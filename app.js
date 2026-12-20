"use strict";
/* ============ 共通 ============ */
const $ = (s, r = document) => r.querySelector(s);
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const DAY = 864e5;
const dayNo = ts => Math.floor((ts - new Date(ts).getTimezoneOffset() * 60000) / DAY);
const today = () => dayNo(Date.now());
const dateNo = s => { const [y, m, d] = s.split("-").map(Number); return Math.floor(Date.UTC(y, m - 1, d) / DAY); };
const fmt = ts => { const d = new Date(ts); return `${d.getMonth() + 1}/${d.getDate()}`; };
const shuffle = a => { a = [...a]; for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const uid = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
// 画面が見えている間だけ進む時計(学習時間の計測用)
let clkAcc = 0, clkOn = document.hidden ? 0 : Date.now();
const act = () => clkAcc + (clkOn ? Date.now() - clkOn : 0);
const minText = ms => ms <= 0 ? "0分" : ms < 60000 ? "1分未満" : ms < 36e5 ? `${Math.round(ms / 60000)}分` : `${Math.floor(ms / 36e5)}時間${Math.round(ms % 36e5 / 60000)}分`;
const mmss = ms => { const s = Math.floor(ms / 1000); return `${Math.floor(s / 60)}:${String(s % 60).padStart(2, "0")}`; };
const TFORMS = { ...FORMS, write: { name: "ライティング" }, mock: { name: "過去問" } };
const FMAX = { p1: 18, p2: 6, p3: 7, l1: 12, l2: 12, l3: 5 };   // 過去問1回分の問題数
const todayStr = () => { const d = new Date(); return `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, "0")}-${String(d.getDate()).padStart(2, "0")}`; };
const countWords = s => (s.trim().match(/[A-Za-z0-9][A-Za-z0-9'’\-]*/g) || []).length;

const STATIONS = [
  { name: "申込開始", date: "2027-03-19" },
  { name: "一次試験", date: "2027-05-30" },
  { name: "二次試験", date: "2027-07-11" },
];
/* ============ 単語のスコアモデル ============
   初めて学んだ日に50点。1語につき1日1回、その日の最初の答えだけで点が動く。
   正解: 連続1回目から +10,+20,+30,+40,+50(6回目以降も+50)。4択はその半分。
   惜しい・ヒント使用: 0点で連続はそのまま。まちがい・分からない: -10点で連続は0回。
   学習しないまま10日を過ぎると、100点以上は5日に-1、100点未満は1日に-1。 */
const START = 50, GAIN = [10, 20, 30, 40, 50], IDLE = 10;
const NEXT = [1, 1, 3, 7, 21];                    // 連続0,1,2,3,4回以上のときの次の復習までの日数
const CHOICE = new Set(["ja", "lja", "en"]);      // 4択の形式
function decay(sc, idle) {
  let k = idle - IDLE; if (k <= 0) return sc;
  if (sc >= 100) { const need = (sc - 99) * 5; if (k < need) return sc - Math.floor(k / 5); k -= need; sc = 99; }
  return Math.max(0, sc - k);
}
const nextDay = (sc, st, d) => sc >= 100 ? d + IDLE + (sc - 99) * 5 : d + NEXT[Math.min(st, 4)];   // 100点以上は99点に下がる日
function scoreAnswer(s, r, m, d) {
  if (s.sc === null) { s.sc = START; s.day = d; }
  if (s.ansDay === d) { s.day = d; return; }      // 同じ日の2回目以降は点を動かさない
  s.sc = decay(s.sc, d - s.day); s.ansDay = s.day = d;
  if (r === "○") { s.st++; const g = GAIN[Math.min(s.st, 5) - 1]; s.sc += !m || CHOICE.has(m) ? g / 2 : g; }
  else if (r !== "△") { s.st = 0; s.sc = Math.max(0, s.sc - 10); }
  s.due = nextDay(s.sc, s.st, d);
}
/* ============ 保存 ============ */
const load = (k, d) => { try { return JSON.parse(localStorage.getItem(k)) ?? d; } catch { return d; } };
let events = load("p1.events", []);
let meta = Object.assign({ newPerDay: 10, sound: true, url: "", key: "", cursor: 0, unsent: [], fb: {}, mean: {}, drafts: {}, times: {}, lastSync: 0 }, load("p1.meta", {}));
let saveFailed = false;
function save() {
  try {
    localStorage.setItem("p1.events", JSON.stringify(events));
    localStorage.setItem("p1.meta", JSON.stringify(meta));
    saveFailed = false;
  } catch { if (!saveFailed) toast("記録を保存できませんでした。端末の空き容量を確認してください。"); saveFailed = true; }
}
function push(t, k, extra = {}) {
  const e = { id: uid(), ts: Date.now(), t, k, ...extra };
  events.push(e); meta.unsent.push(e.id); save(); derive(); return e;
}

/* ============ 記録から成績を組み立てる ============ */
const WMAP = new Map(WORDS.map(w => [w.w, w]));
const QMAP = new Map(QUESTIONS.map(q => [q.id, q]));
let D;
function derive() {
  D = { words: {}, added: {}, forms: {}, tags: {}, q: {}, days: new Set(), subs: [], newToday: 0, flags: {}, ms7: 0, dayMs: {}, dayN: {}, time: {}, time7: {}, mocks: [] };
  const T = today(), W = k => (D.words[k] ??= { n: 0, ok: 0, half: 0, ng: 0, last: null, sc: null, st: 0, day: 0, ansDay: 0, due: 0, first: 0, known: false });
  const gone = new Set(events.filter(e => e.t === "mdel").map(e => e.k));
  for (const e of [...events].sort((a, b) => a.ts - b.ts)) {
    const d = dayNo(e.ts);
    if (["ans", "triage", "sub", "time"].includes(e.t)) D.days.add(d);
    if (e.t === "ans") D.dayN[d] = (D.dayN[d] || 0) + 1;
    const tf = e.t === "ans" ? e.f : e.t === "triage" ? "word" : e.t === "time" ? e.k : null;   // 提出(sub)の時間は time 側で集計済み
    if (tf && e.ms > 0) {
      D.dayMs[d] = (D.dayMs[d] || 0) + e.ms; D.time[tf] = (D.time[tf] || 0) + e.ms;
      if (d > T - 7) { D.ms7 += e.ms; D.time7[tf] = (D.time7[tf] || 0) + e.ms; }
    }
    if (e.t === "triage") {
      const s = W(e.k); if (!s.first) s.first = d;
      s.known = e.r === "known";
      if (s.sc === null) { s.sc = START; s.day = d; s.due = s.known ? d + 1 : d; }
    } else if (e.t === "ans") {
      (D.forms[e.f] ??= []).push(e);
      if (e.f === "word") {
        const s = W(e.k); if (!s.first) s.first = d;
        s.n++; s.last = e.r;
        if (e.r === "○") s.ok++; else if (e.r === "△") s.half++; else s.ng++;
        scoreAnswer(s, e.r, e.m, d);
      } else {
        D.q[e.k] = { r: e.r, ts: e.ts };
        const q = QMAP.get(e.k); if (q && q.form === "p1") (D.tags[q.tag] ??= []).push(e);
      }
    } else if (e.t === "add") D.added[e.k] = { w: e.k, ja: e.d?.ja || "", ctx: e.d?.ctx || "", ts: e.ts };
    else if (e.t === "del") delete D.added[e.k];
    else if (e.t === "sub") D.subs.push(e);
    else if (e.t === "flag") D.flags[e.k] = e.ts;
    else if (e.t === "mock" && !gone.has(e.id)) {
      const x = dateNo(e.d.date), ms = (e.d.min || 0) * 60000; D.mocks.push({ id: e.id, k: e.k, ts: e.ts, ...e.d }); D.days.add(x);
      if (ms) { D.dayMs[x] = (D.dayMs[x] || 0) + ms; D.time.mock = (D.time.mock || 0) + ms; if (x > T - 7 && x <= T) { D.ms7 += ms; D.time7.mock = (D.time7.mock || 0) + ms; } }
    }
  }
  D.mocks.sort((a, b) => a.date < b.date ? -1 : a.date > b.date ? 1 : a.ts - b.ts);
  for (const s of Object.values(D.words)) s.now = s.sc === null ? null : decay(s.sc, T - s.day);
  for (const a of Object.values(D.added)) if (!a.ja && meta.mean[a.w]) a.ja = meta.mean[a.w];
  for (const s of Object.values(D.words)) if (s.first === T && !s.known) D.newToday++;
}
function wordInfo(k) {
  const b = WMAP.get(k), a = D.added[k];
  if (b) return { ...b, prio: !!a };
  if (a) return { w: k, pos: "", ipa: "", ja: a.ja, ex: a.ctx, exJa: "", added: true, prio: true };
  return null;
}
const allWords = () => [...new Set([...Object.keys(D.added), ...WMAP.keys()])].map(wordInfo);
const LEVELS = [["new", "未学習"], ["lv1", "習得中"], ["lv2", "もう少し"], ["lv3", "ほぼ習得済"], ["master", "習得"]];
const wscore = k => D.words[k]?.now ?? null;
const status = k => { const v = wscore(k); return LEVELS[v === null ? 0 : v <= 50 ? 1 : v <= 80 ? 2 : v < 100 ? 3 : 4]; };
const isWeak = k => { const s = D.words[k]; return !!s && s.n > 0 && s.last !== "○"; };
const avgScore = () => { const a = Object.values(D.words).filter(s => s.now !== null); return a.length ? Math.round(a.reduce((x, s) => x + s.now, 0) / a.length) : null; };
const scoreLine = k => { const s = D.words[k], v = wscore(k); if (v === null) return `<p class="sub">まだ学習していません(最初は50点から)</p>`; const n = s.due - today(); return `<p class="sub">スコア <b>${v}点</b>(${status(k)[1]}) ・ 連続${s.st}回 ・ ○${s.ok} △${s.half} ×${s.ng} ・ 次の復習 ${n <= 0 ? "今日" : `${n}日後`}</p>`; };
const rate = a => a.length ? Math.round(100 * a.reduce((s, e) => s + (e.r === "○" ? 1 : e.r === "△" ? .5 : 0), 0) / a.length) : null;

/* ============ 単語の検索(活用形→見出し語) ============ */
function stems(x) {
  const c = [x], add = y => y.length > 1 && c.push(y);
  x = x.replace(/['’]s$/, ""); add(x);
  if (x.endsWith("ies") || x.endsWith("ied")) add(x.slice(0, -3) + "y");
  if (x.endsWith("es")) add(x.slice(0, -2));
  if (x.endsWith("s")) add(x.slice(0, -1));
  for (const suf of ["ed", "ing", "er", "est"]) if (x.endsWith(suf)) {
    const b = x.slice(0, -suf.length); add(b); add(b + "e");
    if (b.length > 2 && b.at(-1) === b.at(-2)) add(b.slice(0, -1));
  }
  if (x.endsWith("ly")) add(x.slice(0, -2));
  return [...new Set(c)];
}
function lookup(raw) {
  const low = raw.toLowerCase();
  for (const c of stems(low)) {
    if (WMAP.has(c)) return { w: c, ja: WMAP.get(c).ja, ipa: WMAP.get(c).ipa };
    if (D.added[c]) return { w: c, ja: D.added[c].ja, ipa: "" };
    if (Object.hasOwn(GLOSS, c)) return { w: c, ja: GLOSS[c], ipa: "" };
  }
  return { w: low.replace(/['’]s$/, ""), ja: "", ipa: "" };
}
const tapText = s => esc(s.replace(/\( \)/g, "(\u00a0\u00a0\u00a0\u00a0\u00a0\u00a0)")).replace(/&#39;/g, "’").split(/(&[a-z]+;)/).map(p => p.startsWith("&") ? p :
  p.replace(/[A-Za-z][A-Za-z’\-]*/g, m => `<span class="tw${S && S.marks.has(lookup(m).w) ? " marked" : ""}" data-tw="${m}">${m}</span>`)).join("");

/* ============ 音声(端末内蔵の読み上げ) ============ */
const TTS = "speechSynthesis" in window;
let voices = [];
const loadVoices = () => { voices = speechSynthesis.getVoices().filter(v => /^en[-_]/i.test(v.lang)); };
if (TTS) { loadVoices(); speechSynthesis.addEventListener?.("voiceschanged", loadVoices); }
function pickVoice(sex) {
  const us = voices.filter(v => /en[-_]US/i.test(v.lang)), pool = us.length ? us : voices;
  const re = sex === "A" ? /\b(david|mark|guy|alex|fred|aaron|male|christopher|eric)\b/i : /(zira|jenny|samantha|aria|ava|allison|female|michelle)/i;
  return pool.find(v => re.test(v.name)) || pool[0] || null;
}
let speakRun = 0;
function speak(lines, onEnd) {
  if (!TTS) { toast("この端末では読み上げを使えません。"); onEnd?.(false); return; }
  const run = ++speakRun; speechSynthesis.cancel();
  const list = typeof lines === "string" ? [["B", lines]] : lines;
  const next = i => {
    if (run !== speakRun) return;
    if (i >= list.length) return onEnd?.(true);
    const u = new SpeechSynthesisUtterance(list[i][1]), v = pickVoice(list[i][0]);
    u.lang = "en-US"; if (v) u.voice = v; u.rate = .95; u.pitch = list[i][0] === "A" ? .85 : 1.1;
    u.onend = () => setTimeout(() => next(i + 1), 250);
    u.onerror = () => { if (run === speakRun) onEnd?.(false); };
    window._utt = u; speechSynthesis.speak(u);
  };
  next(0);
}
const hush = () => { speakRun++; if (TTS) speechSynthesis.cancel(); };
const spk = t => TTS ? `<button class="spk" data-say="${esc(t)}" aria-label="発音を聞く">▶ 発音</button>` : "";

/* ============ 出題 ============ */
let S = null;   // 学習中の状態
let recent = []; // 直前に見た英文(単語追加の候補に使う)
const note = t => { if (t) { recent = recent.filter(x => x !== t); recent.unshift(t); recent = recent.slice(0, 3); } };
const PRI = { "×": 0, "無": 0, "△": 1, "○": 2 };
const dueWords = () => allWords().filter(w => w.ja && D.words[w.w] && D.words[w.w].due <= today())
  .sort((a, b) => { const x = D.words[a.w], y = D.words[b.w]; return (PRI[x.last] ?? 2) - (PRI[y.last] ?? 2) || x.due - y.due; });
function newWords() {
  const un = allWords().filter(w => w.ja && !D.words[w.w]);
  const pr = un.filter(w => w.prio), rest = shuffle(un.filter(w => !w.prio));
  return [...pr.slice(0, 5), ...rest, ...pr.slice(5)];   // 追加語の優先は1回5語まで
}
const clozeRe = w => new RegExp("(^|[^A-Za-z])(" + w.replace(/[.*+?^${}()|[\]\\]/g, "\\$&") + ")(?![A-Za-z])", "i");
// 連続回数とスコアから出題形式を決める
const COST = { ja: 8, lja: 9, en: 9, cloze: 20, dict: 20, spell: 18, order: 30, sent: 45 };   // 1問の目安(秒)
function wordMode(w) {
  const s = D.words[w.w], st = s?.st || 0, v = s?.now ?? START, ex = w.ex && clozeRe(w.w).test(w.ex), snd = meta.sound && TTS;
  const any = a => { a = a.filter(Boolean); return a.length ? a[Math.floor(Math.random() * a.length)] : "spell"; };
  const full = [ex && w.exJa && "sent", ex && "order"];
  if (v >= 100) return any([...full, ex && "cloze"]);
  if (st >= 4) return any(full);
  if (st === 3 || v >= 81) return any([ex && "cloze", snd && "dict"]);
  if (st === 2) return "en";
  return any(["ja", snd && "lja"]);
}
const wordItem = w => ({ type: "word", w: w.w, mode: wordMode(w) });
const within = (items, sec) => { let t = 0; return items.filter((x, i) => (t += COST[x.mode]) <= sec || i === 0); };
function questionPool(forms) {
  return QUESTIONS.filter(q => forms.includes(q.form)).map(q => ({ q, s: D.q[q.id], z: Math.random() }))
    .sort((a, b) => (a.s ? (a.s.r === "○" ? 2 : 1) : 0) - (b.s ? (b.s.r === "○" ? 2 : 1) : 0) || (a.s?.ts || 0) - (b.s?.ts || 0) || a.z - b.z).map(x => x.q);
}
// 同じ長文の設問は続けて出す
const group = qs => { const out = [], used = new Set(); for (const q of qs) { if (used.has(q.id)) continue; const g = q.passage ? qs.filter(x => x.passage === q.passage).sort((a, b) => a.id < b.id ? -1 : 1) : [q]; g.forEach(x => { used.add(x.id); out.push({ type: "q", q: x.id }); }); } return out; };
const PLAN = { 3: { rev: 130, nw: 3, q: 0 }, 10: { rev: 330, nw: 10, q: 3 }, 20: { rev: 480, nw: 10, q: 8 } };   // rev は復習に使う秒数
function startMenu(min) {
  const p = PLAN[min], rev = within(dueWords().map(wordItem), p.rev);
  const quota = Math.max(0, Math.min(p.nw, meta.newPerDay - D.newToday));
  const forms = ["p1", ...(min === 20 ? ["p2", "p3"] : []), ...(meta.sound ? ["l1", "l2", "l3"] : [])];
  const qs = group(shuffle(questionPool(forms).slice(0, p.q)));
  start([...rev, ...qs], quota, `${min}分コース`);
}
function start(items, quota, title) {
  const fresh = quota ? newWords() : [];
  if (!items.length && !(quota && fresh.length)) { toast("今日の分は終わっています。「練習」から形式を選んで続けられます。"); return; }
  S = { items, i: 0, title, marks: new Set(), log: [], fresh, quota, retry: {}, st: null, ex: {} };
  if (quota) { const n = Math.min(quota, fresh.length); for (let j = 0; j < n; j++) S.items.splice(Math.min(j * 4, S.items.length), 0, { type: "triage" }); }
  nextItem(0); location.hash = "#study"; render();
}
const itemForm = it => it.type === "q" ? QMAP.get(it.q).form : "word";
// 解説を読んでいる時間も学習時間に加える(1問につき最大3分)
function settle() { const st = S?.st, it = S?.items[S.i]; if (!st || !it || st.t1 == null) return; const f = itemForm(it); S.ex[f] = (S.ex[f] || 0) + Math.min(act() - st.t1, 180000); st.t1 = act(); }
function flushTime() { if (!S) return; settle(); for (const [f, ms] of Object.entries(S.ex)) if (ms >= 1000) push("time", f, { ms: Math.round(ms) }); S.ex = {}; }
// 途中で離れても、答え終えた分は記録する
function leave() { const st = S?.st; if (!st) return; if (st.pend) { const r = st.pend; st.pend = null; commitTriage(r); } else if (!st.done && st.res) commit(st.res); else if (st.right && !st.done) commit("○"); }
function nextItem(step = 1) {
  settle(); hush(); S.i += step; S.st = null;
  const it = S.items[S.i]; if (!it) return flushTime();
  if (it.type === "triage" && !it.w) { const w = S.fresh.shift(); if (!w) { S.items.splice(S.i, 1); return nextItem(0); } it.w = w.w; }
  const st = S.st = { t0: act(), t1: null, pick: null, done: false, plays: 0 };
  if (it.type === "word") {
    const w = wordInfo(it.w); if (CHOICE.has(it.mode)) st.choices = wordChoices(w, it.mode); else st.txt = "";
    if (it.mode === "order") { st.toks = orderTokens(w.ex); st.sel = []; st.deck = shuffle(st.toks.map((_, i) => i)); }
    if (it.mode === "ja") note(w.ex);   // ほかの形式では、答えが分かる英文を解答前の一覧に出さない
    st.auto = it.mode === "lja" || it.mode === "dict";
  } else if (it.type === "q") {
    const q = QMAP.get(it.q); st.choices = shuffle(q.choices.map((t, i) => ({ t, ok: i === 0 })));
    if (q.form === "p1") note(q.text.replace("( )", q.choices[0]) + " " + q.choices.join(" "));
    if (q.passage) note(PASSAGES[q.passage].text.join(" "));
  } else { st.card = false; note(wordInfo(it.w).ex); }
}
const kanji = s => { const r = new Set(); (s.match(/[\u4e00-\u9fff]{2,}/g) || []).forEach(x => { for (let i = 0; i < x.length - 1; i++) r.add(x.slice(i, i + 2)); }); return r; };
function wordChoices(w, mode) {
  const k = kanji(w.ja), clash = x => [...kanji(x.ja)].some(b => k.has(b));
  const base = WORDS.filter(x => x.w !== w.w && !clash(x) && x.ja !== w.ja);
  const same = shuffle(base.filter(x => !w.pos || x.pos === w.pos)), picks = [...same, ...shuffle(base)].slice(0, 3);
  return shuffle([w, ...picks].map((x, i) => ({ t: mode === "en" ? x.w : x.ja, ok: i === 0 })));
}
const orderTokens = ex => ex.replace(/[.?!]+$/, "").split(/\s+/).map((x, i) => i === 0 && !/^(I|I'm|English)$/.test(x) ? x[0].toLowerCase() + x.slice(1) : x);
const norm = s => s.toLowerCase().replace(/[’‘]/g, "'").replace(/[^a-z0-9' ]+/g, " ").replace(/\s+/g, " ").trim();
function dist(a, b) { let p = [...Array(b.length + 1).keys()]; for (let i = 1; i <= a.length; i++) { const c = [i]; for (let j = 1; j <= b.length; j++) c[j] = Math.min(p[j] + 1, c[j - 1] + 1, p[j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1)); p = c; } return p[b.length]; }
function judge(mode, w, txt) {
  const a = norm(txt);
  if (mode === "order") return a === norm(w.ex) ? "○" : "×";
  if (mode === "sent") {
    const b = norm(w.ex); if (a === b) return "○";
    const A = a.split(" "), B = b.split(" "), hit = B.filter(x => { const i = A.indexOf(x); if (i < 0) return false; A.splice(i, 1); return true; }).length;
    return clozeRe(w.w).test(txt) && hit / B.length >= .7 ? "△" : "×";
  }
  const b = norm(w.w); return a === b ? "○" : dist(a, b) <= (b.length >= 8 ? 2 : b.length >= 4 ? 1 : 0) ? "△" : "×";
}
function submitTyped(giveUp) {
  const st = S.st, it = S.items[S.i]; if (!st || st.pick !== null || st.txt === undefined) return;
  const w = wordInfo(it.w), txt = it.mode === "order" ? st.sel.map(i => st.toks[i]).join(" ") : st.txt;
  if (!giveUp && !txt.trim()) return toast("答えを入れてください");
  hush(); st.pick = giveUp ? -1 : 0; st.given = giveUp ? "" : txt;
  st.ms = Math.min(act() - st.t0, it.mode === "sent" || it.mode === "order" ? 180000 : 90000); st.t1 = act();
  st.raw = giveUp ? "無" : judge(it.mode, w, txt); st.res = st.raw === "○" && st.hint ? "△" : st.raw;
  note(w.ex); render(); if (meta.sound) speak(it.w);
}
function answer(i) {   // i = -1 は「わからない」
  const st = S.st, it = S.items[S.i]; if (!st || !st.choices || st.pick !== null) return;
  hush(); st.pick = i; st.ms = Math.min(act() - st.t0, it.type === "word" ? 60000 : 600000); st.t1 = act();
  st.right = i >= 0 && st.choices[i].ok;
  if (!st.right) commit(i < 0 ? "無" : "×");
  const q = it.type === "q" && QMAP.get(it.q);
  if (it.type === "word") note(wordInfo(it.w).ex);
  if (q && q.script) note(q.script.map(x => x[1]).join(" "));
  render(!q); if (q) $(q.passage ? ".choices" : ".exp").scrollIntoView({ block: q.passage ? "start" : "nearest" }); if (it.type === "word" && meta.sound) speak(it.w);
}
function commit(r) {
  const st = S.st, it = S.items[S.i]; if (st.done) return; st.done = true;
  const f = it.type === "word" ? "word" : QMAP.get(it.q).form, k = it.type === "word" ? it.w : it.q;
  push("ans", k, { f, r, ms: st.ms, ...(it.mode ? { m: it.mode } : {}), ...(st.self ? { self: 1 } : {}) }); S.log.push({ f, k, r });
  if (it.type === "word" && (r === "×" || r === "無") && (S.retry[k] = (S.retry[k] || 0) + 1) <= 2)
    S.items.splice(Math.min(S.i + 5, S.items.length), 0, { type: "word", w: k, mode: "ja" });
}
function confirmRight(r) { commit(r); nextItem(); render(); }
function commitTriage(r) {
  const it = S.items[S.i]; push("triage", it.w, { r, ms: S.st.ms });
  if (r === "known") { if (S.fresh.length) S.items.splice(S.i + 1, 0, { type: "triage" }); }   // 知っている語は新出の数に含めず、次の候補を出す
  else S.items.splice(Math.min(S.i + 4, S.items.length), 0, { type: "word", w: it.w, mode: "ja" });
}
function triage(r) {
  const st = S.st, it = S.items[S.i];
  if (st.card) { st.pend = null; commitTriage(r); nextItem(); return render(); }   // 「やっぱりあやしい」
  st.card = true; st.ms = Math.min(act() - st.t0, 60000); st.t1 = act();
  if (r === "known") st.pend = "known"; else commitTriage(r);
  if (meta.sound) speak(it.w);
  render();
}
function quit() { leave(); settle(); hush(); S.i = S.items.length; S.st = null; flushTime(); render(); sync(true); }

/* ============ ライティングの時間 ============ */
let W = null;   // 計測中の課題
const wTotal = id => (meta.times[id] || 0) + (W && W.id === id ? act() - W.t0 : 0);
function wFlush() { if (!W) return; const ms = Math.round(act() - W.t0); W.t0 = act(); if (ms < 1000) return; meta.times[W.id] = (meta.times[W.id] || 0) + ms; push("time", "write", { ms }); }
function wStart(id) { if (!W) { W = { id, t0: act(), last: act() }; wTick(); } }
function wStop() { wFlush(); W = null; wTick(); }
function wTick() {
  const el = $("#wt"); if (!el) return;
  if (W && act() - W.last > 600000) { wFlush(); W = null; toast("10分間入力がないため、計測を止めました"); }
  const t = WRITING.find(x => x.id === el.dataset.id), used = wTotal(t.id), rest = t.mins * 60000 - used;
  el.textContent = rest >= 0 ? `残り ${mmss(rest + (rest % 1000 ? 999 : 0))}` : `時間超過 +${mmss(-rest)}`;
  el.classList.toggle("over", rest < 0);
  $("#wover").hidden = rest >= 0;
  $("#wbtn").textContent = W ? "一時停止" : used ? "再開する" : "計測を始める";
}
setInterval(wTick, 500);
/* ============ 画面 ============ */
const V = {};
V.home = () => {
  const T = today(), due = dueWords().length, left = Math.max(0, meta.newPerDay - D.newToday);
  const next = STATIONS.find(s => dateNo(s.date) >= T) || STATIONS.at(-1), exam = STATIONS[1];
  const jp = d => { const [, m, x] = d.split("-").map(Number); return `${m}月${x}日`; };
  const avg = avgScore();
  const d1 = dateNo(exam.date) - T, d2 = dateNo(next.date) - T;
  const fbNew = D.subs.filter(s => meta.fb[s.id] && !meta.fb[s.id].seen).length;
  return `
  <section class="sign" aria-label="試験までの日数">
    <p class="sign-name">英検準1級 ${exam.name}</p><p class="sign-sub">Sunday, May 30</p>
    <p class="sign-days">${d1 > 0 ? `あと<b>${d1}</b>日` : d1 === 0 ? "今日が試験日です" : "一次試験は終了しました"}</p>
    <div class="sign-band"><span>いま ${fmt(Date.now())}</span><span>${d2 >= 0 ? `${next.name} ${jp(next.date)}${next === exam ? "" : ` あと${d2}日`}` : ""}</span></div>
  </section>
  ${fbNew ? `<a class="notice" href="#write">添削が${fbNew}件返ってきています</a>` : ""}
  <section><h2>今日の学習</h2>
    <p class="sub">復習 ${due}語 ・ 新しい単語 あと${left}語</p>
    <div class="courses">
      <button class="course" data-act="menu" data-v="3"><b>3分</b><span>単語だけ</span></button>
      <button class="course main" data-act="menu" data-v="10"><b>10分</b><span>単語と問題</span></button>
      <button class="course" data-act="menu" data-v="20"><b>20分</b><span>長文も入れて</span></button>
    </div>
    <label class="switch"><input type="checkbox" data-set="sound" ${meta.sound ? "checked" : ""}><span>音を出せる(オフなら聞く問題を出しません)</span></label>
  </section>
  ${weekChart()}
  <section><h2>単語 ${allWords().length}語${avg === null ? "" : ` ・ 平均スコア ${avg}点`}</h2>${levelTiles()}
  </section>`;
};
function levelTiles() { const n = {}; allWords().forEach(w => { const s = status(w.w)[0]; n[s] = (n[s] || 0) + 1; }); return `<dl class="counts five">${[...LEVELS].reverse().map(([c, t]) => `<div><dt>${t}</dt><dd>${n[c] || 0}</dd></div>`).join("")}</dl>`; }
function weekChart() {
  const T = today(), ds = [...Array(7)].map((_, i) => T - 6 + i), top = Math.max(600000, ...ds.map(d => D.dayMs[d] || 0));
  return `<section><h2>勉強した時間</h2>
    <dl class="counts"><div><dt>今日</dt><dd>${minText(D.dayMs[T] || 0)}</dd></div><div><dt>今日解いた数</dt><dd>${D.dayN[T] || 0}問</dd></div><div><dt>直近7日の合計</dt><dd>${minText(D.ms7)}</dd></div></dl>
    <ol class="week" aria-label="直近7日の学習時間">${ds.map(d => { const ms = D.dayMs[d] || 0, x = new Date(d * DAY); return `<li class="${d === T ? "now" : ""}"><span class="wv">${minText(ms)}</span><span class="wb" aria-hidden="true"><i style="height:${ms ? Math.max(3, Math.round(100 * ms / top)) : 0}%"></i></span><span>${d === T ? "今日" : "日月火水木金土"[x.getUTCDay()]}<small>${x.getUTCMonth() + 1}/${x.getUTCDate()}</small></span></li>`; }).join("")}</ol></section>`;
}
V.practice = () => {
  const weakQ = QUESTIONS.filter(q => D.q[q.id] && D.q[q.id].r !== "○").length, weakW = allWords().filter(w => isWeak(w.w)).length;
  return `<h1>1問1答</h1>
  <div class="row2"><button class="btn" data-act="mix">おまかせ10問</button><button class="btn ghost" data-act="weak" ${weakQ + weakW ? "" : "disabled"}>苦手だけ(${weakQ + weakW})</button></div>
  <h2>形式を選ぶ</h2><ul class="list">${Object.entries(FORMS).map(([f, x]) => {
    const a = D.forms[f] || [], total = f === "word" ? allWords().filter(w => w.ja).length : QUESTIONS.filter(q => q.form === f).length;
    return `<li><button class="item" data-act="form" data-v="${f}"><span><b>${x.name}</b><small>${total}${f === "word" ? "語" : "問"}</small></span><span class="num">${a.length ? `${rate(a)}%` : "未挑戦"}</span></button></li>`;
  }).join("")}</ul>
  <h2>過去問</h2><ul class="list"><li><a class="item" href="#mock"><span><b>過去問の結果を記録</b><small>形式別の正解数と時間を残します</small></span><span class="num">${D.mocks.length ? `${D.mocks.length}回` : "未記録"}</span></a></li></ul>
  <p class="sub">要約と意見論述の練習は「ライティング」にあります。</p>`;
};
function choicesHtml(st) {
  return `<ol class="choices">${st.choices.map((c, i) => `<li><button data-act="ans" data-v="${i}" ${st.pick !== null ? "disabled" : ""} class="${st.pick === null ? "" : c.ok ? "right" : i === st.pick ? "wrong" : "dim"}"><span class="n">${i + 1}</span><span>${esc(c.t)}</span>${st.pick !== null && c.ok ? `<span class="mk">正解</span>` : st.pick === i ? `<span class="mk">あなたの答え</span>` : ""}</button></li>`).join("")}</ol>
  ${st.pick === null ? `<button class="link" data-act="ans" data-v="-1">わからない</button>` : ""}`;
}
V.study = () => {
  if (!S) { return `<h1>学習</h1><p>学習が始まっていません。</p><a class="btn" href="#home">ホームへ</a>`; }
  const it = S.items[S.i], st = S.st;
  if (!it) return finish();
  const head = `<div class="sbar"><button class="link" data-act="quit">終わる</button><progress max="${S.items.length}" value="${S.i}" aria-label="進み具合"></progress><span>${S.i + 1}/${S.items.length}</span></div>`;
  let body = "", foot = "";
  if (it.type === "triage") {
    const w = wordInfo(it.w);
    body = `<p class="kind">新しい単語${w.added ? "(自分で追加)" : ""}</p><p class="big" lang="en">${esc(w.w)}</p><p class="ipa">${w.ipa ? `/${esc(w.ipa)}/` : ""} ${spk(w.w)}</p>` +
      (st.card ? wordCard(w) + (st.pend ? `<p class="sub">思っていた意味と合っていましたか? 明日、確認問題を出します。</p>` : "") : `<p class="sub">意味が分かりますか?</p>`);
    foot = st.card ? `${st.pend ? `<button class="btn ghost" data-act="tri" data-v="unsure">あやしかった</button>` : ""}<button class="btn" data-act="next">${st.pend ? "合っていた" : "次へ"}</button>` :
      `<button class="btn ghost" data-act="tri" data-v="known">知っている</button><button class="btn ghost" data-act="tri" data-v="unsure">あやしい</button><button class="btn" data-act="tri" data-v="unknown">知らない</button>`;
  } else if (it.type === "word") {
    const w = wordInfo(it.w), open = st.pick !== null;
    body = wordHead(it.mode, w, st, open) + (st.choices ? choicesHtml(st) : open ? "" : typedHtml(it.mode, w, st));
    if (open) body += `${st.txt !== undefined && st.given ? `<p>あなたの答え: <b lang="en">${esc(st.given)}</b></p>` : ""}` + wordCard(w) + (st.done ? scoreLine(it.w) : "");  } else {
    const q = QMAP.get(it.q), open = st.pick !== null, p = q.passage && PASSAGES[q.passage];
    body = `<p class="kind">${FORMS[q.form].name}</p>`;
    if (p) body += `<article class="passage" lang="en"><h2>${esc(p.title)}</h2>${p.text.map(x => `<p>${tapText(x)}</p>`).join("")}</article>`;
    if (q.situation) body += `<p class="stem" lang="en"><b>Situation: </b>${tapText(q.situation)}</p>`;
    if (q.script) body += TTS ? `<button class="btn play" data-act="play">${st.plays ? "もう一度聞く" : "音声を聞く"}</button>${!open ? `<p class="sub">${st.plays > 1 ? "2回以上聞いたので、正解しても△になります。" : "本番と同じく1回で聞き取るのが目標です。"}</p>` : ""}` : `<p class="warn">この端末では音声を再生できません。「終わる」を押して別の形式を選んでください。</p>`;
    if (!q.script || q.form === "l3" || open) body += `<p class="stem" lang="en">${q.form === "p2" ? esc(q.text) : tapText(q.text).replace(/\n/g, "<br>")}</p>`;
    else body += `<p class="sub">質問も音声で流れます。</p>`;
    body += choicesHtml(st);
    if (open) body += `<div class="exp"><h3>解説</h3><p>${esc(q.exp)}</p>${q.tr ? `<p class="sub">${esc(q.tr)}</p>` : ""}${q.script ? `<h3>放送文</h3>${q.script.map(([s, t]) => `<p lang="en">${q.form === "l1" ? (s === "A" ? "男性: " : "女性: ") : ""}${tapText(t)}</p>`).join("")}` : ""}
      ${q.form === "p1" ? `<h3>選択肢の単語</h3><p lang="en" class="chips">${q.choices.map(c => { const l = c.includes(" ") ? phr(c) : lookup(c); return `<button class="chip" data-word="${esc(l.w)}">${esc(l.w)}<small>${esc(l.ja)}</small></button>`; }).join("")}</p>` : ""}
      <button class="link" data-act="flag" data-v="${q.id}" ${D.flags[q.id] ? "disabled" : ""}>${D.flags[q.id] ? "報告しました" : "この問題はおかしい"}</button></div>`;
  }
  if (st.pick !== null && st.res) {
    const ok = st.res === "○", alt = !ok && st.raw !== "○" && st.given && (it.mode === "sent" || it.mode === "order");
    foot = `<p class="verdict ${ok ? "ok" : st.res === "△" ? "" : "ng"}">${ok ? "○ 正解" : st.res === "△" ? (st.hint && st.raw === "○" ? "△ 正解(ヒント使用)" : "△ 惜しい") : st.pick < 0 ? "× 答えを確認しましょう" : "× 不正解"}</p>${alt ? `<button class="btn ghost" data-act="self">この答えも正しい</button>` : ""}<button class="btn" data-act="next">次へ</button>`;
  } else if (st.pick !== null && it.type !== "triage") foot = st.right
    ? (st.plays > 1 ? `<p class="verdict">△ 正解(2回以上聞いた)</p><button class="btn" data-act="conf" data-v="△">次へ</button>` : `<p class="verdict ok">○ 正解</p><button class="btn ghost" data-act="conf" data-v="△">自信なし △</button><button class="btn" data-act="conf" data-v="○">自信あり ○</button>`)
    : `<p class="verdict ng">× ${st.pick < 0 ? "答えを確認しましょう" : "不正解"}</p><button class="btn" data-act="next">次へ</button>`;
  else if (it.type !== "triage") foot = `<button class="link" data-act="quick">+ 分からない単語を追加</button>`;
  return head + `<div class="card">${body}</div><div class="foot">${foot}</div>`;
};
const ipaRow = w => `<p class="ipa">${w.ipa ? `/${esc(w.ipa)}/` : ""} ${spk(w.w)}</p>`;
function wordHead(mode, w, st, open) {
  const kind = { ja: "意味を選ぶ", lja: "聞いて意味を選ぶ", en: "意味に合う英語を選ぶ", cloze: "空所に入る語を書く", dict: "聞いて書く", spell: "英語で書く", order: "正しい順に並べる", sent: "英文にして書く" }[mode];
  const k = `<p class="kind">${kind}</p>`;
  if (mode === "ja" || open) return k + `<p class="big" lang="en">${esc(w.w)}</p>` + ipaRow(w);
  if (mode === "lja" || mode === "dict") return k + `<button class="btn play" data-act="hear">もう一度聞く</button>`;
  if (mode === "en" || mode === "spell") return k + `<p class="big jp">${esc(w.ja)}</p>`;
  if (mode === "cloze") return k + `<p class="stem" lang="en">${w.ex.split(clozeRe(w.w)).map((x, i) => i === 2 ? `<span class="blank">(${"\u00a0".repeat(8)})</span>` : tapText(x)).join("")}</p><p class="sub">${esc(w.exJa || "意味: " + w.ja)}</p>`;
  return k + `<p class="stem">${esc(w.exJa || "「" + w.ja + "」を使った文")}</p>`;
}
function hintText(mode, w, st) {
  if (mode === "dict") return `意味: ${w.ja}`;
  if (mode === "sent") return `使う語: ${w.w}`;
  if (mode === "order") return `最初の2語: ${st.toks.slice(0, 2).join(" ")}`;
  return `${w.w.split(" ").map(x => x[0] + " _".repeat(x.length - 1)).join("   ")}(${w.w.replace(/ /g, "").length}文字)`;
}
function typedHtml(mode, w, st) {
  const hint = st.hint ? `<p class="notice">ヒント ${esc(hintText(mode, w, st))}</p>` : "";
  const tail = `${hint}<div class="row2"><button class="btn" type="submit">答える</button></div><div class="row2"><button class="link" type="button" data-act="hint" ${st.hint ? "disabled" : ""}>ヒントを見る(正解でも△)</button><button class="link" type="button" data-act="giveup">分からない</button></div></form>`;
  if (mode === "order") return `<form id="ansf"><div class="slots" lang="en" aria-label="並べた語">${st.sel.map((i, n) => `<button type="button" class="chip" data-act="untok" data-v="${n}">${esc(st.toks[i])}</button>`).join("") || `<span class="sub">下の語を順に押してください</span>`}</div><div class="chips" lang="en">${st.deck.filter(i => !st.sel.includes(i)).map(i => `<button type="button" class="chip" data-act="tok" data-v="${i}">${esc(st.toks[i])}</button>`).join("")}</div>${tail}`;
  const at = `id="ans" lang="en" aria-label="答え" autocapitalize="none" autocomplete="off" autocorrect="off" spellcheck="false"`;
  return `<form id="ansf">${mode === "sent" ? `<textarea ${at} rows="3">${esc(st.txt)}</textarea>` : `<input ${at} maxlength="60" value="${esc(st.txt)}">`}${tail}`;
}
const PHR = { "called off": "call off", "lived up to": "live up to", "taken over": "take over", "figured out": "figure out", "fell through": "fall through", "backed down": "back down", "got over": "get over" };
const phr = c => { const w = WMAP.get(PHR[c] || c); return w ? { w: w.w, ja: w.ja } : { w: c, ja: "" }; };
const wordCard = (w, hideEx) => `<div class="exp"><p class="ja">${esc(w.w)}${w.ipa && hideEx ? ` <span class="ipa">/${esc(w.ipa)}/</span>` : ""}: ${esc(w.ja)}</p>${w.ex && !hideEx ? `<p lang="en">${tapText(w.ex)} ${spk(w.ex)}</p><p class="sub">${esc(w.exJa)}</p>` : ""}</div>`;
function finish() {
  const L = S.log, ng = [...new Set(L.filter(x => x.f === "word" && x.r !== "○").map(x => x.k))], marks = [...S.marks].filter(w => !D.added[w]);
  return `<h1>${L.length ? "おつかれさまでした" : "ここまでにします"}</h1><p>${esc(S.title)} ・ ${L.length}問 ${L.length ? `・ 得点率 ${rate(L)}%` : ""}</p>
  ${marks.length ? `<h2>印をつけた単語</h2><p class="sub">押すと単語リストに追加します。</p><p class="chips">${marks.map(w => { const l = lookup(w); return `<button class="chip" data-word="${esc(l.w)}">${esc(l.w)}<small>${esc(l.ja || "意味は要確認")}</small></button>`; }).join("")}</p>` : ""}
  ${ng.length ? `<h2>もう一度見たい単語</h2><ul class="list">${ng.map(k => wordRow(wordInfo(k))).join("")}</ul>` : ""}
  <div class="row2"><a class="btn" href="#home">ホームへ</a><a class="btn ghost" href="#stats">成績を見る</a></div>`;
}
const wordRow = w => { const [c, t] = status(w.w); return `<li><button class="item" data-word="${esc(w.w)}"><span><b lang="en">${esc(w.w)}</b><small>${esc(w.ja || "意味は要確認")}</small></span><span class="wr"><span class="tag ${c}">${t}</span>${wscore(w.w) === null ? "" : `<small>${wscore(w.w)}点 ・ 連続${D.words[w.w].st}回</small>`}</span></button></li>`; };
let wf = { q: "", s: "all", low: false };
V.words = () => {
  const opts = [["all", "すべて"], ["due", "今日の復習"], ...LEVELS, ["added", "自分で追加"]], avg = avgScore();
  return `<h1>単語</h1><p class="lead">${avg === null ? "学習した単語はまだありません" : `平均スコア ${avg}点(学習した${Object.values(D.words).filter(s => s.now !== null).length}語)`}</p>${levelTiles()}
  <details><summary>スコアのしくみ</summary><ul class="rules"><li>初めて学んだ日に50点から始まります。</li><li>正解すると、連続回数に応じて +10、+20、+30、+40、+50点。4択はその半分です。</li><li>惜しい答え、自信なし、ヒントを使った正解は0点で、連続回数は変わりません。</li><li>まちがいと「分からない」は−10点で、連続は0回に戻ります。</li><li>点が動くのは1語につき1日1回、その日の最初の答えだけです。</li><li>10日を過ぎて学習しないと、少しずつ下がります。</li><li>0〜50 習得中、51〜80 もう少し、81〜99 ほぼ習得済、100以上 習得。</li></ul></details>
  <div class="tools"><input id="wq" type="search" placeholder="英語か日本語で検索" aria-label="単語を検索" value="${esc(wf.q)}"><button class="btn" data-act="quick">+ 追加</button></div>
  <div class="seg" role="group" aria-label="絞り込み">${opts.map(([v, t]) => `<button data-act="wf" data-v="${v}" aria-pressed="${wf.s === v}">${t}</button>`).join("")}<button data-act="wlow" aria-pressed="${wf.low}">スコアが低い順</button></div><ul class="list" id="wl">${wordList()}</ul>`;
};
function wordList() {
  const q = wf.q.trim().toLowerCase();
  const r = allWords().filter(w => (!q || w.w.includes(q) || w.ja.includes(q)) && (wf.s === "all" || (wf.s === "due" ? D.words[w.w]?.due <= today() : wf.s === "added" ? !!D.added[w.w] : status(w.w)[0] === wf.s)));
  if (wf.low) r.sort((a, b) => (wscore(a.w) ?? 1e9) - (wscore(b.w) ?? 1e9));
  return r.length ? r.map(wordRow).join("") : `<li class="empty">当てはまる単語はありません。</li>`;
}
V.write = () => `<h1>ライティング</h1><ul class="list">${WRITING.map(t => `<li><a class="item" href="#task/${t.id}"><span><b>${t.kind}</b><small lang="en">${esc(t.title)}</small></span><span class="num">${t.min}〜${t.max}語 ・ ${t.mins}分</span></a></li>`).join("")}</ul>
  <h2>提出と添削</h2>${D.subs.length ? `<ul class="list">${[...D.subs].reverse().map(subRow).join("")}</ul>` : `<p class="empty">提出した答案と添削結果がここに残ります。</p>`}`;
const subRow = s => { const t = WRITING.find(x => x.id === s.k), f = meta.fb[s.id]; return `<li><a class="item" href="#sub/${esc(s.id)}"><span><b>${esc(t?.kind || "")} <span lang="en">${esc(t?.title || s.k)}</span></b><small>${fmt(s.ts)} 提出 ・ ${countWords(s.d?.text || "")}語${s.ms ? ` ・ ${mmss(s.ms)}` : ""}</small></span><span class="tag ${f ? "master" : "new"}">${f ? `添削済み ${esc(f.score || "")}` : meta.unsent.includes(s.id) ? "未送信" : "添削待ち"}</span></a></li>`; };
V.task = id => {
  const t = WRITING.find(x => x.id === id); if (!t) return V.write(); const d = meta.drafts[id] || "", n = countWords(d);
  return `<a class="link" href="#write">← ライティング</a><h1>${t.kind}</h1><p>${esc(t.prompt)}</p>
  <div class="timer"><span id="wt" data-id="${id}" role="timer"></span><button class="btn ghost" id="wbtn" data-act="wtime" data-v="${id}"></button><p class="sub">目安 ${t.mins}分。書き始めると自動で計測します。</p><p id="wover" class="sub" hidden>目安の時間を過ぎました。このまま最後まで書けます。</p></div><article class="passage" lang="en">${t.text.map(x => `<p>${tapText(x)}</p>`).join("")}</article>
  <label for="ta"><b>答案</b></label><textarea id="ta" data-id="${id}" data-min="${t.min}" data-max="${t.max}" lang="en" rows="12" spellcheck="false" autocapitalize="sentences">${esc(d)}</textarea>
  <div class="foot"><p id="wc" class="verdict">${wcText(n, t)}</p><button class="btn" data-act="submit" data-v="${id}" ${n ? "" : "disabled"}>提出する</button></div>`;
};
const wcText = (n, t) => `${n}語 / 目安 ${t.min}〜${t.max}語`;
V.sub = id => {
  const s = D.subs.find(x => x.id === id); if (!s) return V.write(); const f = meta.fb[id];
  if (f && !f.seen) { f.seen = true; save(); }
  const t = WRITING.find(x => x.id === s.k);
  return `<a class="link" href="#write">← ライティング</a><h1>${esc(t?.kind)} <span lang="en">${esc(t?.title)}</span></h1><p class="sub">${fmt(s.ts)} 提出 ・ ${countWords(s.d.text)}語${s.ms ? ` ・ かかった時間 ${mmss(s.ms)}(目安 ${t?.mins}分${t && s.ms > t.mins * 60000 ? `、${mmss(s.ms - t.mins * 60000)}超過` : ""})` : ""}</p>
  ${f ? `<div class="exp"><h3>添削結果 ${esc(f.score)}</h3><p class="sub">点数はAIによる目安です。</p><p class="pre">${esc(f.detail)}</p>${f.text ? `<h3>直した答案</h3><p class="pre" lang="en">${esc(f.text)}</p>` : ""}${f.comment ? `<h3>ひとこと</h3><p class="pre">${esc(f.comment)}</p>` : ""}</div>` : `<p class="notice">${meta.unsent.includes(id) ? "この端末に保存しました。接続できたときに送信します。" : "添削を待っています。"}</p>`}
  <h2>あなたの答案</h2><p class="pre" lang="en">${esc(s.d.text)}</p><button class="btn ghost" data-act="rewrite" data-v="${esc(id)}">この答案をもとに書き直す</button>`;
};
function bars(rows) {
  return `<ul class="bars">${rows.map(([name, a]) => {
    const all = rate(a), rec = rate(a.slice(-30)), few = a.length < 10, t = a.length ? Math.round(a.reduce((s, e) => s + (e.ms || 0), 0) / a.length / 1000) : 0;
    return `<li><div class="bh"><b>${name}</b><span>${a.length ? `${a.length}問 ・ 平均${t}秒` : "まだ解いていません"}</span></div>${a.length ? `
      <div class="b"><span>全期間</span><i><u style="width:${all}%"></u></i><em>${all}%</em></div><div class="b rec"><span>直近30問</span><i><u style="width:${rec}%"></u></i><em>${rec}%</em></div>${few ? `<p class="sub">データ不足(10問以上で得意・不得意を判定)</p>` : ""}` : ""}</li>`;
  }).join("")}</ul>`;
}
function timeBars() {
  const top = Math.max(1, ...Object.values(D.time));
  return `<ul class="bars time">${Object.entries(TFORMS).map(([f, x]) => {
    const a = D.time[f] || 0, w = D.time7[f] || 0;
    return `<li><div class="bh"><b>${x.name}</b>${a ? "" : "<span>まだ記録がありません</span>"}</div>${a ? `<div class="b"><span>全期間</span><i><u style="width:${100 * a / top}%"></u></i><em>${minText(a)}</em></div><div class="b rec"><span>直近7日</span><i><u style="width:${100 * w / top}%"></u></i><em>${minText(w)}</em></div>` : ""}</li>`;
  }).join("")}</ul>`;
}
const EXAMS = ["2026年度 第2回", "2026年度 第1回", "2025年度 第3回"];
const part = (m, fs) => { const a = fs.filter(f => Number.isFinite(m.sc[f])); return a.length ? { ok: a.reduce((s, f) => s + m.sc[f], 0), max: a.reduce((s, f) => s + FMAX[f], 0), all: a.length === fs.length } : null; };
const RD = ["p1", "p2", "p3"], LS = ["l1", "l2", "l3"];
const partText = (n, p) => p ? `${n} ${p.ok}/${p.max}(${Math.round(100 * p.ok / p.max)}%)${p.all ? "" : " 一部のみ"}` : "";
const mockRow = (m, edit) => `<li class="mock"><div class="bh"><b>${esc(m.k)}</b><span>${esc(m.date.replace(/-/g, "/"))}${m.min ? ` ・ ${m.min}分` : ""}</span></div><p>${[partText("リーディング", part(m, RD)), partText("リスニング", part(m, LS))].filter(Boolean).join(" ・ ")}</p><p class="sub">${Object.keys(FMAX).filter(f => Number.isFinite(m.sc[f])).map(f => `${FORMS[f].short} ${m.sc[f]}/${FMAX[f]}`).join(" ・ ")}</p>${m.memo ? `<p class="pre">${esc(m.memo)}</p>` : ""}${edit ? `<button class="link" data-act="mdel" data-v="${esc(m.id)}">この記録を消す</button>` : ""}</li>`;
function mockCompare() {
  const rows = Object.keys(FMAX).map(f => [f, [...D.mocks].reverse().find(m => Number.isFinite(m.sc[f]))]).filter(x => x[1]);
  return rows.length ? `<h2>過去問と練習の比較</h2><p class="sub">過去問は最新の記録、練習は直近30問です。</p><ul class="bars">${rows.map(([f, m]) => { const a = Math.round(100 * m.sc[f] / FMAX[f]), b = rate((D.forms[f] || []).slice(-30)); return `<li><div class="bh"><b>${FORMS[f].name}</b></div><div class="b rec"><span>過去問</span><i><u style="width:${a}%"></u></i><em>${a}%</em></div>${b === null ? `<p class="sub">練習の記録はまだありません</p>` : `<div class="b"><span>練習</span><i><u style="width:${b}%"></u></i><em>${b}%</em></div>`}</li>`; }).join("")}</ul>` : "";
}
V.mock = () => `<a class="link" href="#practice">← 練習</a><h1>過去問の結果</h1>
  <p class="sub">問題と解答は、英検の公式サイトの「準1級の過去問」ページか市販の過去問集を使います。解いた形式だけ入力すれば記録できます。</p>
  <form id="mockf"><label>どの回<select name="k">${EXAMS.map(x => `<option>${x}</option>`).join("")}<option value="">その他(下に入力)</option></select></label><label>その他の名前<input name="other" maxlength="40" placeholder="例: 過去問集 2024年度第3回"></label>
  <label>解いた日<input name="date" type="date" required max="${todayStr()}" value="${todayStr()}"></label>
  <fieldset><legend>正解数</legend>${Object.entries(FMAX).map(([f, n]) => `<label class="nrow"><span>${FORMS[f].name}</span><input name="${f}" type="number" inputmode="numeric" min="0" max="${n}" step="1"><span>/ ${n}問</span></label>`).join("")}</fieldset>
  <label class="nrow"><span>かかった時間</span><input name="min" type="number" inputmode="numeric" min="0" max="300" step="1"><span>分</span></label><p class="sub">本番の目安: 筆記90分、リスニング約30分</p>
  <label>メモ(任意)<textarea name="memo" rows="2" maxlength="300" placeholder="例: 長文で時間が足りなかった"></textarea></label><div class="row2"><button class="btn">記録する</button></div></form>
  <h2>これまでの記録</h2>${D.mocks.length ? `<ul class="bars">${[...D.mocks].reverse().map(m => mockRow(m, true)).join("")}</ul><p class="sub">正解数の記録です。合否はライティングも含むCSEスコアで決まるため、ここでは判定しません。</p>` : `<p class="empty">まだ記録がありません。</p>`}
  ${mockCompare()}`;
function saveMock(f) {
  const k = f.k.value || f.other.value.trim(); if (!k) { toast("どの回かを入力してください"); return f.other.focus(); }
  const sc = {}; for (const x of Object.keys(FMAX)) if (f[x].value !== "") sc[x] = +f[x].value;
  if (!Object.keys(sc).length) return toast("正解数を1つ以上入力してください");
  const e = { d: { date: f.date.value, sc, min: +f.min.value || 0, memo: f.memo.value.trim() } };
  if (!validMock(e.d)) return toast("入力した数を確認してください");
  push("mock", k, e); render(false); toast("過去問の結果を記録しました"); sync(true);
}
const validMock = d => !!d && typeof d.date === "string" && /^\d{4}-\d\d-\d\d$/.test(d.date) && !!d.sc && typeof d.sc === "object" && Object.entries(d.sc).every(([f, v]) => Object.hasOwn(FMAX, f) && Number.isInteger(v) && v >= 0 && v <= FMAX[f]) && Number.isFinite(d.min) && d.min >= 0 && d.min <= 300;
function verdictText() {
  const r = Object.entries(FORMS).map(([f, x]) => [x.name, D.forms[f] || []]).filter(x => x[1].length >= 10).map(([n, a]) => [n, rate(a.slice(-30))]).sort((a, b) => b[1] - a[1]);
  if (r.length < 2) return "2つ以上の形式で10問ずつ解くと、得意と不得意を表示します。";
  return r[0][1] === r.at(-1)[1] ? "形式による差は、今のところありません。" : `得意: ${r[0][0]}(${r[0][1]}%) / 伸ばしたい: ${r.at(-1)[0]}(${r.at(-1)[1]}%)`;
}
V.stats = () => `<h1>成績</h1><p class="lead">${verdictText()}</p>
  <h2>出題形式別の得点率</h2><p class="sub">○=1点、△=0.5点、×とわからない=0点</p>${bars(Object.entries(FORMS).map(([f, x]) => [x.name, D.forms[f] || []]))}
  <h2>出題形式別の学習時間</h2><p class="sub">解説を読んだ時間も含みます。合計 ${minText(Object.values(D.time).reduce((a, b) => a + b, 0))}</p>${timeBars()}
  <h2>語句問題の内訳</h2>${bars(["動詞", "名詞", "形容詞", "句動詞"].map(t => [t, D.tags[t] || []]))}
  ${mockCompare()}
  <p><a class="link" href="#mock">過去問の結果</a> <a class="link" href="#settings">設定</a> <a class="link" href="#parent">保護者用のまとめ</a></p>`;
V.parent = () => {
  const need = Object.values(D.added).filter(a => !WMAP.has(a.w) && !a.ja), ws = allWords(), T = today();
  return `<a class="link" href="#stats">← 成績</a><h1>保護者用のまとめ</h1>
  <dl class="counts"><div><dt>7日間の学習日</dt><dd>${[...D.days].filter(d => d > T - 7).length}日</dd></div><div><dt>7日間の学習時間</dt><dd>${minText(D.ms7)}</dd></div><div><dt>習得した単語</dt><dd>${ws.filter(w => status(w.w)[0] === "master").length}語</dd></div><div><dt>学習した日</dt><dd>通算${D.days.size}日</dd></div></dl>
  <p class="lead">${verdictText()}</p><h2>出題形式別の得点率</h2>${bars(Object.entries(FORMS).map(([f, x]) => [x.name, D.forms[f] || []]))}
  <h2>出題形式別の学習時間</h2>${timeBars()}
  <h2>過去問</h2>${D.mocks.length ? `<ul class="bars">${[...D.mocks].reverse().map(m => mockRow(m)).join("")}</ul>` : `<p class="empty">記録はまだありません。</p>`}
  <h2>ライティング</h2>${D.subs.length ? `<ul class="list">${[...D.subs].reverse().map(subRow).join("")}</ul>` : `<p class="empty">提出はまだありません。</p>`}
  <h2>意味の確認が必要な単語</h2>${need.length ? `<p>${need.map(a => `<span lang="en">${esc(a.w)}</span>`).join("、")}</p>` : `<p class="empty">ありません。</p>`}
  <h2>「おかしい」と報告された問題</h2>${Object.keys(D.flags).length ? `<ul>${Object.keys(D.flags).map(k => `<li>${esc(k)}: <span lang="en">${esc((QMAP.get(k)?.text || "").slice(0, 70))}</span></li>`).join("")}</ul>` : `<p class="empty">ありません。</p>`}`;
};
V.settings = () => `<a class="link" href="#stats">← 成績</a><h1>設定</h1>
  <h2>1日の新しい単語</h2><p class="sub">テスト期間は0語にすると、復習だけになります。</p><div class="seg" role="group" aria-label="1日の新出語数">${[0, 5, 10, 15].map(n => `<button data-act="npd" data-v="${n}" aria-pressed="${meta.newPerDay === n}">${n}語</button>`).join("")}</div>
  <h2>スプレッドシートとの接続</h2><p class="sub">${meta.url ? `未送信 ${meta.unsent.length}件 ・ ${meta.lastSync ? `最後の同期 ${new Date(meta.lastSync).toLocaleString("ja-JP")}` : "まだ同期していません"}` : "未接続です。記録はこの端末だけに保存されます。"}</p>
  ${meta.syncErr ? `<p class="notice warn">${esc(meta.syncErr)}</p>` : ""}
  <label>接続先URL<input id="surl" type="url" value="${esc(meta.url)}" placeholder="https://script.google.com/macros/s/…/exec"></label><label>合言葉<input id="skey" type="password" autocomplete="off" value="${esc(meta.key)}"></label>
  <div class="row2"><button class="btn" data-act="connect">保存して同期</button></div>
  <h2>バックアップ</h2><div class="row2"><button class="btn ghost" data-act="export">記録を書き出す</button><label class="btn ghost">記録を読み込む<input id="imp" type="file" accept="application/json" class="vh"></label></div>
  <h2>記録を消す</h2><p class="sub">この端末の学習記録と書きかけの答案を消します。接続先URLと合言葉は残ります。シートの記録は消えません。</p><div class="row2"><button class="btn ghost" data-act="wipe">この端末の記録を消す</button></div>`;

/* ============ シート(下から出る画面)と通知 ============ */
const dlg = () => $("#dlg");
function openSheet(html) { dlg().innerHTML = html + `<button class="btn ghost" data-act="close">閉じる</button>`; if (!dlg().open) dlg().showModal(); }
const ctxFor = w => { for (const t of recent) for (const s of t.match(/[^.?!]+[.?!]"?/g) || []) if ((s.match(/[A-Za-z][A-Za-z'’\-]*/g) || []).some(x => lookup(x).w === w)) return s.trim(); return ""; };
function openWord(w, ctx) {
  const i = wordInfo(w), l = i || lookup(w), have = !!D.added[l.w], c = ctx ?? ctxFor(l.w);
  openSheet(`<p class="big" lang="en">${esc(l.w)}</p><p class="ipa">${l.ipa ? `/${esc(l.ipa)}/` : ""} ${spk(l.w)}</p><p class="ja">${esc(l.ja || "辞書にない単語です。追加すると保護者の「要確認」に入ります。")}</p>
    ${i?.ex ? `<p lang="en">${esc(i.ex)}</p><p class="sub">${esc(i.exJa)}</p>` : c ? `<p lang="en">${esc(c)}</p>` : ""}
    ${i ? scoreLine(l.w) : ""}
    ${have ? `<button class="link" data-act="del" data-v="${esc(l.w)}">${WMAP.has(l.w) ? "優先をやめる" : "リストから外す"}</button>` : `<button class="btn" data-act="addw" data-v="${esc(l.w)}" data-ctx="${esc(c)}">${WMAP.has(l.w) ? "優先して学習する" : "単語リストに追加"}</button>`}`);
}
const STOP = new Set("a an the and or but if so as at by for from in into of on off to up out over with without about after before than then that this these those there here it its he she they them his her their we you your our my me i is are was were be been being am do does did done have has had having can could may might will would shall should must not no nor who whom which what when where why how all any some most more many much few each every both either such same other another one two three four five six ten very just also too even still only own again once now yes let's i'm i'd i'll i've don't can't isn't we'd that's it's didn't haven't i can because old able back soon long good new make go get say see come take want know day time people man woman year way think use work".split(" "));
function openQuick() {
  const seen = new Set(), c = [];
  for (const t of recent) for (const m of t.match(/[A-Za-z][A-Za-z'’\-]*/g) || []) { const l = lookup(m); if (l.w.length < 3 || STOP.has(l.w) || STOP.has(m.toLowerCase()) || seen.has(l.w)) continue; seen.add(l.w); c.push(l.w); }
  const hide = S && S.st && S.st.pick === null;
  openSheet(`<h2>単語を追加</h2>${c.length ? `<p class="sub">直前に見た英文の単語です。押すと追加、もう一度押すと取り消します。</p><p class="chips">${c.slice(0, 60).map(w => `<button class="chip" lang="en" data-act="chip" data-v="${esc(w)}" aria-pressed="${!!D.added[w]}">${esc(w)}${hide ? "" : `<small>${esc(lookup(w).ja)}</small>`}</button>`).join("")}</p>` : ""}
    <h3>ほかの教材で見た単語</h3><form id="addf"><label>英語<input name="w" lang="en" autocapitalize="none" autocomplete="off" required maxlength="60"></label><label>意味(空欄でも追加できます)<input name="ja" maxlength="100"></label><label>見つけた文(任意)<input name="ctx" lang="en" maxlength="300"></label><button class="btn">追加する</button></form>`);
}
function addWord(w, ja, ctx) { push("add", w, { d: { ja: ja || lookup(w).ja || "", ctx: ctx || ctxFor(w) } }); toast(`${w} を追加しました`); sync(true); }
let tt; function toast(m) { const t = $("#toast"), d = dlg(); (d && d.open ? d : document.body).append(t); t.textContent = m; t.classList.add("on"); clearTimeout(tt); tt = setTimeout(() => t.classList.remove("on"), 3200); }

/* ============ 同期 ============ */
let syncing = false;
async function sync(quiet) {
  if (!meta.url || syncing) return; syncing = true;
  try {
    for (let i = 0; i < 100; i++) {
      const ids = meta.unsent.slice(0, 100), set = new Set(ids), out = events.filter(e => set.has(e.id));
      const payload = out.map(e => e.t !== "sub" ? e : { ...e, d: { ...e.d, kind: WRITING.find(t => t.id === e.k)?.kind || "", title: WRITING.find(t => t.id === e.k)?.title || "", prompt: (t => t ? t.prompt + "\n\n" + t.text.join("\n\n") : "")(WRITING.find(t => t.id === e.k)) } });
      const res = await fetch(meta.url, { method: "POST", body: JSON.stringify({ key: meta.key, since: meta.cursor, events: payload }) });
      const j = await res.json().catch(() => { throw new Error("JSON"); }); if (!j.ok) throw new Error(j.error || "接続先がエラーを返しました");
      const have = new Set(events.map(e => e.id));
      for (const e of j.events || []) if (validEvent(e) && !have.has(e.id)) { events.push(e); have.add(e.id); }
      meta.unsent = meta.unsent.filter(x => !set.has(x)); meta.cursor = j.next;
      for (const [k, f] of Object.entries(j.fb || {})) meta.fb[k] = { ...f, seen: !!meta.fb[k]?.seen };
      meta.mean = { ...meta.mean, ...(j.mean || {}) }; meta.lastSync = Date.now(); meta.syncErr = ""; save();
      if (!meta.unsent.length && !j.more) break;
    }
    derive(); if (!S?.st && !$("#ta") && !$("#mockf") && !dlg().open) render(); if (!quiet) toast("同期しました");
  } catch (e) {
    const m = navigator.onLine === false ? "電波がありません。記録は端末に残っています。"
      : e instanceof TypeError ? "接続先に届きませんでした。デプロイの「アクセスできるユーザー」が「全員」か、URLが正しいかを確認してください。"
      : e.message === "JSON" ? "接続先から正しい返事がありません。Code.gs を貼り付けて保存した後に、新しいバージョンでデプロイし直してください。"
      : `同期できませんでした: ${e.message}`;
    meta.syncErr = m; if (!quiet) toast(m);
  }
  finally { syncing = false; }
}
const validEvent = e => e && typeof e.id === "string" && typeof e.ts === "number" && typeof e.t === "string" && typeof e.k === "string" && (e.t !== "ans" || Object.hasOwn(FORMS, e.f)) && (e.t !== "time" || Object.hasOwn(TFORMS, e.k)) && (e.ms === undefined || Number.isFinite(e.ms)) && (e.t !== "sub" || typeof e.d?.text === "string") && (e.t !== "mock" || validMock(e.d));

/* ============ 操作 ============ */
const ACT = {
  menu: v => startMenu(+v),
  mix: () => { const w = shuffle(dueWords()).slice(0, 4).map(wordItem), forms = Object.keys(FORMS).filter(f => f !== "word" && (meta.sound || f[0] !== "l")); start(shuffle([...w, ...questionPool(forms).filter(q => !q.passage).slice(0, 10 - w.length).map(q => ({ type: "q", q: q.id }))]), 0, "おまかせ"); },
  weak: () => start(shuffle([...allWords().filter(w => isWeak(w.w)).slice(0, 12).map(wordItem), ...group(QUESTIONS.filter(q => D.q[q.id] && D.q[q.id].r !== "○")).slice(0, 8)]), 0, "苦手だけ"),
  form: f => f === "word" ? start([...dueWords(), ...shuffle(allWords().filter(w => w.ja && (D.words[w.w]?.due ?? 0) > today()))].slice(0, 15).map(wordItem), Math.max(0, meta.newPerDay - D.newToday), "単語") : start(group(questionPool([f]).slice(0, 10)), 0, FORMS[f].name),
  ans: v => answer(+v), next: () => { leave(); nextItem(); render(); }, conf: confirmRight, tri: triage, quit, quick: openQuick, close: () => dlg().close(),
  hear: () => speak(S.items[S.i].w), hint: () => { S.st.hint = true; render(false); $("#ans")?.focus(); }, giveup: () => submitTyped(true),
  tok: v => { S.st.sel.push(+v); render(false); }, untok: v => { S.st.sel.splice(+v, 1); render(false); },
  self: () => { S.st.res = S.st.hint ? "△" : "○"; S.st.self = true; ACT.next(); },
  mdel: v => { if (confirm("この過去問の記録を消しますか?")) { push("mdel", v); render(false); sync(true); } },
  play: () => { const q = QMAP.get(S.items[S.i].q); if (S.st.pick === null) S.st.plays++; speak([...q.script, ...(q.form === "l3" ? [] : [["B", q.text]])]); render(false); },
  flag: v => { push("flag", v); render(false); toast("報告を記録しました"); },
  wf: v => { wf.s = v; render(false); }, wlow: () => { wf.low = !wf.low; render(false); },
  wtime: v => { W ? wStop() : wStart(v); }, npd: v => { meta.newPerDay = +v; save(); render(false); },
  addw: (v, b) => { addWord(v, "", b.dataset.ctx); dlg().close(); render(false); },
  del: v => { push("del", v); dlg().close(); render(false); sync(true); },
  chip: (v, b) => { if (D.added[v]) { push("del", v); b.setAttribute("aria-pressed", "false"); } else { addWord(v); b.setAttribute("aria-pressed", "true"); } },
  submit: v => { const text = $("#ta").value.trim(); if (!text) return; wStop(); const e = push("sub", v, { d: { text }, ms: meta.times[v] || 0 }); delete meta.drafts[v]; delete meta.times[v]; save(); location.hash = "#sub/" + e.id; toast("提出しました"); sync(true); },
  rewrite: v => { const s = D.subs.find(x => x.id === v); if (meta.drafts[s.k] && !confirm("書きかけの答案を、この答案で置き換えますか?")) return; meta.drafts[s.k] = s.d.text; delete meta.times[s.k]; save(); location.hash = "#task/" + s.k; },
  connect: () => { const u = $("#surl").value.trim().replace(/[?#].*$/, ""); if (/\/dev$/.test(u)) return toast("末尾が /dev のURLはテスト用です。「デプロイを管理」にある /exec のURLを入れてください"); if (u && !/\/exec$/.test(u)) return toast("末尾が /exec のURLを入れてください"); if (u && !/^https:\/\/script\.google\.com\//.test(u)) return toast("https://script.google.com/ で始まるURLを入力してください"); if (u !== meta.url) { meta.cursor = 0; meta.unsent = events.map(e => e.id); } meta.url = u; meta.key = $("#skey").value.trim(); meta.syncErr = ""; save(); u ? sync().then(() => render(false)) : render(false); },
  wipe: () => {
    if (syncing) return toast("同期中です。少し待ってからもう一度押してください");
    if (!confirm(`この端末の記録 ${events.length}件を消しますか? 元に戻せません。${meta.url ? "\nシートに記録が残っていると、次の同期で戻ります。" : ""}`)) return;
    events = []; S = null; recent.length = 0; clkAcc = 0;
    Object.assign(meta, { cursor: 0, unsent: [], fb: {}, mean: {}, drafts: {}, times: {}, lastSync: 0, syncErr: "" });
    save(); derive(); render(false); toast("この端末の記録を消しました");
  },
  export: () => { const a = document.createElement("a"); a.href = URL.createObjectURL(new Blob([JSON.stringify({ app: "eiken-p1", events, fb: meta.fb })], { type: "application/json" })); a.download = `eiken-p1-${new Date().toISOString().slice(0, 10)}.json`; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 5000); },
};
document.addEventListener("click", ev => {
  const b = ev.target.closest("[data-act],[data-say],[data-word],[data-tw]"); if (!b || b.disabled) { if (ev.target === dlg()) dlg().close(); return; }
  if (b.dataset.act) ACT[b.dataset.act](b.dataset.v, b);
  else if (b.dataset.say) speak(b.dataset.say);
  else if (b.dataset.word) openWord(b.dataset.word);
  else {
    const w = lookup(b.dataset.tw).w; if (STOP.has(w)) return;
    if (S?.st && S.items[S.i].type !== "triage" && S.st.pick === null) {   // 解答前は意味を見せず、印だけつける
      S.marks.has(w) ? S.marks.delete(w) : S.marks.add(w);
      document.querySelectorAll("[data-tw]").forEach(x => x.classList.toggle("marked", S.marks.has(lookup(x.dataset.tw).w)));
    } else openWord(w);
  }
});
document.addEventListener("input", ev => {
  const t = ev.target;
  if (t.id === "ans" && S?.st) S.st.txt = t.value;
  if (t.id === "wq") { wf.q = t.value; $("#wl").innerHTML = wordList(); }
  if (t.id === "ta") { wStart(t.dataset.id); W.last = act(); meta.drafts[t.dataset.id] = t.value; save(); const n = countWords(t.value); $("#wc").textContent = wcText(n, t.dataset); $("[data-act=submit]").disabled = !n; }
});
document.addEventListener("change", async ev => {
  const t = ev.target;
  if (t.dataset.set) { meta[t.dataset.set] = t.checked; save(); }
  if (t.id === "imp" && t.files[0]) {
    try {
      const j = JSON.parse(await t.files[0].text()); if (j.app !== "eiken-p1" || !Array.isArray(j.events)) throw 0;
      const have = new Set(events.map(e => e.id)), add = j.events.filter(e => validEvent(e) && !have.has(e.id));
      events.push(...add); meta.unsent.push(...add.map(e => e.id)); meta.fb = { ...(j.fb || {}), ...meta.fb }; save(); derive(); render(false); toast(`${add.length}件の記録を読み込みました`);
    } catch { toast("このアプリから書き出したファイルを選んでください"); }
  }
});
document.addEventListener("submit", ev => {
  if (ev.target.id === "ansf") { ev.preventDefault(); return submitTyped(false); }
  if (ev.target.id === "mockf") { ev.preventDefault(); return saveMock(ev.target); }
  if (ev.target.id !== "addf") return; ev.preventDefault(); const f = ev.target, w = f.w.value.trim().toLowerCase().replace(/\s+/g, " ");
  if (!/^[a-z][a-z'’ \-]*$/.test(w)) return toast("英単語を入力してください");
  if (D.added[w]) return toast(`${w} はすでに追加されています`);
  addWord(w, f.ja.value.trim(), f.ctx.value.trim()); f.reset(); f.w.focus();
});
document.addEventListener("keydown", ev => {
  if (ev.target.id === "ans" && ev.target.tagName === "TEXTAREA" && ev.key === "Enter" && !ev.isComposing) { ev.preventDefault(); return submitTyped(false); }
  if (ev.target.matches("input,textarea,select") || dlg().open || !S?.st || !location.hash.startsWith("#study")) return;
  if (S.st.choices && S.st.pick === null && /^[1-4]$/.test(ev.key)) { ev.preventDefault(); answer(+ev.key - 1); }
});

/* ============ 描画 ============ */
function render(top = true) {
  const [v, arg] = (location.hash.slice(1) || "home").split("/");
  document.body.classList.toggle("studying", v === "study" && !!S?.items[S.i]);
  $("#app").innerHTML = (Object.hasOwn(V, v) ? V[v] : V.home)(arg);
  const tab = { task: "write", sub: "write", settings: "stats", parent: "stats", mock: "practice" }[v] || v;
  document.querySelectorAll("nav a").forEach(a => a.getAttribute("href") === "#" + tab ? a.setAttribute("aria-current", "page") : a.removeAttribute("aria-current"));
  wTick(); if (top) scrollTo(0, 0);
  if (v === "study" && S?.st) { if (top && S.st.pick === null) $("#ans")?.focus({ preventScroll: true }); if (S.st.auto) { S.st.auto = false; speak(S.items[S.i].w); } }
}
addEventListener("hashchange", () => { if (!location.hash.startsWith("#study")) { if (S?.st && (S.st.pend || (S.st.res && !S.st.done) || (S.st.right && !S.st.done))) { leave(); nextItem(); } flushTime(); hush(); } if (W && location.hash !== "#task/" + W.id) wStop(); render(); });
addEventListener("online", () => sync(true));
document.addEventListener("visibilitychange", () => { if (document.hidden) { clkAcc = act(); clkOn = 0; flushTime(); wFlush(); hush(); } else { clkOn ||= Date.now(); sync(true); } });
derive(); render(); sync(true);
if ("serviceWorker" in navigator && location.protocol.startsWith("http")) navigator.serviceWorker.register("sw.js").catch(() => {});
