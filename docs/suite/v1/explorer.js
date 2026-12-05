(() => {
const REG = {
  "symmetric-line": {name: "Symmetric line", col: "--mz-r1", text: "The start and goal hubs stand apart; the cities lie on the line halfway between them, so every city is as far from the start as from the goal.", cert: "Exact by Theorem 4.5 (same time to and from each hub, map distances)."},
  "symmetric-clusters": {name: "Symmetric clusters", col: "--mz-r2", text: "As the symmetric line, but the cities come in a few tight clusters along that line, so many flight times are close.", cert: "Exact by Theorem 4.5 (same time to and from each hub, map distances)."},
  "asymmetric-beyond-goal": {name: "Asymmetric beyond the goal", col: "--mz-r3", text: "The cities lie past the goal hub, so both hubs rank them alike: the farther from the start, the farther from the goal.", cert: "Exact by Theorem 5.12 (aligned cities, hub triangles)."},
  "asymmetric-off-centre-line": {name: "Asymmetric off-centre line", col: "--mz-r4", text: "The cities lie on a line across the route, nearer one hub. The farther a city is from the route, the farther it is from both hubs, so both hubs rank the cities alike.", cert: "Exact by Theorem 5.12 (aligned cities, hub triangles)."},
  "asymmetric-between-hubs": {name: "Asymmetric between the hubs", col: "--mz-r5", text: "The cities are scattered between the start and the goal, like real routes. Two cities can be ranked in opposite orders by the two hubs.", cert: "Corollary 5.25 gives the fronts of its instances as those of the thread configurations, which zeno searches only within a work limit, for their plans, so a front is certified only when the solver closes every gap. Published as ranges, out of every score."}};
const RK = Object.keys(REG), CORE = RK.slice(0, 4);
const view = () => document.getElementById("mz-view");
const DATA = new URL("data/", document.currentScript.src).href, PINKEY = "zenosolver-suite-v1-pins";
const ih = i => "#i=" + encodeURIComponent(D.id[i]);
const bandText = () => BANDS.map(([, l, d]) => l.toLowerCase() + " " + d.replace(" landings", "")).join(", ");
const fams = f => M.pool.families[f];
const waitRec = () => M.waiting_record, waitRecFam = () => waitRec().id.split(".")[0];
const leanStop = () => `without a memory limit the Lean checker was stopped at ${waitRec().gib} GiB after ${waitRec().minutes} min ${waitRec().seconds} s`;
function waitPool(f) {
  const x = fams(f);
  if (x.waiting === 1 && waitRecFam() === f) return `One instance in ${nf(x.draws)} draws has it, and its front is not certified: ${leanStop()}.`;
  if (x.waiting === 0) return `None in ${nf(x.draws)} draws (absence established on all ${nf(x.certified)} certified ones).`;
  return `${nf(x.waiting)} instances in ${nf(x.draws)} draws have it.`;
}
function waitPoolText() {
  const [a, b] = ["asymmetric-beyond-goal", "asymmetric-off-centre-line"].map(f => { const w = fams(f).waiting;
    return `${w === 0 ? "none" : w === 1 ? "one instance" : nf(w) + " instances"} in ${nf(fams(f).draws)} ${f === "asymmetric-beyond-goal" ? "beyond-the-goal" : "off-centre"} draws`; });
  const one = fams("asymmetric-beyond-goal").waiting === 1 && waitRecFam() === "asymmetric-beyond-goal";
  return `In the candidate pool, ${a} ${fams("asymmetric-beyond-goal").waiting === 1 ? "has" : "have"} this difficulty, and ${b}.${one ? ` Its front is not certified: ${leanStop()}.` : ""}`;
}
function withMeta() {
  BANDS = [["small", "Small", `up to ${M.rule.small} landings`], ["medium", "Medium", `${M.rule.small + 1} to ${M.rule.medium} landings`], ["large", "Large", `${M.rule.medium + 1} landings or more`]];
  HELP["Landings in a plan (2t − p)"] += ` Size band: ${bandText()}.`;
  WHY.lean_memory = `The Lean checker went over ${M.limits.memory_gib} GiB of memory before it could accept or reject the solver's certificate.`;
  WHY.lean_timeout = `The Lean checker went over ${M.limits.timeout_s} s before it could accept or reject the solver's certificate.`;
  const sp = M.second_pass;
  if (sp) {
    const open = D.part.filter(p => p.split("+").includes("between-hubs")).length, left = open - sp.certified.length;
    const fam = REG["asymmetric-between-hubs"];
    fam.cert = fam.cert.replace("Published as ranges, out of every score.", `The build's second pass (${sp.date}) certified ${left ? `${nf(sp.certified.length)} of the ${nf(open)}` : `all ${nf(open)}`}, scored like the rest${left ? `; ${left === 1 ? "the other one is published as a range" : `the other ${nf(left)} are published as ranges`}, out of every score` : ""}.`);
  }
  if (D.certified.some(c => !c)) {
    HELP["Front"] += " Bounds only: in the asymmetric between-the-hubs family, an instance whose gaps the solver could not all close is published with its bounds.";
    HELP["Part"] += " An instance with bounds only counts in no score.";
  }
}
const SHAPES = [
  ["single", "Single point", "One plan is both the cheapest and the fastest: the front has one point."],
  ["pair", "Two points", "Exactly two best trade-offs."],
  ["linear", "Linear", "Three or more points, all on the straight line from the cheapest plan to the fastest."],
  ["convex", "Convex", "Every point is reachable by a weighted sum of cost and makespan, and the points are not all on one line."],
  ["concave", "Concave", "Only the two end points are reachable by a weighted sum: every point in between is unsupported."],
  ["mixed", "Mixed", "Some points between the ends are reachable by a weighted sum, some are not."]];
const SHN = Object.fromEntries(SHAPES.map(([k, l]) => [k, l]));
const GSH = [["sp", "Single or two points"], ...SHAPES.slice(2).map(([k, l]) => [k, l])];
const CELLSH = {degenerate: "sp"};
const PARTS = [["core", "Core", "Three per cell of the grid (family × size band × front shape), spread out by maximin."],
  ["trap", "Trap instance", "The first instance in seed order with the difficulty that has a matching control."],
  ["control", "Control", "Drawn to match its trap instance (same family, cities, passengers, planes, cost pattern and scales, front size within 10%) with no difficulty at all."],
  ["between-hubs", "Between the hubs", "Asymmetric between the hubs, three per size band, selected before their fronts were certified; the build's second pass certified them."]];
const PARTN = Object.fromEntries(PARTS.map(([k, l]) => [k, l]));
const partsOf = i => D.part[i].split("+");
const SHORT = {ho: "Hand-over", parity: "Relaxation gap", greedy: "Greedy misses", wait: "Waiting"};
const TRAPS = [
  ["ho", "Needs a hand-over", "Some best plans need a passenger to change plane: the exact front differs from the front without hand-over (Theorem 5.17)."],
  ["parity", "Relaxation gap", "Between two front points, the simple relaxation underestimates the cost, so a stronger argument is needed: the exact program in the symmetric families, the role, Lagrangian or balanced bounds in the asymmetric ones."],
  ["greedy", "Greedy misses points", "A simple greedy scheduler misses points of this front (it handles symmetric flight times only, so it is tested on the symmetric families)."],
  ["wait", "Waiting matters", "A plane has to wait for a passenger, and that changes the front."]];
const TRAPKEY = {handover: "ho", relaxation: "parity", greedy: "greedy", waiting: "wait"};
let BANDS = [];
const COSTS = {anti: "Near cities cost more", independent: "Costs unrelated to distance", correlated: "Near cities cost less"};
const DUR = {d1: "10 to 40", d2: "100 to 400", d3: "1,000 to 4,000", d60: "10 to 60"};
const CSC = {c10: "0 to 10", c1k: "0 to 1,000", c100: "0 to 100", c20: "0 to 20"};
const WHY = {bracket: "The solver left some gaps open: the front shown is achieved, and each open gap has a proven lower bound.",
  lean_memory: "The Lean checker went over 1.5 GiB of memory before it could accept or reject the solver's certificate.",
  lean_timeout: "The Lean checker went over 300 s before it could accept or reject the solver's certificate.",
  certificate_failed: "The certificate could not be written within the limits."};
const HELP = {
  "Family": "The generator the instance comes from: where the cities lie on the map relative to the two hubs. It decides which theorem makes the front exact.",
  "Front": "Exact front: the solver proved the front and a checker proved correct in Lean accepted the proof.",
  "Front shape": "The class of the exact front, from exact arithmetic on its points: single point, two points, linear, convex, concave or mixed. It is an axis of the suite's grid, with single point and two points merged.",
  "Gapped": "Yes when some jump between neighbouring front points, on the 0–1 scale, is more than twice what evenly spaced points would give.",
  "Part": "Core: three per cell of the grid (family × size band × front shape), spread out by maximin. Trap instance and control: a pair at equal size that differs in one difficulty. Between the hubs: the asymmetric between-the-hubs family, three per size band, selected before their fronts were certified; the build's second pass certified them, and they are scored like the rest.",
  "Pair": "A trap instance and its control share the family, the number of cities, passengers and planes, the cost pattern and scales, and a front size within 10%. The control has no difficulty at all, so the pair isolates what the difficulty does at equal size.",
  "Cell": "The grid cell the instance fills: family, size band and front shape. The rule takes the first candidate in seed order, then each next one as far as possible from those taken (maximin).",
  "Cost scale": "The range the landing costs were drawn from.",
  "Cities": "Places between the start hub and the goal hub where planes can land. Passengers reach the goal only through them.",
  "Passengers": "Every passenger starts at the start hub and must reach the goal hub. A plane carries one passenger at a time.",
  "Planes": "Every plane starts at the start hub and ends at the goal hub, and carries at most one passenger at a time.",
  "Landings in a plan (2t − p)": "With t passengers and p planes, a best plan lands 2t − p times at cities (Theorem 4.5). This is the size of the problem.",
  "Landings (2t − p)": "With t passengers and p planes, a best plan lands 2t − p times at cities (Theorem 4.5). This is the size of the problem.",
  "Points on the front": "The number of best trade-offs: plans that no other plan beats on both cost and makespan, counted once per (cost, makespan) pair.",
  "Unsupported points": "Front points that no weighted sum of cost and makespan picks as best, whatever the weights: each lies above the straight line joining two other front points. A method that adds the two objectives with weights can never find them.",
  "Cost range": "From the cheapest plan on the front to the most expensive one. The most expensive front point is the fastest plan.",
  "Makespan range": "From the fastest plan on the front to the slowest. The makespan is the time when the last plane reaches the goal.",
  "Costs": "How landing costs were drawn against flight times. 'Near cities cost more' creates a real trade-off between cost and time; 'near cities cost less' usually makes one plan both the cheapest and the fastest.",
  "Flight times": "The range of the flight times from the start hub to the cities. Positions are drawn on a map at that scale and every flight time is the rounded distance. Longer times allow more distinct makespans.",
  "Hypervolume (normalised)": "Scale cost and makespan to 0–1, from the front's cheapest plan to its fastest. The hypervolume is the share of that unit square the front dominates, measured from the corner (1, 1). Higher: the front reaches plans that are both cheap and fast.",
  "Bulge κ": "How the front bends. Join neighbouring front points by straight lines on the 0–1 scale: κ is 0 for a straight front, positive when it bulges towards cheap-and-fast (convex), negative when it sags away (concave). Always between −0.5 and 0.5.",
  "Knee strength": "How far the best compromise sticks out beyond the straight line from the cheapest plan to the fastest, on the 0–1 scale. 0: no plan beats that line. Close to 1: one plan is nearly as cheap as the cheapest and nearly as fast as the fastest.",
  "Largest gap (normalised)": "The longest jump between two neighbouring front points on the 0–1 scale. A large gap is a range of trade-offs where no plan exists.",
  "Crossed pairs of cities": "Pairs of cities where one is closer to the start but farther from the goal than the other. The symmetric families and the two aligned ones (beyond the goal, off-centre line) have none. In the asymmetric between-the-hubs family, a crossed pair can make a direct flight between cities pay off, which no theorem covers yet.",
  "Cities beaten by another (no slower, no dearer)": "Cities for which another city is no slower to reach from the start, no slower to the goal, and no more expensive. A best plan never needs them; the solver drops them before solving.",
  "Solver time": "Time the solver took to compute the exact front and its proof, on one thread.",
  "Lean check time": "Time the checker proved correct in Lean took to accept the solver's certificate. A dash means it was not recorded."};
TRAPS.forEach(([, l, e]) => { HELP[l] = e + " The Difficulties page shows an example."; });
SHAPES.forEach(([, l, e]) => { HELP["shape:" + l] = e; });
const q = k => HELP[k] ? `<button type="button" class="qm" data-h="${esc(k)}" aria-label="What is this: ${esc(k)}?">?</button>` : "";
{
  const tip = document.createElement("div"); tip.id = "qtip"; tip.hidden = true; tip.setAttribute("role", "tooltip"); document.body.appendChild(tip);
  let at = null;
  const show = b => { tip.textContent = HELP[b.dataset.h] || ""; tip.hidden = false;
    const r = b.getBoundingClientRect(), w = tip.offsetWidth, h = tip.offsetHeight;
    let x = Math.min(Math.max(8, r.left + r.width / 2 - w / 2), innerWidth - w - 8), y = r.bottom + 8;
    if (y + h > innerHeight - 8) y = Math.max(8, r.top - h - 8);
    tip.style.left = x + "px"; tip.style.top = y + "px"; at = b; };
  const hide = () => { tip.hidden = true; at = null; };
  document.addEventListener("mouseover", e => { const b = e.target.closest && e.target.closest(".qm"); if (b) show(b); });
  document.addEventListener("mouseout", e => { if (e.target.closest && e.target.closest(".qm")) hide(); });
  document.addEventListener("focusin", e => { const b = e.target.closest && e.target.closest(".qm"); if (b) show(b); else hide(); });
  document.addEventListener("click", e => { const b = e.target.closest && e.target.closest(".qm"); if (b) { e.preventDefault(); e.stopPropagation(); show(b); } else hide(); }, true);
  document.addEventListener("keydown", e => { if (e.key === "Escape") hide(); });
  addEventListener("scroll", hide, {passive: true}); addEventListener("hashchange", hide);
}
const PINC = ["--mz-c1", "--mz-c2", "--mz-c3", "--mz-c4", "--mz-c5", "--mz-c6"];
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"}[c]));
const nf = v => v == null ? "—" : Number(v).toLocaleString("en-US");
const f3 = v => v == null ? "—" : Number(v).toFixed(3);
const pct = v => v == null ? "—" : (v > 0 && v < .01 ? "<1%" : Math.round(100 * v) + "%");
const probe = document.createElement("span"); probe.hidden = true; document.body.appendChild(probe);
const color = v => { probe.style.color = `var(${v})`; return getComputedStyle(probe).color; };
const band = s => s == null ? null : s <= M.rule.small ? "small" : s <= M.rule.medium ? "medium" : "large";
let D, N, CELLS, PAIRS, M, shown = [], page = 0, sortKey = "id", sortDir = 1;
const F0 = () => ({reg: new Set(RK), band: "", cert: "", traps: new Set(), shape: new Set(SHAPES.map(s => s[0])), part: "", cost: "", dur: "", q: ""});
const F = F0();
let pins = [], pinIds = []; try { pinIds = JSON.parse(localStorage.getItem(PINKEY) || "[]"); } catch {}
const savePins = () => { try { localStorage.setItem(PINKEY, JSON.stringify(pins.map(i => D.id[i]))); } catch {} const p = document.getElementById("npin"); p.hidden = !pins.length; p.textContent = pins.length; };
const cache = new Map();
const traps = i => ({ho: D.needs_ho[i] === true, parity: (D.parity_gaps[i] || 0) > 0, greedy: (D.greedy_missed[i] || 0) > 0, wait: (D.waiting_gaps[i] || 0) > 0});
const pl = (v, one, many) => `${nf(v)} ${v === 1 ? one : many}`;
const sizeText = i => `${pl(D.n[i], "city", "cities")} · ${pl(D.t[i], "passenger", "passengers")} · ${pl(D.p[i], "plane", "planes")}`;
const title = i => `${REG[D.family[i]].name} · ${sizeText(i)}`;
const regDot = r => `<span class="dot" style="background:var(${REG[r].col})"></span>`;
const status = i => D.certified[i] ? `<span class="st ok">Exact front</span>` : `<span class="st no">Bounds only</span>`;
const trapTags = i => { const t = traps(i); return TRAPS.filter(([k]) => t[k]).map(([, l]) => `<span class="tag">${l}</span>`).join(""); };
const partTags = i => partsOf(i).map(p => `<span class="tag part">${PARTN[p]}</span>`).join("");
const idx = id => D.id.indexOf(id);
const pairName = lab => { const p = PAIRS.find(x => `${x.trap}-${x.family}` === lab); return p ? `${TRAPS.find(([k]) => k === TRAPKEY[p.trap])[1]}, ${REG[p.family].name}` : lab; };
async function stratum(i) { const s = D.stratum[i]; if (!cache.has(s)) cache.set(s, fetch(`${DATA}strata/${encodeURIComponent(s)}.json`).then(r => r.json())); return (await cache.get(s))[D.id[i]]; }
const pairs = f => { const o = []; for (let k = 0; k + 1 < f.length; k += 2) o.push([f[k], f[k + 1]]); return o; };

fetch(DATA + "index.json").then(r => r.json()).then(j => { D = j.data; N = D.id.length; CELLS = j.cells; PAIRS = j.pairs; M = j.meta; withMeta();
  pins = pinIds.map(idx).filter(i => i >= 0).slice(0, 6); savePins(); window.addEventListener("hashchange", route); route(); })
  .catch(() => { view().innerHTML = `<p class="empty">The suite data could not be loaded.</p>`; });

function route() {
  const h = location.hash.slice(1) || "overview", m = /^i=(.+)$/.exec(h), mi = m ? idx(decodeURIComponent(m[1])) : -1;
  document.querySelectorAll("#mz-tabs a").forEach(a => a.classList.toggle("on", a.dataset.v === (m ? "browse" : h)));
  const top = document.getElementById("mz-tabs").getBoundingClientRect().top + scrollY - 72;
  if (scrollY > top) window.scrollTo(0, top);
  if (mi >= 0) return sheet(mi);
  if (h === "browse") return browse();
  if (h === "compare") return compare();
  if (h === "difficulties") return difficulties();
  overview();
}

/* ---------- overview ---------- */
function sketch(fam) {
  const W = 260, H = 96, hy = 48; let S = 34, G = 226, dots = [], extra = "";
  let seed = {"symmetric-line": 3, "symmetric-clusters": 5, "asymmetric-beyond-goal": 7, "asymmetric-off-centre-line": 13, "asymmetric-between-hubs": 11}[fam];
  const rnd = () => (seed = seed * 16807 % 2147483647) / 2147483647;
  if (fam === "symmetric-line") { for (let k = 0; k < 9; k++) dots.push([130, 10 + 76 * rnd()]); extra = `<line x1="130" y1="4" x2="130" y2="92" stroke="var(--mz-rule)" stroke-dasharray="3 3"/>`; }
  if (fam === "symmetric-clusters") { for (const c of [16, 40, 78]) for (let k = 0; k < 3; k++) dots.push([130, c + 7 * (rnd() - .5)]); extra = `<line x1="130" y1="4" x2="130" y2="92" stroke="var(--mz-rule)" stroke-dasharray="3 3"/>`; }
  if (fam === "asymmetric-off-centre-line") { for (let k = 0; k < 9; k++) dots.push([98, 10 + 76 * rnd()]); extra = `<line x1="98" y1="4" x2="98" y2="92" stroke="var(--mz-rule)" stroke-dasharray="3 3"/>`; }
  if (fam === "asymmetric-beyond-goal") { S = 22; G = 126; for (let k = 0; k < 8; k++) { const x = 160 + 90 * rnd(); dots.push([x, hy + (x - 126) * .45 * (rnd() * 2 - 1)]); } }
  if (fam === "asymmetric-between-hubs") { S = 22; G = 238; for (let k = 0; k < 8; k++) dots.push([60 + 140 * rnd(), hy + 34 * (rnd() * 2 - 1)]); }
  let s = extra + dots.map(([x, y]) => `<line x1="${S}" y1="${hy}" x2="${x}" y2="${y}" stroke="var(--mz-rule)"/><line x1="${G}" y1="${hy}" x2="${x}" y2="${y}" stroke="var(--mz-rule)"/>`).join("");
  s += dots.map(([x, y]) => `<circle cx="${x}" cy="${y}" r="4.5" fill="var(${REG[fam].col})"/>`).join("");
  s += [[S, "S"], [G, "G"]].map(([x, l]) => `<circle cx="${x}" cy="${hy}" r="11" fill="var(--mz-ink)"/><text x="${x}" y="${hy + 4}" text-anchor="middle" style="fill:var(--mz-bg);stroke:none;font-weight:600">${l}</text>`).join("");
  return `<svg viewBox="0 0 ${W} ${H}" class="sk" role="img" aria-label="Sketch of where the cities lie">${s}</svg>`;
}
const instLink = id => { const i = idx(id); return i < 0 ? "—" : `<a class="pairlink" href="${ih(i)}">${esc(sizeText(i))}</a><br><span class="small muted">s ${nf(D.s[i])} · ${pl(D.k[i], "front point", "front points")}</span>`; };
function overview() {
  const cnt = p => { let c = 0; for (let i = 0; i < N; i++) if (p(i)) c++; return c; };
  const nRows = D.part.reduce((a, _, i) => a + partsOf(i).length, 0), nBoth = cnt(i => partsOf(i).length > 1), nCore = cnt(i => partsOf(i).includes("core")), nOpen = cnt(i => partsOf(i).includes("between-hubs")), nOpenCert = cnt(i => partsOf(i).includes("between-hubs") && D.certified[i]), nPair = PAIRS.filter(p => p.trap_id).length;
  const rows = RK.map(r => ({r, n: cnt(i => D.family[i] === r)}));
  const grid = {};
  for (let i = 0; i < N; i++) if (partsOf(i).includes("core")) { const k = `${D.family[i]}|${D.band[i]}|${CELLSH[D.cell[i]] || D.cell[i]}`; grid[k] = (grid[k] || 0) + 1; }
  const cell = (f, b, sh) => { const v = grid[`${f}|${b}|${sh}`] || 0, c = CELLS[`${f}|${b}|${sh === "sp" ? "degenerate" : sh}`] || 0;
    return `<td class="num"><a class="cell${v < 3 ? " thin" : ""}" href="#browse" data-f="${f}" data-b="${b}" data-s="${sh}" title="${esc(REG[f].name)}, ${b}, ${esc(SHN[sh] || "single or two points")}: ${v} taken of ${c} certified candidates">${nf(v)}</a><span class="cand">of ${nf(c)}</span></td>`; };
  const prow = p => { const k = TRAPKEY[p.trap], lab = TRAPS.find(([x]) => x === k)[1];
    if (!p.trap_id) return `<tr><td class="l">${lab}</td><td class="l">${regDot(p.family)}${REG[p.family].name}</td><td class="l" colspan="4"><span class="muted">Empty in v1. ${k === "wait" ? waitPool(p.family) : ""}</span></td></tr>`;
    return `<tr><td class="l">${lab}</td><td class="l">${regDot(p.family)}${REG[p.family].name}</td><td class="l">${BANDS.find(([b]) => b === p.band)[1]}</td><td class="l">${instLink(p.trap_id)}</td><td class="l">${instLink(p.control_id)}</td>
      <td class="l small muted">${nf(+p.hits)} trap instances in the band; trap instance ${nf(+p.tried)} tried; ${nf(+p.draws)} control draws<br><button type="button" class="btn" data-cmp="${idx(p.trap_id)},${idx(p.control_id)}" style="margin-top:6px;min-height:30px;padding:4px 10px">Compare the two</button></td></tr>`; };
  view().innerHTML = `
  <p class="lead">The ${nf(N)} instances of revision ${M.revision}, chosen by a fixed rule from a seeded pool of ${nf(M.pool.draws)} draws, before any method ran on them. Each one is a map: a start hub, a goal hub and cities at real positions, every flight lasting the distance between its ends. Every scored instance has a known exact Pareto front of cost against makespan, computed by the solver and checked by a separate checker proved correct in Lean. The list is reproduced exactly by re-running the selection.</p>
  <div class="figs"><div><b>${nf(N)}</b><span>instances${nBoth ? ` (${nf(nRows)} rows: ${nBoth === 1 ? "one instance is" : nf(nBoth) + " instances are"} both a core pick and a trap instance)` : ""}</span></div><div><b>${nf(nCore)}</b><span>core instances, three per cell of the grid</span></div>
    <div><b>${nf(nPair)}</b><span>trap pairs (${nf(2 * nPair)} rows): a difficulty against a matched control</span></div><div><b>${nf(nOpen)}</b><span>instances between the hubs${nOpenCert === nOpen ? ", certified by the build's second pass" : nOpenCert ? `: ${nf(nOpenCert)} certified by the build's second pass, ${nf(nOpen - nOpenCert)} with bounds` : ", published with bounds"}</span></div></div>
  <section><h3>Five families of maps</h3><p class="muted small" style="margin-top:4px">What separates them is where the cities lie relative to the two hubs. The first four have exact fronts by a theorem and fill the grid; the fifth, outside the grid, is the part between the hubs, whose fronts are certified only where the solver closes every gap. Click one to browse it.</p>
  <div class="regs">${rows.map(x => `<a class="reg" href="#browse" data-r="${x.r}" style="--rc:var(${REG[x.r].col});color:inherit;text-decoration:none">
    <h4><span>${REG[x.r].name}</span><span class="n">${nf(x.n)}</span></h4>${sketch(x.r)}<p class="small">${REG[x.r].text}</p><p class="small muted">${REG[x.r].cert}</p></a>`).join("")}</div></section>
  <section class="box"><h3>The grid</h3>
    <p class="small muted" style="margin-top:4px;max-width:90ch">Core instances by family, size band (landings s = 2t − p: ${bandText()}; eligible up to s = ${nf(M.rule.ceiling)}) and front shape, with “single point” and “two points” merged into one class. In each cell the rule takes the first candidate in seed order, then each next one as far as possible from those taken (maximin): ${nf(M.rule.cells)} cells, ${nf(nCore)} instances. Under each count, the number of certified candidates the cell had. Click a number to list those instances.</p>
    <div class="scroll" style="margin-top:10px"><table class="mz-grid"><thead><tr><th class="l">Family</th><th class="l">Band</th>${GSH.map(([k, l]) => `<th>${l}${q("shape:" + l)}</th>`).join("")}</tr></thead><tbody>
    ${CORE.map(f => BANDS.map(([b, bl], j) => `<tr${j === 0 ? ' class="first"' : ""}><td class="l">${j === 0 ? regDot(f) + REG[f].name : ""}</td><td class="l">${bl}</td>${GSH.map(([sh]) => cell(f, b, sh)).join("")}</tr>`).join("")).join("")}</tbody></table></div></section>
  <section class="box"><h3>Trap pairs</h3><p class="small muted" style="margin-top:4px;max-width:90ch">For each difficulty and family, a trap instance and a control at the same size: same family, number of cities, passengers and planes, cost pattern and scales, and a front size within 10%, the control having no difficulty at all. Each pair sits in the first size band where its difficulty occurs. Every control was drawn for its trap instance and certified under the same limits as the pool.${q("Pair")}</p>
    <div class="scroll" style="margin-top:10px"><table><thead><tr><th class="l">Difficulty</th><th class="l">Family</th><th class="l">Band</th><th class="l">Trap instance</th><th class="l">Control</th><th class="l">How it was found</th></tr></thead><tbody>${PAIRS.map(prow).join("")}</tbody></table></div>
    <p class="small muted" style="margin-top:8px">Every greedy miss and almost every relaxation gap comes with a hand-over, so those trap instances carry two difficulties while their control carries none.</p>
    <dl class="facts" style="margin-top:12px">${TRAPS.map(([k, l, e]) => `<dt>${l}</dt><dd class="small" style="text-align:left">${e} <a href="#difficulties">See the example.</a></dd>`).join("")}</dl></section>
  <section style="margin-top:24px">
    <div class="box"><h3>Every instance on one chart</h3><p class="small muted" style="margin-top:4px">Across: landings s = 2t − p, the size of a plan. Up: number of points on the exact front.${D.certified.some(c => !c) ? " Hollow: instances with bounds only." : ""} Ringed: trap instances and controls. Click a dot to open the instance.</p>
      <div class="fig" id="mapbox"><canvas id="map"></canvas><div id="tip" hidden></div></div>
      <div class="legend">${RK.map(r => `<span>${regDot(r)}${REG[r].name}</span>`).join("")}</div></div>
  </section>
  <p class="small muted" style="margin-top:28px">Revision ${M.revision}, built on ${M.built}. Its ${nf(M.files)} files were checked against the release's <code>MANIFEST.sha256</code> when this page was generated; frozen list sha256 <code>${M.frozen_sha256.slice(0, 16)}…</code>. Limits per instance: ${M.limits.timeout_s} s, ${M.limits.threads === 1 ? "one thread" : M.limits.threads + " threads"}, ${M.limits.memory_gib} GiB of memory, ${M.limits.refine_seconds} s of refinement.</p>`;
  document.querySelectorAll(".reg").forEach(a => a.onclick = () => { Object.assign(F, F0()); F.reg = new Set([a.dataset.r]); });
  document.querySelectorAll(".cell").forEach(a => a.onclick = () => { Object.assign(F, F0()); F.reg = new Set([a.dataset.f]); F.band = a.dataset.b; F.shape = new Set(a.dataset.s === "sp" ? ["single", "pair"] : [a.dataset.s]); F.part = "core"; });
  document.querySelectorAll("[data-cmp]").forEach(b => b.onclick = () => { pins = b.dataset.cmp.split(",").map(Number); savePins(); location.hash = "compare"; });
  mapChart();
}
let mapPts = [];
function mapChart() {
  const box = document.getElementById("mapbox"), cv = document.getElementById("map");
  const draw = () => {
    const W = box.clientWidth, H = box.clientHeight, r = devicePixelRatio || 1; cv.width = W * r; cv.height = H * r;
    const g = cv.getContext("2d"); g.setTransform(r, 0, 0, r, 0, 0);
    const L = 54, R = 10, T = 22, B = 30, lx = v => L + (W - L - R) * Math.log10(v) / Math.log10(200), ly = v => H - B - (H - T - B) * Math.log10(v) / Math.log10(5000);
    g.strokeStyle = color("--mz-rule"); g.fillStyle = color("--mz-ink2"); g.font = "12px Inter,sans-serif";
    for (const v of [1, 3, 10, 30, 100]) { g.beginPath(); g.moveTo(lx(v), T); g.lineTo(lx(v), H - B); g.stroke(); g.textAlign = "center"; g.fillText(v, lx(v), H - B + 16); }
    for (const v of [1, 10, 100, 1000]) { g.beginPath(); g.moveTo(L, ly(v)); g.lineTo(W - R, ly(v)); g.stroke(); g.textAlign = "right"; g.fillText(nf(v), L - 6, ly(v) + 4); }
    for (const [v, lab] of [[M.rule.small + .5, "small | medium"], [M.rule.medium + .5, "medium | large"]]) { g.save(); g.setLineDash([4, 4]); g.strokeStyle = color("--mz-ink2"); g.beginPath(); g.moveTo(lx(v), T); g.lineTo(lx(v), H - B); g.stroke(); g.restore(); g.textAlign = "center"; g.fillText(lab, lx(v), T - 6); }
    g.textAlign = "left"; g.fillText("front points", 4, 12); g.textAlign = "right"; g.fillText("landings", W - R, H - B - 6);
    const cols = Object.fromEntries(RK.map(k => [k, color(REG[k].col)])), ink = color("--mz-ink"); mapPts = [];
    for (let i = 0; i < N; i++) { if (D.s[i] == null || !D.k[i]) continue;
      const h = Math.sin(i * 12.9898) * 43758.5453, a = h - Math.floor(h) - .5, b = h * 7.1 - Math.floor(h * 7.1) - .5;
      const x = lx(D.s[i] * (1 + .07 * a)), y = ly(D.k[i] * (1 + .07 * b)); mapPts.push([x, y, i]);
      if (D.certified[i]) { g.globalAlpha = .8; g.fillStyle = cols[D.family[i]]; g.beginPath(); g.arc(x, y, 4, 0, 7); g.fill(); }
      else { g.globalAlpha = 1; g.strokeStyle = cols[D.family[i]]; g.lineWidth = 2; g.beginPath(); g.arc(x, y, 4.5, 0, 7); g.stroke(); g.lineWidth = 1; }
      if (D.pair[i]) { g.globalAlpha = 1; g.strokeStyle = ink; g.lineWidth = 1.4; g.beginPath(); g.arc(x, y, 7, 0, 7); g.stroke(); g.lineWidth = 1; } }
    g.globalAlpha = 1; };
  new ResizeObserver(draw).observe(box);
  const near = e => { let b = -1, d = 100; for (const [x, y, i] of mapPts) { const q = (x - e.offsetX) ** 2 + (y - e.offsetY) ** 2; if (q < d) { d = q; b = i; } } return b; };
  const tip = document.getElementById("tip");
  cv.onmousemove = e => { const i = near(e); if (i < 0) { tip.hidden = true; return; } tip.hidden = false; tip.style.left = e.offsetX + "px"; tip.style.top = e.offsetY + "px"; tip.textContent = `${title(i)} · ${D.k[i]} front points · ${partsOf(i).map(p => PARTN[p]).join(" and ")}`; };
  cv.onmouseleave = () => tip.hidden = true;
  cv.onclick = e => { const i = near(e); if (i >= 0) location.hash = ih(i).slice(1); };
}

/* ---------- browse ---------- */
function keep(i) {
  if (!F.reg.has(D.family[i])) return false;
  if (F.band && band(D.s[i]) !== F.band) return false;
  if (F.cert && D.certified[i] !== (F.cert === "yes")) return false;
  if (D.shape[i] && !F.shape.has(D.shape[i])) return false;
  if (!D.shape[i] && F.shape.size < SHAPES.length) return false;
  if (F.part === "pairs" ? !D.pair[i] : F.part && !partsOf(i).includes(F.part)) return false;
  if (F.cost && D.assoc[i] !== F.cost) return false;
  if (F.dur && D.dscale[i] !== F.dur) return false;
  if (F.q && !D.id[i].includes(F.q)) return false;
  if (F.traps.size) { const t = traps(i); for (const k of F.traps) if (!t[k]) return false; }
  return true;
}
function browse() {
  const count = pred => { let c = 0; for (let i = 0; i < N; i++) if (pred(i)) c++; return c; };
  view().innerHTML = `
  <h2>Browse the suite</h2><p class="lead">Filter on the left, click an instance to open its sheet, tick boxes to compare up to six.</p>
  <div class="browse" style="margin-top:20px"><div class="side" role="search" aria-label="Filters">
    <fieldset><legend>Part${q("Part")}</legend><select id="f-part"><option value="">Every part</option>${PARTS.map(([k, l]) => `<option value="${k}" ${F.part === k ? "selected" : ""}>${l} (${nf(count(i => partsOf(i).includes(k)))})</option>`).join("")}<option value="pairs" ${F.part === "pairs" ? "selected" : ""}>Trap instances and controls (${nf(count(i => !!D.pair[i]))})</option></select></fieldset>
    <fieldset><legend>Family</legend>${RK.map(r => `<label class="opt"><input type="checkbox" data-f="reg" value="${r}" ${F.reg.has(r) ? "checked" : ""}>${regDot(r)}${REG[r].name}<span class="c">${nf(count(i => D.family[i] === r))}</span></label>`).join("")}</fieldset>
    <fieldset><legend>Size</legend><label class="opt"><input type="radio" name="band" value="" ${!F.band ? "checked" : ""}>Any size</label>${BANDS.map(([v, l, d]) => `<label class="opt"><input type="radio" name="band" value="${v}" ${F.band === v ? "checked" : ""}>${l} <span class="muted small">${d}</span></label>`).join("")}</fieldset>
    <fieldset><legend>Front shape</legend>${SHAPES.map(([k, l, e]) => `<label class="opt" title="${esc(e)}"><input type="checkbox" data-f="shape" value="${k}" ${F.shape.has(k) ? "checked" : ""}>${l}<span class="c">${nf(count(i => D.shape[i] === k))}</span></label>`).join("")}</fieldset>
    <fieldset><legend>Difficulties (all ticked must hold)</legend>${TRAPS.map(([k, l, e]) => `<label class="opt" title="${esc(e)}"><input type="checkbox" data-f="trap" value="${k}" ${F.traps.has(k) ? "checked" : ""}>${l}<span class="c">${nf(count(i => traps(i)[k]))}</span></label>`).join("")}</fieldset>
    <fieldset${D.certified.some(c => !c) ? "" : " hidden"}><legend>Front</legend><select id="f-cert"><option value="">Exact or bounds</option><option value="yes" ${F.cert === "yes" ? "selected" : ""}>Exact front only</option><option value="no" ${F.cert === "no" ? "selected" : ""}>Bounds only</option></select></fieldset>
    <fieldset><legend>Costs</legend><select id="f-cost"><option value="">Any cost pattern</option>${Object.entries(COSTS).map(([k, l]) => `<option value="${k}" ${F.cost === k ? "selected" : ""}>${l}</option>`).join("")}</select></fieldset>
    <fieldset><legend>Flight times</legend><select id="f-dur"><option value="">Any scale</option>${Object.entries(DUR).map(([k, l]) => `<option value="${k}" ${F.dur === k ? "selected" : ""}>${l}</option>`).join("")}</select></fieldset>
    <fieldset><legend>Instance id contains</legend><input type="search" id="f-q" value="${esc(F.q)}" placeholder="e.g. asymmetric-beyond-goal.S" autocomplete="off"></fieldset>
    <button id="reset">Clear filters</button>
  </div><div>
    <div class="presets"><span class="small muted" style="align-self:center">Quick views:</span>
      <button data-p="pairs">Trap pairs</button><button data-p="ho">Need a hand-over</button><button data-p="concave">Concave fronts</button><button data-p="hubs">Between the hubs</button></div>
    <div class="pager" style="margin-top:0;margin-bottom:8px"><span id="count"></span><button class="primary" id="go-cmp" ${pins.length ? "" : "disabled"}>Compare ${pins.length || ""} selected</button></div>
    <div class="scroll"><table><thead><tr><th class="l">Compare</th><th class="l" data-k="id" style="cursor:pointer">Instance</th><th class="l" data-k="part" style="cursor:pointer">Part</th><th data-k="s" style="cursor:pointer">Landings</th><th data-k="k" style="cursor:pointer">Front points</th><th class="l hide-s" data-k="shape" style="cursor:pointer">Shape</th><th class="l">Difficulties</th><th class="l hide-s">Front</th></tr></thead><tbody class="rows" id="rows"></tbody></table></div>
    <div class="pager"><button id="prev">Previous</button><span id="pg"></span><button id="next">Next</button></div>
  </div></div>`;
  const re = () => { shown = []; for (let i = 0; i < N; i++) if (keep(i)) shown.push(i); sortRows(); page = 0; rowsOut(); };
  document.querySelectorAll("[data-f=reg]").forEach(c => c.onchange = () => { c.checked ? F.reg.add(c.value) : F.reg.delete(c.value); re(); });
  document.querySelectorAll("[data-f=trap]").forEach(c => c.onchange = () => { c.checked ? F.traps.add(c.value) : F.traps.delete(c.value); re(); });
  document.querySelectorAll("[data-f=shape]").forEach(c => c.onchange = () => { c.checked ? F.shape.add(c.value) : F.shape.delete(c.value); re(); });
  document.querySelectorAll("[name=band]").forEach(c => c.onchange = () => { F.band = c.value; re(); });
  [["f-cert", "cert"], ["f-cost", "cost"], ["f-dur", "dur"], ["f-part", "part"]].forEach(([id, k]) => document.getElementById(id).onchange = e => { F[k] = e.target.value; re(); });
  document.getElementById("f-q").oninput = e => { F.q = e.target.value.trim(); re(); };
  document.getElementById("reset").onclick = () => { Object.assign(F, F0()); browse(); };
  document.querySelectorAll("[data-p]").forEach(b => b.onclick = () => {
    Object.assign(F, F0());
    if (b.dataset.p === "pairs") { F.part = "pairs"; sortKey = "pair"; sortDir = 1; }
    if (b.dataset.p === "ho") { F.traps = new Set(["ho"]); F.cert = "yes"; }
    if (b.dataset.p === "concave") { F.shape = new Set(["concave"]); F.cert = "yes"; }
    if (b.dataset.p === "hubs") F.reg = new Set(["asymmetric-between-hubs"]);
    browse(); });
  document.querySelectorAll("th[data-k]").forEach(th => th.onclick = () => { const k = th.dataset.k; sortDir = sortKey === k ? -sortDir : 1; sortKey = k; sortRows(); page = 0; rowsOut(); });
  document.getElementById("prev").onclick = () => { if (page) { page--; rowsOut(); } };
  document.getElementById("next").onclick = () => { if ((page + 1) * 40 < shown.length) { page++; rowsOut(); } };
  document.getElementById("go-cmp").onclick = () => location.hash = "compare";
  re();
}
function sortRows() { const a = D[sortKey]; shown.sort((x, y) => { const u = a[x], v = a[y]; if (u == null || u === "") return 1; if (v == null || v === "") return -1; return (u < v ? -1 : u > v ? 1 : 0) * sortDir || (sortKey === "pair" ? (D.part[x] < D.part[y] ? 1 : -1) : x - y); }); }
function rowsOut() {
  document.getElementById("count").textContent = `${nf(shown.length)} instances`;
  const sl = shown.slice(page * 40, page * 40 + 40);
  const tb = document.getElementById("rows");
  tb.innerHTML = sl.map(i => `<tr data-i="${i}"><td class="l"><input type="checkbox" class="pin" data-i="${i}" ${pins.includes(i) ? "checked" : ""} aria-label="Compare this instance"></td>
    <td class="l">${regDot(D.family[i])}<span class="name">${esc(REG[D.family[i]].name)}</span><br><span class="small">${esc(sizeText(i))}</span><span class="id">${esc(D.id[i])}</span></td>
    <td class="l">${partTags(i)}${D.pair[i] ? `<br><span class="small muted">${esc(pairName(D.pair[i]))}</span>` : ""}</td>
    <td class="num">${nf(D.s[i])}</td><td class="num">${nf(D.k[i])}</td><td class="l hide-s"><span class="shp">${esc(SHN[D.shape[i]] || "—")}${D.gapped[i] ? ", gapped" : ""}</span></td><td class="l">${trapTags(i) || '<span class="muted small">none</span>'}</td><td class="l hide-s">${status(i)}</td></tr>`).join("")
    || `<tr><td colspan="8" class="l muted">No instance matches. Clear a filter.</td></tr>`;
  tb.querySelectorAll("tr[data-i]").forEach(tr => tr.onclick = e => { if (!e.target.classList.contains("pin")) location.hash = ih(+tr.dataset.i).slice(1); });
  tb.querySelectorAll(".pin").forEach(c => c.onchange = () => { togglePin(+c.dataset.i); c.checked = pins.includes(+c.dataset.i); const b = document.getElementById("go-cmp"); b.disabled = !pins.length; b.textContent = `Compare ${pins.length || ""} selected`; });
  document.getElementById("pg").textContent = shown.length ? `${nf(page * 40 + 1)}–${nf(Math.min(shown.length, page * 40 + 40))} of ${nf(shown.length)}` : "";
}
function togglePin(i) { if (pins.includes(i)) pins = pins.filter(x => x !== i); else if (pins.length < 6) pins.push(i); savePins(); }

/* ---------- instance sheet ---------- */
function roleText(i) {
  const o = [];
  for (const p of partsOf(i)) {
    if (p === "core") o.push(`<b>Core instance</b> of the cell ${esc(REG[D.family[i]].name)}, ${esc(D.band[i])}, ${esc(D.cell[i] === "degenerate" ? "single or two points" : (SHN[D.cell[i]] || D.cell[i]).toLowerCase())}: pick ${nf(D.rank[i])} of 3${D.rank[i] === 1 ? " (the first candidate in seed order)" : " (the farthest from the picks before it)"}.${q("Cell")}`);
    if (p === "trap" || p === "control") { const j = idx(D.partner[i]);
      o.push(`<b>${p === "trap" ? "Trap instance" : "Control"}</b> of the pair “${esc(pairName(D.pair[i]))}”. ${p === "trap" ? "Its control" : "Its trap instance"}: <a href="${ih(j)}">${esc(sizeText(j))}, ${pl(D.k[j], "front point", "front points")}</a>. <button type="button" class="btn" id="cmppair" style="min-height:30px;padding:4px 10px">Compare the two</button>${q("Pair")}`); }
    if (p === "between-hubs") { const sp = M.second_pass, c = sp && sp.certified.includes(D.id[i]), np = c && sp.new_points[D.id[i]], tr = c && (sp.splits || {})[D.id[i]];
      o.push(c ? `<b>Between the hubs</b>, pick ${nf(D.rank[i])} of 3 in its size band: certified by the build's second pass (${sp.date}), and scored like the rest. ${np ? `Its front has ${pl(np.length, "point", "points")} that the first build had not found, ${np.map(([c, m]) => `(${c}, ${m})`).join(" and ")}; every point the first build found is on the front.` : `The first build had found every point of the front, without proving it.`}${tr ? ` zeno's bounds leave ${nf(tr.gaps)} of its ${nf(tr.of)} gaps open; the certificate closes them by case splits on the landings of the cities, whose trees a search outside zeno found, and which zeno and both checkers verified.` : ""}`
        : `<b>Between the hubs</b>, pick ${nf(D.rank[i])} of 3 in its size band: published with its proven bounds, out of every score.`); }
  }
  return o.map(t => `<p style="margin-top:6px">${t}</p>`).join("");
}
async function sheet(i) {
  const v = view(), t = traps(i);
  const pos = shown.indexOf(i);
  v.innerHTML = `<div class="sheet-head"><div><a class="small" href="#browse">← Back to the list</a>
      <h2 style="margin-top:6px">${esc(title(i))}</h2><p class="muted small" style="margin-top:4px">Instance <code>${esc(D.id[i])}</code></p></div>
    <div class="actions">${pos > 0 ? `<a class="btn" href="${ih(shown[pos - 1])}">Previous</a>` : ""}${pos >= 0 && pos < shown.length - 1 ? `<a class="btn" href="${ih(shown[pos + 1])}">Next</a>` : ""}
      <button id="pinbtn" class="${pins.includes(i) ? "" : "primary"}">${pins.includes(i) ? "Remove from comparison" : "Add to comparison"}</button></div></div>
  <div class="note">${roleText(i)}</div>
  <p style="margin-top:12px">${regDot(D.family[i])}${esc(REG[D.family[i]].text)} ${status(i)}${D.certified[i] ? ` <span class="muted small">${esc(REG[D.family[i]].cert)}</span>` : ` <span class="muted small">${esc(WHY[D.why_not[i]] || D.why_not[i] || D.verdict[i])}</span>`}</p>
  <section class="cols" style="margin-top:16px">
    <div class="box"><h3>${D.certified[i] ? "Exact Pareto front" : "Best plans found (bounds only)"}</h3><p class="small muted" style="margin-top:4px">${D.certified[i] ? "Each point is a plan no other plan beats on both cost and makespan." : "Each point is a plan the solver found; the exact front may hold better plans where gaps stayed open."}</p>
      <div class="fig" id="fp"></div>
      <div class="legend"><span><span class="dot" style="background:var(--mz-acc)"></span>reachable by a weighted sum of the two objectives</span><span><span class="dot" style="background:var(--mz-bg);border:2px solid var(--mz-warn)"></span>not reachable by any weighted sum (unsupported)</span><span id="nhkey"></span></div></div>
    <div class="box"><h3>At a glance</h3><dl class="facts" style="margin-top:8px">
      <dt>Cities${q("Cities")}</dt><dd>${nf(D.n[i])}</dd><dt>Passengers${q("Passengers")}</dt><dd>${nf(D.t[i])}</dd><dt>Planes${q("Planes")}</dt><dd>${nf(D.p[i])}</dd>
      <dt>Landings in a plan (2t − p)${q("Landings in a plan (2t − p)")}</dt><dd>${nf(D.s[i])} · ${band(D.s[i]) ?? "—"}</dd>
      <dt>Points on the front${q("Points on the front")}</dt><dd>${nf(D.k[i])}</dd><dt>Front shape${q("Front shape")}</dt><dd>${esc(SHN[D.shape[i]] || "—")}${D.shape[i] ? q("shape:" + SHN[D.shape[i]]) : ""}</dd>
      <dt>Unsupported points${q("Unsupported points")}</dt><dd>${nf(D.unsup[i])} (${pct(D.unsup_share[i])})</dd>
      <dt>Cost range${q("Cost range")}</dt><dd>${nf(D.cost_min[i])} to ${nf(D.cost_max[i])}</dd><dt>Makespan range${q("Makespan range")}</dt><dd>${nf(D.mk_min[i])} to ${nf(D.mk_max[i])}</dd>
      <dt>Costs${q("Costs")}</dt><dd>${esc(COSTS[D.assoc[i]] || D.assoc[i])}</dd><dt>Cost scale${q("Cost scale")}</dt><dd>${esc(CSC[D.cscale[i]] || D.cscale[i])}</dd>
      <dt>Flight times${q("Flight times")}</dt><dd>${esc(DUR[D.dscale[i]] || D.dscale[i])}</dd><dt>Part${q("Part")}</dt><dd>${partsOf(i).map(p => esc(PARTN[p])).join(" and ")}</dd></dl>
      <h4 style="margin-top:16px">Difficulties</h4><dl class="facts" style="margin-top:4px">${TRAPS.map(([k, l]) => `<dt>${l}${q(l)}</dt><dd>${detail(i, k, t[k])}</dd>`).join("")}</dl></div>
  </section>
  <section class="cols"><div class="box"><h3>The instance</h3><div class="fig dia" id="inst"></div><p class="small muted" id="centraltext"></p><p class="small muted" style="margin-top:8px" id="cityintro"></p><div class="scroll" style="max-height:340px;overflow-y:auto;margin-top:8px"><table id="cities"></table></div></div>
    <div class="box"><h3>Shape of the front</h3><dl class="facts" style="margin-top:8px">
      <dt>Hypervolume (normalised)${q("Hypervolume (normalised)")}</dt><dd>${f3(D.hv[i])}</dd><dt>Bulge κ${q("Bulge κ")}</dt><dd>${f3(D.kappa[i])}</dd>
      <dt>Knee strength${q("Knee strength")}</dt><dd>${f3(D.knee[i])}</dd><dt>Largest gap (normalised)${q("Largest gap (normalised)")}</dt><dd>${f3(D.gap[i])}</dd>
      <dt>Gapped${q("Gapped")}</dt><dd>${D.shape[i] ? (D.gapped[i] ? "yes" : "no") : "—"}</dd>
      <dt>Crossed pairs of cities${q("Crossed pairs of cities")}</dt><dd>${nf(D.crossed[i])}</dd><dt>Cities beaten by another (no slower, no dearer)${q("Cities beaten by another (no slower, no dearer)")}</dt><dd>${nf(D.dominated[i])}</dd>
      <dt>Solver time${q("Solver time")}</dt><dd>${D.sec[i] == null ? "—" : D.sec[i].toFixed(2) + " s"}</dd><dt>Lean check time${q("Lean check time")}</dt><dd>${D.lean_sec[i] == null || !D.certified[i] ? "—" : D.lean_sec[i].toFixed(2) + " s"}</dd></dl>
      <details><summary>Front points as a list</summary><pre id="frontlist"></pre></details>
      <details><summary>How it was computed</summary><pre id="tech"></pre></details></div></section>
  <section class="box" style="margin-top:16px"><h3>Run a planner on it</h3>
    <p class="small" style="margin-top:4px">Files: <a id="dl-dat" download="${esc(D.id[i])}.dat">${esc(D.id[i])}.dat</a>, the instance${D.certified[i] ? `; <a id="dl-front" download="${esc(D.id[i])}.front">${esc(D.id[i])}.front</a>, its exact front as <code>cost makespan</code> lines` : ". This instance has no certified front, so it is not scored"}.
      <a href="../../instances/evaluate.html">Plans and scoring</a> explains each step.</p>
    <pre id="runcmd"></pre></section>`;
  document.getElementById("pinbtn").onclick = () => { togglePin(i); sheet(i); };
  const cp = document.getElementById("cmppair"); if (cp) cp.onclick = () => { pins = [i, idx(D.partner[i])]; savePins(); location.hash = "compare"; };
  let x; try { x = await stratum(i); } catch { document.getElementById("fp").innerHTML = `<p class="empty">Could not load this instance.</p>`; return; }
  if (location.hash !== ih(i)) return;
  const asym = !!x.db;
  const dia = document.getElementById("inst"); dia.style.height = (x.d.length > 10 ? 300 : 60 + x.d.length * 52) + "px";
  const ct = x.has_central && !x.central ? `${x.d.length * (x.d.length - 1) / 2} direct flights between cities, at map distances.` : centralText(x);
  instView(dia, x, document.getElementById("centraltext"), ct, x.d.length > 10 ? "map" : "dia");
  document.getElementById("cityintro").textContent = asym ? "d: flight time from the start hub; d̄: flight time to the goal hub; c: landing cost." : "d: flight time to and from the hubs; c: landing cost.";
  document.getElementById("cities").innerHTML = `<thead><tr><th class="l">City</th><th>d</th>${asym ? "<th>d̄</th>" : ""}<th>c</th></tr></thead><tbody>${x.d.map((d, k) => `<tr><td class="l">${k + 1}</td><td class="num">${nf(d)}</td>${asym ? `<td class="num">${nf(x.db[k])}</td>` : ""}<td class="num">${nf(x.c[k])}</td></tr>`).join("")}</tbody>`;
  const P = pairs(x.front);
  runFiles(i, x, P);
  document.getElementById("frontlist").textContent = "cost  makespan  type\n" + P.map((p, k) => `${p[0]}  ${p[1]}  ${({E: "extreme", N: "supported", U: "unsupported"})[x.cls[k]] || ""}`).join("\n");
  const tr = M.second_pass && (M.second_pass.splits || {})[D.id[i]];
  document.getElementById("tech").textContent = `zeno ${x.args}${tr ? `\n(the second pass also gave zeno, with --splits, the trees of case splits of ${pl(tr.gaps, "gap", "gaps")}; the certificate holds them)` : ""}\n\n${(x.report || []).join("\n")}\n\nseed ${D.seed[i]}${x.central ? "\n\ncentral flight table:\n" + x.central.map(r => r.join(" ")).join("\n") : x.has_central ? "\n\n(central flight table too large to show)" : ""}`;
  if (x.nh) document.getElementById("nhkey").innerHTML = `<span style="display:inline-block;width:20px;border-top:2px dashed var(--mz-ink2);vertical-align:middle;margin-right:6px"></span>best plans without hand-over`;
  plotFronts(document.getElementById("fp"), [{F: P, cls: x.cls, col: "--mz-acc"}], x.nh ? pairs(x.nh) : null, false);
}
/* The instance file, byte for byte as the release writes it (gen_suite.py checks dat_text against
   every file), the front as `cost makespan` lines, and the commands that use them. */
function runFiles(i, x, P) {
  const id = D.id[i], central = x.central || x.central_full;
  const row = r => r.join(" "), uri = t => "data:text/plain;charset=utf-8," + encodeURIComponent(t);
  const dat = [x.d, ...(x.db ? [x.db] : []), x.c].map(row).concat(["central"], central.map(row)).join("\n") + "\n";
  document.getElementById("dl-dat").href = uri(dat);
  const fr = document.getElementById("dl-front");
  if (fr) fr.href = uri(P.map(row).join("\n") + "\n");
  const cmd = [`# the PDDL problem (domain: pddl/multi-zeno-travel.pddl)`,
    `zeno pddl -n ${D.n[i]} -t ${D.t[i]} -p ${D.p[i]} -d ${id}.dat --no-front -O ${id}.pddl`,
    `# run the planner; keep its IPC plans in runs/${id}/, one plan per file`];
  if (fr) cmd.push(`bench/tools/score_front.py ${id}.front runs/${id} --problem ${id}.pddl --floor-makespan`);
  document.getElementById("runcmd").textContent = cmd.join("\n");
}
function detail(i, k, on) {
  if (k === "ho") return D.needs_ho[i] == null ? "not computed" : on ? `yes: ${nf(D.ho_points[i])} front points need one` : "no";
  if (k === "parity") return D.parity_gaps[i] == null ? "not tested" : on ? `yes: ${nf(D.parity_gaps[i])} gaps` : "no";
  if (k === "greedy") return D.greedy[i] !== "ok" ? "not tested" : on ? `yes: misses ${nf(D.greedy_missed[i])} points` : "no";
  return D.waiting_gaps[i] == null ? (D.family[i].startsWith("symmetric") ? "impossible (Theorem 4.5)" : "not tested") : on ? `yes: ${nf(D.waiting_gaps[i])} gaps` : "no";
}

/* ---------- fronts chart (one or several) ---------- */
function plotFronts(el, series, nh, norm) {
  const draw = () => {
    const W = el.clientWidth, H = el.clientHeight; if (!W) return;
    const L = norm ? 40 : 58, R = 12, T = 20, B = 34;
    const all = series.flatMap(s => s.F).concat(nh || []);
    if (!all.length) { el.innerHTML = `<p class="empty">No front recorded.</p>`; return; }
    if (series.length === 1 && series[0].F.length === 1 && !(nh && nh.length > 1)) { const q = series[0].F[0]; el.innerHTML = `<p class="empty">A single best plan: cost ${nf(q[0])}, makespan ${nf(q[1])}. One plan is both cheapest and fastest.</p>`; return; }
    let x0, x1, y0, y1;
    if (norm) { x0 = 0; x1 = 1; y0 = 0; y1 = 1; }
    else { x0 = Math.min(...all.map(p => p[1])); x1 = Math.max(...all.map(p => p[1])); y0 = Math.min(...all.map(p => p[0])); y1 = Math.max(...all.map(p => p[0])); if (x0 === x1) { x0--; x1++; } if (y0 === y1) { y0--; y1++; } }
    const px = v => L + (W - L - R) * (v - x0) / (x1 - x0), py = v => H - B - (H - T - B) * (v - y0) / (y1 - y0);
    const tk = (a, b, n) => { const st = 10 ** Math.floor(Math.log10((b - a) / n)), m = [1, 2, 5, 10].find(m => (b - a) / (st * m) <= n) * st, o = []; for (let v = Math.ceil(a / m) * m; v <= b + 1e-9; v += m) o.push(+v.toFixed(6)); return o; };
    let s = tk(x0, x1, W < 400 ? 3 : 5).map(v => `<line x1="${px(v)}" x2="${px(v)}" y1="${T}" y2="${H - B}" stroke="var(--mz-rule)"/><text x="${px(v)}" y="${H - B + 16}" text-anchor="middle">${norm ? v : nf(v)}</text>`).join("") +
      tk(y0, y1, 4).map(v => `<line x1="${L}" x2="${W - R}" y1="${py(v)}" y2="${py(v)}" stroke="var(--mz-rule)"/><text x="${L - 6}" y="${py(v) + 4}" text-anchor="end">${norm ? v : nf(v)}</text>`).join("") +
      `<text x="${W - R}" y="${H - 4}" text-anchor="end">${norm ? "makespan, scaled 0 to 1" : "makespan"}</text><text x="4" y="12">${norm ? "cost, scaled 0 to 1" : "cost"}</text>`;
    const stair = P => P.slice().sort((a, b) => a[1] - b[1]).map((p, k) => (k ? `H${px(p[1])}V${py(p[0])}` : `M${px(p[1])},${py(p[0])}`)).join("");
    if (nh) s += `<path d="${stair(nh)}" fill="none" stroke="var(--mz-ink2)" stroke-width="1.6" stroke-dasharray="5 4"/>`;
    for (const se of series) {
      s += `<path d="${stair(se.F)}" fill="none" stroke="var(${se.col})" stroke-width="${series.length > 1 ? 2 : 1}" opacity="${series.length > 1 ? .9 : .4}"/>`;
      if (se.F.length <= 1200) s += se.F.map((p, k) => se.cls && se.cls[k] === "U"
        ? `<circle cx="${px(p[1])}" cy="${py(p[0])}" r="3.5" fill="var(--mz-bg)" stroke="var(--mz-warn)" stroke-width="1.8"/>`
        : `<circle cx="${px(p[1])}" cy="${py(p[0])}" r="${series.length > 1 ? 2.8 : 3.8}" fill="var(${se.col})"/>`).join("");
    }
    if (series.length === 1 && series[0].F.length > 1200) s += `<text x="${W - R}" y="12" text-anchor="end">${nf(series[0].F.length)} points, drawn as a line</text>`;
    el.innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Pareto front, cost against makespan">${s}</svg>`;
  };
  new ResizeObserver(draw).observe(el);
}

/* ---------- instance diagram, plan timeline, front chart ---------- */
const CITYC = k => `var(${PINC[k % PINC.length]})`;
const tu = v => `${nf(v)} time unit${v === 1 ? "" : "s"}`;
const svgOut = (el, W, H, s, label) => { el.innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="${esc(label)}">${s}</svg>`; };
const ticks = (a, b, n) => { const st = 10 ** Math.floor(Math.log10(Math.max(b - a, 1e-9) / n)), m = [1, 2, 5, 10].find(m => (b - a) / (st * m) <= n) * st, o = []; for (let v = Math.ceil(a / m) * m; v <= b + 1e-9; v += m) o.push(+v.toFixed(6)); return o; };
function instDiagram(el, x) {
  const draw = () => {
    const W = el.clientWidth, H = el.clientHeight; if (!W) return;
    const n = x.d.length, db = x.db || x.d;
    if (n > 10) {
      const asym = !!x.db, xs = x.d, ys = asym ? db : x.c, L = 54, R = 12, T = 22, B = 34;
      const x0 = Math.min(...xs), x1 = Math.max(...xs) || 1, y0 = Math.min(...ys), y1 = Math.max(...ys) || 1;
      const px = v => L + (W - L - R) * (v - x0) / ((x1 - x0) || 1), py = v => H - B - (H - T - B) * (v - y0) / ((y1 - y0) || 1);
      let s = ticks(x0, x1, 4).map(v => `<line x1="${px(v)}" x2="${px(v)}" y1="${T}" y2="${H - B}" stroke="var(--mz-rule)"/><text x="${px(v)}" y="${H - B + 16}" text-anchor="middle">${nf(v)}</text>`).join("") +
        ticks(y0, y1, 4).map(v => `<line x1="${L}" x2="${W - R}" y1="${py(v)}" y2="${py(v)}" stroke="var(--mz-rule)"/><text x="${L - 6}" y="${py(v) + 4}" text-anchor="end">${nf(v)}</text>`).join("");
      s += xs.map((v, k) => `<circle cx="${px(v)}" cy="${py(ys[k])}" r="3.5" fill="var(--mz-acc)" opacity=".7"><title>City ${k + 1}: d ${v}${asym ? ", d̄ " + db[k] : ""}, cost ${x.c[k]}</title></circle>`).join("");
      s += `<text x="${W - R}" y="${H - 4}" text-anchor="end">flight time from the start hub</text><text x="4" y="12">${asym ? "flight time to the goal hub" : "landing cost"}</text>`;
      return svgOut(el, W, H, s, `${n} cities`);
    }
    const hx = 30, gx = W - 30, bw = Math.min(118, W * .26), cx = W / 2, top = 30, bot = H - 22, hy = (top + bot) / 2, ax = cx - bw / 2, bx = cx + bw / 2;
    const ys = x.d.map((_, k) => n === 1 ? hy : top + (bot - top) * k / (n - 1));
    const C = x.central || (x.has_central ? null : defaultCentral(x));
    let s = "";
    x.d.forEach((d, k) => {
      const y = ys[k];
      s += `<line x1="${hx}" y1="${hy}" x2="${ax}" y2="${y}" stroke="var(--mz-ink2)" stroke-width="1.5"/><line x1="${bx}" y1="${y}" x2="${gx}" y2="${hy}" stroke="var(--mz-ink2)" stroke-width="1.5"/>`;
      s += `<text x="${hx + (ax - hx) * .55}" y="${hy + (y - hy) * .55 - 5}" text-anchor="middle" style="fill:var(--mz-ink);font-weight:600">${nf(d)}</text>`;
      s += `<text x="${bx + (gx - bx) * .62}" y="${y + (hy - y) * .62 - 5}" text-anchor="middle" style="fill:var(--mz-ink);font-weight:600">${nf(db[k])}</text>`;
    });
    if (C && n <= 4) for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
      const lab = (X, Y, a) => `<text x="${X}" y="${Y}" text-anchor="${a}" style="fill:var(--mz-c4);font-weight:600">${nf(C[i][j])}</text>`;
      if (j === i + 1) s += `<line x1="${cx}" y1="${ys[i] + 17}" x2="${cx}" y2="${ys[j] - 17}" stroke="var(--mz-c4)" stroke-width="1.8" stroke-dasharray="5 3"/>` + lab(cx + 7, (ys[i] + ys[j]) / 2 + 4, "start");
      else { const b = 18 + 22 * (j - i - 1);
        s += `<path d="M${bx},${ys[i] + 9} C${bx + b},${ys[i] + 9} ${bx + b},${ys[j] - 9} ${bx},${ys[j] - 9}" fill="none" stroke="var(--mz-c4)" stroke-width="1.8" stroke-dasharray="5 3"/>` + lab(bx + b * .75 + 4, (ys[i] + ys[j]) / 2 + 4, "start"); }
    }
    x.d.forEach((d, k) => {
      const y = ys[k];
      s += `<rect x="${ax}" y="${y - 17}" width="${bw}" height="34" rx="5" fill="var(--mz-bg)" stroke="${CITYC(k)}" stroke-width="2.5"/>`;
      s += `<text x="${cx}" y="${y - 2}" text-anchor="middle" style="fill:var(--mz-ink);font-weight:600">City ${k + 1}</text><text x="${cx}" y="${y + 12}" text-anchor="middle">landing costs ${nf(x.c[k])}</text>`;
    });
    s += `<circle cx="${hx}" cy="${hy}" r="15" fill="var(--mz-ink)"/><text x="${hx}" y="${hy + 4}" text-anchor="middle" style="fill:var(--mz-bg);stroke:none;font-weight:600">S</text><text x="${hx}" y="${hy - 22}" text-anchor="middle">start</text>`;
    s += `<circle cx="${gx}" cy="${hy}" r="15" fill="var(--mz-ink)"/><text x="${gx}" y="${hy + 4}" text-anchor="middle" style="fill:var(--mz-bg);stroke:none;font-weight:600">G</text><text x="${gx}" y="${hy - 22}" text-anchor="middle">goal</text>`;
    svgOut(el, W, H, s, `${n} cities between the start and goal hubs`);
  };
  observe(el, draw);
}
function defaultCentral(x) { const db = x.db || x.d, m = x.d.map((d, k) => Math.max(d, db[k])); return m.map((a, i) => m.map((b, j) => i === j ? 0 : a + b + 100)); }
function centralText(x) {
  if (!x.central && x.has_central) return "";
  if (!x.central) return "Dashed: direct flights between cities. This instance uses the default table, longer than any detour through a hub.";
  const o = []; for (let i = 0; i < x.central.length; i++) for (let j = i + 1; j < x.central.length; j++) o.push(`${i + 1}–${j + 1} takes ${nf(x.central[i][j])}`);
  return o.length <= 6 ? `Dashed: direct flights between cities (${o.join(", ")}), at map distances.` : `${o.length} direct flights between cities, at map distances; too many to draw here, the map at scale shows them.`;
}
function gantt(el, planes, o = {}) {
  const draw = () => {
    const W = el.clientWidth; if (!W) return;
    const rows = planes.length, RH = 46, L = 64, R = 14, T = 14, H = rows * RH + T + 34; el.style.height = H + "px";
    const end = o.end || Math.max(...planes.flat().map(g => g.e)), px = v => L + (W - L - R) * v / end;
    let s = `<defs><pattern id="hatch${o.id}" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(45)"><rect width="6" height="6" fill="var(--mz-bg)"/><line x1="0" y1="0" x2="0" y2="6" stroke="var(--mz-warn)" stroke-width="2.2"/></pattern></defs>`;
    s += ticks(0, end, W < 500 ? 4 : 8).map(v => `<line x1="${px(v)}" x2="${px(v)}" y1="${T}" y2="${T + rows * RH}" stroke="var(--mz-rule)"/><text x="${px(v)}" y="${T + rows * RH + 16}" text-anchor="middle">${nf(v)}</text>`).join("");
    const short = c => c === "CI" ? "S" : c === "CG" ? "G" : c.slice(1);
    planes.forEach((legs, k) => {
      const y = T + k * RH + 8;
      s += `<text x="0" y="${y + 15}" style="fill:var(--mz-ink);font-weight:600">Plane ${k + 1}</text>`;
      let t = 0;
      legs.forEach(g => {
        if (g.s > t) { s += `<rect x="${px(t)}" y="${y}" width="${px(g.s) - px(t)}" height="22" fill="url(#hatch${o.id})"><title>Plane ${k + 1} waits from ${t} to ${g.s}</title></rect>`;
          if (o.waitText && o.waitText[k]) s += `<text x="${(px(t) + px(g.s)) / 2}" y="${y - 3}" text-anchor="middle" style="fill:var(--mz-warn);font-weight:600">${o.waitText[k]}</text>`; }
        const w = px(g.e) - px(g.s), hl = o.hl && g.pax === o.hl;
        const fill = g.pax ? (hl ? "var(--mz-c2)" : "var(--mz-acc)") : "var(--mz-zone)";
        s += `<rect x="${px(g.s) + .5}" y="${y}" width="${Math.max(w - 1, 1)}" height="22" rx="2" fill="${fill}" stroke="${g.pax ? "none" : "var(--mz-ink2)"}" stroke-width=".8"><title>Plane ${k + 1}: ${short(g.from)} to ${short(g.to)}, ${g.s}–${g.e}${g.pax ? `, carrying passenger ${g.pax}` : ", empty"}</title></rect>`;
        if (g.pax && w >= 24) s += `<text x="${px(g.s) + w / 2}" y="${y + 15}" text-anchor="middle" style="fill:#fff;stroke:none;font-weight:600">P${g.pax}</text>`;
        if (w >= 12) s += `<text x="${px(g.e) - 2}" y="${y + 34}" text-anchor="end" style="font-size:11px">${short(g.to)}</text>`;
        t = g.e;
      });
    });
    if (o.link) { const [a, ta, b, tb, text] = o.link, ya = T + a * RH + 30, yb = T + b * RH + 8;
      s += `<path d="M${px(ta)},${ya} C${px(ta)},${ya + 14} ${px(tb)},${yb - 14} ${px(tb)},${yb}" fill="none" stroke="var(--mz-c2)" stroke-width="2" stroke-dasharray="4 3"/>`;
      s += `<text x="${(px(ta) + px(tb)) / 2}" y="${(ya + yb) / 2 + 4}" text-anchor="middle" style="fill:var(--mz-ink);font-weight:600">${esc(text)}</text>`; }
    s += `<text x="${W - R}" y="${H - 2}" text-anchor="end">time</text>`;
    svgOut(el, W, H, s, "Plan timeline, one row per plane");
  };
  new ResizeObserver(draw).observe(el);
}
function frontChart(el, cfg) {
  const draw = () => {
    const W = el.clientWidth, H = el.clientHeight; if (!W) return;
    const L = 46, R = 16, T = 22, B = 34, all = cfg.series.flatMap(x => x.F).concat((cfg.marks || []).map(m => m.p));
    let [x0, x1] = cfg.xr || [Math.min(...all.map(p => p[1])), Math.max(...all.map(p => p[1]))], y0 = Math.min(...all.map(p => p[0])), y1 = Math.max(...all.map(p => p[0]));
    const padx = (x1 - x0) * .06, pady = (y1 - y0) * .1; x0 -= padx; x1 += padx; y0 -= pady; y1 += pady;
    const px = v => L + (W - L - R) * (v - x0) / (x1 - x0), py = v => H - B - (H - T - B) * (v - y0) / (y1 - y0);
    let s = `<defs><clipPath id="cp${cfg.id}"><rect x="${L}" y="${T}" width="${W - L - R}" height="${H - T - B}"/></clipPath></defs>`;
    s += ticks(x0, x1, W < 420 ? 4 : 6).map(v => `<line x1="${px(v)}" x2="${px(v)}" y1="${T}" y2="${H - B}" stroke="var(--mz-rule)"/><text x="${px(v)}" y="${H - B + 16}" text-anchor="middle">${nf(v)}</text>`).join("") +
      ticks(y0, y1, 4).map(v => `<line x1="${L}" x2="${W - R}" y1="${py(v)}" y2="${py(v)}" stroke="var(--mz-rule)"/><text x="${L - 6}" y="${py(v) + 4}" text-anchor="end">${nf(v)}</text>`).join("");
    s += `<text x="${W - R}" y="${H - 2}" text-anchor="end">makespan</text><text x="4" y="12">cost</text><g clip-path="url(#cp${cfg.id})">`;
    for (const se of cfg.series) {
      const q = se.F.slice().sort((a, b) => a[1] - b[1]);
      if (se.line !== false) s += `<path d="${q.map((p, k) => (k ? `H${px(p[1])}V${py(p[0])}` : `M${px(p[1])},${py(p[0])}`)).join("")}" fill="none" stroke="var(${se.col})" stroke-width="2" ${se.dash ? 'stroke-dasharray="5 4"' : ""}/>`;
      s += q.map(p => se.hollow ? `<circle cx="${px(p[1])}" cy="${py(p[0])}" r="6" fill="none" stroke="var(${se.col})" stroke-width="2"/>` : `<circle cx="${px(p[1])}" cy="${py(p[0])}" r="4" fill="var(${se.col})"/>`).join("");
    }
    s += `</g>`;
    for (const m of cfg.marks || []) {
      const X = px(m.p[1]), Y = py(m.p[0]), left = X > W * .6;
      s += `<circle cx="${X}" cy="${Y}" r="7" fill="var(--mz-bg)" stroke="var(--mz-warn)" stroke-width="2.2" stroke-dasharray="${m.solid ? "0" : "3 2"}"/>`;
      s += `<text x="${X + (left ? -12 : 12)}" y="${Y + (m.dy || 4)}" text-anchor="${left ? "end" : "start"}" style="fill:var(--mz-warn);font-weight:600">${esc(m.text)}</text>`;
    }
    svgOut(el, W, H, s, "Pareto fronts, cost against makespan");
  };
  new ResizeObserver(draw).observe(el);
}
function chips(groups, limit) {
  return groups.map((g, k) => `<div class="chiprow"><span class="pl">Plane ${String.fromCharCode(65 + k)}</span>${g.map(c => `<span class="chip" style="background:${CITYC(c - 1)}">${c}</span>`).join("")}<span class="muted small">flies ${g.reduce((a, c) => a + 2 * EX.parity.inst.d[c - 1], 0)} of ${limit}</span></div>`).join("");
}

/* ---------- the instance as a map, at scale ---------- */
const observe = (el, draw) => { if (el._ro) el._ro.disconnect(); el._ro = new ResizeObserver(draw); el._ro.observe(el); };
function fitMap(x) {
  const n = x.d.length, db = x.db || x.d, T = [];
  if (x.coords) return {P: [x.coords.S, x.coords.G, ...x.coords.cities], from: "coords", central: true};
  for (let i = 0; i < n; i++) T.push([0, i + 2, x.d[i]], [1, i + 2, db[i]]);
  let longPair = null;
  if (x.central) { for (let i = 0; i < n && !longPair; i++) for (let j = i + 1; j < n; j++) { const v = x.central[i][j], via = Math.min(x.d[i] + x.d[j], db[i] + db[j]); if (v > via) { longPair = [i, j, v, via]; break; } } }
  else if (!x.has_central && n > 1) { const C = defaultCentral(x); longPair = [0, 1, C[0][1], Math.min(x.d[0] + x.d[1], db[0] + db[1])]; }
  const useCentral = !!x.central && !longPair;
  if (useCentral) for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) T.push([i + 2, j + 2, x.central[i][j]]);
  const span = x.d.map((d, i) => [Math.abs(d - db[i]), d + db[i]]), lo = Math.max(...span.map(v => v[0])), hi = Math.min(...span.map(v => v[1]));
  const hubClash = lo > hi ? [span.findIndex(v => v[0] === lo), span.findIndex(v => v[1] === hi)] : null;
  const adjOf = () => { const adj = Array.from({length: n + 2}, () => []); for (const [a, b, t] of T) { const w = 1 / Math.max(t, 1) ** 2; adj[a].push([b, t, w]); adj[b].push([a, t, w]); } return adj; };
  const adj = adjOf();
  let seed = 7; const rnd = () => (seed = seed * 16807 % 2147483647) / 2147483647;
  const start = (D, signs) => { D = Math.max(D, 1e-3); const P = [[-D / 2, 0], [D / 2, 0]];
    x.d.forEach((d, i) => { const X = (d * d - db[i] * db[i]) / (2 * D), y = Math.sqrt(Math.max(0, d * d - (X + D / 2) ** 2)) || .1 * (i + 1); P.push([X + .01 * i, signs[i] * y]); }); return P; };
  const solve = P => { for (let it = 0; it < 600; it++) for (let a = 0; a < P.length; a++) {
      let nx = 0, ny = 0, den = 0;
      for (const [b, t, w] of adj[a]) { let dx = P[a][0] - P[b][0], dy = P[a][1] - P[b][1], len = Math.hypot(dx, dy); if (len < 1e-9) { dx = 1e-6 * (a + 1); dy = 1e-6; len = Math.hypot(dx, dy); }
        nx += w * (P[b][0] + t * dx / len); ny += w * (P[b][1] + t * dy / len); den += w; }
      if (den) P[a] = [nx / den, ny / den]; }
    let stress = 0; for (const [a, b, t] of T) stress += (Math.hypot(P[a][0] - P[b][0], P[a][1] - P[b][1]) - t) ** 2 / Math.max(t, 1) ** 2; return [stress, P]; };
  const Ds = lo <= hi ? [lo, (lo + hi) / 2, hi, 1e-3] : [lo, hi];
  const signSets = [x.d.map((_, i) => i % 2 ? -1 : 1), x.d.map(() => 1), ...[0, 1, 2].map(() => x.d.map(() => rnd() < .5 ? -1 : 1))];
  const errOf = P => { let e = 0, mt = 0; for (const [a, b, t] of T) { e = Math.max(e, Math.abs(Math.hypot(P[a][0] - P[b][0], P[a][1] - P[b][1]) - t)); mt = Math.max(mt, t); } return [e, mt]; };
  const runs = [];
  for (const D of Ds) for (const sg of signSets) { const r = solve(start(D, sg)), [e, mt] = errOf(r[1]); runs.push({stress: r[0], P: r[1], exact: e <= 1, sep: Math.hypot(r[1][0][0] - r[1][1][0], r[1][0][1] - r[1][1][1])}); }
  const P = runs.sort((u, v) => u.stress - v.stress)[0].P;
  let maxAbs = 0, worst = null, maxT = 0;
  for (const [a, b, t] of T) { const e = Math.abs(Math.hypot(P[a][0] - P[b][0], P[a][1] - P[b][1]) - t); maxT = Math.max(maxT, t); if (e > maxAbs) { maxAbs = e; worst = [a, b, t]; } }
  return {P, from: "fit", central: useCentral, longPair, maxAbs, maxT, worst, hubClash, span};
}
function mapAtScale(el, x, noteEl) {
  const fit = fitMap(x), n = x.d.length, name = a => a === 0 ? "start" : a === 1 ? "goal" : `city ${a - 1}`;
  const exact = fit.from === "coords" || fit.maxAbs <= 1;
  let note = fit.from === "coords" ? "Drawn from the instance's own coordinates; flight times are the distances, rounded." :
    fit.hubClash ? "These flight times were not drawn from positions on a map." :
    exact ? "Positions reconstructed from the flight times (this instance has no coordinates); every flight time is reproduced to within one time unit (flight times are rounded to whole units)." :
    `Not an exact map: no positions reproduce every flight time. The closest layout is shown; its largest error is ${tu(Math.round(fit.maxAbs * 10) / 10)} (${name(fit.worst[0])} to ${name(fit.worst[1])}, which takes ${nf(fit.worst[2])}).`;
  const P0 = fit.P[0], P1 = fit.P[1], same = Math.hypot(P0[0] - P1[0], P0[1] - P1[1]) <= Math.max(.5, .02 * (fit.maxT || 1));
  if (same) note += " In this layout the start and goal hubs are at the same place.";
  if (fit.longPair) { const [i, j, v, via] = fit.longPair; note += ` Direct flights between cities are left out: city ${i + 1} to ${j + 1} takes ${nf(v)}, longer than going through a hub (${nf(via)}), which no map allows.`; }
  if (noteEl) noteEl.textContent = note;
  if (fit.hubClash) {
    const db = x.db || x.d, [b, a] = fit.hubClash;
    if (el._ro) el._ro.disconnect();
    el.innerHTML = `<div class="nomap"><b>No map can have these flight times.</b>
      <p>City ${a + 1} is ${nf(x.d[a])} from the start and ${nf(db[a])} from the goal, so on any map the two hubs are at most ${nf(x.d[a] + db[a])} apart.</p>
      <p>City ${b + 1} is ${nf(x.d[b])} from the start and ${nf(db[b])} from the goal. Two distances from one point differ by at most the distance between the hubs, so they would have to be at least ${nf(Math.abs(x.d[b] - db[b]))} apart.</p>
      <p>Both cannot hold.</p></div>`;
    return;
  }
  const draw = () => {
    const W = el.clientWidth, H = el.clientHeight; if (!W) return;
    let P = fit.P.map(p => p.slice());
    const [s0, g0] = P; let ang = Math.atan2(g0[1] - s0[1], g0[0] - s0[0]);
    if (Math.hypot(g0[0] - s0[0], g0[1] - s0[1]) < 1e-6) { const cx = P.slice(2).reduce((a, p) => a + p[0], 0) / n, cy = P.slice(2).reduce((a, p) => a + p[1], 0) / n; ang = Math.atan2(cy - s0[1], cx - s0[0]) - Math.PI / 2; }
    const ca = Math.cos(-ang), sa = Math.sin(-ang);
    P = P.map(([a, b]) => [(a - s0[0]) * ca - (b - s0[1]) * sa, (a - s0[0]) * sa + (b - s0[1]) * ca]);
    const xs = P.map(p => p[0]), ys = P.map(p => p[1]), m = 30, bar = 28;
    const x0 = Math.min(...xs), x1 = Math.max(...xs), y0 = Math.min(...ys), y1 = Math.max(...ys);
    const k = Math.min((W - 2 * m) / Math.max(x1 - x0, 1e-9), (H - 2 * m - bar) / Math.max(y1 - y0, 1e-9));
    const ox = (W - (x1 - x0) * k) / 2, oy = (H - bar - (y1 - y0) * k) / 2;
    const px = p => [ox + (p[0] - x0) * k, H - bar - oy - (p[1] - y0) * k];
    let s = "";
    if (n <= 12) for (let i = 0; i < n; i++) for (const h of [0, 1]) { const [a, b] = px(P[h]), [c, e] = px(P[i + 2]); s += `<line x1="${a}" y1="${b}" x2="${c}" y2="${e}" stroke="var(--mz-rule)" stroke-width="1"/>`; }
    if (fit.central && n <= 12) for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) { const [a, b] = px(P[i + 2]), [c, e] = px(P[j + 2]); s += `<line x1="${a}" y1="${b}" x2="${c}" y2="${e}" stroke="var(--mz-c4)" stroke-width="1.2" stroke-dasharray="4 3" opacity=".7"/>`; }
    P.slice(2).forEach((p, i) => { const [a, b] = px(p); s += `<circle cx="${a}" cy="${b}" r="${n <= 12 ? 9 : 4}" fill="${n <= 6 ? CITYC(i) : "var(--mz-acc)"}" opacity="${n <= 12 ? 1 : .75}"><title>City ${i + 1}: cost ${x.c[i]}, ${x.d[i]} from the start${x.db ? ", " + x.db[i] + " to the goal" : ""}</title></circle>`;
      if (n <= 12) s += `<text x="${a}" y="${b + 4}" text-anchor="middle" style="fill:#fff;stroke:none;font-weight:600;font-size:11px">${i + 1}</text>`; });
    const hubs = same ? [[0, "S=G", "start = goal"]] : [[0, "S", "start"], [1, "G", "goal"]];
    hubs.forEach(([h, l, w]) => { const [a, b] = px(P[h]); s += `<circle cx="${a}" cy="${b}" r="${l.length > 1 ? 17 : 13}" fill="var(--mz-ink)" opacity=".92"/><text x="${a}" y="${b + 4}" text-anchor="middle" style="fill:var(--mz-bg);stroke:none;font-weight:600;font-size:${l.length > 1 ? 11 : 13}px">${l}</text><text x="${a}" y="${b - 18}" text-anchor="middle">${w}</text>`; });
    const span = Math.max(x1 - x0, y1 - y0), unit = 10 ** Math.floor(Math.log10(span / 4)), len = [1, 2, 5, 10].map(v => v * unit).filter(v => v * k <= W * .3).pop() || unit;
    s += `<line x1="${m}" y1="${H - 10}" x2="${m + len * k}" y2="${H - 10}" stroke="var(--mz-ink)" stroke-width="2"/><text x="${m + len * k + 6}" y="${H - 6}">${tu(len)}</text>`;
    svgOut(el, W, H, s, "The instance drawn at scale");
  };
  observe(el, draw);
}
function instView(el, x, noteEl, extraNote, first) {
  const wrap = document.createElement("div"); wrap.className = "seg";
  wrap.innerHTML = `<button type="button" aria-pressed="true" data-m="dia">Diagram</button><button type="button" aria-pressed="false" data-m="map">Map at scale</button>`;
  el.before(wrap);
  const base = el.style.height;
  const set = mode => { wrap.querySelectorAll("button").forEach(b => b.setAttribute("aria-pressed", b.dataset.m === mode));
    if (mode === "map") { el.style.height = "300px"; mapAtScale(el, x, noteEl); } else { el.style.height = base; instDiagram(el, x); if (noteEl) noteEl.textContent = extraNote || ""; } };
  wrap.querySelectorAll("button").forEach(b => b.onclick = () => set(b.dataset.m));
  set(first || (x.coords ? "map" : "dia"));
}

/* ---------- the four difficulties, by example ---------- */
const exSize = x => `${REG[x.id.split(".")[0]].name}: ${nf(x.d.length)} cities, ${nf(x.t)} passengers, ${nf(x.p)} planes, so ${nf(2 * x.t - x.p)} landings.`;
// The arrow of a hand-over in a Gantt chart: [plane, drop-off time, plane, pick-up time, label] of passenger 1.
function handOver(planes, label) {
  const legs = planes.flatMap((l, k) => l.filter(g => g.pax === 1).map(g => ({...g, k})));
  const on = legs.find(g => g.to[0] === "c"), off = legs.find(g => g.from[0] === "c");
  return [on.k, on.e, off.k, off.s, label(on.to.slice(1))];
}
let EX = null;
async function difficulties() {
  const v = view();
  v.innerHTML = `<p class="muted">Loading the examples…</p>`;
  try { EX = EX || await (await fetch(DATA + "examples.json")).json(); } catch { v.innerHTML = `<p class="empty">The examples could not be loaded.</p>`; return; }
  if (location.hash !== "#difficulties") return;
  const suiteLink = id => { const i = D.id.indexOf(id); return i >= 0 ? ` <a href="${ih(i)}">It is in the suite: open it.</a>` : ""; };
  // The suite's trap pair for difficulty k, of the example's family when there is one.
  const pairLink = (k, x) => {
    const ps = PAIRS.filter(q => TRAPKEY[q.trap] === k && q.trap_id), p = ps.find(q => q.family === x.id.split(".")[0]) || ps[0];
    if (!p) return "";
    const name = esc(REG[p.family].name.toLowerCase());
    return p.trap_id === x.id ? ` It is the trap instance of the suite's ${name} pair for this difficulty.` : ` <a href="${ih(idx(p.trap_id))}">The suite's ${name} pair for this difficulty.</a>`;
  };
  const block = (key, title, lead, instText, body, figs) => `<section class="ex" id="ex-${key}"><div>
      <h3>${title}</h3><p class="lead" style="font-size:16px">${lead}</p>
      <div class="fig dia" id="d-${key}"></div><p class="small muted" id="n-${key}"></p><p class="small muted">${instText}</p>
      <div class="exbody">${body}</div></div><div class="exfigs">${figs}</div></section>`;
  const E = EX, fmt = v => nf(v);
  v.innerHTML = `<h2>Four difficulties, by example</h2>
  <p class="lead">The first three examples are small instances of the suite, chosen to be easy to read; each links to the suite's trap pair for its difficulty. The fourth is Example 5.20 of the theory note. The solver recomputed every front, and every plan was checked by simulating every flight. Times and costs are in the instance's own units. S is the start hub, G the goal hub, numbers are cities. Switch to “Map at scale” to see where the cities really are.</p>
  <p class="lead" style="font-size:16px">Every instance has direct flights between cities, drawn dashed on maps of up to four cities. None of the plans below uses one, and that is not chance: on these maps a theorem shows a direct flight never improves the front (Theorem 4.4 in the symmetric families, Theorem 5.12 when both hubs rank the cities alike). In the asymmetric between-the-hubs family it can, and that is why that family is open.</p>
  ${block("ho", "Needs a hand-over", "Some best plans need a passenger to change plane on the way.",
    `${exSize(E.ho.inst)} ${centralText(E.ho.inst)}${suiteLink(E.ho.inst.id)}${pairLink("ho", E.ho.inst)}`,
    `<p>At cost 6 the best plan ends at 766. Plane 1 flies passenger 1 to city 3 and leaves them there at 107. Plane 2 delivers passenger 3, comes back from the goal, picks passenger 1 up at 659 and flies them to the goal. Each plane lands twice.</p>
     <p>A plane that carries its passengers alone lands an odd number of times (1, 3, 5…): each trip with a passenger takes it across, each empty trip brings it back. Without a hand-over the four landings split 1 + 3, and the busy plane ends at 980.</p>`,
    `<h4>Best plan at cost 6, with a hand-over: ends at 766</h4><div class="fig gantt" id="g-ho1"></div>
     <h4>Best plan at cost 6 without hand-over: ends at 980</h4><div class="fig gantt" id="g-ho2"></div>
     <h4>The whole front moves</h4><div class="fig fr" id="f-ho"></div>
     <div class="legend"><span><span class="dot" style="background:var(--mz-acc)"></span>exact front</span><span><span style="display:inline-block;width:20px;border-top:2px dashed var(--mz-ink2);vertical-align:middle;margin-right:6px"></span>best plans without hand-over</span></div>
     <p class="small muted">Three of the four front points need a hand-over. Without one, the cheapest plan ends at 1,656 instead of 1,104.</p>`)}
  ${block("parity", "Relaxation gap", "A quick lower bound on the cost is too optimistic between two front points, so only the exact program can close that gap.",
    `${exSize(E.parity.inst)} ${centralText(E.parity.inst)}${suiteLink(E.parity.inst.id)}${pairLink("parity", E.parity.inst)}`,
    `<p>Here a landing at a city of flight time d costs its plane 2d of flying. To finish within ${fmt(E.parity.limit)}, each plane may fly at most ${fmt(E.parity.limit)}.</p>
     <p>The quick bound, the <i>relaxation</i>, checks only that. It lets plane A land twice at city 4 and plane B at city 1 and three times at city 7: they fly 1,252 and 1,280, cost ${fmt(E.parity.relaxed.cost)}. Nobody can fly that. A plane that shares no city with the other cannot hand passengers over, so it lands an odd number of times; here both planes land an even number of times at cities the other never visits.</p>
     <p>The cheapest real plan within 1,280 costs ${fmt(E.parity.real.cost)}: plane B lands at city 4 instead of city 1, and passenger 1 changes plane there.</p>`,
    `<h4>What the relaxation allows: cost ${fmt(E.parity.relaxed.cost)}, not flyable</h4><div class="chips">${chips(E.parity.relaxed.groups, E.parity.limit)}</div>
     <h4>The cheapest real plan within ${fmt(E.parity.limit)}: cost ${fmt(E.parity.real.cost)}</h4><div class="fig gantt" id="g-par"></div>
     <h4>The front and the relaxation's phantom point</h4><div class="fig fr" id="f-par"></div>
     <p class="small muted">Between makespans 1,252 and 1,296 the front stays at cost ${fmt(E.parity.real.cost)}; the relaxation claims ${fmt(E.parity.relaxed.cost)} by 1,280.</p>`)}
  ${block("greedy", "Greedy misses points", "A simple scheduler finds plans fast, but not the whole front.",
    `${exSize(E.greedy.inst)} ${centralText(E.greedy.inst)}${suiteLink(E.greedy.inst.id)}${pairLink("greedy", E.greedy.inst)}`,
    `<p>The greedy deals the landings to the planes one at a time, longest flight first, each to the plane that has flown least so far. Here it finds four of the five front points.</p>
     <p>It misses cost ${fmt(E.greedy.missed[0][0])}, makespan ${fmt(E.greedy.missed[0][1])}: four landings at city 1 and ten at city 2. They fill the four planes exactly: two planes land twice at city 1 and once at city 2, the other two four times at city 2 and hand a passenger over. Dealt one at a time, longest first, these landings never fit within 144, and the greedy's best plan by 144 costs 130.</p>`,
    `<h4>Exact front and the greedy's points</h4><div class="fig fr" id="f-gr"></div>
     <div class="legend"><span><span class="dot" style="background:var(--mz-acc)"></span>exact front</span><span><span class="dot" style="background:var(--mz-bg);border:2px solid var(--mz-c3)"></span>found by the greedy</span></div>
     <h4>The missed plan: cost ${fmt(E.greedy.missed[0][0])}, ends at ${fmt(E.greedy.missed[0][1])}</h4><div class="fig gantt" id="g-gr"></div>`)}
  ${block("wait", "Waiting matters", "Sometimes a plane must wait for a passenger, and counting flying time alone gets the front wrong.",
    `A small map with the hubs 1.5 apart; both hubs rank the two cities alike. 11 passengers, 5 planes. ${centralText(E.wait.inst)} The instance of Example 5.20 of the theory note.`,
    `<p>In this plan of cost 5 every plane flies exactly 14. Planes 1 and 2 each drop three passengers at city 1, at times 2, 6 and 10, then cross with a fourth. Planes 3, 4 and 5 cross at city 2, then collect the dropped passengers at city 1 and fly them to the goal.</p>
     <p>All three collectors reach city 1 at time 5, but only two passengers are there yet. Plane 5 waits until 6, and the plan ends at 15.</p>
     <p>Counting flying time only would put a point at cost 5, makespan 14. There is none: no plan finishing by 14 costs less than 6 (Example 5.20, checked in Lean).</p>
     <p class="small muted">${waitPoolText()} So the suite has no waiting pair in v1.</p>`,
    `<h4>The plan of cost 5: every plane flies 14, it ends at 15</h4><div class="fig gantt" id="g-wa"></div>
     <h4>The front near that point</h4><div class="fig fr" id="f-wa"></div>`)}`;
  const H = id => document.getElementById(id);
  for (const k of ["ho", "parity", "greedy", "wait"]) { const el = H("d-" + k); el.style.height = (60 + EX[k].inst.d.length * 52) + "px"; instView(el, EX[k].inst, H("n-" + k), "", "dia"); }
  gantt(H("g-ho1"), E.ho.plans[0].planes, {id: 1, hl: 1, end: E.ho.plans[1].makespan, link: handOver(E.ho.plans[0].planes, c => `P1 waits at city ${c}, changes plane`)});
  gantt(H("g-ho2"), E.ho.plans[1].planes, {id: 2, end: E.ho.plans[1].makespan});
  frontChart(H("f-ho"), {id: 1, series: [{F: E.ho.nh, col: "--mz-ink2", dash: true}, {F: E.ho.front, col: "--mz-acc"}]});
  gantt(H("g-par"), E.parity.real.planes, {id: 3, end: E.parity.limit, hl: 1, link: handOver(E.parity.real.planes, c => `P1 changes plane at city ${c}`)});
  frontChart(H("f-par"), {id: 2, series: [{F: E.parity.front, col: "--mz-acc"}], marks: [{p: [E.parity.relaxed.cost, E.parity.limit], text: `relaxation: ${fmt(E.parity.relaxed.cost)} by ${fmt(E.parity.limit)}`}]});
  frontChart(H("f-gr"), {id: 3, series: [{F: E.greedy.front, col: "--mz-acc"}, {F: E.greedy.greedy, col: "--mz-c3", hollow: true, line: false}], marks: [{p: E.greedy.missed[0], text: `missed: ${fmt(E.greedy.missed[0][0])} at ${fmt(E.greedy.missed[0][1])}`, solid: true}]});
  gantt(H("g-gr"), E.greedy.plan.planes, {id: 4, hl: 1, link: handOver(E.greedy.plan.planes, c => `P1 changes plane at city ${c}`)});
  gantt(H("g-wa"), E.wait.plan.planes, {id: 5, end: 16, waitText: {4: "waits 1"}});
  frontChart(H("f-wa"), {id: 4, xr: [12, 17], series: [{F: E.wait.front.filter(p => p[1] >= 12 && p[1] <= 17), col: "--mz-acc"}], marks: [{p: E.wait.phantom, text: "flying time only: cost 5 by 14", dy: -8}]});
}

/* ---------- comparison ---------- */
async function compare() {
  const v = view();
  if (!pins.length) { v.innerHTML = `<h2>Compare instances</h2><p class="empty" style="margin-top:20px">Nothing selected yet. In <a href="#browse">Browse</a>, tick up to six instances, or use “Compare the two” on a trap pair.</p>`; return; }
  v.innerHTML = `<div class="sheet-head"><div><h2>Compare ${pins.length} instance${pins.length > 1 ? "s" : ""}</h2><p class="lead">Fronts are scaled to 0–1 on both axes so that their shapes can be compared; the small charts keep each instance's own units.</p></div>
    <div class="actions"><a class="btn" href="#browse">Add more</a><button id="clear">Clear all</button></div></div>
  <section class="box"><h3>Front shapes, overlaid</h3><div class="fig" id="ov"></div>
    <div class="legend">${pins.map((i, k) => `<span><span class="dot" style="background:var(${PINC[k]})"></span>${k + 1}. ${esc(title(i))}</span>`).join("")}</div></section>
  <div class="multi">${pins.map((i, k) => `<div class="mini" style="--pc:var(${PINC[k]})"><div class="sheet-head"><h4>${k + 1}. <a href="${ih(i)}">${esc(REG[D.family[i]].name)}</a></h4><button data-rm="${i}" aria-label="Remove">Remove</button></div><p class="id">${esc(D.id[i])}</p><div class="fig" id="m${k}"></div></div>`).join("")}</div>
  <section class="scroll"><table><thead><tr><th class="l"></th>${pins.map((i, k) => `<th class="l"><span class="dot" style="background:var(${PINC[k]})"></span>${k + 1}</th>`).join("")}</tr></thead><tbody>
    ${[["Family", i => regDot(D.family[i]) + esc(REG[D.family[i]].name)], ["Part", i => partTags(i)], ["Front", status], ["Front shape", i => esc(SHN[D.shape[i]] || "—") + (D.gapped[i] ? ", gapped" : "")], ["Cities", i => nf(D.n[i])], ["Passengers", i => nf(D.t[i])], ["Planes", i => nf(D.p[i])], ["Landings (2t − p)", i => nf(D.s[i])],
       ["Points on the front", i => nf(D.k[i])], ["Unsupported points", i => `${nf(D.unsup[i])} (${pct(D.unsup_share[i])})`], ["Cost range", i => `${nf(D.cost_min[i])}–${nf(D.cost_max[i])}`],
       ["Makespan range", i => `${nf(D.mk_min[i])}–${nf(D.mk_max[i])}`], ["Bulge κ", i => f3(D.kappa[i])], ["Knee strength", i => f3(D.knee[i])], ["Costs", i => esc(COSTS[D.assoc[i]] || "")], ["Flight times", i => esc(DUR[D.dscale[i]] || "")],
       ...TRAPS.map(([k, l]) => [l, i => detail(i, k, traps(i)[k])]), ["Solver time", i => D.sec[i] == null ? "—" : D.sec[i].toFixed(2) + " s"]]
      .map(([l, f]) => `<tr><th class="l">${l}${q(l)}</th>${pins.map(i => `<td class="l">${f(i)}</td>`).join("")}</tr>`).join("")}</tbody></table></section>`;
  document.getElementById("clear").onclick = () => { pins = []; savePins(); compare(); };
  v.querySelectorAll("[data-rm]").forEach(b => b.onclick = () => { togglePin(+b.dataset.rm); compare(); });
  const data = await Promise.all(pins.map(i => stratum(i).catch(() => null)));
  if (location.hash !== "#compare") return;
  const normd = data.map((x, k) => { if (!x) return []; const P = pairs(x.front), i = pins[k];
    const cr = (D.cost_max[i] - D.cost_min[i]) || 1, mr = (D.mk_max[i] - D.mk_min[i]) || 1;
    return P.map(p => [(p[0] - D.cost_min[i]) / cr, (p[1] - D.mk_min[i]) / mr]); });
  plotFronts(document.getElementById("ov"), normd.map((F, k) => ({F, col: PINC[k]})), null, true);
  data.forEach((x, k) => { if (x) plotFronts(document.getElementById("m" + k), [{F: pairs(x.front), cls: x.cls, col: PINC[k]}], x.nh ? pairs(x.nh) : null, false); });
}
})();
