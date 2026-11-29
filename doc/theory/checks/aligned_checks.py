"""Numerical check of the proof in doc/theory/aligned-conjecture.md (the aligned conjecture).

The construction of the working paper is run on feasible plans WITH central flights and every claim
of the paper is re-checked on each of them:

  Lemma 1.4 (normal form)  shortcuts, swaps of passengers and exchanges of futures at a city until no
                           stop both brings a passenger and takes one; every move removes a hand-off
                           and leaves a leg system on the same legs; then items (a) and (b);
  Lemma 2.1 (hub times)    (a) on every segment and (b) on every chain (named P2 and P1 in the code);
  Lemmas 3.1, 3.2          first and last hand-offs, the arrows, the full paths, t <= #A + Lambda;
  Lemma 4.1 (re-pairing)   on every full path, (R) (if dbar(u) <= dbar(v)) or (F) (if d(v) <= d(u)):
                           a pairing of its hub departures with its hub arrivals, every pair flown,
                           the link's inequality (L);
  Lemma 5.1 (payment)      a landing of the plan in the right city for every pair, all distinct;
  Section 6                the planes and loops of pairs, the scheduled configuration S, its validity,
                           c(S) <= C, M_tmpl(S) <= M, and the shrinking to 2t - p landings.

The template of S (Lemma 5.5 of the note) is then simulated by flowplan.simulate, which shares no code
with this file: it must be a plan of cost c(S) and makespan M_tmpl(S). With positive hub durations the
pairs are also flown as a plan without central flights (Corollary 7.4) and simulated.

The inputs are leg systems (Definition 1.1 of the paper): feasible plans, and plans whose succession
was scrambled (`scramble`), which have zero-time loops when durations vanish.

Locations: 0 = C_I, 1..n central, n+1 = C_G (as in flowplan.py). The central table is directed and has
a diagonal (the Lean network has flights i -> i).

usage: python3 aligned_checks.py random <trials> <seed> [atri|hub|tight] [zero probability] [big]
           random feasible plans (many relays and hand-offs; 30% with chains found by search, which
           may hand a passenger backwards at one instant; some with a scrambled succession) on
           random aligned instances; the central table satisfies (AΔ) (atri, tight = shortest
           flights) or only its hub triangles (hub, directed); `big` draws up to 6 planes and 14
           passengers
       python3 aligned_checks.py flow <trials> <seed>
           plans drawn from the flow model of flowplan.py with random arc weights (needs highspy)
       python3 aligned_checks.py tiny <leg sets> <seed> [max legs] [cap per leg set]
           small sets of legs (routes and zero-time closed walks) on tiny aligned instances, with
           EVERY succession and EVERY family of at least p disjoint chains on them (a random sample
           of `cap` leg systems when there are more)
       python3 aligned_checks.py ablate <trials> <seed>
           the same random plans with one ingredient removed at a time (no normal form; identity
           pairing; R forced), to see that each one is needed
       python3 aligned_checks.py crossed <trials> <seed>
           control: instances with a crossed pair, where the construction must stop on some plan
       python3 aligned_checks.py ex510
           control: the plan of Example 5.10
"""
import random
import sys
from collections import Counter


class Fail(Exception):
    pass


class Crossed(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


# --- instances -----------------------------------------------------------------------------------


class Inst:
    def __init__(self, d, db, c, D):
        self.n, self.d, self.db, self.c, self.D = len(d), list(d), list(db), list(c), [list(r) for r in D]
        self.G = self.n + 1

    def city(self, a):
        return 1 <= a <= self.n

    def dur(self, a, b):
        n, G = self.n, self.G
        if a == 0 and 1 <= b <= n:
            return self.d[b - 1]
        if b == 0 and 1 <= a <= n:
            return self.d[a - 1]
        if a == G and 1 <= b <= n:
            return self.db[b - 1]
        if b == G and 1 <= a <= n:
            return self.db[a - 1]
        if 1 <= a <= n and 1 <= b <= n:
            return self.D[a - 1][b - 1]
        return None

    def __repr__(self):
        return f"Inst(d={self.d}, db={self.db}, c={self.c}, D={self.D})"


def crossed_pairs(inst):
    r = range(inst.n)
    return [(x, y) for x in r for y in r if inst.d[x] < inst.d[y] and inst.db[y] < inst.db[x]]


def hub_triangles(inst):
    """(AΔ) on the triangles through a hub, the only ones the proof uses."""
    d, db, D, r = inst.d, inst.db, inst.D, range(inst.n)
    return all(d[j] <= d[i] + D[i][j] and d[i] <= D[i][j] + d[j] and db[j] <= db[i] + D[i][j]
               and db[i] <= D[i][j] + db[j] for i in r for j in r if i != j)


def atri(inst):
    """(AΔ): dur(a, b) <= dur(a, x) + dur(x, b) for a != b, on the flights that exist."""
    d, db, D, r = inst.d, inst.db, inst.D, range(inst.n)
    return hub_triangles(inst) and all(
        D[i][j] <= d[i] + d[j] and D[i][j] <= db[i] + db[j] and all(D[i][j] <= D[i][k] + D[k][j] for k in r)
        for i in r for j in r if i != j)


def gen_instance(rng, mode="atri", zero=0.0, nmax=4, dmax=8, family="aligned"):
    """A random instance; `family` aligned (d and dbar sorted alike, ties allowed) or crossed."""
    while True:
        n = rng.randint(1, nmax) if family == "aligned" else rng.randint(2, nmax)

        def one():
            return 0 if rng.random() < zero else rng.randint(1, dmax)

        d = sorted(one() for _ in range(n))
        db = sorted((one() for _ in range(n)), reverse=(family == "crossed"))
        perm = list(range(n))
        rng.shuffle(perm)
        d, db = [d[i] for i in perm], [db[i] for i in perm]
        c = [rng.randint(0, 9) for _ in range(n)]
        lo0 = 0 if zero > 0 else 1
        D = [[0] * n for _ in range(n)]
        ok = True
        for i in range(n):
            D[i][i] = rng.randint(lo0, 3)  # the flight i -> i is free of (AΔ)
            for j in range(i + 1, n):
                lo = max(lo0, abs(d[i] - d[j]), abs(db[i] - db[j]))
                hi = min(d[i] + d[j], db[i] + db[j])
                if mode == "hub":  # only the hub triangles: directed, as long as one likes
                    D[i][j], D[j][i] = lo + rng.choice((0, 0, 1, 2, 5)), lo + rng.choice((0, 0, 1, 2, 5))
                    continue
                if lo > hi:
                    ok = False
                    break
                D[i][j] = D[j][i] = lo if mode == "tight" or rng.random() < 0.5 else rng.randint(lo, hi)
            if not ok:
                break
        if not ok:
            continue
        if mode != "hub":
            for k in range(n):
                for i in range(n):
                    for j in range(n):
                        if len({i, j, k}) == 3 and D[i][k] + D[k][j] < D[i][j]:
                            D[i][j] = D[i][k] + D[k][j]
        inst = Inst(d, db, c, D)
        if not hub_triangles(inst) or (mode != "hub" and not atri(inst)):
            continue
        if (family == "aligned") != (not crossed_pairs(inst)):
            continue
        return inst


# --- leg systems: legs, a succession (routes and zero-time loops) and the passengers' chains ----------


class LS:
    def __init__(self, legs, succ, pred, chains):
        self.legs, self.succ, self.pred, self.chains = legs, succ, pred, chains

    def copy(self):
        return LS(list(self.legs), list(self.succ), list(self.pred), [list(c) for c in self.chains])


def from_routes(routes, journeys):
    """A leg system from flowplan's routes [(a, b, depart, arrive)] and journeys [(plane, index)]."""
    legs, succ, pred, ident = [], [], [], {}
    for q, r in enumerate(routes):
        prev = None
        for j, leg in enumerate(r):
            ident[(q, j)] = len(legs)
            legs.append(tuple(leg))
            succ.append(None)
            pred.append(prev)
            if prev is not None:
                succ[prev] = len(legs) - 1
            prev = len(legs) - 1
    return LS(legs, succ, pred, [[ident[x] for x in j] for j in journeys])


def check_ls(inst, ls, p, t):
    """Feasibility of a leg system: flights, the succession, the chains (Definition 1.2, Lemma 3.2)."""
    G = inst.G
    starts = ends = 0
    for i, (a, b, e, f) in enumerate(ls.legs):
        dd = inst.dur(a, b)
        need(dd is not None and e >= 0 and f == e + dd, "leg is not a flight")
        s, q = ls.succ[i], ls.pred[i]
        if s is None:
            need(b == G, "a route ends outside C_G")
            ends += 1
        else:
            need(ls.pred[s] == i and ls.legs[s][0] == b and f <= ls.legs[s][2], "succession")
        if q is None:
            need(a == 0, "a route starts outside C_I")
            starts += 1
        else:
            need(ls.succ[q] == i, "succession (pred)")
    need(starts == p and ends == p, "number of routes")
    need(len(ls.chains) == t, "number of chains")
    seen = set()
    for ch in ls.chains:
        need(ch and ls.legs[ch[0]][0] == 0 and ls.legs[ch[-1]][1] == G, "chain ends")
        for l in ch:
            need(l not in seen, "capacity")
            seen.add(l)
        for x, y in zip(ch, ch[1:]):
            need(inst.city(ls.legs[x][1]) and ls.legs[x][1] == ls.legs[y][0] and ls.legs[x][3] <= ls.legs[y][2],
                 "chain not contiguous")


def cost_makespan(inst, ls):
    return (sum(inst.c[b - 1] for (a, b, e, f) in ls.legs if inst.city(b)), max(f for (a, b, e, f) in ls.legs))


def handoffs(ls, ch):
    """The hand-offs of a chain: (bringer landing, taker landing, city), in the order of the chain."""
    return [(ch[q - 1], ls.pred[ch[q]], ls.legs[ch[q - 1]][1]) for q in range(1, len(ch))
            if ls.succ[ch[q - 1]] != ch[q]]


def handoff_count(ls):
    return sum(len(handoffs(ls, ch)) for ch in ls.chains)


def mixed_stop(inst, ls):
    """A stop that both brings a passenger and takes one (a violation of N2), or None."""
    where = {l: (pi, q) for pi, ch in enumerate(ls.chains) for q, l in enumerate(ch)}
    for lam, (a, b, e, f) in enumerate(ls.legs):
        if not inst.city(b):
            continue
        mu = ls.succ[lam]
        if lam not in where or mu not in where:
            continue
        p1, q1 = where[lam]
        p2, q2 = where[mu]
        nu, bb = ls.chains[p1][q1 + 1], ls.chains[p2][q2 - 1]
        if nu != mu and bb != lam:
            return lam, mu, p1, q1, p2, q2, nu, bb
    return None


def normalize(inst, ls, p, t, stats=None):
    """Lemma 1.4: shortcut, swap or exchange until no stop both brings and takes. Each move removes a
    hand-off and leaves a leg system (re-checked after every move)."""
    while True:
        m = mixed_stop(inst, ls)
        if m is None:
            return ls
        lam, mu, p1, q1, p2, q2, nu, bb = m
        before = handoff_count(ls)
        if p1 == p2:  # the same passenger: its chain passes the city twice
            ch = ls.chains[p1]
            ls.chains[p1] = ch[:q1 + 1] + ch[q2:] if q1 < q2 else ch[:q2] + ch[q1 + 1:]
            kind = "shortcut"
        elif ls.legs[bb][3] <= ls.legs[nu][2]:  # the taken passenger arrives before the brought one leaves
            c1, c2 = ls.chains[p1], ls.chains[p2]
            ls.chains[p1], ls.chains[p2] = c1[:q1 + 1] + c2[q2:], c2[:q2] + c1[q1 + 1:]
            kind = "swap"
        else:  # both planes are in the city when the brought passenger leaves: exchange their futures
            tp = ls.pred[nu]
            ls.succ[lam], ls.pred[nu] = nu, lam
            ls.succ[tp], ls.pred[mu] = mu, tp
            kind = "exchange"
        need(handoff_count(ls) < before, f"a {kind} did not remove a hand-off")
        check_ls(inst, ls, p, t)
        if stats is not None:
            stats[kind] += 1


def check_normal(inst, ls):
    """Lemma 1.4 (a) and (b) on a normal leg system."""
    in_chain = {l for ch in ls.chains for l in ch}
    hs = [h for ch in ls.chains for h in handoffs(ls, ch)]
    bring, take = [b for b, _, _ in hs], [tk for _, tk, _ in hs]
    need(len(set(bring) | set(take)) == 2 * len(hs), "Lemma 1.4(b): the stops of the hand-offs are not distinct")
    need(all(ls.legs[b][1] == x and ls.legs[tk][1] == x and inst.city(x) for b, tk, x in hs), "hand-off stops off their city")
    need(not (set(take) & in_chain), "Lemma 1.4(a): a stop whose landing lies in a chain takes")
    need(all(ls.succ[b] not in in_chain for b in bring), "Lemma 1.4(a): a stop whose second leg lies in a chain brings")


def scramble(rng, ls, k):
    """Exchange the successors of two legs that arrive in one location, when the times allow, k times:
    another leg system on the same legs, with zero-time loops when durations vanish."""
    for _ in range(k):
        a1 = rng.randrange(len(ls.legs))
        s1 = ls.succ[a1]
        if s1 is None:
            continue
        cand = [a2 for a2 in range(len(ls.legs)) if a2 != a1 and ls.legs[a2][1] == ls.legs[a1][1]
                and ls.succ[a2] is not None and ls.legs[a1][3] <= ls.legs[ls.succ[a2]][2]
                and ls.legs[a2][3] <= ls.legs[s1][2]]
        if cand:
            a2 = rng.choice(cand)
            s2 = ls.succ[a2]
            ls.succ[a1], ls.succ[a2], ls.pred[s2], ls.pred[s1] = s2, s1, a1, a2
    return ls


def orbits(ls):
    """The routes (from the legs without predecessor) and the loops of the succession."""
    routes, loops, seen = [], [], set()
    for l in range(len(ls.legs)):
        if ls.pred[l] is None:
            r, x = [], l
            while x is not None:
                r.append(x)
                seen.add(x)
                x = ls.succ[x]
            routes.append(r)
    for l in range(len(ls.legs)):
        if l not in seen:
            cyc, x = [], l
            while x not in seen:
                cyc.append(x)
                seen.add(x)
                x = ls.succ[x]
            need(x == l, "the succession is not a permutation")
            loops.append(cyc)
    return routes, loops


def segments(inst, ls):
    """The routes and the loops cut after every hub arrival; loops without a hub have no segment."""
    routes, loops = orbits(ls)
    segs, hubless = [], 0
    for kind, orbit in [("r", r) for r in routes] + [("l", c) for c in loops]:
        if kind == "l":
            need(len({ls.legs[l][2] for l in orbit} | {ls.legs[l][3] for l in orbit}) == 1, "a loop is not instantaneous")
            idx = [i for i, l in enumerate(orbit) if not inst.city(ls.legs[l][1])]
            if not idx:
                hubless += 1
                continue
            orbit = orbit[idx[-1] + 1:] + orbit[:idx[-1] + 1]
        cur = []
        for l in orbit:
            cur.append(l)
            if not inst.city(ls.legs[l][1]):
                segs.append(cur)
                cur = []
        need(not cur, "an orbit does not end in a hub")
    return segs, len(loops), hubless


# --- the construction ----------------------------------------------------------------------------


def construct(inst, ls, p, t, rng, stats, pairing="RF"):
    """Steps 2-4 on a leg system in normal form. Returns the scheduled configuration and the simple plan."""
    d, db, G, legs = inst.d, inst.db, inst.G, ls.legs
    C, M = cost_makespan(inst, ls)
    segs, nloops, hubless = segments(inst, ls)
    stats["loops of legs after the normal form"] += nloops
    stats["of which without a hub"] += hubless
    seg_of = {l: si for si, sg in enumerate(segs) for l in sg}

    def typ(si):
        return legs[segs[si][0]][0], legs[segs[si][-1]][1]

    def sigma(l):
        return legs[l][2]

    def phi(l):
        return legs[l][3]

    # (P2): a segment lasts at least the two hub flights of each of its cities
    for si, sg in enumerate(segs):
        h, h2 = typ(si)
        for l in sg[:-1]:
            x = legs[l][1]
            need(inst.dur(h, x) + inst.dur(x, h2) <= phi(sg[-1]) - sigma(sg[0]), "(P2) fails")
    # (P1): a passenger's hub times leave room for a crossing at each city of its chain
    for ch in ls.chains:
        for l in ch[:-1]:
            x = legs[l][1]
            need(sigma(ch[0]) + d[x - 1] + db[x - 1] <= phi(ch[-1]), "(P1) fails")

    out_arrow, in_arrow = {}, {}
    for pi, ch in enumerate(ls.chains):
        sa, sb = seg_of[ch[0]], seg_of[ch[-1]]
        need(segs[sa][0] == ch[0] and segs[sb][-1] == ch[-1] and sa not in out_arrow and sb not in in_arrow, "arrows")
        out_arrow[sa], in_arrow[sb] = pi, pi

    # Lemma 3.1 for every passenger whose two segments differ
    for pi, ch in enumerate(ls.chains):
        hs = handoffs(ls, ch)
        if seg_of[ch[0]] != seg_of[ch[-1]]:
            need(hs and seg_of.get(hs[0][0]) == seg_of[ch[0]] and seg_of.get(hs[-1][1]) == seg_of[ch[-1]], "Lemma 3.1 fails")
            need(hs[0][0] != segs[seg_of[ch[0]]][-1] and hs[-1][1] != segs[seg_of[ch[-1]]][-1], "Lemma 3.1: not a stop")

    pairs, used, links, in_path = {}, {}, [], set()

    def add(start, end, city, pay, role, link=None):
        need(start not in pairs, "a departure is paired twice")
        hs, he = legs[start][0], legs[end][1]
        need({"drop": (0, 0), "pick": (G, G)}.get(role, None) in (None, (hs, he)) and (role != "cross" or hs != he),
             "role against the hubs")
        need(inst.dur(hs, city) + inst.dur(city, he) <= phi(end) - sigma(start), f"{role} pair cannot be flown")
        need(pay not in used, "a landing pays twice")
        need(legs[pay][1] == city, "a landing pays for another city")
        used[pay] = role
        pairs[start] = dict(start=start, end=end, city=city, role=role, link=link, pay=pay)

    for s0 in range(len(segs)):
        if typ(s0) != (0, 0) or s0 not in out_arrow:
            continue
        path, pax, cur = [s0], [], s0
        while cur in out_arrow:
            pax.append(out_arrow[cur])
            cur = seg_of[ls.chains[pax[-1]][-1]]
            path.append(cur)
        if typ(cur) != (G, G):
            continue
        m = len(path) - 2
        need(all(typ(x) == (0, G) for x in path[1:-1]), "interior of a path")
        h0, hm = handoffs(ls, ls.chains[pax[0]]), handoffs(ls, ls.chains[pax[-1]])
        need(h0 and hm, "a link passenger without hand-off")
        (b1, t1, u0), (bl, tl, v) = h0[0], hm[-1]
        need(seg_of.get(b1) == path[0] and seg_of.get(tl) == path[-1], "hand-off landings outside the end segments")
        S, E = [segs[x][0] for x in path], [segs[x][-1] for x in path]
        okR, okF = db[u0 - 1] <= db[v - 1], d[v - 1] <= d[u0 - 1]
        if pairing == "RF":
            if not (okR or okF):
                raise Crossed(f"cities {u0} and {v} are crossed")
            mode = rng.choice("RF") if okR and okF else ("R" if okR else "F")
        else:
            mode = pairing
        stats["full paths"] += 1
        stats[f"paths with m = {min(m, 3)}{'+' if m >= 3 else ''}"] += 1
        lid = len(links)
        if mode == "R":
            top = max(phi(E[i]) for i in range(1, m + 2))
            jp = rng.choice([i for i in range(1, m + 2) if phi(E[i]) == top])
            add(S[0], E[0], u0, b1, "drop", lid)
            add(S[m + 1], E[jp], u0, t1, "pick", lid)
            for i in range(1, m + 1):
                add(S[i], E[i] if i < jp else E[i + 1], legs[S[i]][1], S[i], "cross")
            links.append((S[0], S[m + 1], u0))
            stats["R"] += 1
            stats["re-paired paths"] += jp != m + 1
        elif mode == "F":
            low = min(sigma(S[i]) for i in range(m + 1))
            j = rng.choice([i for i in range(m + 1) if sigma(S[i]) == low])
            add(S[j], E[0], v, bl, "drop", lid)
            add(S[m + 1], E[m + 1], v, tl, "pick", lid)
            for k in range(1, m + 1):
                add(S[k - 1] if k <= j else S[k], E[k], legs[E[k]][0], segs[path[k]][-2], "cross")
            links.append((S[j], S[m + 1], v))
            stats["F"] += 1
            stats["re-paired paths"] += j != 0
        else:  # "I": the identity pairing at the nearer city, for the ablation
            w, pay = (u0, (b1, t1)) if okR else (v, (bl, tl))
            add(S[0], E[0], w, pay[0], "drop", lid)
            add(S[m + 1], E[m + 1], w, pay[1], "pick", lid)
            for i in range(1, m + 1):
                free = [l for l in segs[path[i]][:-1] if l not in used and l not in pay]
                need(free, "no free landing on a path segment")
                add(S[i], E[i], legs[free[0]][1], free[0], "cross")
            links.append((S[0], S[m + 1], w))
        in_path.update(path)
        # the link's chain: the drop-off reaches the city before the pick-up has to leave it
        sB, sP, w = links[-1]
        need(sigma(sB) + d[w - 1] + db[w - 1] <= phi(pairs[sP]["end"]), "the link is late")

    for si, sg in enumerate(segs):
        if si in in_path:
            continue
        h, h2 = typ(si)
        if h != h2:
            free = [l for l in sg[:-1] if l not in used]
            need(free, "a crossing segment has no free landing")
            l = rng.choice(free)
            add(sg[0], sg[-1], legs[l][1], l, "cross")
        else:
            pairs[sg[0]] = dict(start=sg[0], end=sg[-1], city=None, role="none", link=None, pay=None)
    need(len(pairs) == len(segs) and len({pr["end"] for pr in pairs.values()}) == len(segs), "not a pairing")
    need(t <= sum(typ(si) == (0, G) for si in range(len(segs))) + len(links), "Lemma 3.2: t > #A + Lambda")

    # the planes' sequences of pairs, by the succession at the hubs; the rest are zero-time loops
    routes, visited = [], set()
    for l in range(len(legs)):
        if ls.pred[l] is None:
            seq, s, clock = [], l, 0
            while s is not None:
                pr = pairs[s]
                need(clock <= sigma(s) <= phi(pr["end"]), "pairs out of order on a route")
                clock = phi(pr["end"])
                visited.add(s)
                seq.append(pr)
                s = ls.succ[pr["end"]]
            need(legs[seq[-1]["end"]][1] == G, "a route of pairs ends outside C_G")
            routes.append(seq)
    need(len(routes) == p, "number of routes of pairs")
    loop_pairs = [pr for s, pr in pairs.items() if s not in visited]
    for s in list(pairs):
        if s not in visited:
            x, times = s, set()
            while x not in visited:
                visited.add(x)
                times |= {sigma(x), phi(pairs[x]["end"])}
                x = ls.succ[pairs[x]["end"]]
            need(x == s and len(times) == 1, "a cycle of pairs is not an instantaneous loop")
            stats["output loops"] += 1

    # Step 4: the scheduled configuration (loops go to plane 0: drop-offs first, the rest last)
    Dr, Pk, Cr = [[] for _ in range(p)], [[] for _ in range(p)], [[] for _ in range(p)]
    for pr in loop_pairs:
        if pr["role"] == "drop":
            need(d[pr["city"] - 1] == 0, "a loop drop-off weighs")
            Dr[0].append((pr["city"], pr["link"]))
    for k, seq in enumerate(routes):
        need(sum(pr["role"] == "cross" for pr in seq) % 2 == 1, "even number of crossings")
        for pr in seq:
            if pr["role"] == "drop":
                Dr[k].append((pr["city"], pr["link"]))
            elif pr["role"] == "pick":
                Pk[k].append((pr["city"], pr["link"]))
            elif pr["role"] == "cross":
                Cr[k].append(pr["city"])
    for pr in loop_pairs:
        if pr["role"] == "pick":
            need(db[pr["city"] - 1] == 0, "a loop pick-up weighs")
            Pk[0].append((pr["city"], pr["link"]))
        elif pr["role"] == "cross":
            need(d[pr["city"] - 1] + db[pr["city"] - 1] == 0, "a loop crossing weighs")
            Cr[0].append(pr["city"])
    need(sum(pr["role"] == "cross" and legs[pr["start"]][0] == 0 for pr in loop_pairs)
         == sum(pr["role"] == "cross" and legs[pr["start"]][0] == G for pr in loop_pairs), "a loop is not balanced")
    S = (Dr, Pk, Cr)
    check_sched(inst, S, p)
    need(tmpl(inst, S) <= M, f"M_tmpl = {tmpl(inst, S)} > M = {M}")
    need(sched_cost(inst, S) <= C, "c(S) > C")
    need(Counter(legs[l][1] for l in used) == Counter(sched_cities(S)), "the payments are not the landings of S")
    passengers = len(links) + sum((len(x) + 1) // 2 for x in Cr)
    need(passengers >= t, f"only {passengers} passengers for t = {t}")
    S2 = shrink(S, p, t, rng)
    check_sched(inst, S2, p)
    need(len(sched_cities(S2)) == 2 * t - p, "|S| is not 2t - p")
    need(tmpl(inst, S2) <= M and sched_cost(inst, S2) <= C, "shrinking raised a bound")
    stats["links"] += len(links)
    return S2, routes, loop_pairs, pairs, links


def sched_cities(S):
    Dr, Pk, Cr = S
    return [x for k in range(len(Dr)) for x in [y for y, _ in Dr[k]] + [y for y, _ in Pk[k]] + Cr[k]]


def sched_cost(inst, S):
    return sum(inst.c[x - 1] for x in sched_cities(S))


def check_sched(inst, S, p):
    """Validity (Definition 5.2): odd crossings, mate injective onto drop-offs of the same city, equal numbers."""
    Dr, Pk, Cr = S
    need(all(len(Cr[k]) % 2 == 1 for k in range(p)), "even number of crossings on a plane")
    drops = Counter((x, l) for k in range(p) for x, l in Dr[k])
    picks = Counter((x, l) for k in range(p) for x, l in Pk[k])
    need(drops == picks and all(v == 1 for v in drops.values()), "mate is not a bijection between slots of one city")
    need(len({l for _, l in drops}) == len(drops), "a link is used twice")


def tmpl(inst, S):
    """The template value M_tmpl(S) of Definition 5.2."""
    d, db = inst.d, inst.db
    Dr, Pk, Cr = S
    p = len(Dr)
    best, pre, suf = 0, {}, {}
    for k in range(p):
        lam = (2 * sum(d[x - 1] for x, _ in Dr[k]) + 2 * sum(db[x - 1] for x, _ in Pk[k])
               + sum(d[x - 1] + db[x - 1] for x in Cr[k]))
        best = max(best, lam)
        acc = 0
        for x, l in Dr[k]:
            pre[l] = (acc, x)
            acc += 2 * d[x - 1]
        acc = 0
        for x, l in reversed(Pk[k]):
            suf[l] = acc
            acc += 2 * db[x - 1]
    for l, (a, x) in pre.items():
        best = max(best, a + d[x - 1] + db[x - 1] + suf[l])
    return best


def shrink(S, p, t, rng):
    """Step 6: drop links, then pairs of crossings, down to t passengers."""
    Dr, Pk, Cr = [list(x) for x in S[0]], [list(x) for x in S[1]], [list(x) for x in S[2]]
    ids = sorted({l for k in range(p) for _, l in Dr[k]})
    excess = len(ids) + sum((len(x) + 1) // 2 for x in Cr) - t
    drop = set(rng.sample(ids, min(excess, len(ids))))
    excess -= len(drop)
    if excess > 0:
        drop = set(ids)
    Dr = [[s for s in x if s[1] not in drop] for x in Dr]
    Pk = [[s for s in x if s[1] not in drop] for x in Pk]
    while excess > 0:
        k = rng.choice([k for k in range(p) if len(Cr[k]) >= 3])
        rng.shuffle(Cr[k])
        Cr[k] = Cr[k][2:]
        excess -= 1
    return Dr, Pk, Cr


def template_plan(inst, S):
    """The template of S (Lemma 5.5) as routes and journeys for flowplan.simulate."""
    d, db, G = inst.d, inst.db, inst.G
    Dr, Pk, Cr = S
    p = len(Dr)
    routes, journeys, clock, drop_at, drop_leg = [[] for _ in range(p)], [], [0] * p, {}, {}
    for k in range(p):
        T = 0
        for x, l in Dr[k]:
            drop_leg[l], drop_at[l] = (k, len(routes[k])), T + d[x - 1]
            routes[k] += [(0, x, T, T + d[x - 1]), (x, 0, T + d[x - 1], T + 2 * d[x - 1])]
            T += 2 * d[x - 1]
        for i, x in enumerate(Cr[k]):
            if i % 2 == 0:
                journeys.append([(k, len(routes[k])), (k, len(routes[k]) + 1)])
                routes[k] += [(0, x, T, T + d[x - 1]), (x, G, T + d[x - 1], T + d[x - 1] + db[x - 1])]
            else:
                routes[k] += [(G, x, T, T + db[x - 1]), (x, 0, T + db[x - 1], T + db[x - 1] + d[x - 1])]
            T += d[x - 1] + db[x - 1]
        clock[k] = T
    for k in range(p):
        T = clock[k]
        for y, l in Pk[k]:
            e = max(T + db[y - 1], drop_at[l])
            journeys.append([drop_leg[l], (k, len(routes[k]) + 1)])
            routes[k] += [(G, y, T, T + db[y - 1]), (y, G, e, e + db[y - 1])]
            T = e + db[y - 1]
    return routes, journeys


def simple_plan(inst, routes, pairs, links, t):
    """The pairs flown as a plan without central flights (routes only), for flowplan.simulate."""
    out, pos = [], {}
    for k, seq in enumerate(routes):
        r = []
        for pr in seq:
            if pr["role"] == "none":
                continue
            (hs, _, s, _), (_, he, _, f) = pr["legs"]
            w = pr["city"]
            pos[pr["start"]] = (k, len(r))
            r += [(hs, w, s, s + inst.dur(hs, w)), (w, he, f - inst.dur(w, he), f)]
        out.append(r)
    journeys = []
    for sB, sP, w in links:
        (k, i), (k2, i2) = pos[sB], pos[sP]
        journeys.append([(k, i), (k2, i2 + 1)])
    for s, pr in pairs.items():
        if pr["role"] == "cross" and pr["legs"][0][0] == 0 and s in pos:
            k, i = pos[s]
            journeys.append([(k, i), (k, i + 1)])
    return out, journeys[:t]


def run(inst, ls, p, t, rng, stats, pairing="RF", do_normalize=True, simulate=None):
    """The whole proof on one plan. Raises Fail if a claim of the proof is false on it."""
    check_ls(inst, ls, p, t)
    C, M = cost_makespan(inst, ls)
    central = sum(inst.city(a) and inst.city(b) for (a, b, e, f) in ls.legs)
    stats["plans"] += 1
    stats["plans with central legs"] += central > 0
    stats["central legs"] += central
    stats["hand-offs before"] += handoff_count(ls)
    stats["loops of legs in the input"] += len(orbits(ls)[1])
    ls = ls.copy()
    if do_normalize:
        legs = list(ls.legs)
        normalize(inst, ls, p, t, stats)
        need(ls.legs == legs, "the normal form changed the legs")
        need(mixed_stop(inst, ls) is None, "the leg system is not normal")
        check_normal(inst, ls)
    stats["hand-offs after"] += handoff_count(ls)
    S, routes, loop_pairs, pairs, links = construct(inst, ls, p, t, rng, stats, pairing)
    if simulate is not None:
        zero = [[0] * inst.n for _ in range(inst.n)]
        r3, j3 = template_plan(inst, S)
        need(simulate(inst.d, inst.db, inst.c, zero, t, p, r3, j3) == (sched_cost(inst, S), tmpl(inst, S)),
             "the template is not a plan of cost c(S) and makespan M_tmpl(S)")
        stats["templates simulated"] += 1
    if min(inst.d + inst.db) > 0:  # Corollary 7.4: positive hub durations
        need(not loop_pairs, "a loop of pairs although every hub duration is positive")
    if simulate is not None and min(inst.d + inst.db) > 0:
        for pr in pairs.values():
            pr["legs"] = (ls.legs[pr["start"]], ls.legs[pr["end"]])
        r2, j2 = simple_plan(inst, routes, pairs, links, t)
        c2, m2 = simulate(inst.d, inst.db, inst.c, zero, t, p, r2, j2)
        need(c2 <= C and m2 <= M, "the simple plan is not below the plan")
        stats["simple plans simulated"] += 1
    return S


# --- random feasible plans -------------------------------------------------------------------------


def gen_plan(rng, inst, p, t, steps):
    """A random feasible plan: planes wander (central flights, waits), passengers board whatever leaves."""
    n, G = inst.n, inst.G
    legs, succ, pred = [], [], []
    ploc, ptime, plast = [0] * p, [0] * p, [None] * p
    xloc, xtime, chains, done = [0] * t, [0] * t, [[] for _ in range(t)], [False] * t

    def fly(k, y, pax=None, wait=0):
        x = ploc[k]
        dep = ptime[k] + wait
        if pax is not None:
            dep = max(dep, xtime[pax])
        arr = dep + inst.dur(x, y)
        lid = len(legs)
        legs.append((x, y, dep, arr))
        succ.append(None)
        pred.append(plast[k])
        if plast[k] is not None:
            succ[plast[k]] = lid
        plast[k], ploc[k], ptime[k] = lid, y, arr
        if pax is not None:
            chains[pax].append(lid)
            xloc[pax], xtime[pax] = y, arr
            done[pax] = y == G

    for _ in range(steps):
        k = rng.randrange(p)
        x = ploc[k]
        if x in (0, G):
            y = rng.randint(1, n)
        else:
            r = rng.random()
            y = 0 if r < 0.25 else G if r < 0.5 else rng.randint(1, n)
        cand = [q for q in range(t) if not done[q] and xloc[q] == x] if x != G else []
        pax = rng.choice(cand) if cand and y != 0 and rng.random() < 0.8 else None
        fly(k, y, pax, 0 if rng.random() < 0.7 else rng.randint(1, 3))
    order = list(range(t))
    rng.shuffle(order)
    for q in order:
        while not done[q]:
            x, k = xloc[q], rng.randrange(p)
            if ploc[k] != x:
                if x == 0:
                    if ploc[k] == G:
                        fly(k, rng.randint(1, n))
                    fly(k, 0)
                else:
                    fly(k, x)
            fly(k, rng.randint(1, n) if x == 0 else G, q)
    for k in range(p):
        if ploc[k] == 0:
            fly(k, rng.randint(1, n))
        if ploc[k] != G:
            fly(k, G)
    return LS(legs, succ, pred, chains)


def gen_plan2(rng, inst, p):
    """Random routes first, then chains found by search among the legs: any order of legs that the
    times allow, so with zero durations a passenger may be handed backwards along a route."""
    n, G = inst.n, inst.G
    legs, succ, pred = [], [], []
    for k in range(p):
        x, T, last, steps = 0, 0, None, rng.randint(2, 12)
        while True:
            if x in (0, G):
                y = rng.randint(1, n)
            elif steps <= 0:
                y = G
            else:
                r = rng.random()
                y = 0 if r < 0.25 else G if r < 0.5 else rng.randint(1, n)
            dep = T + (0 if rng.random() < 0.8 else rng.randint(1, 2))
            legs.append((x, y, dep, dep + inst.dur(x, y)))
            succ.append(None)
            pred.append(last)
            if last is not None:
                succ[last] = len(legs) - 1
            last, x, T, steps = len(legs) - 1, y, dep + inst.dur(x, y), steps - 1
            if x == G and steps <= 0:
                break
    used, chains = set(), []
    firsts = [l for l, leg in enumerate(legs) if leg[0] == 0]
    rng.shuffle(firsts)
    for f in firsts:
        for _ in range(3):
            ch = [f]
            while legs[ch[-1]][1] != G and len(ch) < 8:
                x, T = legs[ch[-1]][1], legs[ch[-1]][3]
                cand = [l for l, leg in enumerate(legs) if leg[0] == x and leg[2] >= T and leg[1] != 0
                        and l not in used and l not in ch]
                if not cand:
                    break
                ch.append(rng.choice(cand))
            if legs[ch[-1]][1] == G:
                chains.append(ch)
                used.update(ch)
                break
    return LS(legs, succ, pred, chains)


# --- every leg system on a small set of legs ---------------------------------------------------------


def tiny_legs(rng):
    """A tiny aligned instance satisfying (T) (durations 0..2, directed table) and a small set of legs:
    the legs of one or two random routes and of up to two zero-time closed walks."""
    while True:
        n, dm = rng.randint(1, 3), rng.choice((1, 1, 2))
        d, db = [rng.randint(0, dm) for _ in range(n)], [rng.randint(0, dm) for _ in range(n)]
        D = [[rng.choice((0, 0, 1)) if i == j else max(abs(d[i] - d[j]), abs(db[i] - db[j])) + rng.choice((0, 0, 0, 1))
              for j in range(n)] for i in range(n)]
        inst = Inst(d, db, [rng.randint(0, 3) for _ in range(n)], D)
        if hub_triangles(inst) and not crossed_pairs(inst):
            break
    G, legs = inst.G, []
    for _ in range(rng.randint(1, 2)):
        x, T, steps = 0, 0, rng.randint(1, 3)
        while True:
            y = rng.randint(1, n) if x in (0, G) else (G if steps <= 0 else rng.choice((0, G, rng.randint(1, n))))
            T += 0 if rng.random() < 0.8 else 1
            legs.append((x, y, T, T + inst.dur(x, y)))
            x, T, steps = y, T + inst.dur(x, y), steps - 1
            if x == G and steps <= 0:
                break
    top = max(f for (_, _, _, f) in legs)
    for _ in range(rng.randint(0, 2)):  # a closed walk of flights of duration 0, at one instant
        a, tau, walk = rng.randint(0, G), rng.randint(0, top), []
        x = a
        for _ in range(3):
            nxt = [y for y in range(G + 1) if inst.dur(x, y) == 0]
            if not nxt:
                break
            y = rng.choice(nxt)
            walk.append((x, y, tau, tau))
            x = y
            if x == a:
                legs += walk
                break
    return inst, legs


def successions(inst, legs):
    """Every succession on the legs (Definition 1.1, item 2), as (succ, pred, p)."""
    import itertools
    G = inst.G
    arr = [[l for l, leg in enumerate(legs) if leg[1] == x] for x in range(G + 1)]
    dep = [[l for l, leg in enumerate(legs) if leg[0] == x] for x in range(G + 1)]
    p = len(dep[0]) - len(arr[0])
    if p < 1 or len(arr[G]) - len(dep[G]) != p or any(len(arr[x]) != len(dep[x]) for x in range(1, G)):
        return
    per_loc = []
    for x in range(G + 1):  # in C_G the p last legs have no successor, in C_I the p first no predecessor
        if x == G:
            ms = [dict(zip(sub, dep[x])) for sub in itertools.permutations(arr[x], len(dep[x]))]
        else:
            ms = [dict(zip(arr[x], sub)) for sub in itertools.permutations(dep[x], len(arr[x]))]
        ms = [m for m in ms if all(legs[a][3] <= legs[b][2] for a, b in m.items())]
        if not ms:
            return
        per_loc.append(ms)
    for combo in itertools.product(*per_loc):
        succ, pred = [None] * len(legs), [None] * len(legs)
        for m in combo:
            for a, b in m.items():
                succ[a], pred[b] = b, a
        yield succ, pred, p


def chain_families(inst, legs, pmin):
    """Every family of at least pmin pairwise disjoint chains (Definition 1.1, item 3)."""
    chains = []

    def extend(ch):
        x, T = legs[ch[-1]][1], legs[ch[-1]][3]
        if x == inst.G:
            chains.append(tuple(ch))
            return
        for l, leg in enumerate(legs):
            if l not in ch and leg[0] == x and leg[2] >= T and leg[1] != 0:
                extend(ch + [l])

    for l, leg in enumerate(legs):
        if leg[0] == 0:
            extend([l])
    out = []

    def choose(i, cur, used):
        if i == len(chains):
            if len(cur) >= pmin:
                out.append([list(c) for c in cur])
            return
        choose(i + 1, cur, used)
        if not used & set(chains[i]):
            choose(i + 1, cur + [chains[i]], used | set(chains[i]))

    if len(chains) <= 16:
        choose(0, [], set())
    return out


def main_tiny(legsets, seed, maxlegs=8, cap=3000):
    """Exhaustive on small leg sets: every succession and every family of chains."""
    try:
        import flowplan
        simulate = flowplan.simulate
    except ImportError:
        simulate = None
    rng, stats, done, full = random.Random(seed), Counter(), 0, 0
    while done < legsets:
        inst, legs = tiny_legs(rng)
        if len(legs) > maxlegs:
            continue
        sus = list(successions(inst, legs))
        if not sus:
            continue
        p = sus[0][2]
        fams = chain_families(inst, legs, p)
        if not fams:
            continue
        systems = [(su, f) for su in sus for f in fams]
        full += len(systems) <= cap
        for (succ, pred, _), fam in systems if len(systems) <= cap else rng.sample(systems, cap):
            ls = LS(list(legs), list(succ), list(pred), [list(c) for c in fam])
            try:
                run(inst, ls, p, len(fam), rng, stats, simulate=simulate)
            except (Fail, Crossed) as e:
                print("FAILURE", type(e).__name__, e, inst, "p", p, "t", len(fam))
                print("  legs", ls.legs, "\n  succ", ls.succ, "\n  chains", ls.chains)
                return 1
        done += 1
    stats["leg sets"], stats["leg sets enumerated in full"] = legsets, full
    report(stats, f"tiny leg sets, seed {seed}, at most {maxlegs} legs: every claim holds on every leg system")
    return 0


def draw(rng, mode, zero, family="aligned", big=False):
    while True:
        inst = gen_instance(rng, mode, zero, family=family)
        p = rng.randint(1, 6 if big else 4)
        if rng.random() < 0.3:
            ls = gen_plan2(rng, inst, p)
            if p <= len(ls.chains):
                return inst, p, len(ls.chains), scramble(rng, ls, rng.randint(1, 10)) if rng.random() < 0.5 else ls
            continue
        t = rng.randint(p, p + (8 if big else 4))
        ls = gen_plan(rng, inst, p, t, rng.randint(0, (25 if big else 12) * p))
        return inst, p, t, scramble(rng, ls, rng.randint(1, 10)) if rng.random() < 0.2 else ls


def report(stats, title):
    print(title)
    for k in sorted(stats):
        print(f"  {k}: {stats[k]}")


def main_random(trials, seed, mode="atri", zero=0.0, big=False):
    rng, stats = random.Random(seed), Counter()
    try:
        import flowplan
        simulate = flowplan.simulate
    except ImportError:
        simulate = None
    for i in range(trials):
        inst, p, t, ls = draw(rng, mode, zero, big=big)
        try:
            run(inst, ls, p, t, rng, stats, simulate=simulate)
        except (Fail, Crossed) as e:
            print("FAILURE", type(e).__name__, e, inst, "p", p, "t", t)
            print("  legs", ls.legs, "\n  succ", ls.succ, "\n  chains", ls.chains)
            return 1
    report(stats, f"random plans, seed {seed}, table {mode}, zero probability {zero}{', big' if big else ''}: "
                  f"every claim holds on {trials} plans")
    return 0


def main_ablate(trials, seed):
    for name, kw in (("no normal form", dict(do_normalize=False)), ("identity pairing", dict(pairing="I")),
                     ("R on every path", dict(pairing="R")), ("F on every path", dict(pairing="F"))):
        rng, stats, fails = random.Random(seed), Counter(), Counter()
        for i in range(trials):
            inst, p, t, ls = draw(rng, "atri", 0.0)
            try:
                run(inst, ls, p, t, rng, stats, **kw)
            except Fail as e:
                fails[str(e).split(" = ")[0]] += 1
        print(f"seed {seed}, {name}: {sum(fails.values())} of {trials} plans fail", dict(fails))
    return 0


def main_crossed(trials, seed):
    rng, stats, crossed, other = random.Random(seed), Counter(), 0, Counter()
    for i in range(trials):
        inst, p, t, ls = draw(rng, "atri", 0.0, family="crossed")
        try:
            run(inst, ls, p, t, rng, stats)
        except Crossed:
            crossed += 1
        except Fail as e:
            other[str(e)] += 1
    print(f"seed {seed}, crossed instances: the construction stops on a crossed pair in {crossed} of {trials} plans; "
          f"other failures: {dict(other)}")
    return 0 if crossed > 0 and not other else 1


def main_ex510():
    """Example 5.10: d = (1, 3), dbar = (3, 1), central flight 2; the plan of cost 15 and makespan 8."""
    inst = Inst([1, 3], [3, 1], [6, 1], [[0, 2], [2, 0]])
    routes = [[(0, 1, 0, 1), (1, 0, 1, 2), (0, 2, 2, 5), (2, 3, 5, 6), (3, 2, 6, 7), (2, 3, 7, 8)],
              [(0, 2, 0, 3), (2, 1, 3, 5), (1, 3, 5, 8)]]
    journeys = [[(0, 0), (1, 2)], [(0, 2), (0, 3)], [(1, 0), (0, 5)]]
    ls = from_routes(routes, journeys)
    try:
        run(inst, ls, 2, 3, random.Random(0), Counter())
    except Crossed as e:
        print("Example 5.10: the construction stops, as it must:", e)
        return 0
    print("Example 5.10: the construction went through, which contradicts the example")
    return 1


def random_weights(rng, n, reward):
    """Random arc weights for the flow model; negative ones draw plans through central flights."""
    weights = {}

    def arc_cost(a, ta, b, tb, flight):
        if not flight:
            return 0
        key = (a, ta, b, tb)
        if key not in weights:
            central = 1 <= a <= n and 1 <= b <= n
            weights[key] = rng.randint(-reward, 2) if central else rng.randint(0, 9)
        return weights[key]

    return arc_cost


def main_flow(trials, seed):
    import flowplan
    rng, stats, drawn = random.Random(seed), Counter(), 0
    while drawn < trials:
        inst = gen_instance(rng, rng.choice(("atri", "tight")), 0.0, nmax=3, dmax=5)
        n = inst.n
        p = rng.randint(1, 3)
        t = rng.randint(p, p + 2)
        s = 2 * t - p
        D = [[0 if i == j else inst.D[i][j] for j in range(n)] for i in range(n)]
        lo = min(a + b for a, b in zip(inst.d, inst.db))
        M = rng.randint(lo, min(40, s * max(a + b for a, b in zip(inst.d, inst.db))))
        reward = rng.choice((0, 3, 8))
        arc_cost = random_weights(rng, n, reward) if rng.random() < 0.7 else None
        res = flowplan.min_cost(inst.d, inst.db, inst.c, D, t, p, M, arc_cost=arc_cost)
        if res is None:
            continue
        _, routes, journeys = res
        flowplan.simulate(inst.d, inst.db, inst.c, D, t, p, routes, journeys)
        ls = from_routes(routes, journeys)
        drawn += 1
        try:
            run(inst, ls, p, t, rng, stats, simulate=flowplan.simulate)
        except (Fail, Crossed) as e:
            print("FAILURE", type(e).__name__, e, inst, "p", p, "t", t, "M", M)
            print("  routes", routes, "\n  journeys", journeys)
            return 1
    report(stats, f"plans of the flow model, seed {seed}: every claim holds on {trials} plans")
    return 0


if __name__ == "__main__":
    a = sys.argv[1:]
    if len(a) >= 3 and a[0] == "random":
        sys.exit(main_random(int(a[1]), int(a[2]), a[3] if len(a) > 3 else "atri", float(a[4]) if len(a) > 4 else 0.0,
                             "big" in a[5:]))
    elif len(a) >= 3 and a[0] == "flow":
        sys.exit(main_flow(int(a[1]), int(a[2])))
    elif len(a) >= 3 and a[0] == "ablate":
        sys.exit(main_ablate(int(a[1]), int(a[2])))
    elif len(a) >= 3 and a[0] == "crossed":
        sys.exit(main_crossed(int(a[1]), int(a[2])))
    elif len(a) >= 3 and a[0] == "tiny":
        sys.exit(main_tiny(int(a[1]), int(a[2]), *map(int, a[3:5])))
    elif a[:1] == ["ex510"]:
        sys.exit(main_ex510())
    else:
        print(__doc__)
