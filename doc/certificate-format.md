# Front certificates, format versions 1 and 2

`zeno --certificate FILE` writes, next to the front, a certificate that a checker can verify without trusting the solver. The reference checker is `zeno check FILE`; the Lean checker in `lean/` (`lake exe zeno-check FILE`), whose soundness is proved in Lean, reads the same format. This page defines the format and what a checker must verify. The proofs behind each obligation are in `doc/theory/exact-front.md`.

## What a certificate proves

For an instance with symmetric durations and a front $(C_1, M_1), \dots, (C_r, M_r)$ with $M_1 < \dots < M_r$ and $C_1 > \dots > C_r$, the certificate shows that this list is exactly the Pareto front:

1. **Achieved.** For every $i$, the plan given for point $i$ is feasible and has cost $C_i$ and makespan $M_i$. The checker simulates it.
2. **Nothing is faster than $M_1$.** $M_1 = 2\, d_{\min} \lceil s/p \rceil$, where $s = 2t - p$. Every plan has at least $s$ segments (counting lemma), some plane flies at least $\lceil s/p \rceil$ of them, and under (S) each lasts at least $2 d_{\min}$.
3. **Nothing in a gap is cheaper.** For every $i < r$, every plan with makespan $< M_{i+1}$ costs at least $C_i$. Such a plan has $\lfloor M/2 \rfloor \le h = \lfloor (M_{i+1} - 1)/2 \rfloor$; with $g$ the gcd of the durations, its groups fit in level $T = \lfloor h / g \rfloor$ of the instance with durations divided by $g$ (for a front point $M_{i+1} = 2gT_{i+1}$, so $T = T_{i+1} - 1$). As $E$ and $L$ are non-increasing, it suffices that the bound at level $T$ is at least $C_i$. The certificate names how the checker establishes this bound:
   - `relaxed`: recompute the relaxation $L(T)$ (no admissibility). Lemma R gives $\text{cost} \ge L(\lfloor M/2 \rfloor)$ for every plan under (S) alone, whatever the central flights.
   - `forest`: recompute $E(T)$ with the link-forest dynamic program (trees of at most $\min(p, t-p+1)$ planes). This relies on a converse theorem: every plan is dominated by an admissible partition. It holds when the central flights satisfy (A1) or the triangle inequality (AΔ), both of which imply the hub triangles (H) of Theorem 4.4, and the certificate must list the assumption `A1` (or its synonym `A1|AD`, below).
4. **Nothing is cheaper than $C_r$.** $C_r = s \cdot c_{\min}$: every plan lands at least $s$ times.

Then every plan $(C, M)$ is weakly dominated by a listed point: $M \ge M_1$ by 2; if $M_i \le M < M_{i+1}$ then $C \ge C_i$ by 3; if $M \ge M_r$ then $C \ge C_r$ by 4. Together with 1, the list is the front.

A certificate whose gap bounds are all `relaxed` is valid for every symmetric instance, whatever its central flights: it needs neither (A1) nor (AΔ).

The assumptions on central flights, from §1.4 of the theory note: (A1) $d_{ij} \ge d_i + d_j$ for every central flight (no faster than through a hub); (AΔ) $\mathrm{dur}(a,b) \le \mathrm{dur}(a,x) + \mathrm{dur}(x,b)$ whenever the three flights exist. A certificate does not contain the central flights, so no checker can test them: `assume` states the instances the certificate is claimed for.

## Syntax

A text file of lines. Blank lines and lines starting with `#` are ignored. Tokens are separated by spaces. All numbers are non-negative integers.

```
zeno-certificate 1
instance <n> <t> <p>
d <d_1> ... <d_n>
dbar <dbar_1> ... <dbar_n>
c <c_1> ... <c_n>
assume <assumption>...
front <r>
<C_1> <M_1>
...
<C_r> <M_r>
plan <i> <p>
plane <k> <m>
<from> <to> <depart> <arrive> <passenger>
...
lower-bounds <r - 1>
<i> <kind>
...
end
```

- `d`: durations between $C_I$ and each central city; `dbar`: between $C_G$ and each central city; `c`: landing costs.
- `assume`: the assumptions the solver used. A checker refuses an obligation that needs an assumption the certificate does not list, and rejects a certificate that lists an assumption it does not know (the known ones are `S`, `A1`, `A1|AD`, `A1-NS`, `T+AL`, `T` and `H`). Version 1 knows:
  - `S`: symmetric durations, i.e. `d` = `dbar`.
  - `A1`: the token of `forest` gaps. Its name comes from (A1), central flights at least as long as through a hub, but the gaps it allows are sound when the central flights satisfy (A1) **or** (AΔ). Both checkers are proved sound for both. In the theory note, this is Theorem 4.4, under the hub triangles (H) that (A1) and (AΔ) both imply (Lemma 1.5). In Lean, it is `Cert.check_sound_A1` under (A1) and `Cert.check_sound_ATri` under (AΔ), with the variants `Cert.check_sound_anywhere_ATri` (planes ending anywhere), `Cert.check_sound_rat_ATri` (rational times) and `Cert.check_sound_minimal_ATri`.
  - `A1|AD`: the same scope, spelled out, (A1) or (AΔ). `zeno check` accepts it for `forest` gaps like `A1`. The Lean checker reads only `A1`, so it rejects the `forest` gaps of a certificate that lists `A1|AD` alone.
- What zeno writes and reports:
  - `zeno --certificate` lists `A1` when a gap needs the forest bound and the instance's central flights satisfy (A1) or (AΔ). The default table ($\max(d_i, \bar d_i) + \max(d_j, \bar d_j) + 100$) satisfies (A1), and `--metric` tables satisfy (AΔ). When the central flights satisfy neither and a gap needs the forest bound, it writes no certificate (Example 4.7 shows such a gap can hide a cheaper plan). Without a `forest` gap, it lists `S` only.
  - `zeno check` reports that the forest gaps relied on `A1|AD`, i.e. (A1) or (AΔ).
- `front`: the points by increasing makespan.
- `plan <i> <p>`: the plan of point $i$ (1-based), for the $p$ planes, in order $i = 1..r$. Each `plane <k> <m>` (k = 1..p, in order) is followed by its $m$ legs, in flight order.
- A leg: locations are `0` for $C_I$, `1`..`n` for the central cities, `n+1` for $C_G$; times are integers; `passenger` is `1`..`t`, or `0` when the plane flies empty.
- `lower-bounds`: one line per gap $i = 1..r-1$, in order, with its kind, `relaxed` or `forest`.
- Limits of the reference reader: every number at most $2^{36}$, $n, t, p \le 10^5$, at most $10^7$ legs in all.

## Plan semantics (obligation 1)

A plan is feasible when:

- every plane starts in $C_I$ at time $\ge 0$; each leg leaves the location where the previous one arrived, no earlier than that arrival; each leg is a flight between a hub ($C_I$ or $C_G$) and a central city, lasting `d` (via $C_I$) or `dbar` (via $C_G$) — there is no $C_I$–$C_G$ flight, and version 1 has no central-to-central legs; every plane ends in $C_G$;
- every passenger $1..t$ starts in $C_I$ at time 0 and rides a chain of legs, each leaving where the previous one arrived and no earlier, ending in $C_G$;
- a leg carries at most one passenger (by construction of the format).

Boarding and debarking take no time. The cost is the sum of `c` over the legs that land in a central city; the makespan is the last arrival.

## Example

`zeno -n 2 -t 5 -p 2 -d tests/golden/data/lpt-counterexample.dat --certificate lpt.cert` writes a certificate for the instance $d = (6, 10)$, $c = (40, 20)$, $t = 5$, $p = 2$, whose front has six points; `zeno check lpt.cert` verifies it.

## Version 2: non-symmetric instances

`zeno --certificate FILE` on a non-symmetric instance writes a version 2 certificate when its bracket is exact (every gap closed), and always for one plane when the central flights satisfy the hub triangles through $C_I$ (the one-plane certificates, below). Version 2 differs from version 1 in four places.

**Central flights.** A version 2 certificate may list flights between central cities, in a block after the line `c`:

    central <k>
    <i> <j> <duration>      (k lines, k ≥ 1)

Each line says that the flights $i \to j$ and $j \to i$ between the central cities $i < j$ (numbered `1`..`n`) last `duration`. A pair is listed at most once. The block is needed when a plan flies between central cities, as the plans that `zeno` builds for $t = p + 1$ may (the run configurations of `doc/theory/guarantees.md`, Definition 7.5); `zeno` then lists the flights its plans fly, with the durations of the instance's table. A certificate without the block is written and checked as before.

- *Plans.* With the block, a leg may join two different central cities $i$ and $j$: the pair must be listed, and the leg must last the listed duration. A leg between two cities that are not listed, or from a city to itself, is rejected. The other rules of obligation 1 are unchanged, for the passengers too.
- *Entries against assumptions.* An entry is a statement about the central table, as an assumption is. A checker rejects an entry that no table satisfying the listed assumptions can have: under `T` or `T+AL`, `duration` must be at least $\max(|d_i - d_j|, |\bar d_i - \bar d_j|)$; under `A1-NS`, at least $\min(d_i + d_j, \bar d_i + \bar d_j)$; under `H`, at least $|d_i - d_j|$. It also rejects cities out of order or out of range, a pair listed twice, an empty block, a block in a version 1 certificate, and the kind `odd` with a block.
- *What acceptance means.* The points are the Pareto front of the feasible plans for every central table that satisfies the listed assumptions **and agrees with the listed entries** ($d_c(i, j) = d_c(j, i) =$ `duration` for each). Without the block the statement is for every table under the assumptions; with it, for fewer tables, which include the instance's. The bounds are the same in both cases and do not read the entries. In Lean: `CentralCert.check_sound_listed` (Theorem 8.12 of the theory note); `CentralCert.exists_table` shows that under `T` or `T+AL` such a table exists.

One bracket whose bounds close has no certificate: one whose fastest point is certified by the work bound of a central table that violates (T), since a checker recomputes that bound from the hub durations under (T) only. `zeno` does not report such a front as exact: it says that the bounds close the front for these central flights and that no certificate can state it.

- The header is `zeno-certificate 2`, and `dbar` may differ from `d`. `assume` lists `S` only for symmetric durations, `A1-NS` or `T+AL` when a bound below needs one of them, and `T` when `fastest work` or a `price` bound needs it. Both make every plan weakly dominated by a role configuration with the same cost and loads at most its makespan (Corollary 5.4 of the theory note), and by a scheduled configuration (Theorem 5.3):
  - `A1-NS`: central flights are useless, $d_{ij} \ge \min(d_i + d_j, \bar d_i + \bar d_j)$ (Theorem 5.3). It is an assumption on the central flights, which the certificate does not contain: no checker tests it.
  - `T+AL`: the hub triangles (T), $d_{ij} \ge |d_i - d_j|$ and $d_{ij} \ge |\bar d_i - \bar d_j|$ for every central flight, for **aligned** durations: no two cities $x, y$ with $d_x < d_y$ and $\bar d_y < \bar d_x$ (Theorem 5.12; (AΔ) implies (T)). The two halves are treated differently. Alignment is a property of `d` and `dbar`, which the certificate contains: **both checkers test it**, and reject a certificate that lists `T+AL` with a crossed pair of cities, whether or not a bound uses the token. (T) is a property of the central flights: it is an assumption, as `A1-NS` is.
  - A certificate may list both; either assumption on the central flights then suffices (in Lean, `Cert2.check_sound_A1NS` and `Cert2.check_sound_aligned`), and `zeno check` reports `A1-NS`.
  - `T`: the hub triangles (T) alone, without alignment, for `fastest work` and `price` (below). Under (T) the shortest route from $C_I$ to $C_G$ crosses a single city, so the work bound of Proposition 3.7 is $W = \lceil s \min_i (d_i + \bar d_i)/p\rceil$, which a checker computes from `d` and `dbar`; and every central flight lasts at least $\max(|d_i - d_j|, |\bar d_i - \bar d_j|)$, the least table that (T) allows, on which a checker verifies the price bound. (T) is a property of the central flights: an assumption, and no checker tests anything for `T`. `T+AL` states (T) as well, so `fastest work` and `price` are accepted under either token. `T` gives no bound to `roles`, `lagrangian`, `balanced` or `search`. The two readers compare whole tokens: `T` is not a prefix match of `T+AL`.
- What zeno writes and reports for version 2:
  - `zeno --certificate` lists `A1-NS` when a bound needs it and the central flights satisfy (A1-NS), as the default table does. It lists `T+AL` when they violate (A1-NS) but satisfy (T) and the durations are aligned, as for a `--metric --hubs apart` instance with short central flights whose two hubs rank the cities alike. With neither, it writes no certificate that needs one: (AΔ) alone does not suffice for non-symmetric instances, since with a crossed pair short central flights can beat every role configuration (Example 5.10 of the theory note).
  - `zeno check` reports the token the bounds relied on: `A1-NS` if the certificate lists it, `T+AL` otherwise. For `T+AL` it also says that the durations are aligned, which it has tested.
  - The solver bounds the fastest makespan by the work bound with $\Phi$ the shortest route from $C_I$ to $C_G$ in its own central table, which may run through central flights; a certificate cannot use that $\Phi$. So `zeno --certificate` writes `fastest work` only when the bound of its other kinds does not certify the fastest point and $W$ does, and only when the central flights satisfy (T): then $\Phi = \min_i (d_i + \bar d_i)$, the certificate's $W$ is the solver's, and the certificate lists `T` (unless it lists `T+AL`). When the fastest point needs $W$ and the central flights violate (T), it writes no certificate. `zeno check` reports `T` when `fastest work` relied on it, `T+AL` when that token is listed and `T` is not.
- Levels are in units of the gcd g of all durations, and are full loads: a crossing $C_I \to i \to C_G$ or back weighs $d_i + \bar d_i$, a drop-off $2 d_i$, a pick-up $2 \bar d_i$. A plan of makespan $< M_{i+1}$ fits in level $T = \lfloor (M_{i+1} - 1)/g \rfloor$. (For symmetric durations, version 1's half-loads and level $\lfloor (M_{i+1}-1)/(2g) \rfloor$ are kept.)
- A line `fastest <kind>` after the front names the bound that rules out plans faster than $M_1$: the bound at level $\lfloor (M_1 - 1)/g \rfloor$ must be infinite. Kinds: `closed` (symmetric only, as in version 1), `relaxed`, `roles`, `balanced`, `search`, `price` (`T` or `T+AL`; below, with the weights $-\mu$ at the level $M_1 - 1$: the check must give $V(M_1 - 1, C_G) = +\infty$ or $p\,V + t\,\rho(C_G) > 0$), and `work` (`T` or `T+AL`): $M_1$ must equal the work bound $W = \lceil s \min_i (d_i + \bar d_i)/p\rceil$ of Proposition 3.7, with $s = 2t - p$: every passenger must climb from $C_I$ to $C_G$, a route of at least $\min_i (d_i + \bar d_i)$ under (T), and a plane that ends in $C_G$ climbs at most that much more than it descends (Proposition 3.7(b)). `work` is not a gap kind.
- Gap kinds, in addition to `relaxed` (lemma R with weight $\min(2d_i, 2\bar d_i)$ per landing, no assumption) and `forest` (symmetric, `A1` or `A1|AD`):
  - `roles` (A1-NS or T+AL): each plane flies an odd number $\ge 1$ of crossings and its other landings weigh at least $\min(2d, 2\bar d)$; all loads add up to the crossing weight of the landings, so the largest is at least that over $p$.
  - `lagrangian mu_1 ... mu_n` (A1-NS or T+AL): with one signed integer multiplier per city, a drop-off in $i$ costs $c_i + \mu_i$ and a pick-up $c_i - \mu_i$; the balance of drop-offs and pick-ups city by city drops out and the planes decouple. Every $\mu$ gives a lower bound, so the checker only evaluates the bound at the listed $\mu$.
  - `balanced` (A1-NS or T+AL): the checker reruns the exact program over balanced role configurations (a branch and bound against the cost $C_i$) and requires that it finishes.
  - `search` (A1-NS or T+AL): the checker reruns the exhaustive search over role configurations of cost below $C_i$ with exact schedules (every order of drop-offs, matching and pick-up order) and requires that none finishes before $M_{i+1}$. By Corollary 5.6 (schedulable domination, Theorem 5.3, or Theorem 5.12 for `T+AL`) this rules out every feasible plan, also on instances with a city of $d = \bar d = 0$. This is the only kind that closes gaps opened by harmful waiting (Proposition 5.7). It is also a valid `fastest` kind.
  - `price <M> <q> <k> <from_1> <to_1> <mu_1> ... <from_k> <to_k> <mu_k>` (T or T+AL; also `fastest price ...` on the `fastest` line): the price bound of Proposition 3.8 at the level $M$, which must be $M_{i+1} - 1$ for a gap ($M_1 - 1$ for the fastest point), with the denominator $q \ge 1$ and the price $\mu$ of each listed directed flight (locations numbered as in the legs: `0` for $C_I$, `1`..`n`, `n+1` for $C_G$; every ordered pair but a pair of hubs is a flight, the self-loop of a city included; a flight not listed has price 0, and the readers reject a location out of range, a pair of hubs and a flight listed twice). The checker works on the least central table that (T) allows, $d'_{ij} = \max(|d_i - d_j|, |\bar d_i - \bar d_j|)$ (0 on a self-loop), with the weight $q\,c(b) - \mu(a, b)$ on a flight $a \to b$ ($c$ is 0 at a hub; $-\mu(a, b)$ for the fastest point). It computes $V(\tau, x)$ for $\tau = 0..M$ by dynamic programming (waiting, the flights of positive duration, then $n + 2$ rounds of Bellman–Ford over the flights of duration 0 inside the time $\tau$) and $\rho(x)$ by $n + 2$ rounds of Bellman–Ford over the prices, then checks every inequality: $V(0, C_I) \le 0$, $V(\tau + 1, x) \le V(\tau, x)$, $V(\tau + \delta, b) \le V(\tau, a) + w(a, b)$ for every flight of duration $\delta$ and $\tau + \delta \le M$, $\rho(C_I) \le 0$ and $\rho(b) \le \rho(a) + \mu(a, b)$. A failed inequality (a cycle of flights of duration 0 with negative weight, for instance) rejects the certificate. Then a gap needs $\lceil (p\,V(M, C_G) + t\,\rho(C_G))/q\rceil \ge C_i$ (or $V(M, C_G) = +\infty$). Under (T) every central flight lasts at least as long as on the least table, so the bound holds (Proposition 3.8(b), Theorem 8.10). `zeno --certificate` writes `price` for the gaps and the fastest point that only prices certify, with the prices of its search, when the central flights satisfy (T), and lists `T` unless it lists `T+AL`; `zeno check` reports `T` (or `T+AL`) when a price bound relied on it. The reference checker evaluates in 64-bit integers and rejects a certificate whose evaluation overflows.

### One-plane certificates: the kind `odd` and the assumption `H`

With one plane no passenger changes plane. Under the hub triangles through $C_I$, (H): $d_{ij} \ge |d_i - d_j|$ for every central flight, the front of all plans is then the front of the multisets of $s = 2t - 1$ landings, a landing at $x$ weighing $w_x = d_x + \bar d_x$ (Corollary 5.18 of the theory note), whatever $\bar d$: aligned or crossed durations, with or without (A1-NS). A one-plane certificate states this front.

- `H`: the assumption, (H). It is a property of the central flights, which the certificate does not contain: no checker tests it. (T), and so (AΔ), imply it. It asks nothing of the durations to $C_G$.
- `odd`: the kind, for the `fastest` line and for the gaps, with no value after it. Let $g$ be the gcd of the $w_x$ (1 if they are all 0). The bound below a point of makespan $M$ is the least cost of a multiset of $s$ landings with $w(X) \le M - 1$: the entry $G[s][\lfloor (M - 1)/g \rfloor]$ of the one-plane table for the weights $w/g$, $+\infty$ if no multiset fits. A gap needs it to be at least $C_i$ below $M_{i+1}$; the fastest point needs it to be $+\infty$ below $M_1$ (or $M_1 = 0$).
- **Both checkers test that the certificate has one plane** (`instance <n> <t> 1`) and that it lists `H`, and reject an `odd` bound otherwise: with two planes a hand-over can beat the odd partitions. Another token does not replace `H`.
- A one-plane certificate has `fastest odd` and the kind `odd` on every gap. The Lean checker verifies the kind `odd` in such a certificate only (`Cert2.checkOdd`): it rejects one that mixes `odd` with another kind. `zeno check` evaluates every bound by its own kind, so it also accepts a certificate with one plane and `H` in which some gaps have another kind whose bound holds. `zeno` never writes one.
- What zeno writes and reports: for a non-symmetric instance with one plane whose central flights satisfy (H), as the default table and every table within the triangle inequality do, `zeno` computes the front of the odd multisets (the function `solveFrontNH` of the theory note's Theorem 6.11, in C++) instead of a bracket, and `zeno --certificate` writes a one-plane certificate that lists `H` alone. When the central flights violate (H), it brackets the front as for any other instance, and its certificate, if any, has the other kinds. `zeno check` reports `H`, and says that it has tested that there is one plane.
- Soundness of the Lean checker: `Cert2.checkOdd_sound` (Theorem 8.11 of the theory note), for every central table that satisfies (H); `Cert2.checkOdd_sound_A1NS` for every table that satisfies (A1-NS).

Example: `zeno -n 3 -t 3 -p 1 -d FILE --certificate odd.cert` on $d = (1, 4, 5)$, $\bar d = (9, 4, 5)$, $c = (7, 3, 1)$ with a table within the triangle inequality writes `lean/test/certificates/accepted/v2-odd-crossed.cert`: six points, `assume H`, `fastest odd` and five `odd` gaps. City 1 is crossed with the other two and the table violates (A1-NS), so no other kind but lemma R, the work bound and the price bound holds for it.

Obligations 1 and 4 are unchanged. The reference checker (`zeno check`) reads both versions. The Lean checker (`lean/`) verifies version 1. Of version 2 it verifies the `relaxed`, `roles`, `lagrangian`, `balanced`, `search` and `price` gaps, and `fastest closed`, `relaxed`, `roles`, `balanced`, `search`, `work` and `price`. It verifies the kind `odd` in the one-plane certificates, by a separate function (`Cert2.checkOdd`, sound by `Cert2.checkOdd_sound`, Theorem 8.11). Its soundness theorems are about every feasible plan, with or without a city of $d = \bar d = 0$ (`lean/README.md`): `Cert2.check_sound` for a certificate that does not list `T+AL` (every central table that satisfies (A1-NS) if `A1-NS` is listed and (T) if `T` is listed, every table if neither is; Theorem 8.7 of the theory note), `Cert2.check_sound_aligned` for one that lists `T+AL` (every central table that satisfies (T); Theorem 8.8), `Cert2.check_sound_work` for one that lists neither `A1-NS` nor `T+AL` (every central table that satisfies the hub triangles through $C_I$ or through $C_G$, and (T) if it uses `price`; Theorem 8.9), and `Cert2.check_sound_price` for any of them (every central table that satisfies (T), and (A1-NS) if `A1-NS` is listed; Theorem 8.10).
