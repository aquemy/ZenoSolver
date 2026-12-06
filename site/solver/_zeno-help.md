```text
$ zeno --help
usage: zeno [front] [instance options] [solver options]
       zeno check CERTIFICATE
       zeno graph FILE [--plans] [--certificate FILE] [--stats]
                       [--thread-work N] [--no-threads] [--no-closure]
       zeno pddl [instance options] [-O FILE] [--no-front]
       zeno generate [instance options] [-O FILE]

front     Pareto front (cost, makespan) as "cost makespan" lines by
          increasing cost (the default command). Exact for symmetric
          instances whose central flights satisfy (A1) or the triangle
          inequality (AΔ) (Theorems 4.4 and 4.5; in Lean,
          solveFront_isParetoFront_ATri): the default table satisfies (A1),
          --metric tables (AΔ). With a central-flight table,
          stderr says which holds, or warns that the front may not be exact
          (Example 4.7). For non-symmetric instances: achieved points
          (simulated plans) and, on stderr, which gaps a lower bound
          certifies, and the work bound on the fastest makespan
          (Proposition 3.7), which needs no assumption on the central
          flights beyond the symmetry zeno requires of every table.
          With one passenger more than planes (t = p + 1, two planes or
          more) and central flights that violate (A1-NS), the achieved
          points include plans that fly between central cities (the run
          configurations of doc/theory/guarantees.md, Definition 7.5), each
          checked by simulation; they add points and no bound, and the
          certificate of a front with such a plan lists the central
          flights the plans fly.
          With two passengers or more beyond the planes (t >= p + 2) and
          central flights that violate (A1-NS), the achieved points include
          plans that fly between central cities too (the thread
          configurations of doc/theory/exact-front.md, Definition 5.23),
          searched within a work limit where the bounds leave a gap or the
          fastest point uncertified, each checked by simulation; they add
          points and no bound, and the certificate of a front with such a
          plan lists the central flights the plans fly.
          Under the hub triangles (T), a gap or a fastest point that the
          price bound (Proposition 3.8) leaves open on the least central
          table that (T) allows is tried on the instance's own central
          flights; the front is then exact for the central tables that
          agree with the central flights the bound relies on, which stderr
          names and the certificate lists (Theorem 8.13).
          Exact for a non-symmetric instance with one plane whose central
          flights satisfy the hub triangles through C_I (H), crossed
          durations included (Corollary 5.18; in Lean,
          solveFrontNH_isParetoFront_one_hub): the front of the odd
          multisets of 2t - 1 landings
check     verify a front certificate (doc/certificate-format.md) and print
          the assumptions it relied on (S; A1|AD: central flights satisfy
          (A1) or (AΔ), as for the Lean checker, Cert.check_sound_A1 and
          Cert.check_sound_ATri; A1-NS; T+AL: central flights satisfy the
          hub triangles (T), for aligned durations, which the checker tests,
          Cert2.check_sound_aligned; T: central flights satisfy the hub
          triangles (T), for the work bound on the fastest point,
          Cert2.check_sound_work; H: central flights satisfy the hub
          triangles through C_I, for one plane, which the checker tests,
          Cert2.checkOdd_sound). A certificate that lists central flights
          (a `central` block) states the front for the central tables that
          agree with them, CentralCert.check_sound_listed; its bounds of the
          kind price-central are verified on the listed flights,
          CentralCert.checkPrice_sound_listed. A gap of the kind split is
          closed by a tree of case splits on the numbers of landings in the
          cities, each case by a price bound with charges on the landings
          (Theorem 8.15), CentralCert.checkSplit_sound_listed. A certificate
          of version 3 states the front of an instance on a flight graph
          (doc/graph-format.md), with no assumption: its plans are simulated
          on the listed flights and its bounds verified on them
          (Theorem 8.17), GraphCert.check_sound
graph     the front of an instance on a flight graph (doc/graph-format.md),
          whose flights may be one-way, join the hubs or a location to
          itself: "cost makespan" lines by increasing cost, achieved by plans
          simulated on the graph (thread configurations on the graph, with
          Pareto-optimal ways, within --thread-work N timetables, default
          20000000; and, for an undirected connected graph without a flight
          between the hubs, the clique solver on its metric closure, the
          plans unfolded along shortest paths). Every bound (the fastest
          point, every gap, the cost floor) is a tree of case splits on the
          landings of the cities, each case closed by the price bound on the
          graph (Proposition 8.16), searched by a linear program. stderr
          says which are certified; the front is exact when all are and the
          certificate (version 3, --certificate FILE) is accepted by the
          checker (Theorem 8.17, GraphCert.check_sound), and a bracket
          otherwise, with its open gaps and their lower bounds
pddl      write the instance as a PDDL problem for pddl/multi-zeno-travel.pddl,
          with its front as comments unless --no-front (default file
          zeno<n>n<t>t<p>pMulti.pddl)
generate  write the instance as a data file for -d (default: standard output)

Instance (the options of the 2016 zenoSolver, without its swap; see below):
  -n N        central cities (default 3)
  -t N        passengers (default 3)
  -p N        planes (default 2), 1 <= p <= t
  -d FILE     data file: durations then costs (2 lines), or C_I-side
              durations, C_G-side durations, costs (3 lines); then, optionally,
              a line "central" and n lines of n central-flight durations
              (symmetric, zero diagonal). Without it, central flights last
              max(d_i, dbar_i) + max(d_j, dbar_j) + 100, which satisfies (A1)
  -C K -D K   generator of costs / durations: 1 log, 2 sqrt, 3 identity (default),
              4 power of two, 5 staircase
  -E K -W K   non-symmetric durations: -E generates the C_I-side durations,
              -W the C_G-side ones
  -r R        multiply before truncating to integers (default 1)
  -j -k       cost generator scale / translation
  -l -m       duration generator scale / translation
  -x -y       output scale / translation of both generators
  -F          accepted for compatibility (the front is always printed)

Metric instances (every flight lasts the distance between its ends):
  --metric plane|sphere  random points, uniform in the square [0, 100]^2
                         (plane), or uniform on a sphere of radius 6371 km with
                         great-circle distances (sphere)
  --seed S               seed of the points and of --random-costs (default 1)
  --hubs same|apart      same (default): C_I and C_G are one point, so the
                         durations are symmetric (S); apart: two points, and the
                         instance is non-symmetric
  --coords FILE          the points instead of random ones: one "x,y" (plane)
                         or "lat,lon" in degrees (sphere) per line, optionally
                         after a label; the hub first (C_I, then C_G with
                         --hubs apart), then the n central cities
  --random-costs LO,HI   uniform random integer costs (default: -C -j -k -x -y,
                         not scaled by -r)
  -r R                   distances are multiplied by R (default 1) and
                         rounded, then every duration becomes its shortest
                         path over the flights, so the table satisfies the
                         triangle inequality (AΔ) exactly. With --hubs same
                         the front is exact (Theorems 4.4 and 4.5)
  -d -D -E -W -l -m do not apply. `zeno generate` writes the table as the
  "central" block of the data file.

Each option means what it says, and data files are read as written. The 2016
solvers swapped durations and costs whenever the first duration exceeded the
second, which their generator always did: a 2016 or paper instance
"-C a -D b" is "-C b -D a" here, and "-C c -E a -W b" is "-C a -E c -W b".
Two exceptions. When truncation ties the first two durations, the 2016 code
did not swap, so its flags mean the same here (-n 10 -D 1 -r 1 starts with
d = (2, 2, ...); `zeno generate` on both forms shows which case applies).
And zeno scales both duration sides of -E/-W with -l/-m, so the -E/-W rule is
exact only if the 2016 instance had the same -j/-k as -l/-m (the defaults
do); otherwise write it as a data file.

Solver (front):
  --threads N          worker threads (default: all cores)
  --levels MODE        auto (default), sweep (bracket every level) or search
                       (bisect for the breakpoints; for wide level ranges)
  --no-handover        the front of the plans without hand-over instead (no
                       passenger changes plane; Theorem 5.17): the partitions
                       of 2t - p landings into p groups of odd sizes, a landing
                       at x weighing d_x + dbar_x. Any durations; exact when
                       the central flights satisfy (H) or (A1-NS). With
                       --plans, the plans fly crossings only
  --plans              after the front, print a plan for every point (checked
                       by simulation): one line per plane, legs as
                       from->to[depart,arrive] with the passenger carried (pK)
  --certificate FILE   write a certificate of the front to FILE
  --stats              print solver statistics on stderr
  --stats-json FILE    write the statistics, the front and one record per gap
                       (the bound that closes it and the bounds computed) to
                       FILE as one JSON object (doc/stats-json.md)
  --splits FILE        non-symmetric instances under the hub triangles (T): read
                       trees of case splits on the landings of the cities
                       from FILE, one per line as '<level> <tree>' (the tree
                       as in a `split` gap, doc/certificate-format.md). A gap
                       that no bound and no price certifies is certified by
                       a tree at its level whose bound, verified here,
                       reaches the cost to prove (Theorem 8.15); a tree that
                       does not is ignored. The solver does not search for
                       trees (experiments/E22_split finds them)
  --refine-seconds S   non-symmetric instances: stop refining open gaps after
                       S seconds (default 30); they stay open, with their bounds
  --switches LIST      turn algorithmic optimisations on or off, for ablation
                       benchmarks: name=on|off,... (all=off: every one off).
                       Each is exact: the front does not change. Two switches
                       are not optimisations: run-configs=off (t = p + 1) and
                       thread-configs=off (t >= p + 2) drop the plans that fly
                       between central cities from the achieved points of a
                       bracket. And price-central=off
                       keeps the price bound on the least central table that
                       the hub triangles (T) allow: fewer fronts are certified,
                       and a certified front holds for every table under (T)
  -h, --help           this help
```
