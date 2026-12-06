# Instances on a flight graph, format `zeno-graph 1`

The instances of the 2016 solvers are cliques: every city is joined to both hubs and to every other city, by flights in both directions. A **graph instance** lists its flights instead. A flight goes from one location to another, in one direction, and lasts a non-negative integer duration; a pair of locations that the file does not list has no flight. Nothing else is assumed: a flight may be one-way, join the two hubs $C_I$ and $C_G$, or join a location to itself, and a duration may be 0. Planes and passengers start in $C_I$ at time 0 and must end in $C_G$; a plane flies only listed flights, and a passenger rides the planes (the model of `doc/theory/exact-front.md`, on the graph; in Lean, `FlightGraph` and `GFeasible`). The front of such an instance is stated by a certificate of version 3 (`doc/certificate-format.md`), which `zeno graph FILE --certificate CERT` writes when it certifies the front (`README.md`, Commands).

## Syntax

A text file of lines. Blank lines and lines starting with `#` are ignored. Tokens are separated by spaces. All numbers are non-negative integers written with decimal digits only.

```
zeno-graph 1
graph <n> <t> <p>
c <c_1> ... <c_n>
flights <k>
<from> <to> <duration>        (k lines)
end
```

- `graph`: `n` cities, `t` passengers, `p` planes, with $p \ge 1$ (and $n, t, p \le 100000$). $p \le t$ is not required.
- `c`: the landing cost of each city; a landing at a hub costs nothing.
- `flights`: the flights, one per line. Locations: `0` for $C_I$, `1`..`n` for the cities, `n+1` for $C_G$. Each ordered pair is listed at most once; the flight `a b` says nothing of `b a`.
- Nothing may follow `end`.

The reader (`zeno::readGraphInstance`) rejects a location above `n+1`, a pair listed twice, `p = 0` and a number above $2^{36}$, with the line number.

## Example

The instance of `lean/test/certificates/accepted/v3-graph-hubflight.cert`: one city, a flight between the hubs in both directions, three passengers and two planes.

```
zeno-graph 1
graph 1 3 2
c 2
flights 6
0 1 1
0 2 3
1 0 1
1 2 1
2 0 3
2 1 1
end
```

A clique instance with hub durations $d$, $\bar d$ and a central table is the graph instance with the flights $0 \leftrightarrow i$ of duration $d_i$, $i \leftrightarrow n+1$ of duration $\bar d_i$, and $i \leftrightarrow j$ of duration $d_c(i, j)$, without the flights between the hubs.
