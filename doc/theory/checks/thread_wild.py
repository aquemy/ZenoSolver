"""thread_checks.py on a wilder family of tables with (T) only.

The family `loose` of guarantee_checks.py adds to every central flight an excess of at most K over
the least value that (T) allows. Here the excess is 0 with probability 0.4 and between 1 and 3K
otherwise, so that the triangle inequality fails between cities, through a hub, and for the hub
flights through the other hub, by large amounts. Everything else is thread_checks.py: the family
name to pass is `loose`.

usage (from doc/theory/checks, with ortools; the arguments are those of thread_checks.py):
  python3 thread_wild.py least loose count seed r procs [nmin nmax K pmin pmax out]
  python3 thread_wild.py fronts loose count seed r procs [nmin nmax K pmin pmax out]
  python3 thread_wild.py scale loose count seed procs [nmin nmax K cap out]
`scale` ends with an error if the reduction of the working paper fails on a plan, which happens on
this family (a run of a thread shorter than its direct flight): the report printed before it
lists the plans. These are computations on samples: they check a statement and prove none.
"""
import guarantee_checks as GK

def hubs_inst(rng, n, K, loose):
    d = [rng.randint(1, K) for _ in range(n)]
    db = [rng.randint(1, K) for _ in range(n)]
    D = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            exc = 0 if (not loose or rng.random() < 0.4) else rng.randint(1, 3 * K)
            D[i][j] = D[j][i] = max(1, abs(d[i] - d[j]), abs(db[i] - db[j])) + exc
    return dict(d=d, db=db, D=D)

GK.hubs_inst = hubs_inst
import thread_checks as TC

if __name__ == "__main__":
    TC.main()
