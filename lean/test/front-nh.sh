#!/usr/bin/env bash
# The verified front without hand-over against the C++ one (Theorem 6.11):
#  1. for every instance of the given lists (default: the golden instances), write the instance with
#     `zeno --certificate`, and require `zeno-front --no-handover` and `zeno front --no-handover` to
#     print the same front (cost makespan lines by increasing cost);
#  2. the same on COUNT seeded random instances (default 200), symmetric and not, some with zero
#     durations, written as a data file for `zeno -d` and as an instance header for `zeno-front`.
# Usage, from the repository root:
#   bash lean/test/front-nh.sh ZENO ZENO_FRONT [OUT_DIR] [COUNT] [LIST|DATA_DIR ...]
set -u
zeno=$1
front=$2
out=${3:-$(mktemp -d)}
count=${4:-200}
shift 4 2>/dev/null || shift $#
lists=("$@")
if [ ${#lists[@]} -eq 0 ]; then
    lists=("tests/golden/instances.txt|tests/golden/data")
fi
mkdir -p "$out"
status=0
total=0

compare() { # name, zeno arguments..., then the instance file for zeno-front as the last argument
    local name=$1 file=${!#}
    local args=("${@:2:$(($# - 2))}")
    total=$((total + 1))
    if ! "$zeno" "${args[@]}" --no-handover > "$out/$name.expected" 2> "$out/$name.err"; then
        echo "FAIL  $name: zeno ${args[*]} --no-handover failed"
        status=1
        return
    fi
    if ! "$front" --no-handover "$file" > "$out/$name.actual"; then
        echo "FAIL  $name: zeno-front --no-handover failed"
        status=1
        return
    fi
    if cmp -s "$out/$name.expected" "$out/$name.actual"; then
        echo "ok    $name: $(wc -l < "$out/$name.actual" | tr -d ' ') points"
    else
        echo "FAIL  $name: the fronts differ"
        diff "$out/$name.expected" "$out/$name.actual" | head -10
        status=1
    fi
}

for entry in "${lists[@]}"; do
    list=${entry%%|*}
    data=${entry#*|}
    while IFS='|' read -r name args; do
        case "$name" in ''|'#'*) continue ;; esac
        args=${args//@DATA@/$data}
        cert="$out/$name.cert"
        # shellcheck disable=SC2086
        if ! "$zeno" $args --certificate "$cert" > /dev/null; then
            echo "FAIL  $name: zeno $args --certificate failed"
            status=1
            continue
        fi
        # shellcheck disable=SC2086
        compare "$name" $args "$cert"
    done < "$list"
done

# Seeded random instances: data file (d, dbar, c) and instance header, plus their t and p.
python3 - "$out" "$count" <<'EOF'
import random, sys
out, count = sys.argv[1], int(sys.argv[2])
rng = random.Random(20261130)
with open(f"{out}/random.list", "w") as lst:
    for k in range(count):
        n = rng.randint(1, 5)
        t = rng.randint(1, 7)
        p = rng.randint(1, t)
        lo = 0 if rng.random() < 0.2 else 1
        d = [rng.randint(lo, 12) for _ in range(n)]
        db = list(d) if k % 2 == 0 else [rng.randint(lo, 12) for _ in range(n)]
        c = [rng.randint(0, 30) for _ in range(n)]
        name = f"random-{k:03d}"
        with open(f"{out}/{name}.dat", "w") as f:
            f.write(" ".join(map(str, d)) + "\n" + " ".join(map(str, db)) + "\n" + " ".join(map(str, c)) + "\n")
        with open(f"{out}/{name}.inst", "w") as f:
            f.write(f"instance {n} {t} {p}\n")
            f.write("d " + " ".join(map(str, d)) + "\n")
            f.write("dbar " + " ".join(map(str, db)) + "\n")
            f.write("c " + " ".join(map(str, c)) + "\n")
        lst.write(f"{name} {n} {t} {p}\n")
EOF
while read -r name n t p; do
    compare "$name" -n "$n" -t "$t" -p "$p" -d "$out/$name.dat" "$out/$name.inst"
done < "$out/random.list"

echo "$total fronts without hand-over compared"
exit $status
