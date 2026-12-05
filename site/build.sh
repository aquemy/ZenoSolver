#!/usr/bin/env bash
# Build the website into docs/, which GitHub Pages serves from master /docs.
#
#   bash site/build.sh            # query Lean (lean/ built with `lake build`)
#   bash site/build.sh --no-lean  # reuse site/lean-status.json
#
# Needs Python >= 3.11, Quarto, and XeLaTeX for docs/blueprint.pdf. A built `zeno`
# (build/release/zeno) refreshes the help text and the PDDL example; without one the committed
# copies are kept. The claim graph is rebuilt from the git history with the `claimgraph` package
# (Python 3.13, through uv) from $CLAIMGRAPH_SRC (default ~/projects/hother/claimgraph), or from the
# pip requirement in $CLAIMGRAPH_SPEC; without either the committed graph is kept.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$here")"

blueprint_args=()
if [[ "${1:-}" == "--no-lean" ]]; then
    blueprint_args+=(--no-lean)
fi

python3 "$here/gen_blueprint.py" "${blueprint_args[@]+"${blueprint_args[@]}"}"
python3 "$here/gen_pages.py"

# The problem page's plans, the instance fronts and the algorithm page's figures are computed with
# zeno; without a built zeno the committed data is kept.
if [[ -x "$root/build/release/zeno" ]]; then
    for gen in gen_problem.py gen_fronts.py gen_algorithm.py; do
        if [[ -f "$here/$gen" ]]; then
            python3 "$here/$gen"
        fi
    done
else
    echo "build: no build/release/zeno; keeping the committed problem, fronts and algorithm data" >&2
fi

# The benchmark suite's data comes from its release folder ($SUITE_SRC: v1/, selection/, pool/);
# without it the committed site/suite/v1/data/ is kept.
if [[ -n "${SUITE_SRC:-}" ]]; then
    suite_args=(--suite "$SUITE_SRC")
    if [[ -x "$root/build/release/zeno" ]]; then
        suite_args+=(--zeno "$root/build/release/zeno")
    fi
    python3 "$here/gen_suite.py" "${suite_args[@]}"
else
    echo "build: no SUITE_SRC; keeping the committed benchmark suite data" >&2
fi

claimgraph_src="${CLAIMGRAPH_SRC:-$HOME/projects/hother/claimgraph}"
if command -v uv >/dev/null && [[ -d "$claimgraph_src" ]]; then
    uv run --no-project --python 3.13 --with-editable "$claimgraph_src" python "$here/gen_graph.py"
elif command -v uv >/dev/null && [[ -n "${CLAIMGRAPH_SPEC:-}" ]]; then
    uv run --no-project --python 3.13 --with "$CLAIMGRAPH_SPEC" python "$here/gen_graph.py"
else
    echo "graph: claimgraph not available; keeping the committed site/graph/" >&2
fi
sh "$here/fonts/fetch.sh"
quarto render "$here"
touch "$root/docs/.nojekyll"

# docs/ must be self-contained: no link may leave it (repository files are linked on GitHub).
if grep -rlE '(href|src)="(\.\./)+(doc|lean|src|include|bench|tests|site)/' "$root/docs" --include='*.html'; then
    echo "build: the pages above link outside docs/" >&2
    exit 1
fi
# Every link into the blueprint must reach a node. gen_blueprint.py (above) and the `node` shortcode
# fail on an unknown label; this also catches hand-written links to proofs.html#anchor.
python3 - "$root/docs" <<'EOF'
import re, sys
from pathlib import Path
docs = Path(sys.argv[1])
ids = set(re.findall(r'\bid="([^"]+)"', (docs / "proofs.html").read_text(encoding="utf-8")))
bad = sorted({(str(page.relative_to(docs)), anchor) for page in docs.rglob("*.html")
              for anchor in re.findall(r'href="(?:\.{1,2}/)*proofs\.html#([^"]+)"',
                                       page.read_text(encoding="utf-8", errors="replace"))
              if anchor not in ids})
for page, anchor in bad:
    print(f"build: {page} links to proofs.html#{anchor}, which is not on the blueprint", file=sys.stderr)
sys.exit(1 if bad else 0)
EOF
for f in blueprint.pdf graph/claimgraph-viewer.html graph/history-timeline.html instances/fronts.json \
         suite/v1/explorer.js suite/v1/data/index.json suite/v1/data/examples.json; do
    test -f "$root/docs/$f" || { echo "build: docs/$f is missing" >&2; exit 1; }
done
# The budget is this site's own guard, so that growth is seen; GitHub Pages allows far more. Most of
# the growth is the claim-graph viewer: it embeds claimgraph's replay, one frame per knowledge commit,
# and each frame repeats the status of every claim, so the file grows with commits times claims
# (8.1 MB on 2026-12-05: 193 frames of about 200 claims). Frames that store only the changes would
# belong to claimgraph's viewer format. Until then the budget leaves room for it: 24 MiB.
size_kb=$(du -sk "$root/docs" | cut -f1)
if (( size_kb > 24576 )); then
    echo "build: docs/ is ${size_kb} KiB, above the 24 MiB budget" >&2
    exit 1
fi
echo "site: docs/ is ready ($(find "$root/docs" -type f | wc -l | tr -d ' ') files, ${size_kb} KiB)"
