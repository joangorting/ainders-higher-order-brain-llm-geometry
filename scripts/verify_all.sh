#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
HARNESS="${OAI_HARNESS:-$HOME/openai-math-lab/oai_v4341/plane_harness}"
RUN_LEANCHECKER=0
for arg in "$@"; do
  case "$arg" in
    --leanchecker) RUN_LEANCHECKER=1 ;;
    *) echo "Unknown arg: $arg" >&2; exit 2 ;;
  esac
done

if [[ -d "$HOME/openai-math-lab/.elan" ]]; then
  export ELAN_HOME="${ELAN_HOME:-$HOME/openai-math-lab/.elan}"
fi
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

DEP_P2=(CrownJewel3 Cancellation Harmonic Statement HarmonicPremises)
DEP_P4A=(Angles Average CrownJewel1OAIBridge Rate SiteBridge Strong Target Cover Flatten LimitTarget Rectangle Goal Moves Plane Simple Split Columns Wire Graphs Transfer Balanced Limit Weight Obstruction Amplify Select Interpolate Discharge)
DEP_P4B=(PentagramSOS BergNikolaev PentagramOAIBridge PentagramGeometry PentagramOperational PentagramTreeBlindness PentagramOperationalRate FiveGoal AlgebraGoal OneGoal CycleForms FiveSites Independence Waves TraceCurve Separate ClassEval DiagonalLaw)
CORE_TB=(Gate0 Brain QuantumPhiBlindness ClassicalHOIGeometry)
ASTRA62=(Goal62 Orient62 Bound62 Interpolate62 Realize62 SourceGoal62 Entropy62 Source62 Consequences62)

ASTRA63=(Goal63 Basis63 Orbit63 RankGoal63 Rank63 Invisible63 KL63 CertGoal63 Cert63)
ASTRA64=(Goal64 BoundGoal64 Lift64 Basis64 Sign64 Energy64 Spread64 KL64 BinaryGoal64 Binary64)
ASTRA65=(TestGoal65 Test65 Line65 MemoryGoal65 Memory65 Lag65 Sign65 ChainGoal65 Chain65)
DEPS=("${DEP_P2[@]}" "${DEP_P4A[@]}" "${DEP_P4B[@]}")
MODULES=("${CORE_TB[@]}" "${ASTRA62[@]/#/astra62/}" "${ASTRA63[@]/#/astra63/}" "${ASTRA64[@]/#/astra64/}" "${ASTRA65[@]/#/astra65/}")

echo "=== [1/4] Forbidden-token scan across all Lean files ==="
python3 -O -E -B - "$ROOT" "$TMP/expected" "${DEPS[@]/#/deps/}" "${MODULES[@]}" <<'PY'
import re, sys
from collections import Counter
from pathlib import Path

root = Path(sys.argv[1])
files = [root / "lean" / (m + ".lean") for m in sys.argv[3:]]
counts = Counter(f.parent.name for f in files)
if counts != {"deps": 51, "lean": 4, "astra62": 9, "astra63": 9, "astra64": 10, "astra65": 9}:
    raise SystemExit(f"Unexpected build inventory: {counts}")
if len({f.stem for f in files}) != 92 or set(root.rglob("*.lean")) != set(files):
    raise SystemExit("Lean sources and the 92 distinct build targets must match exactly")

bad = re.compile(r"\b(sorry|admit|axiom|unsafe|sorryAx|native_decide|implemented_by|extern)\b")
names = []
for f in files:
    # Respect nested block comments and ignore comment markers in line comments.
    depth = 0
    code = []
    for line in f.read_text().splitlines():
        start = 0
        for match in re.finditer(r"/-|-/|--", line):
            if not depth:
                code.append(line[start:match.start()])
                if match[0] == "--":
                    start = len(line)
                    break
            if match[0] == "/-":
                depth += 1
            elif match[0] == "-/" and depth:
                depth -= 1
            start = match.end()
        if not depth:
            code.append(line[start:])
        code.append("\n")
    if depth:
        raise SystemExit(f"Unclosed block comment in {f}")
    src = " ".join(code)
    m = bad.search(src)
    if m:
        raise SystemExit(f"FORBIDDEN TOKEN {m.group(0)} in {f}")
    if f.parent.name != "deps":
        for decl in re.findall(r"^ *#print +axioms +([\w.]+)", src, re.M):
            namespace = re.search(r"^ *namespace +(\w+)", src, re.M).group(1)
            names.append(f"{namespace}.{decl}")
if (len(names) != 111 or len(set(names)) != 111
        or sum(n.startswith("Ternary.") for n in names) != 17
        or sum(n.startswith("Axes.") for n in names) != 21
        or sum(n.startswith("Bags.") for n in names) != 10
        or sum(n.startswith("Ghost.") for n in names) != 19):
    raise SystemExit("Expected 44 + 17 + 21 + 29 distinct Track B #print axioms targets")
Path(sys.argv[2]).write_text("\n".join(names) + "\n")
print("OK: 92/92 Lean files clean of forbidden tokens.")
PY

echo "=== [2/4] Compile 92 standalone Lean v4.34.1 modules (-DwarningAsError=true) ==="
LP="$(cd "$HARNESS" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$TMP:$LP"
LEAN_VERSION="$(cd "$HARNESS" && lean --version)"
[[ "$LEAN_VERSION" == "Lean (version 4.34.1,"* ]] || { echo "Wrong Lean: $LEAN_VERSION" >&2; exit 1; }

compile_module() {
  local src="$ROOT/lean/$1.lean"
  local mod="${1##*/}"
  echo "  lean $1.lean"
  if ! (cd "$HARNESS" && lake env lean -DwarningAsError=true -R "${src%/*}" -o "$TMP/$mod.olean" "$src") > "$TMP/build.log" 2>&1 ||
     grep -qi 'warning:' "$TMP/build.log"; then
    cat "$TMP/build.log" >&2
    exit 1
  fi
}
for m in "${DEPS[@]}"; do
  compile_module "deps/$m"
done

OUT="$TMP/lean_111_unconditional.stdout"
: > "$OUT"
for m in "${MODULES[@]}"; do
  compile_module "$m"
  cat "$TMP/build.log" >> "$OUT"
done

python3 -O -E -B - "$OUT" "$TMP/expected" <<'PY'
import re, sys
from pathlib import Path

txt = Path(sys.argv[1]).read_text()
expected = Path(sys.argv[2]).read_text().splitlines()
receipt = re.compile(r"'([\w.]+)' depends on axioms: \[propext,\s*Classical\.choice,\s*Quot\.sound\]")
names = receipt.findall(txt)
if receipt.sub("", txt).strip():
    raise SystemExit("Unexpected compiler output or nonstandard axioms:\n" + receipt.sub("", txt).strip())
if len(set(names)) != 111 or names != expected:
    raise SystemExit("Missing, duplicate or unexpected Track B axiom receipts")
print("OK: 111/111 unique Track B receipts (44 + 17 + 21 + 29), exactly [propext, Classical.choice, Quot.sound], zero warnings.")
PY

if [[ "$RUN_LEANCHECKER" -eq 1 ]]; then
  echo "=== [3/4] Independent leanchecker kernel verification on all 41 core Track B modules ==="
  LC_OUT="$TMP/leanchecker.stdout"
  : > "$LC_OUT"
  for path in "${MODULES[@]}"; do
    m="${path##*/}"
    if ! (cd "$HARNESS" && lake env leanchecker "$m") > "$TMP/check.log" 2>&1 ||
       grep -qi 'warning:' "$TMP/check.log"; then
      cat "$TMP/check.log" >&2
      exit 1
    fi
    cat "$TMP/check.log" >> "$LC_OUT"
    echo "leanchecker PASS: $m" | tee -a "$LC_OUT"
  done
  [[ "$(grep -c '^leanchecker PASS:' "$LC_OUT")" -eq 41 ]]
  echo "OK: 41/41 leanchecker PASS"
else
  echo "=== [3/4] Skipping leanchecker (pass --leanchecker to enable) ==="
fi

echo "=== [4/4] Python verification suites (-O -E -B, PYTHONOPTIMIZE=1 hardened) ==="
(cd "$ROOT/python" && python3 -O -E -B verify.py > /dev/null && echo "OK: python/verify.py (23,352 metrics, 2,121 rational witnesses)")
(cd "$ROOT/python" && python3 -O -E -B controls.py > /dev/null && echo "OK: python/controls.py (exact rational Omega & ring controls)")
(cd "$TMP" && python3 -O -E -B "$ROOT/python/finite_certificate.py")
NUMPY_PYTHON="${NUMPY_PYTHON:-python3}"
if ! "$NUMPY_PYTHON" -O -E -B -c 'import numpy' 2>/dev/null && [[ -x "$HOME/venvs/math/bin/python" ]]; then
  NUMPY_PYTHON="$HOME/venvs/math/bin/python"
fi
"$NUMPY_PYTHON" -O -E -B "$ROOT/python/visibility_check.py"

for test in sharp controls; do
  (cd "$TMP" && python3 -O -E -B "$ROOT/python/astra64/$test.py") > "$TMP/$test.stdout"
  cmp "$TMP/$test.stdout" "$ROOT/receipts/astra64_$test.stdout"
  echo "OK: python/astra64/$test.py matches the archived control"
done

# The frozen control reads its input by basename from the working directory.
cp "$ROOT/results/qwen25_and_sensitivity_exact_ipf.json" "$TMP/"
(cd "$TMP" && python3 -O -E -B "$ROOT/python/astra65/controls.py") > "$TMP/astra65_controls.stdout"
cmp "$TMP/astra65_controls.stdout" "$ROOT/receipts/astra65_controls.stdout"
echo "OK: python/astra65/controls.py matches the archived control"

# The IPF drivers write JSON. Replay in isolation to preserve the published receipts.
mkdir -p "$TMP/python" "$TMP/results"
cp "$ROOT/python/verify_astra62_ipf_bridge.py" "$ROOT/python/verify_chennu_exact_ipf.py" "$TMP/python/"
cp "$ROOT/results/chennu_exact_ipf.json" "$TMP/results/"
if [[ -f "$ROOT/results/main.npz" ]]; then
  ln -s "$ROOT/results/main.npz" "$TMP/results/main.npz"
fi
"$NUMPY_PYTHON" -O -E -B "$TMP/python/verify_astra62_ipf_bridge.py"
"$NUMPY_PYTHON" -O -E -B "$TMP/python/verify_chennu_exact_ipf.py"
(cd "$ROOT/python" && python3 -O -E -B verify_empirical_receipts.py)

# Only publish the requested logs after all checks have succeeded.
if [[ -n "${SAVE_AXIOM_LOG:-}" ]]; then
  cp "$OUT" "$SAVE_AXIOM_LOG"
fi
if [[ "$RUN_LEANCHECKER" -eq 1 && -n "${SAVE_LEANCHECKER_LOG:-}" ]]; then
  cp "$LC_OUT" "$SAVE_LEANCHECKER_LOG"
fi
echo "ALL TRACK B VERIFICATIONS PASSED!"
