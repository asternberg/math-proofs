#!/bin/bash
# Usage: check_through_ten.sh [formal-conjectures checkout] [open-math-agents checkout]
# Requires the Formal Conjectures problem module and Mathlib to be built.
set -euo pipefail

sumner_dir=$(cd -- "$(dirname -- "$0")/.." && pwd)
checkout_parent=$(cd -- "$sumner_dir/../.." && pwd)
formal_dir=${1:-"$checkout_parent/.lean-env/formal-conjectures"}
upstream_dir=${2:-"$checkout_parent/open-math-agents"}

if [[ -d "$checkout_parent/.lean-env/elan/bin" ]]; then
  export ELAN_HOME=${ELAN_HOME:-"$checkout_parent/.lean-env/elan"}
  export PATH="$ELAN_HOME/bin:$PATH"
fi

upstream_dir=$(cd -- "$upstream_dir" && pwd)
cd -- "$formal_dir"
build_dir=$(mktemp -d "${TMPDIR:-/tmp}/sumner-through-ten.XXXXXX")
printf 'Build artifacts: %s\n' "$build_dir"

source_prefix=SumnerUniversalTournamentConjecture.sumner_conjecture
module_prefix=R_SumnerUniversalTournamentConjecture_sumner_conjecture
mkdir -p "$build_dir/OMAReductions"
cp "$upstream_dir/reductions/$source_prefix.R1.lean" \
  "$build_dir/OMAReductions/${module_prefix}_R1.lean"
cp "$upstream_dir/reductions/$source_prefix.R1.H3.R1.lean" \
  "$build_dir/OMAReductions/${module_prefix}_R1_H3_R1.lean"

# Separate upstream submissions export the same solution name.
sed 's/^theorem OMA\.solution /theorem OMA.sumnerFewLeavesSolution /' \
  "$upstream_dir/proofs/$source_prefix.R1.H1.lean" > "$build_dir/SumnerFewLeaves.lean"
sed 's/^theorem OMA\.solution /theorem OMA.sumnerHeartFourSolution /' \
  "$upstream_dir/proofs/$source_prefix.R1.H3.R1.H1.lean" > "$build_dir/SumnerHeartFour.lean"
cp "$sumner_dir"/{AnalyticOrderTen,HallDeficitBandComplete}.lean "$build_dir/"

lean_path="$build_dir:$(lake env printenv LEAN_PATH)"
check_module() {
  lake env env "LEAN_PATH=$lean_path" lean --root="$build_dir" -DwarningAsError=true \
    -o "$build_dir/$1.olean" "$build_dir/$1.lean"
}

check_module "OMAReductions/${module_prefix}_R1"
check_module "OMAReductions/${module_prefix}_R1_H3_R1"

modules=(SumnerFewLeaves SumnerHeartFour AnalyticOrderTen HallDeficitBandComplete)
pids=()
for module in "${modules[@]}"; do
  check_module "$module" &
  pids+=("$!")
done
failed=0
for index in "${!modules[@]}"; do
  if ! wait "${pids[$index]}"; then
    printf 'Lean failed for %s\n' "${modules[$index]}" >&2
    failed=1
  fi
done
(( failed == 0 ))

cp "$sumner_dir/SumnerInductionStep.lean" "$build_dir/"
check_module SumnerInductionStep

cp "$sumner_dir/SumnerThroughTen.lean" "$build_dir/"
check_module SumnerThroughTen

cat > "$build_dir/Audit.lean" <<'LEAN'
import SumnerThroughTen

/-! Print the axioms of the bounded Sumner statements. -/

#print axioms SumnerOrderTen.sumner_through_ten
#print axioms SumnerOrderTen.sumner_order_ten
LEAN

audit=$(lake env env "LEAN_PATH=$lean_path" lean --root="$build_dir" \
  -DwarningAsError=true "$build_dir/Audit.lean")
printf '%s\n' "$audit"
expected="'SumnerOrderTen.sumner_through_ten' depends on axioms: [propext, Classical.choice, Quot.sound]"$'\n'
expected+="'SumnerOrderTen.sumner_order_ten' depends on axioms: [propext, Classical.choice, Quot.sound]"
[[ "$audit" == "$expected" ]]
