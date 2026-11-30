#!/bin/bash
# Usage: check_hall_linear.sh [formal-conjectures checkout] [open-math-agents checkout]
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
build_dir=$(mktemp -d "${TMPDIR:-/tmp}/sumner-hall-linear.XXXXXX")
printf 'Build artifacts: %s\n' "$build_dir"

source_prefix=SumnerUniversalTournamentConjecture.sumner_conjecture
reduction=OMAReductions/R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1
mkdir -p "$build_dir/OMAReductions"
cp "$upstream_dir/reductions/$source_prefix.R1.lean" "$build_dir/$reduction.lean"
sed 's/^theorem OMA\.solution /theorem OMA.sumnerFewLeavesSolution /' \
  "$upstream_dir/proofs/$source_prefix.R1.H1.lean" > "$build_dir/SumnerFewLeaves.lean"

modules=(HallDeficitBandComplete LowDegreeAndRootSplit HallWeightedCutoff
  HallLinearIngredients HallLinearBudget HallLinearTree HallLinearGreedy HallLinearFinish
  HallLinearPath HallLinearHost HallLinearSeed HallLinearBand)
for module in "${modules[@]}"; do
  cp "$sumner_dir/$module.lean" "$build_dir/"
done

lean_path="$build_dir:$(lake env printenv LEAN_PATH)"
check_module() {
  lake env env "LEAN_PATH=$lean_path" lean --root="$build_dir" -DwarningAsError=true \
    -o "$build_dir/$1.olean" "$build_dir/$1.lean"
}

check_module "$reduction"
check_module SumnerFewLeaves
for module in "${modules[@]}"; do
  check_module "$module"
done

cat > "$build_dir/Audit.lean" <<'LEAN'
import HallLinearBand
import HallLinearPath
import HallWeightedCutoff

/-! Audit the axioms of the semidegree bands and the path connector. -/

#print axioms SumnerHallMaster.embeds_of_hall_weighted_cutoff
#print axioms SumnerHallConnector.embeds_of_linear_semidegree_band
#print axioms SumnerHallConnector.exists_path_avoiding
LEAN

audit=$(lake env env "LEAN_PATH=$lean_path" lean --root="$build_dir" \
  -DwarningAsError=true "$build_dir/Audit.lean")
printf '%s\n' "$audit"
expected="'SumnerHallMaster.embeds_of_hall_weighted_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]"$'\n'
expected+="'SumnerHallConnector.embeds_of_linear_semidegree_band' depends on axioms: [propext, Classical.choice, Quot.sound]"$'\n'
expected+="'SumnerHallConnector.exists_path_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]"
[[ "$audit" == "$expected" ]]
