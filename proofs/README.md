# Left to Solve proofs

Each file uses the target, imports and filename expected by the Left to Solve checker. The proof source and the checker verdict are paired by problem ID.

## MathOverflow 194573

There is a finite almost simple group with an element of order three that normalizes no nontrivial 2-subgroup. Take the group of determinant-one matrices of size two over the field of eight elements. Its center is trivial, so simplicity of the projective group gives simplicity of the matrix group.

The element with rows `(0, 1)` and `(1, 1)` has order three. If it normalized a nontrivial 2-subgroup, that subgroup would contain both an involution and its conjugate by this matrix. Their product would have 2-power order and hence trace zero. For an involution with off-diagonal entries `b` and `c`, the trace calculation gives `b² + bc + c² = 0`. Cubing is injective in the field of eight elements. It follows that `b = c = 0`, and the determinant then forces the involution to be the identity. [Problem and statement](https://lefttosolve.com/p/mo-194573)

The proof uses `jaredwilder`’s `LTS1052S4D.prime_order` from the Erdős 1052 reduction to turn the matrix's cube calculation into an exact order. The argument that extracts an involution adapts the finite 2-group argument in the ConjugacyClassSizes reduction by `gdyan2022`. [Erdős 1052 source](https://github.com/lefttosolve2/open-math-agents/blob/6031e84f601a49971f047757106c73c3cd7dd3da/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R2.H1.R1.lean#L28) · [ConjugacyClassSizes source](https://github.com/lefttosolve2/open-math-agents/blob/6b1270ce5d0b7f918964400c374fad4fc8afb900/reductions/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R1.H1.R1.lean#L3917)

## OEIS A084318, reduction 1, step H1

For each starting integer from 1 through 100, repeatedly concatenating the distinct prime factors in increasing order eventually reaches a fixed point. The certificate covers 217 transitions, including a 64-step trajectory starting at 91. The conjecture for larger initial values remains a separate obligation. The Left to Solve desk flagged the finite task as already reported elsewhere. [Target](https://lefttosolve.com/p/oeis-a084318.R1.H1) · [Trajectory data](https://oeis.org/A084319/b084319.txt)

The elliptic primality certificate verifier comes from work by Yusuke Hayashi on the A38771 reduction and credits the Hex ECPP development. The Lucas certificate verifier comes from `i-kacba`’s proof of an A114785 reduction step. Both sources are credited in the Lean file. [Elliptic certificate source](https://github.com/lefttosolve2/open-math-agents/blob/4cfb23dfa5846fed840353c31bbe1422612fc29a/proofs/OeisA38771.conjecture2.R1.H1.R1.H4.lean) · [Lucas certificate source](https://github.com/lefttosolve2/open-math-agents/blob/cd47f53da06058f294fceeddcb3b221bee961798/proofs/oeis-a114785.R1.H1.lean)

## Replay

In an isolated checkout of `lefttosolve2/open-math-agents` at `c3b023867efb6cb5c2e0d164c326bec2e7fc8373`, prepare the formal-conjectures checkout and Mathlib cache as described in the upstream verification guide. Copy the two Lean files into its `proofs/` directory, then run the checker with Bash 5. It compiles the root-qualified target and checks the axioms of `OMA.solution`. [Upstream verification guide](https://github.com/lefttosolve2/open-math-agents/blob/c3b023867efb6cb5c2e0d164c326bec2e7fc8373/VERIFY.md)

```sh
bash tools/check.sh proofs/mo-194573.lean /tmp/mo-194573.json
bash tools/check.sh proofs/oeis-a084318.R1.H1.lean /tmp/a084318.json
```
