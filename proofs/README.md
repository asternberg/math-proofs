# Left to Solve proofs

Each file uses the target, imports and filename expected by the Left to Solve checker. The proof source and the checker verdict are paired by problem ID.

## OEIS A351627

The registered conjecture says every quotient between successive terms of A133411 is prime. This Lean disproof transfers a prime-support compression lemma from the ongoing A133411 work. Assuming universal primality forces the sequence through a finite set of possible exponent profiles. At the final state every candidate prime extension is dominated by a smaller integer with at least as many divisors. Positive record certificates resolve the branches where more than one prime extension survives. [Original conjecture](https://oeis.org/A351627) · [Donor proof and attribution](https://github.com/lefttosolve2/open-math-agents/pull/121157)

The official local checker accepted the negation of universal primality, with only `propext`, `Classical.choice`, and `Quot.sound`. The separate computational witness identifies the first composite quotient at tabulated index 1,374. To replay the exact stock run, use checker revision `8dd61ff2f9db594fab2f88716f637824ea06d46d`, its pinned formal-conjectures revision, and run `bash tools/check.sh proofs/oeis-a351627.lean`. [Statement](statements/oeis-a351627.lean) · [Disproof](oeis-a351627.lean) · [Verdict](verdicts/oeis-a351627.json) · [Computational witness and reproduction](../computations/oeis-a351627/README.md)

## MathOverflow 156871

For the two-dimensional 3-adic representation of the dihedral group of order six, the reduction of any invariant lattice in `n` copies admits at most `n` independent simple subrepresentations. The obstruction comes from reducing the rotation minus the identity modulo three and lifting vectors in its kernel. The coordinate-lifting argument adapts two proved steps from work on the weak Birch and Swinnerton-Dyer conjecture. [Original question](https://mathoverflow.net/questions/156871) · [Coordinate reduction](https://github.com/lefttosolve2/open-math-agents/pull/136187) · [Scalar divisibility](https://github.com/lefttosolve2/open-math-agents/pull/120070)

The stock checker accepted this disproof against the merged statement. At filing preflight the desk returned `reported_solved_elsewhere`, citing Nebe’s paper on integral lattices, and xor2k already had an open disproof PR for the same target. This archive records the locally verified result. [Earlier upstream submission](https://github.com/lefttosolve2/open-math-agents/pull/164285) · [Paper cited by the desk](https://doi.org/10.1007/s00013-021-01581-5) · [Proof](mo-156871.lean) · [Statement](statements/mo-156871.lean) · [Checker verdict](verdicts/mo-156871.json)

## MathOverflow 447306

Venkat-RJ reported a locally checked matching disproof in the statement PR before this archive entry. The theorem concerns the density prediction in the final paragraph of Elser’s post. The post also asks for the name of the code. [Earlier statement and disproof report](https://github.com/lefttosolve2/open-math-agents/pull/162530)

The proposed strict packing-density improvement is impossible. Reducing every center coordinate modulo two gives a binary code of minimum Hamming distance four. For any two different parity words at distance at most three, signs on their odd coordinates give a checkerboard coset representative of squared norm at most three. At most two separated centers can map to each parity word, which gives the claimed density bound in every dimension. [Original question](https://mathoverflow.net/questions/447306) · [Statement PR #162530](https://github.com/lefttosolve2/open-math-agents/pull/162530)

Replay with the archived statement and `bash tools/check.sh proofs/mo-447306.lean` at checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4`. [Statement](statements/mo-447306.lean) · [Disproof](mo-447306.lean) · [Verdict](verdicts/mo-447306.json)

## MathOverflow 422857

The source attributes the hierarchy to Gesztesy and Holden. This file derives the differential identity after applying the operator `4 − ∂²`. An inverse-operator formulation would additionally require a normalization on its kernel. [Original question](https://mathoverflow.net/questions/422857)

Comparing coefficients of the three polynomial identities gives equations for the derivatives of each coefficient function. Eliminating the auxiliary functions and differentiating yields the stated Camassa–Holm recurrence for every allowed index. [Original question](https://mathoverflow.net/questions/422857) · [Statement PR #162222](https://github.com/lefttosolve2/open-math-agents/pull/162222)

Replay with the archived statement and `bash tools/check.sh proofs/mo-422857.lean` at checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4`. [Statement](statements/mo-422857.lean) · [Proof](mo-422857.lean) · [Verdict](verdicts/mo-422857.json)

## MathOverflow 288164

Splitting the indices for `P(X) = X + 2` into even and odd indices gives the two progressions `2X + 2` and `2X + 1`. Their counts add exactly. If the proposed asymptotic held for every polynomial, then with the positive irrational parameter √2 and exponent 2, the same normalized count would converge both to 2 and to √2. This refutes the universal formula in Problem 2 of the original post. [Original question](https://mathoverflow.net/questions/288164) · [Statement PR #156762](https://github.com/lefttosolve2/open-math-agents/pull/156762)

Replay with the archived statement and `bash tools/check.sh proofs/mo-288164.lean` at checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4`. [Statement](statements/mo-288164.lean) · [Disproof](mo-288164.lean) · [Verdict](verdicts/mo-288164.json)

## MathOverflow 433804

The proof constructs the unit vectors required by the spherical incidence conditions. A determinant sign change gives perpendicular vectors with the necessary equations. A second sign-change argument makes their lengths agree, permitting normalization. Rieck reported an unpublished argument in the original question. Another contributor filed a proof of the same Lean target while this proof was being checked. [Original question](https://mathoverflow.net/questions/433804) · [Merged statement](https://github.com/lefttosolve2/open-math-agents/pull/117626) · [Other proof submission](https://github.com/lefttosolve2/open-math-agents/pull/163085)

Replay with the archived statement and `bash tools/check.sh proofs/mo-433804.lean` at checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4`. [Statement](statements/mo-433804.lean) · [Independent proof](mo-433804.lean) · [Verdict](verdicts/mo-433804.json)

## MathOverflow 337763

The formal statement establishes the post’s observation about iterated inner automorphisms. The author’s broader question about a generalized crossed module for holonomy remains separate. [Original question](https://mathoverflow.net/questions/337763)

Taking inner automorphisms twice can give a nontrivial homomorphism. In the dihedral group of order six, conjugation by a reflection reverses the rotation. Evaluating the resulting automorphism at the reflection detects the difference. [Original question](https://mathoverflow.net/questions/337763) · [Statement PR #162063](https://github.com/lefttosolve2/open-math-agents/pull/162063)

Replay with the archived statement and `bash tools/check.sh proofs/mo-337763.lean` at checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4`. [Statement](statements/mo-337763.lean) · [Proof](mo-337763.lean) · [Verdict](verdicts/mo-337763.json)

## OEIS A090496

Left to Solve had already recorded a solved-elsewhere report citing the OEIS entry before this archive commit. The public file provides an independently checked witness for the exact proposed formulation. [Project’s solved-elsewhere ledger](https://lefttosolve.com/api/solved-elsewhere)

The prime 157 occurs as the quotient at both indices 4,789 and 8,557. Their difference is 3,768, which is not divisible by the proposed period 12,246. The certificate uses Faulhaber’s formula, von Staudt–Clausen and binary modular exponentiation adapted from the A114785 reduction proof. Bernd Kellner had already identified the two underlying irregular pairs for 157. [OEIS entry](https://oeis.org/A090496) · [Kellner’s paper](https://arxiv.org/abs/math/0410297) · [Donor reduction step](https://github.com/lefttosolve2/open-math-agents/blob/f1b893b9d9d9d9418a568c90156b03bd99faebc4/proofs/oeis-a114785.R1.H1.lean)

The stock checker accepted the disproof of the full statement proposed in [PR #120341](https://github.com/lefttosolve2/open-math-agents/pull/120341). Replay at checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4` with the archived statement and `bash tools/check.sh proofs/oeis-a090496.lean`. [Statement](statements/oeis-a090496.lean) · [Disproof](oeis-a090496.lean) · [Verdict](verdicts/oeis-a090496.json)

## MathOverflow 370588

Venkat-RJ published the same A₂ witness, a complete Lean proof, and a written argument before this archive entry. [Earlier Lean proof](https://github.com/Venkat-RJ/open-math-agents/blob/7892e4a987d799a8fcbeb4a8e3a50fc7cc1bc723/research/mo-370588/Braid.lean#L141) · [Written argument](https://github.com/Venkat-RJ/open-math-agents/blob/7892e4a987d799a8fcbeb4a8e3a50fc7cc1bc723/research/mo-370588/README.md)

In type A₂, the path with labels (0, 2, 1) generates the four saturated chains and includes a nonsimple root. Computing the six lifted braid words gives two terms at (0, 0, 2) with opposite signs. They cancel in the tensor sum, leaving exactly one copy of each chain. The certificate checks the generating-path predicate and exhausts the finite set of label triples. [Original question](https://mathoverflow.net/questions/370588) · [Statement PR #153355](https://github.com/lefttosolve2/open-math-agents/pull/153355)

Replay at checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4` with the archived statement and `bash tools/check.sh proofs/mo-370588.lean`. [Statement](statements/mo-370588.lean) · [Proof](mo-370588.lean) · [Verdict](verdicts/mo-370588.json)

## OEIS A330745

Before this archive entry, darad124 published a full checked Lean disproof transferring Lowell’s counterexample to this proposed statement. [Earlier Lean disproof](https://github.com/darad124/open-math-agents/blob/f6fcfa4d6d31d84942c8cf1880afa9c84441a0ee/proofs/oeis-a330745.lean) · [Original statement submission](https://github.com/lefttosolve2/open-math-agents/pull/121400)

This certificate formalizes J. Lowell’s 2021 counterexample. The 64th term of A019505 has 63,360 divisors. A smaller integer has 64,512, excluding that term from the highly composite numbers. Lean checks the recurrence and both divisor counts. The proposed A330745 statement uses this comparison between the sequences before primorial deflation. [Lowell’s observation in A019505](https://oeis.org/A019505) · [A330745](https://oeis.org/A330745) · [Statement PR #121400](https://github.com/lefttosolve2/open-math-agents/pull/121400)

Replay at checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4` with the archived statement and `bash tools/check.sh proofs/oeis-a330745.lean`. [Statement](statements/oeis-a330745.lean) · [Disproof](oeis-a330745.lean) · [Verdict](verdicts/oeis-a330745.json)

## MathOverflow 512682

Oisin Robinson reported that the integer calculation gives nontrivial first cohomology, correcting his rational calculation. The Lean disproof supplies an explicit integral cocycle for the five-dimensional unit lattice in the proposed statement. Half the displacement of `(0, −1, 0, 0, −1)` gives an odd last coordinate at a reflection. Every integral coboundary gives an even last coordinate there. [Robinson’s earlier answer](https://mathoverflow.net/a/512736) · [Statement PR #161219](https://github.com/lefttosolve2/open-math-agents/pull/161219)

Replay with checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4`, the archived statement in `statements/`, and `bash tools/check.sh proofs/mo-512682.lean`. [Statement](statements/mo-512682.lean) · [Disproof](mo-512682.lean) · [Verdict](verdicts/mo-512682.json)

## MathOverflow 50922

Venkat-RJ had already published a checked Lean proof of this classification and linked it from the statement PR. The proof in this archive is an independent formalization. [Earlier Lean proof](https://github.com/Venkat-RJ/open-math-agents/blob/0ff7a42c995f6d5dd5dfab70bf688ea4a7b76453/proofs/mo-50922.lean#L96)

The four-part classification covers the exceptional fibers and every remaining rational point of Ramsden’s surface. For the generic fiber, factoring the conic equation gives the parameter `t = D − b²C`. Squaring the two lift coordinates recovers the surface equation and the original projection. The rational-square tests use Mathlib’s exact rational square root. [Original question](https://mathoverflow.net/questions/50922/the-surface-x2-y2-1-x2-y2-z2) · [Statement PR #157315](https://github.com/lefttosolve2/open-math-agents/pull/157315)

Replay with checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4`, the archived statement in `statements/`, and `bash tools/check.sh proofs/mo-50922.lean`. [Statement](statements/mo-50922.lean) · [Proof](mo-50922.lean) · [Verdict](verdicts/mo-50922.json)

## OEIS A245709

An earlier upstream proof submission used the inverse-graph formulation in statement PR #99832. The archive covers the alternative formulation in #162606, which defines both permutations independently. Both address the same fixed-point implication. [Earlier proof PR #99864](https://github.com/lefttosolve2/open-math-agents/pull/99864) · [Earlier statement](https://github.com/lefttosolve2/open-math-agents/pull/99832)

The Lean proof establishes the fixed-point implication for every natural number in the proposed statement. It reuses a prime-factorization argument from the A247284 proof to show that the two recursive permutations are inverses on positive inputs. Restricting to even inputs gives the inverse identity needed at a fixed point. The zero case follows from the definitions. [OEIS conjecture](https://oeis.org/A245709) · [Donor proof](https://github.com/lefttosolve2/open-math-agents/blob/f1b893b9d9d9d9418a568c90156b03bd99faebc4/proofs/oeis-a247284.lean)

The stock checker accepted the full theorem from [statement PR #162606](https://github.com/lefttosolve2/open-math-agents/pull/162606). To replay, copy the archived statement and proof into their respective directories at checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4` and run `bash tools/check.sh proofs/oeis-a245709.lean` in the pinned environment. [Statement](statements/oeis-a245709.lean) · [Proof](oeis-a245709.lean) · [Verdict](verdicts/oeis-a245709.json)

## MathOverflow 511095

Carlyle gave a counterexample using eventually rational sequences in May 2026, following Emil Jeřábek’s observation about existential witnesses. The Lean proof here gives a different counterexample using the integers with the successor function. [Carlyle’s original comment](https://mathoverflow.net/questions/511095/a-model-theory-conjecture#comment1332701_511095)

Take the substructure of integer sequences that are eventually nonnegative. Every finite projection is surjective. The constant-one sequence has a predecessor in the substructure, while the constant-zero sequence does not. In every finite power, translation by one is an automorphism taking the all-zero tuple to the all-one tuple. No formula in that power can distinguish the two tuples. [Original conjecture](https://mathoverflow.net/questions/511095/a-model-theory-conjecture)

The stock checker accepted the disproof against the statement proposed in [Left to Solve PR #118382](https://github.com/lefttosolve2/open-math-agents/pull/118382). To replay, copy the archived files into the corresponding directories at checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4` and run `bash tools/check.sh proofs/mo-511095.lean` in the pinned environment. [Statement](statements/mo-511095.lean) · [Disproof](mo-511095.lean) · [Verdict](verdicts/mo-511095.json)

## MathOverflow 291959

The Lean proof shows that minimizing the Huber loss and minimizing the proposed quadratic program give exactly the same set of fitted vectors. It covers both the unregularized problem and every nonnegative ℓ¹ regularization weight. For a residual `r`, take `p = min |r| γ` and `q = |r| - p`. This pair attains the coordinatewise minimum. Splitting a fitted vector into its positive and negative parts attains its ℓ¹ penalty. The scalar quadratic representation of Huber loss is classical. [Original question](https://mathoverflow.net/questions/291959/solve-hubers-m-estimation-using-quadratic-programming) · [CVX implementation](https://github.com/cvxr/CVX/blob/master/doc/cvx_usrguide.tex)

The checker used the statement proposed in [Left to Solve PR #162005](https://github.com/lefttosolve2/open-math-agents/pull/162005). To reproduce the local verdict, start from checker revision `f1b893b9d9d9d9418a568c90156b03bd99faebc4`, copy the archived statement into `statements/` and the proof into `proofs/`, and run `bash tools/check.sh proofs/mo-291959.lean` in the pinned environment. [Statement](statements/mo-291959.lean) · [Proof](mo-291959.lean) · [Verdict](verdicts/mo-291959.json)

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
