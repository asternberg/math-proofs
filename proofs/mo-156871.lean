import OMAStatements.S_mo_156871
import Mathlib

/-!
# Integral forms of powers of the two-dimensional dihedral representation

At p = 3, a rotation in the ordinary two-dimensional representation of the
dihedral group of order six has cyclotomic polynomial X²+X+1. For any stable
lattice in any direct power, if T is the rotation minus the identity, then
T² = -3(T+1). Lifting a fixed residue vector gives ker(T mod 3) ⊆ im(T mod 3).
Every simple modular subrepresentation is fixed by the rotation, so rank-nullity
bounds the number of independent simples by the multiplicity of the ordinary
representation.

The final independent-family dimension bound generalizes the finite rank-sum
induction of the ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable
reduction R1.H1.R1. The integral lifting argument adapts the
surjectivity and kernel calculation for free-lattice reduction in the ongoing
weak Birch and Swinnerton-Dyer formalization, in card_quot_two_fin_int from
WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R1. Its change of base
to the 3-adic integers uses red_dvd from the same project’s R1.H2.R1.H2.R3.
Both directions of the kernel calculation enter the proof.
-/

noncomputable section
open Finset Module
namespace LatticeCounterexample
/-- Finite independent sup-rank induction adapted from
`ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R1.H1.R1`, lines 1609–1641.
The ambient bound is sharpened to the common containing subspace. -/
lemma sum_finrank_le_of_iSupIndep_in {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Fintype ι] [DecidableEq ι]
    (F : ι → Submodule K V) (hind : iSupIndep F) (S : Submodule K V) (hFS : ∀ i, F i ≤ S) :
    ∑ i : ι, Module.finrank K (F i) ≤ Module.finrank K S := by
  have hfin : ∀ s : Finset ι,
      ∑ i ∈ s, Module.finrank K (F i) = Module.finrank K (⨆ i ∈ s, F i : Submodule K V) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hbot : (⨆ i ∈ (∅ : Finset ι), F i : Submodule K V) = ⊥ := by simp
      rw [Finset.sum_empty, hbot, finrank_bot]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      have hsup : (⨆ i ∈ insert a s, F i : Submodule K V) = F a ⊔ ⨆ i ∈ s, F i := by
        apply le_antisymm
        · refine iSup₂_le (fun i hi => ?_)
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact le_sup_left
          · exact le_trans (le_iSup₂ (f := fun j (_ : j ∈ s) => F j) i his) le_sup_right
        · refine sup_le (le_iSup₂ (f := fun j (_ : j ∈ insert a s) => F j) a (Finset.mem_insert_self a s))
            (iSup₂_le (fun i hi => le_iSup₂ (f := fun j (_ : j ∈ insert a s) => F j) i
              (Finset.mem_insert_of_mem hi)))
      have hdisj : Disjoint (F a) (⨆ i ∈ s, F i) := by
        refine Disjoint.mono_right ?_ (hind a)
        refine iSup₂_le (fun j hj => ?_)
        have hne : j ≠ a := fun heq => ha (heq ▸ hj)
        exact le_iSup₂ (f := fun j (_ : j ≠ a) => F j) j hne
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (F a) (⨆ i ∈ s, F i)
      rw [hdisj.eq_bot, finrank_bot, add_zero, ← hsup] at hadd
      exact hadd.symm
  rw [hfin Finset.univ]
  exact Submodule.finrank_mono (iSup₂_le fun i _ => hFS i)


theorem simple_count_contradiction {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (n : ℕ) (T : V →ₗ[K] V)
    (hdim : Module.finrank K V = 2*n) (hker : LinearMap.ker T ≤ LinearMap.range T)
    (W : Fin (n+1) → Submodule K V) (hw : ∀ i, W i ≠ ⊥) (hind : iSupIndep W)
    (hsub : ∀ i, W i ≤ LinearMap.ker T) : False := by
  have hbound := sum_finrank_le_of_iSupIndep_in W hind _ hsub
  have hrat := T.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_mono hker
  have hlo : n+1 ≤ ∑ i : Fin (n+1), Module.finrank K (W i) := by
    calc n+1 = ∑ _ : Fin (n+1), 1 := by simp
         _ ≤ _ := Finset.sum_le_sum fun i _ => by
           apply Nat.one_le_iff_ne_zero.mpr
           intro h
           exact hw i (Submodule.finrank_eq_zero.mp h)
  omega
end LatticeCounterexample
end

noncomputable section
open Matrix
namespace LatticeCounterexample
abbrev red : (ℤ_[3]) →+* (ZMod 3) := PadicInt.toZMod
variable {I : Type*} [Fintype I] [DecidableEq I]
def rv (v : I → (ℤ_[3])) : I → (ZMod 3) := fun i => red (v i)

omit [DecidableEq I] in
lemma rv_mul (A : Matrix I I (ℤ_[3])) (v : I → (ℤ_[3])) :
    rv (A.mulVec v) = (A.map red).mulVec (rv v) := by
  ext i
  exact red.map_mulVec A v i

omit [Fintype I] [DecidableEq I] in
lemma rv_surj (x : I → (ZMod 3)) : ∃ v : I → (ℤ_[3]), rv v = x := by
  refine ⟨fun i => ((x i).val:(ℤ_[3])), ?_⟩
  ext i
  simp [rv]

/-- Scalar lift used in the in-flight weak BSD reduction, R1.H2.R1.H2.R3 line 74. -/
private lemma red_dvd {z : (ℤ_[3])} (hz : red z = 0) : (3:(ℤ_[3])) ∣ z := by
  change z ∈ RingHom.ker red at hz
  simpa only [red, PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,Nat.cast_ofNat] using hz

omit [Fintype I] [DecidableEq I] in
/-- The coordinate reduction argument from card_quot_two_fin_int in
weakBSD.R1.H3.R1.H3.R3.H3.R1, lines 61–90, applied over the 3-adic integers.
Together with rv_surj this identifies the quotient of the whole lattice. -/
lemma rv_kernel (v : I → (ℤ_[3])) : rv v = 0 ↔ ∃ y : I → (ℤ_[3]), v = (3:(ℤ_[3])) • y := by
  constructor
  · intro hv
    have hdiv (i : I) : (3:(ℤ_[3])) ∣ v i := red_dvd (congrFun hv i)
    choose u hu using hdiv
    exact ⟨u,funext hu⟩
  · rintro ⟨y,rfl⟩
    ext i
    change red (3*y i) = 0
    rw [map_mul,map_ofNat]
    exact zero_mul _

/-- In every integral form of the rational cyclotomic representation, a fixed class
lifts to a multiple of 3 under T. Applying T again identifies it with an image class. -/
theorem fixed_is_image (A T : Matrix I I (ℤ_[3])) (hT : T=A-1)
    (hq : T*T = (-(3:(ℤ_[3]))) • A) (x : I → (ZMod 3)) (hx : (T.map red).mulVec x=0) :
    ∃ v : I → (ZMod 3), (T.map red).mulVec v = x := by
  obtain ⟨u,rfl⟩ := rv_surj x
  have hzero : rv (T.mulVec u) = 0 := (rv_mul T u).trans hx
  obtain ⟨y,he⟩ := (rv_kernel _).mp hzero
  have he2 : T.mulVec (T.mulVec u) = (-(3:(ℤ_[3]))) • A.mulVec u := by
    rw [Matrix.mulVec_mulVec,hq,Matrix.smul_mulVec]
  rw [he,Matrix.mulVec_smul] at he2
  have hy' : T.mulVec y = -(A.mulVec u) := by
    ext i
    have hi := congrFun he2 i
    simp only [Pi.smul_apply,smul_eq_mul,neg_mul] at hi
    exact mul_left_cancel₀ (by norm_num : (3:(ℤ_[3])) ≠ 0) (by simpa using hi)
  have hv : rv (A.mulVec u) = rv u := by
    have h' : rv ((A-1).mulVec u) = 0 := hT ▸ hzero
    rw [Matrix.sub_mulVec,Matrix.one_mulVec] at h'
    ext i
    have hi := congrFun h' i
    change red ((A.mulVec u) i - u i) = 0 at hi
    change red ((A.mulVec u) i) = red (u i)
    exact sub_eq_zero.mp (by simpa only [map_sub] using hi)
  refine ⟨-(rv y), ?_⟩
  rw [Matrix.mulVec_neg, ← rv_mul, hy']
  ext i
  simpa [rv] using congrFun hv i

end LatticeCounterexample
end

noncomputable section
open Matrix
namespace LatticeCounterexample
variable (F : Type*) [CommRing F]
def rot : Matrix (Fin 2) (Fin 2) F := !![0, -1; 1,-1]
def refl : Matrix (Fin 2) (Fin 2) F := !![0,1;1,0]
private def integerAction : DihedralGroup 3 → Matrix (Fin 2) (Fin 2) ℤ
  | .r i => (rot ℤ)^i.val
  | .sr i => refl ℤ * (rot ℤ)^i.val
private def integerModel : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := integerAction
  map_one' := by decide
  map_mul' := by decide +kernel

def s3model : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) F :=
  (Int.castRingHom F).mapMatrix.toMonoidHom.comp integerModel

@[simp] lemma map_rot {E : Type*} [CommRing E] (f : F →+* E) : (rot F).map f = rot E := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot]
@[simp] lemma map_refl {E : Type*} [CommRing E] (f : F →+* E) : (refl F).map f = refl E := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [refl]
@[simp] lemma s3model_r : s3model F (.r 1) = rot F := by
  have h : integerModel (.r 1) = rot ℤ := by decide
  change (integerModel (.r 1)).map (Int.castRingHom F) = _
  rw [h,map_rot]
@[simp] lemma s3model_s : s3model F (.sr 0) = refl F := by
  have h : integerModel (.sr 0) = refl ℤ := by decide
  change (integerModel (.sr 0)).map (Int.castRingHom F) = _
  rw [h,map_refl]

@[simp] lemma map_model {E : Type*} [CommRing E] (f : F →+* E) (g : DihedralGroup 3) :
    (s3model F g).map f = s3model E g := by
  ext i j
  change f ((Int.castRingHom F) (integerModel g i j)) = (Int.castRingHom E) (integerModel g i j)
  simp
lemma rot_poly : rot F * rot F + rot F + 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

end LatticeCounterexample
end

noncomputable section
open Matrix
open OMA.S_mo_156871
namespace LatticeCounterexample
variable {F : Type*} [Field F]
def vR (v : Fin 2 → F) : Fin 2 → F := ![-v 1, v 0-v 1]
def vS (v : Fin 2 → F) : Fin 2 → F := ![v 1,v 0]
omit [Field F] in
private lemma vector_eq {v w : Fin 2 → F} (h0 : v 0=w 0) (h1 : v 1=w 1) : v=w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
lemma anti_of_proper (W : Submodule F (Fin 2 → F)) (hW : W ≠ ⊤)
    (hR : ∀ v ∈ W, vR v ∈ W) (hS : ∀ v ∈ W, vS v ∈ W) {v : Fin 2 → F} (hv : v ∈ W) :
    v 0+v 1=0 := by
  by_contra hn
  have hd : (![1,1] : Fin 2 → F) ∈ W := by
    convert W.smul_mem (v 0+v 1)⁻¹ (W.add_mem hv (hS v hv)) using 1
    apply vector_eq
    · change 1 = (v 0+v 1)⁻¹ * (v 0 + v 1); simp [hn]
    · change 1 = (v 0+v 1)⁻¹ * (v 1 + v 0); rw [add_comm (v 1) (v 0)]; simp [hn]
  have h0 : (![-1,0] : Fin 2 → F) ∈ W := by simpa [vR] using hR _ hd
  have h1 : (![0,-1] : Fin 2 → F) ∈ W := by simpa [vS] using hS _ h0
  apply hW
  apply top_unique
  intro x _
  convert W.add_mem (W.smul_mem (-(x 0)) h0) (W.smul_mem (-(x 1)) h1) using 1
  apply vector_eq <;> simp

lemma abs_lines [CharZero F] (W : Submodule F (Fin 2 → F))
    (hR : ∀ v ∈ W, vR v ∈ W) (hS : ∀ v ∈ W, vS v ∈ W) : W=⊥ ∨ W=⊤ := by
  by_cases h : W=⊤
  · exact Or.inr h
  left
  apply bot_unique
  intro v hv
  have h₀ := anti_of_proper W h hR hS hv
  have h₁ := anti_of_proper W h hR hS (hR v hv)
  change -v 1 + (v 0 - v 1)=0 at h₁
  change v=0
  apply vector_eq
  · change v 0=0; linear_combination (2/3:F)*h₀ + (1/3:F)*h₁
  · change v 1=0; linear_combination (1/3:F)*h₀ - (1/3:F)*h₁
end LatticeCounterexample
end

noncomputable section
open Matrix
open scoped Kronecker
namespace LatticeCounterexample
variable {n d : ℕ}
lemma cyclotomic_transport (R : Matrix (Fin d) (Fin d) (ℚ_[3])) (hR : R*R+R+1=0)
    (A : Matrix (Fin n × Fin d) (Fin n × Fin d) (ℤ_[3]))
    (P : (Matrix (Fin n × Fin d) (Fin n × Fin d) (ℚ_[3]))ˣ)
    (h : P.val * ((1 : Matrix (Fin n) (Fin n) (ℚ_[3])) ⊗ₖ R) =
      A.map (algebraMap (ℤ_[3]) (ℚ_[3])) * P.val) : A*A+A+1=0 := by
  let B := (1 : Matrix (Fin n) (Fin n) (ℚ_[3])) ⊗ₖ R
  let C := A.map (algebraMap (ℤ_[3]) (ℚ_[3]))
  change P.val * B = C * P.val at h
  have hB : B*B+B+1=0 := by
    dsimp [B]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.kronecker_add,
      ← Matrix.one_kronecker_one (m := Fin n) (n := Fin d), ← Matrix.kronecker_add, hR,
      Matrix.kronecker_zero]
  have hC : (C*C+C+1)*P.val=0 := by
    calc
      _ = P.val * (B*B+B+1) := by
        rw [add_mul,add_mul,Matrix.one_mul,mul_add,mul_add,Matrix.mul_one,
          Matrix.mul_assoc C C,← h,← Matrix.mul_assoc C,← h,Matrix.mul_assoc]
      _ = 0 := by rw [hB,Matrix.mul_zero]
  have hz : C*C+C+1=0 := by
    simpa [Matrix.mul_assoc] using congrArg (· * (P⁻¹).val) hC
  apply Matrix.map_injective (show Function.Injective (algebraMap (ℤ_[3]) (ℚ_[3])) from Subtype.coe_injective)
  simpa only [Matrix.map_add _ (map_add _),Matrix.map_mul,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _),C] using hz

lemma cyclotomic_square {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I (ℤ_[3]))
    (hA : A*A+A+1=0) : (A-1)*(A-1) = (-(3:(ℤ_[3]))) • A := by
  calc
    _ = (A*A+A+1)-(A+A+A) := by noncomm_ring
    _ = _ := by
      rw [hA,zero_sub,neg_smul]
      congr 1
      rw [show (3:(ℤ_[3])) = 1+1+1 by norm_num, add_smul,add_smul,one_smul]

end LatticeCounterexample
end

noncomputable section
open Matrix
open OMA.S_mo_156871
namespace LatticeCounterexample
variable {I : Type*} [Fintype I] [DecidableEq I]
private lemma rot_comm_or (g : (DihedralGroup 3)) : ((DihedralGroup.r (1 : ZMod 3))) * g = g * ((DihedralGroup.r (1 : ZMod 3))) ∨ ((DihedralGroup.r (1 : ZMod 3))) * g = (g*((DihedralGroup.r (1 : ZMod 3))))*((DihedralGroup.r (1 : ZMod 3))) := by
  cases g with
  | r z => fin_cases z <;> decide
  | sr z => fin_cases z <;> decide

theorem simple_fixed (a : (DihedralGroup 3) →* Matrix I I (ZMod 3))
    (hNil : (a ((DihedralGroup.r (1 : ZMod 3)))-1)*(a ((DihedralGroup.r (1 : ZMod 3)))-1)=0) (W : Submodule (ZMod 3) (I → (ZMod 3)))
    (hs : simpleSpace (fun g => a g) W) :
    W ≤ LinearMap.ker (a ((DihedralGroup.r (1 : ZMod 3)))-1).mulVecLin := by
  let T := (a ((DihedralGroup.r (1 : ZMod 3)))-1).mulVecLin
  have hfix (v : I → (ZMod 3)) : v ∈ LinearMap.ker T ↔ (a ((DihedralGroup.r (1 : ZMod 3)))).mulVec v=v := by
    simp only [LinearMap.mem_ker, T, Matrix.mulVecLin_apply, Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
  have hk : preservesSpace (fun g => a g) (LinearMap.ker T) := by
    intro g v hv
    apply (hfix _).2
    have h := (hfix v).1 hv
    rw [Matrix.mulVec_mulVec, ← a.map_mul]
    rcases rot_comm_or g with h'|h'
    · rw [h',a.map_mul,← Matrix.mulVec_mulVec,h]
    · rw [h',a.map_mul,a.map_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h,h]
  have hstable : preservesSpace (fun g => a g) (W ⊓ LinearMap.ker T) :=
    fun g v hv => ⟨hs.2.1 g v hv.1,hk g v hv.2⟩
  obtain ⟨v,hvW,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs.1
  have hInt : W ⊓ LinearMap.ker T ≠ ⊥ := by
    have nz {x : I → (ZMod 3)} (hx : x ∈ W ⊓ LinearMap.ker T) (hne : x ≠ 0) : W ⊓ LinearMap.ker T ≠ ⊥ := fun hd => hne (by simpa only [hd, Submodule.mem_bot] using hx)
    by_cases hv : T v = 0
    · exact nz ⟨hvW,hv⟩ hv0
    · apply nz (x := T v) _ hv
      constructor
      · change (a ((DihedralGroup.r (1 : ZMod 3)))-1).mulVec v ∈ W
        rw [Matrix.sub_mulVec,Matrix.one_mulVec]
        exact W.sub_mem (hs.2.1 ((DihedralGroup.r (1 : ZMod 3))) v hvW) hvW
      · change (a ((DihedralGroup.r (1 : ZMod 3)))-1).mulVec ((a ((DihedralGroup.r (1 : ZMod 3)))-1).mulVec v) = 0
        rw [Matrix.mulVec_mulVec,hNil,Matrix.zero_mulVec]
  rcases hs.2.2 _ inf_le_left hstable with he|he
  · exact (hInt he).elim
  · exact inf_eq_left.mp he
end LatticeCounterexample
end

noncomputable section
open Matrix
open scoped Kronecker
open OMA.S_mo_156871
namespace LatticeCounterexample
theorem obstruction {n : ℕ} (σ : (DihedralGroup 3) →* Matrix (Fin n × Fin 2) (Fin n × Fin 2) (ℤ_[3]))
    (R : Matrix (Fin 2) (Fin 2) (ℚ_[3])) (hR : R*R+R+1=0)
    (P : (Matrix (Fin n × Fin 2) (Fin n × Fin 2) (ℚ_[3]))ˣ)
    (hP : P.val * ((1 : Matrix (Fin n) (Fin n) (ℚ_[3])) ⊗ₖ R) =
      (σ ((DihedralGroup.r (1 : ZMod 3)))).map (algebraMap (ℤ_[3]) (ℚ_[3])) * P.val)
    (W : Fin (n+1) → Submodule (ZMod 3) ((Fin n × Fin 2) → (ZMod 3)))
    (hw : ∀ i, simpleSpace (fun g => (σ g).map red) (W i))
    (hi : iSupIndep W) : False := by
  let A := σ ((DihedralGroup.r (1 : ZMod 3)))
  let T := A-1
  let a := red.mapMatrix.toMonoidHom.comp σ
  have hr : T.map red = a ((DihedralGroup.r (1 : ZMod 3)))-1 := by
    change red.mapMatrix (A-1) = red.mapMatrix A - 1
    rw [map_sub,map_one]
  have hq := cyclotomic_square A (cyclotomic_transport R hR A P hP)
  have nil : (a ((DihedralGroup.r (1 : ZMod 3)))-1)*(a ((DihedralGroup.r (1 : ZMod 3)))-1)=0 := by
    rw [← hr, ← Matrix.map_mul]
    change ((A-1)*(A-1)).map red = 0
    rw [hq]
    ext i j
    have hcol := (rv_kernel (fun i => (-(3:(ℤ_[3]))) * A i j)).mpr
      ⟨fun i => -A i j, funext fun i => by simp [neg_mul,mul_neg]⟩
    exact congrFun hcol i
  refine simple_count_contradiction n (T.map red).mulVecLin ?_ ?_ W (fun i => (hw i).1) hi ?_
  · simp [Nat.mul_comm]
  · intro x hx
    exact fixed_is_image A T rfl hq x hx
  · rw [hr]
    exact fun i => simple_fixed a nil _ (hw i)

end LatticeCounterexample
end

noncomputable section
open Matrix
open OMA.S_mo_156871
namespace LatticeCounterexample
private lemma action_eq {F : Type*} [Field F] (W : Submodule F (Fin 2 → F))
    (h : preservesSpace (s3model F) W) :
    (∀ v ∈ W, vR v ∈ W) ∧ (∀ v ∈ W, vS v ∈ W) := by
  have hr (v : Fin 2 → F) : (rot F).mulVec v = vR v := by
    ext i; fin_cases i <;> simp [rot,vR,Matrix.mulVec,dotProduct,Fin.sum_univ_two,sub_eq_add_neg]
  have hs (v : Fin 2 → F) : (refl F).mulVec v = vS v := by
    ext i; fin_cases i <;> simp [refl,vS,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  exact ⟨fun v hv => by simpa only [s3model_r,hr] using h (.r 1) v hv,
    fun v hv => by simpa only [s3model_s,hs] using h (.sr 0) v hv⟩

theorem abs_model (F : Type*) [Field F] [CharZero F] (W : Submodule F (Fin 2 → F))
    (h : preservesSpace (s3model F) W) : W=⊥ ∨ W=⊤ :=
  abs_lines W (action_eq W h).1 (action_eq W h).2

def anti : Submodule (ZMod 3) (Fin 2 → (ZMod 3)) where
  carrier := {v | v 0 + v 1 = 0}
  zero_mem' := by simp
  add_mem' := by intro v w hv hw; change v 0+v 1=0 at hv; change w 0+w 1=0 at hw
                 change v 0+w 0+(v 1+w 1)=0; linear_combination hv+hw
  smul_mem' := by intro a v hv; change v 0+v 1=0 at hv
                  change a*v 0+a*v 1=0; rw [← mul_add,hv,mul_zero]

theorem red_model :
    ∃! W : Submodule (ZMod 3) (Fin 2 → (ZMod 3)), preservesSpace (s3model (ZMod 3)) W ∧ W≠⊥ ∧ W≠⊤ := by
  refine ⟨anti,⟨?_,?_,?_⟩,?_⟩
  · change ∀ (g : DihedralGroup 3) (v : Fin 2 → (ZMod 3)), v 0+v 1=0 →
      ((s3model (ZMod 3) g).mulVec v) 0 + ((s3model (ZMod 3) g).mulVec v) 1 = 0
    decide +kernel
  · intro h
    have hm : (![1,-1] : Fin 2 → (ZMod 3)) ∈ anti := by change 1+(-1:(ZMod 3))=0; decide
    rw [h] at hm
    have hzero : (1:(ZMod 3))=0 := congrFun (show (![1,-1] : Fin 2 → (ZMod 3)) = 0 from hm) 0
    exact one_ne_zero hzero
  · intro h
    have hm : (![1,0] : Fin 2 → (ZMod 3)) ∈ anti := h.symm ▸ Submodule.mem_top
    change (1:(ZMod 3))+0=0 at hm
    exact (one_ne_zero : (1:(ZMod 3)) ≠ 0) (by simpa only [add_zero] using hm)
  · intro W h
    have ha (v : Fin 2 → (ZMod 3)) (hv : v ∈ W) : v 0+v 1=0 :=
      anti_of_proper W h.2.2 (action_eq W h.1).1 (action_eq W h.1).2 hv
    apply le_antisymm (fun v hv => ha v hv)
    obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2.1
    have line : ∀ (v u : Fin 2 → (ZMod 3)), v≠0 → v 0+v 1=0 → u 0+u 1=0 → ∃ c:(ZMod 3), c•v=u := by decide
    intro u hu
    obtain ⟨c,rfl⟩ := line v u hne (ha v hv) hu
    exact W.smul_mem c hv
end LatticeCounterexample
end

open LatticeCounterexample OMA.S_mo_156871
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156871.main) := by
  intro h
  let ρ := s3model ℤ_[3]
  have hab : 0 < 2 ∧ ∀ W : Submodule (AlgebraicClosure ℚ_[3]) (Fin 2 → AlgebraicClosure ℚ_[3]),
      preservesSpace (fun g => ((ρ g).map (algebraMap ℤ_[3] ℚ_[3])).map
        (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3]))) W → W=⊥ ∨ W=⊤ := by
    refine ⟨by decide,?_⟩
    simp only [ρ,map_model]
    exact abs_model _
  have hmod : ∃! W : Submodule (ZMod 3) (Fin 2 → ZMod 3),
      preservesSpace (fun g => (ρ g).map red) W ∧ W≠⊥ ∧ W≠⊤ := by
    simpa only [ρ,map_model] using red_model
  obtain ⟨n,σ,P,_,hP,W,hw,hi⟩ := h 3 (DihedralGroup 3) 2 ρ hab hmod
  apply obstruction σ (rot ℚ_[3]) (rot_poly ℚ_[3]) P _ W hw hi
  simpa only [ρ,s3model_r,map_rot] using hP (.r 1)
