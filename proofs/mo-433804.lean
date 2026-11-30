import OMAStatements.S_mo_433804
import Mathlib

/-!
# Aligning a colored ring with three prescribed great circles

Michael Rieck posed this problem at https://mathoverflow.net/questions/433804.
The statement in PR #117626 uses the dot products of two perpendicular frame vectors.
The proof below uses the cross product to construct a frame and a real quadratic equation
to normalize its vectors to equal length.

Start with the red unit normal `r`. Set `w = t • (r ⨯₃ u)` with `u` perpendicular
to `r`. For fixed `t` the two remaining incidences are linear constraints on `u`.
Their determinant with the red constraint is quadratic in `t`. The gap bounds show
that it vanishes somewhere between minus one and one. This gives perpendicular
vectors with the second no longer than the first.

The incidence space also contains the pair `(0, green ⨯₃ blue)`, for which the
second vector is longer. Restrict the orthogonality quadratic to a three-dimensional
space containing the two pairs. After a change of coordinates its equation becomes
`x*z = K*y²`. Explicit paths in that cone and the intermediate value theorem give
a nonzero pair of equal lengths. Rescaling gives the requested orthonormal frame.
-/

namespace SphereFrame

/-- A projective null cone of a ternary quadratic connects any two of its projective points.
Here the points are the first and last coordinate axes. -/
theorem null_between (a b c d : ℝ) (G : ℝ × ℝ × ℝ → ℝ) (hG : Continuous G)
    (hP : 0 ≤ G (1, 0, 0)) (hQ : ∀ z : ℝ, z ≠ 0 → G (0, 0, z) ≤ 0) :
    ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      a*x*z + b*x*y + c*y*z + d*y^2 = 0 ∧ G (x,y,z) = 0 := by
  have find (p : ℝ → ℝ × ℝ × ℝ) (hp : Continuous p)
      (start : 0 ≤ G (p 0)) (stop : G (p 1) ≤ 0)
      (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, (p t).1 ≠ 0 ∨ (p t).2.1 ≠ 0 ∨ (p t).2.2 ≠ 0)
      (hz : ∀ t : ℝ, let (x,y,z) := p t; a*x*z+b*x*y+c*y*z+d*y^2=0) :
      ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        a*x*z+b*x*y+c*y*z+d*y^2=0 ∧ G (x,y,z)=0 := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1)
      (hG.comp hp).continuousOn (show 0 ∈ Set.Icc ((G ∘ p) 1) ((G ∘ p) 0) from ⟨stop,start⟩)
    exact (show ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      a*x*z+b*x*y+c*y*z+d*y^2=0 ∧ G (x,y,z)=0 from
      ⟨_,_,_,hn t ht,hz t,he⟩)
  by_cases ha : a = 0
  · apply find (fun t => (1-t, 0, t))
    · fun_prop
    · simpa using hP
    · simpa using hQ 1 one_ne_zero
    · intro t ht; dsimp; by_cases h : t = 0 <;> simp [h]
    · intro t; simp [ha]
  let B := b/a
  let C := c/a
  let K := (b*c/a-d)/a
  have Bc : a*B=b := by dsimp [B]; field_simp
  have Cc : a*C=c := by dsimp [C]; field_simp
  have Kc : a*K=a*B*C-d := by dsimp [K,B,C]; field_simp
  let v (x y z : ℝ) := (x-C*y,y,z-B*y)
  have qv (x y z : ℝ) (hk : x*z=K*y^2) :
      let (i,j,k) := v x y z; a*i*k+b*i*j+c*j*k+d*j^2=0 := by
    dsimp [v]
    rw [← Bc, ← Cc]
    linear_combination a*hk + y^2*Kc
  have nzv (x y z : ℝ) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
      (v x y z).1 ≠ 0 ∨ (v x y z).2.1 ≠ 0 ∨ (v x y z).2.2 ≠ 0 := by
    by_cases hy : y = 0
    · simpa [v,hy] using h
    · exact Or.inr (Or.inl hy)
  by_cases hk : K = 0
  · by_cases hmid : G (v 0 1 0) ≤ 0
    · apply find (fun t => v (1-t) t 0)
      · dsimp [v]; fun_prop
      · simpa [v] using hP
      · simpa using hmid
      · intro t ht; apply nzv; by_cases h : t = 0 <;> simp [h]
      · intro t; apply qv; simp [hk]
    · apply find (fun t => v 0 (1-t) t)
      · dsimp [v]; fun_prop
      · simpa using (le_of_lt (lt_of_not_ge hmid))
      · simpa [v] using hQ 1 one_ne_zero
      · intro t ht; apply nzv; by_cases h : t = 0 <;> simp [h]
      · intro t; apply qv; simp [hk]
  · apply find (fun t => v ((1-t)^2) ((1-t)*t) (K*t^2))
    · dsimp [v]; fun_prop
    · simpa [v] using hP
    · simpa [v] using hQ K hk
    · intro t ht; apply nzv; by_cases h : t = 0 <;> simp [h,hk]
    · intro t; apply qv; ring

end SphereFrame

namespace SphereFrame
open Matrix
abbrev V := Fin 3 → ℝ

def Incidence (r g b : V) (ca sa cb sb : ℝ) (u w : V) : Prop :=
  r ⬝ᵥ u = 0 ∧ ca * (g ⬝ᵥ u) + sa * (g ⬝ᵥ w) = 0 ∧
  cb * (b ⬝ᵥ u) + sb * (b ⬝ᵥ w) = 0

private theorem quad_zeros (a b c : ℝ) (hc : c ≤ 0) (hs : 0 ≤ a+c) :
    ∃ t ∈ Set.Icc (-1:ℝ) 1, a*t^2+b*t+c = 0 := by
  let f (t : ℝ) := a*t^2+b*t+c
  have h : Continuous f := by dsimp [f]; fun_prop
  have h0 : f 0 ≤ 0 := by simpa [f] using hc
  by_cases hp : 0 ≤ f 1
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) h.continuousOn
      (show 0 ∈ Set.Icc (f 0) (f 1) from ⟨h0,hp⟩)
    exact ⟨t, ⟨by linarith [ht.1],ht.2⟩,he⟩
  · have hm : 0 ≤ f (-1) := by dsimp [f] at hp ⊢; nlinarith
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (-1:ℝ) ≤ 0 by norm_num) h.continuousOn
      (show 0 ∈ Set.Icc (f 0) (f (-1)) from ⟨h0,hm⟩)
    exact ⟨t,⟨ht.1,by linarith [ht.2]⟩,he⟩

private theorem double_cross (r g b : V) :
    r ⬝ᵥ ((g ⨯₃ r) ⨯₃ (b ⨯₃ r)) = (r ⬝ᵥ r) * (r ⬝ᵥ (g ⨯₃ b)) := by
  simp_rw [cross_apply, vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  ring

private theorem det_formula (r g b : V) (ca sa cb sb t : ℝ) (hr : r ⬝ᵥ r = 1) :
    r ⬝ᵥ ((ca • g + (t*sa) • (g ⨯₃ r)) ⨯₃ (cb • b + (t*sb) • (b ⨯₃ r))) =
      (r ⬝ᵥ (g ⨯₃ b)) * (ca*cb + t^2*sa*sb) +
      t*(ca*sb*(r ⬝ᵥ (g ⨯₃ (b ⨯₃ r))) + sa*cb*(r ⬝ᵥ ((g ⨯₃ r) ⨯₃ b))) := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, dotProduct_add,
    dotProduct_smul, smul_eq_mul, double_cross, hr, one_mul]
  ring

theorem short_frame (r g b : V) (ca sa cb sb : ℝ)
    (hr : r ⬝ᵥ r = 1) (h0 : ca*cb ≤ 0) (h1 : 0 ≤ ca*cb + sa*sb) :
    ∃ u w : V, u ≠ 0 ∧ u ⬝ᵥ w = 0 ∧ w ⬝ᵥ w ≤ u ⬝ᵥ u ∧
      Incidence r g b ca sa cb sb u w := by
  let A := r ⬝ᵥ (g ⨯₃ b)
  let B := ca*sb*(r ⬝ᵥ (g ⨯₃ (b ⨯₃ r))) + sa*cb*(r ⬝ᵥ ((g ⨯₃ r) ⨯₃ b))
  obtain ⟨t,ht,hd⟩ : ∃ t ∈ Set.Icc (-1:ℝ) 1,
      A*(ca*cb+t^2*sa*sb)+t*B=0 := by
    by_cases hA : A=0
    · exact ⟨0,by constructor <;> norm_num,by simp [hA]⟩
    · obtain ⟨t,ht,h⟩ := quad_zeros (sa*sb) (B/A) (ca*cb) h0 (by linarith)
      refine ⟨t,ht,?_⟩
      field_simp [hA] at h
      linear_combination h
  let v := ca • g + (t*sa) • (g ⨯₃ r)
  let v' := cb • b + (t*sb) • (b ⨯₃ r)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![r,v,v']
  have hM : M.det = 0 := by
    change Matrix.det ![r,v,v'] = 0
    rw [← triple_product_eq_det]
    exact (det_formula _ _ _ _ _ _ _ _ hr).trans hd
  obtain ⟨u,hu,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  have er : r ⬝ᵥ u=0 := congrFun he 0
  have eg : v ⬝ᵥ u=0 := congrFun he 1
  have eb : v' ⬝ᵥ u=0 := congrFun he 2
  refine ⟨u, t • (r ⨯₃ u), hu, ?_, ?_, er, ?_, ?_⟩
  · rw [dotProduct_smul, dot_cross_self, smul_zero]
  · have hnn : 0 ≤ u ⬝ᵥ u := by simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    have hsq : t*t ≤ 1 := by nlinarith [mul_nonneg (by linarith [ht.1] : 0≤t+1) (by linarith [ht.2] : 0≤1-t)]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, cross_dot_cross, hr, er, one_mul, zero_mul, sub_zero]
    nlinarith [mul_nonneg hnn (by linarith : 0≤1-t*t)]
  · simp only [v, add_dotProduct, smul_dotProduct, smul_eq_mul] at eg
    rw [dotProduct_smul, smul_eq_mul, triple_product_permutation g r u, triple_product_permutation r u g,
      dotProduct_comm u (g ⨯₃ r)]
    linear_combination eg
  · simp only [v', add_dotProduct, smul_dotProduct, smul_eq_mul] at eb
    rw [dotProduct_smul, smul_eq_mul, triple_product_permutation b r u, triple_product_permutation r u b,
      dotProduct_comm u (b ⨯₃ r)]
    linear_combination eb

end SphereFrame

namespace SphereFrame
open Matrix

private lemma self_pos {u : V} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  have h : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  exact lt_of_le_of_ne h (fun he => hu (dotProduct_self_eq_zero.mp he.symm))

private theorem add_inc {r g b u w v z : V} {ca sa cb sb : ℝ}
    (h : Incidence r g b ca sa cb sb u w) (h' : Incidence r g b ca sa cb sb v z) :
    Incidence r g b ca sa cb sb (u+v) (w+z) := by
  obtain ⟨hr,hg,hb⟩ := h
  obtain ⟨hr',hg',hb'⟩ := h'
  simp only [Incidence,dotProduct_add,hr,hr',add_zero,true_and]
  constructor <;> linarith

private theorem smul_inc {r g b u w : V} {ca sa cb sb : ℝ}
    (h : Incidence r g b ca sa cb sb u w) (a : ℝ) :
    Incidence r g b ca sa cb sb (a • u) (a • w) := by
  obtain ⟨hr,hg,hb⟩ := h
  simp only [Incidence,dotProduct_smul,smul_eq_mul,hr,mul_zero,true_and]
  constructor
  · linear_combination a*hg
  · linear_combination a*hb

theorem complete_frame (r g b : V) (ca sa cb sb : ℝ)
    (hr : r ⬝ᵥ r=1) (hg : g ⬝ᵥ g=1) (hb : b ⬝ᵥ b=1) (hgb : |g ⬝ᵥ b|<1)
    (hsa : sa ≠ 0) (hsb : sb ≠ 0) (h0 : ca*cb ≤ 0) (h1 : 0 ≤ ca*cb+sa*sb) :
    ∃ u w : V, u ⬝ᵥ u = 1 ∧ w ⬝ᵥ w = 1 ∧ u ⬝ᵥ w = 0 ∧
      Incidence r g b ca sa cb sb u w := by
  obtain ⟨u,w,hu,how,hw,hi⟩ := short_frame r g b ca sa cb sb hr h0 h1
  let q := g ⨯₃ b
  let v := r ⨯₃ u
  let m := g ⬝ᵥ b
  have hdet : 0 < 1 - m*m := by
    obtain ⟨l,h⟩ := abs_lt.mp hgb
    dsimp [m]
    nlinarith [mul_pos (by linarith : 0 < 1 + g ⬝ᵥ b) (by linarith : 0 < 1 - g ⬝ᵥ b)]
  have qq : q ⬝ᵥ q = 1-m*m := by simp [q,m,cross_dot_cross,hg,hb,dotProduct_comm b g]
  have vv : v ⬝ᵥ v = u ⬝ᵥ u := by simp [v,cross_dot_cross,hr,hi.1]
  have uv : u ⬝ᵥ v = 0 := dot_cross_self _ _
  have vu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm,uv]
  have hn := self_pos hu
  have qinc : Incidence r g b ca sa cb sb 0 q := by
    simp [Incidence,q,dot_self_cross,dot_cross_self]
  let h := -(ca*(g ⬝ᵥ v))/sa
  let k := -(cb*(b ⬝ᵥ v))/sb
  let l := (h-m*k)/(1-m*m)
  let n := (k-m*h)/(1-m*m)
  let w' := l • g + n • b
  have eg : g ⬝ᵥ w' = h := by
    simp only [w',dotProduct_add,dotProduct_smul,smul_eq_mul,hg,mul_one]
    change l + n*m = h
    calc
      _ = ((h-m*k)+(k-m*h)*m)/(1-m*m) := by dsimp [l,n]; ring
      _ = h := (div_eq_iff hdet.ne').2 (by ring)
  have eb : b ⬝ᵥ w' = k := by
    simp only [w',dotProduct_add,dotProduct_smul,smul_eq_mul,hb,mul_one,dotProduct_comm b g]
    change l*m + n = k
    calc
      _ = ((h-m*k)*m+(k-m*h))/(1-m*m) := by dsimp [l,n]; ring
      _ = k := (div_eq_iff hdet.ne').2 (by ring)
  have vi : Incidence r g b ca sa cb sb v w' := by
    refine ⟨dot_self_cross _ _, ?_, ?_⟩
    · rw [eg]; dsimp [h]; field_simp <;> ring
    · rw [eb]; dsimp [k]; field_simp <;> ring
  let U (p : ℝ × ℝ × ℝ) := p.1 • u + p.2.1 • v
  let W (p : ℝ × ℝ × ℝ) := p.1 • w + p.2.1 • w' + p.2.2 • q
  let G (p : ℝ × ℝ × ℝ) := (U p) ⬝ᵥ (U p) - (W p) ⬝ᵥ (W p)
  have cont : Continuous G := by
    dsimp [G,U,W,dotProduct]; fun_prop
  have hp : 0 ≤ G (1,0,0) := by simpa [G,U,W] using sub_nonneg.mpr hw
  have hq (z : ℝ) (_ : z ≠ 0) : G (0,0,z) ≤ 0 := by
    simp [G,U,W,smul_dotProduct,dotProduct_smul,smul_eq_mul,qq]
    nlinarith [mul_nonneg (sq_nonneg z) hdet.le]
  obtain ⟨x,y,z,hxyz,orth,hval⟩ :=
    null_between (u ⬝ᵥ q) (u ⬝ᵥ w' + v ⬝ᵥ w) (v ⬝ᵥ q) (v ⬝ᵥ w') G cont hp hq
  let p := (x,y,z)
  have o : U p ⬝ᵥ W p = 0 := by
    simp only [p,U,W,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,how]
    linear_combination orth
  have eq : U p ⬝ᵥ U p = W p ⬝ᵥ W p := sub_eq_zero.mp hval
  have pos : 0 < U p ⬝ᵥ U p := by
    apply self_pos
    intro hz
    have hx := congrArg (fun a : V => a ⬝ᵥ u) hz
    have hy := congrArg (fun a : V => a ⬝ᵥ v) hz
    simp only [p,U,add_dotProduct,smul_dotProduct,smul_eq_mul,vu,uv,vv,mul_zero,
      zero_add,add_zero,zero_dotProduct] at hx hy
    have x0 := (mul_eq_zero.mp hx).resolve_right hn.ne'
    have y0 := (mul_eq_zero.mp hy).resolve_right hn.ne'
    have hzz : z ≠ 0 := by simpa [x0,y0] using hxyz
    have eW : W p = z • q := by simp [W,p,x0,y0]
    rw [hz, zero_dotProduct, eW, smul_dotProduct, dotProduct_smul, qq] at eq
    exact (mul_ne_zero hzz (mul_ne_zero hzz hdet.ne')) eq.symm
  let s := (Real.sqrt (U p ⬝ᵥ U p))⁻¹
  have hs : s*(s*(U p ⬝ᵥ U p))=1 := by
    have hroot := Real.sq_sqrt pos.le
    have hpos := Real.sqrt_pos.mpr pos
    dsimp [s]; field_simp <;> nlinarith
  have inc : Incidence r g b ca sa cb sb (U p) (W p) := by
    have hl := add_inc (add_inc (smul_inc hi x) (smul_inc vi y)) (smul_inc qinc z)
    simpa [p,U,W] using hl
  refine ⟨s • U p,s • W p,?_,?_,?_,smul_inc inc s⟩
  · simpa only [smul_dotProduct,dotProduct_smul,smul_eq_mul] using hs
  · simpa only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← eq] using hs
  · simp [smul_dotProduct,dotProduct_smul,o]

end SphereFrame


open Matrix SphereFrame

theorem OMA.solution : type_of% @OMA.S_mo_433804.main := by
  intro r g b hr hg hb _ hgb _ a b' ha hab hbp ha2 hgap hb2
  have hs₁ := Real.sin_pos_of_pos_of_lt_pi ha (hab.trans hbp)
  have hs₂ := Real.sin_pos_of_pos_of_lt_pi (ha.trans hab) hbp
  have hc₁ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (show -(Real.pi/2) ≤ a by linarith [Real.pi_pos]) ha2
  have hc₂ := Real.cos_nonpos_of_pi_div_two_le_of_le
    (show Real.pi/2 ≤ b' by linarith) (by linarith [Real.pi_pos])
  have gap := Real.cos_nonneg_of_mem_Icc
    (show a-b' ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [Real.pi_pos])
  rw [Real.cos_sub] at gap
  obtain ⟨u,w,hu,hw,huw,hi⟩ :=
    complete_frame r g b (Real.cos a) (Real.sin a) (Real.cos b') (Real.sin b') hr hg hb
      hgb hs₁.ne' hs₂.ne' (mul_nonpos_of_nonneg_of_nonpos hc₁ hc₂) gap
  exact ⟨u,w,hu,hw,huw,hi.1,
    by simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul] using hi.2.1,
    by simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul] using hi.2.2⟩
