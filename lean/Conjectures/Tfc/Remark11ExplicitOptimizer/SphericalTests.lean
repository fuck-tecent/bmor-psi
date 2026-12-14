import Conjectures.Tfc.Remark11SphereTransport
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Polynomial tests on the unit sphere

Separate off one harmonic summand by solving the homogeneous equation
c Q + |X|² ΔQ = P. Differentiation lowers the degree by two and increases
the positive coefficient, so the recursion terminates at a harmonic polynomial.
Stone–Weierstrass and L² density then extend the spherical eigenvalue
identities to the upper energy bound for bounded reflection-invariant tests.
-/

noncomputable section
open MvPolynomial
namespace TfcTf000.SphericalTests

variable {d k : ℕ}

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ
def radSq (d : ℕ) : Poly d := ∑ i : Fin d, X i ^ 2

def lap (p : Poly d) : Poly d := ∑ i, pderiv i (pderiv i p)

private theorem homogeneous_lap {p : Poly d} (hp : p.IsHomogeneous k) :
    (lap p).IsHomogeneous (k-2) := by
  unfold lap
  exact IsHomogeneous.sum _ _ _ fun i _ => (hp.pderiv (i := i)).pderiv (i := i)

private theorem homogeneous_radSq (d : ℕ) : (radSq d).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow (R := ℝ) i 2

private theorem lap_small {p : Poly d} (hp : p.IsHomogeneous k) (hk : k < 2) : lap p = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : (pderiv i p).IsHomogeneous 0 := by
    simpa only [show k-1=0 by omega] using hp.pderiv (i := i)
  have he : pderiv i p = C ((pderiv i p).coeff 0) :=
    (homogeneousComponent_eq_self h).symm.trans (homogeneousComponent_zero _)
  rw [he,pderiv_C]

private theorem lap_sub (p q : Poly d) : lap (p-q) = lap p - lap q := by
  simp only [lap,map_sub,Finset.sum_sub_distrib]

private theorem lap_scale (c : ℝ) (p : Poly d) : lap (C c * p) = C c * lap p := by
  simp only [lap,pderiv_C_mul,Finset.mul_sum]

private theorem pd_radSq (i : Fin d) : pderiv i (radSq d) = 2 * X i := by
  simp [radSq,map_sum,pderiv_X,Pi.single_apply]

private theorem lap_product {p : Poly d} (hp : p.IsHomogeneous k) :
    lap (radSq d * p) = C (2*(d:ℝ)+4*k)*p + radSq d * lap p := by
  have h (i : Fin d) : pderiv i (pderiv i (radSq d*p)) =
      2*p+4*(X i*pderiv i p)+radSq d*pderiv i (pderiv i p) := by
    rw [pderiv_mul,pd_radSq,map_add,pderiv_mul,pderiv_mul,pderiv_mul,pd_radSq,pderiv_X_self,
      show pderiv i (2 : Poly d) = 0 by rw [show (2 : Poly d) = 1+1 by ring,map_add,pderiv_one,add_zero]]
    ring
  unfold lap
  simp only [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Finset.mul_sum,hp.sum_X_mul_pderiv,nsmul_eq_mul,map_add,map_mul,map_natCast,map_ofNat]
  ring

private theorem lift_lap {p : Poly d} (hp : p.IsHomogeneous k) {c : ℝ} (hc : 0 < c) :
    ∃ q : Poly d, q.IsHomogeneous k ∧ C c*q + radSq d * lap q = p := by
  induction k using Nat.strong_induction_on generalizing p c with
  | ind k ih =>
    by_cases hk : k < 2
    · refine ⟨C c⁻¹*p,hp.C_mul _,?_⟩
      rw [lap_scale,lap_small hp hk,mul_zero,mul_zero,add_zero,← mul_assoc,← map_mul,
        mul_inv_cancel₀ hc.ne',map_one,one_mul]
    let w := 2*(d:ℝ) + 4*((k-2:ℕ):ℝ)
    obtain ⟨s,hs,he⟩ := ih (k-2) (by omega) (homogeneous_lap hp)
      (show 0 < c+w by unfold w; positivity)
    have h₁ : (radSq d*s).IsHomogeneous k := by
      simpa only [show 2+(k-2) = k by omega] using (homogeneous_radSq d).mul hs
    let q := C c⁻¹ * (p - radSq d*s)
    have h₂ : lap q = s := by
      unfold q
      rw [lap_scale,lap_sub,lap_product hs,← he,map_add,add_mul]
      change C c⁻¹ * (C c*s + C w*s + radSq d*lap s - (C w*s+radSq d*lap s)) = s
      rw [add_assoc,add_sub_cancel_right,← mul_assoc,← map_mul,inv_mul_cancel₀ hc.ne',
        map_one,one_mul]
    refine ⟨q,(hp.sub h₁).C_mul _,?_⟩
    rw [h₂]
    unfold q
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hc.ne',map_one,one_mul,sub_add_cancel]

theorem harmonic_split (hd : 0 < d) {p : Poly d} (hp : p.IsHomogeneous k) (hk : 2 ≤ k) :
    ∃ h q : Poly d, h.IsHomogeneous k ∧ lap h = 0 ∧ q.IsHomogeneous (k-2) ∧
      p = h + radSq d*q := by
  obtain ⟨q,hq,he⟩ := lift_lap (homogeneous_lap hp)
    (show 0 < 2*(d:ℝ)+4*((k-2:ℕ):ℝ) by positivity)
  have h₀ : (radSq d*q).IsHomogeneous k := by
    simpa only [show 2+(k-2) = k by omega] using (homogeneous_radSq d).mul hq
  exact ⟨p - radSq d*q,q,hp.sub h₀,by rw [lap_sub,lap_product hq,he,sub_self],
    hq, (sub_add_cancel p _).symm⟩

/-- Keep the finite expansion indexed by degree so that different
summands have distinct eigenvalues in the spherical kernel formula. -/
def Expansion (p : Poly d) : Prop :=
  ∃ s : Finset ℕ, ∃ H : ℕ → Poly d,
    (∀ i ∈ s, (H i).IsHomogeneous i ∧ lap (H i) = 0) ∧
    ∀ z : Fin d → ℝ, (∑ i, z i^2) = 1 → eval z p = ∑ i ∈ s, eval z (H i)

private theorem Expansion.add {p q : Poly d} (hp : Expansion p) (hq : Expansion q) :
    Expansion (p+q) := by
  obtain ⟨s,F,hF,he⟩ := hp
  obtain ⟨t,G,hG,hg⟩ := hq
  let A := fun i => if i ∈ s then F i else 0
  let B := fun i => if i ∈ t then G i else 0
  refine ⟨s ∪ t,fun i => A i+B i,?_,?_⟩
  · intro i _
    have h (r : Finset ℕ) (H : ℕ → Poly d) (hr : ∀ j ∈ r, (H j).IsHomogeneous j ∧ lap (H j) = 0) :
        (if i ∈ r then H i else 0).IsHomogeneous i ∧ lap (if i ∈ r then H i else 0) = 0 := by
      by_cases hi : i ∈ r
      · simpa only [hi,ite_true] using hr i hi
      · simp [hi,isHomogeneous_zero,lap]
    have ha : (A i).IsHomogeneous i ∧ lap (A i) = 0 := h s F hF
    have hb : (B i).IsHomogeneous i ∧ lap (B i) = 0 := h t G hG
    refine ⟨ha.1.add hb.1,?_⟩
    rw [show lap (A i+B i) = lap (A i)+lap (B i) by simp [lap,Finset.sum_add_distrib],
      ha.2,hb.2,zero_add]
  · intro z hz
    simp only [map_add,Finset.sum_add_distrib]
    rw [he z hz,hg z hz]
    congr 1
    · calc
        _ = ∑ i ∈ s, eval z (A i) := Finset.sum_congr rfl fun i hi => by simp [A,hi]
        _ = _ := Finset.sum_subset Finset.subset_union_left (by intro i _ hi; simp [A,hi])
    · calc
        _ = ∑ i ∈ t, eval z (B i) := Finset.sum_congr rfl fun i hi => by simp [B,hi]
        _ = _ := Finset.sum_subset Finset.subset_union_right (by intro i _ hi; simp [B,hi])

private theorem expand_homogeneous (hd : 0 < d) {p : Poly d} (hp : p.IsHomogeneous k) :
    Expansion p := by
  have hbase {m : ℕ} (g : Poly d) (hg : g.IsHomogeneous m) (he : lap g = 0) :
      Expansion g :=
    ⟨{m},fun _ => g,by simpa using And.intro hg he,by simp⟩
  induction k using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    rcases lt_or_ge k 2 with hk|hk
    · exact hbase p hp (lap_small hp hk)
    obtain ⟨h,q,hh,hl,hq,he⟩ := harmonic_split hd hp hk
    rw [he]
    apply (hbase h hh hl).add
    obtain ⟨s,H,hH,hz⟩ := ih (k-2) (by omega) hq
    refine ⟨s,H,hH,fun z h₁ => ?_⟩
    rw [map_mul,hz z h₁]
    simp [radSq,h₁]

theorem expand_on_sphere (hd : 0 < d) (p : Poly d) : Expansion p := by
  have h (s : Finset ℕ) : Expansion (∑ i ∈ s, homogeneousComponent i p) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨∅,fun _ => 0,by simp,by simp⟩
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (expand_homogeneous hd (homogeneousComponent_isHomogeneous a p)).add ih
  simpa only [sum_homogeneousComponent] using h (Finset.range (p.totalDegree+1))

/-! ### Testing a spectral bound on finite expansions -/

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem diag_sum (s : Finset ℕ) (e : ℕ → V)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪e i,e j⟫ = 0) :
    ‖∑ i ∈ s, e i‖^2 = ∑ i ∈ s, ‖e i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi (fun j hj hji => ho i hi j hj hji.symm),
    real_inner_self_eq_norm_sq]

private theorem finite_bound (s : Finset ℕ) (e : ℕ → V)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪e i,e j⟫ = 0)
    (u y : V) {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hc : ∀ i ∈ s, |c i| ≤ 1)
    (hy : ∀ i ∈ s, ⟪y,e i⟫ = r*c i*⟪u,e i⟫) :
    ⟪y,∑ i ∈ s, e i⟫ ≤ r*‖u‖*‖∑ i ∈ s, e i‖ := by
  let z := fun i => c i • e i
  have hz : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪z i,z j⟫ = 0 := by
    intro i hi j hj hij
    simp only [z,real_inner_smul_left,real_inner_smul_right,ho i hi j hj hij,mul_zero]
  have hn : ‖∑ i ∈ s, z i‖ ≤ ‖∑ i ∈ s, e i‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [diag_sum s z hz,diag_sum s e ho]
    refine Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [show z i = c i • e i from rfl,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc i hi)
  have he : ⟪y,∑ i ∈ s, e i⟫ = r*⟪u,∑ i ∈ s, z i⟫ := by
    rw [inner_sum,inner_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hy i hi,show z i = c i • e i from rfl,real_inner_smul_right,mul_assoc]
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) hr.le

open MeasureTheory

variable {Ω : Type} [TopologicalSpace Ω]

/-- Restrict an ambient polynomial to a compact set through its coordinates. -/
def restrictPoly (z : Fin d → C(Ω,ℝ)) : Poly d →ₐ[ℝ] C(Ω,ℝ) := aeval z

theorem restrictPoly_apply (z : Fin d → C(Ω,ℝ)) (p : Poly d) (x : Ω) :
    restrictPoly z p x = eval (fun i => z i x) p := by
  have h : (ContinuousMap.evalAlgHom ℝ ℝ x).comp (restrictPoly z) =
      aeval (R := ℝ) (fun i => z i x) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,restrictPoly,aeval_X]
    rfl
  exact DFunLike.congr_fun h p

variable [CompactSpace Ω]

private theorem restrictPoly_dense (z : Fin d → C(Ω,ℝ))
    (hs : ∀ x y : Ω, x ≠ y → ∃ i, z i x ≠ z i y) :
    DenseRange (restrictPoly z) := by
  have h : (restrictPoly z).range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := hs x y hxy
    exact ⟨_,⟨z i,⟨X i,aeval_X z i⟩,rfl⟩,hi⟩
  intro f
  exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ h f

variable [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def polyL2 (z : Fin d → C(Ω,ℝ)) (p : Poly d) : Lp ℝ 2 μ :=
  ContinuousMap.toLp 2 μ ℝ (restrictPoly z p)

private theorem polyL2_dense [T2Space Ω] [μ.WeaklyRegular] (z : Fin d → C(Ω,ℝ))
    (hs : ∀ x y : Ω, x ≠ y → ∃ i, z i x ≠ z i y) :
    DenseRange (polyL2 μ z) :=
  (ContinuousMap.toLp_denseRange ℝ μ ℝ (p := 2) (by simp)).comp
    (restrictPoly_dense z hs) (ContinuousMap.toLp 2 μ ℝ).continuous

private theorem polyL2_sum (z : Fin d → C(Ω,ℝ)) (hz : ∀ x, (∑ i, z i x^2) = 1)
    (p : Poly d) (s : Finset ℕ) (H : ℕ → Poly d)
    (he : ∀ w : Fin d → ℝ, (∑ i, w i^2) = 1 → eval w p = ∑ i ∈ s, eval w (H i)) :
    polyL2 μ z p = ∑ i ∈ s, polyL2 μ z (H i) := by
  have h : restrictPoly z p = ∑ i ∈ s, restrictPoly z (H i) := by
    ext x
    simp only [ContinuousMap.sum_apply,restrictPoly_apply]
    exact he _ (hz x)
  unfold polyL2
  rw [h,map_sum]

/-- The weak eigenvalue equations on harmonic polynomials determine a
bound on the full L² complement of the first two degrees. -/
theorem degree_two_bound [T2Space Ω] [μ.WeaklyRegular] (hd : 0 < d) (z : Fin d → C(Ω,ℝ))
    (hz : ∀ x, (∑ i, z i x^2) = 1) (hs : ∀ x y : Ω, x ≠ y → ∃ i, z i x ≠ z i y)
    (k : ℕ → ℝ) (hk : ∀ i, 0 < k i) (hdec : StrictAnti k)
    (ho : ∀ i j (p q : Poly d), i ≠ j → p.IsHomogeneous i → lap p = 0 →
      q.IsHomogeneous j → lap q = 0 → ⟪polyL2 μ z p,polyL2 μ z q⟫ = 0)
    (u y : Lp ℝ 2 μ)
    (hlo : ∀ i (p : Poly d), i < 2 → p.IsHomogeneous i → lap p = 0 →
      ⟪u,polyL2 μ z p⟫ = 0)
    (hy : ∀ i (p : Poly d), p.IsHomogeneous i → lap p = 0 →
      ⟪y,polyL2 μ z p⟫ = k i*⟪u,polyL2 μ z p⟫) :
    ⟪y,u⟫ ≤ k 2*‖u‖^2 := by
  let T := {v : Lp ℝ 2 μ | ⟪y,v⟫ ≤ k 2*‖u‖*‖v‖}
  have ht : IsClosed T := isClosed_le (continuous_const.inner continuous_id)
    (continuous_const.mul continuous_norm)
  have hsub : Set.range (polyL2 μ z) ⊆ T := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨s,H,hh,he⟩ := expand_on_sphere hd p
    rw [polyL2_sum μ z hz p s H he]
    let e := fun i => polyL2 μ z (H i)
    apply finite_bound s e _ u y (hk 2) (fun i => if i < 2 then 0 else k i/k 2)
    · intro i _
      split
      · simp
      · next hi =>
        rw [abs_of_pos (div_pos (hk i) (hk 2)),div_le_one (hk 2)]
        exact hdec.antitone (le_of_not_gt hi)
    · intro i hi
      have hh' := hy i (H i) (hh i hi).1 (hh i hi).2
      unfold e
      rw [hh']
      split
      · next hi' => rw [hlo i (H i) hi' (hh i hi).1 (hh i hi).2,mul_zero,mul_zero]
      · rw [mul_div_cancel₀ _ (hk 2).ne']
    · intro i hi j hj hij
      exact ho i j (H i) (H j) hij (hh i hi).1 (hh i hi).2 (hh j hj).1 (hh j hj).2
  have h : ⟪y,u⟫ ≤ k 2*‖u‖*‖u‖ :=
    closure_minimal hsub ht (polyL2_dense μ z hs u)
  simpa only [pow_two,mul_assoc] using h

/-! ### From pointwise spherical eigenfunctions to bounded tests -/

def act (K : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) := ∫ y, K x y*f y ∂μ

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
private theorem bounded_L2 (f : Ω → ℝ) (hf : Measurable f) {A : ℝ} (ha : ∀ x, |f x| ≤ A) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable A (ae_of_all _ fun x => ha x)

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
theorem act_bounded (K : Ω → Ω → ℝ) (hm : Measurable (Function.uncurry K))
    (hn : ∀ x y, 0 ≤ K x y) (hr : ∀ x, (∫ y, K x y ∂μ) = 1)
    (f : Ω → ℝ) (hf : Measurable f) {A : ℝ} (ha : ∀ x, |f x| ≤ A) :
    Measurable (act μ K f) ∧ ∀ x, |act μ K f x| ≤ A := by
  have hme : Measurable (fun z : Ω × Ω => K z.1 z.2*f z.2) :=
    hm.mul (hf.comp measurable_snd)
  refine ⟨hme.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro x
  rw [← Real.norm_eq_abs]
  unfold act
  have hi : Integrable (K x) μ := Integrable.of_integral_ne_zero (by rw [hr]; norm_num)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.mul_const A) ?_).trans_eq ?_
  · filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn x y)]
    exact mul_le_mul_of_nonneg_left (ha y) (hn x y)
  · rw [integral_mul_const,hr,one_mul]

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
private theorem symmetry (K : Ω → Ω → ℝ) (hm : Measurable (Function.uncurry K))
    (hn : ∀ x y, 0 ≤ K x y) (hr : ∀ x, (∫ y, K x y ∂μ) = 1)
    (hs : ∀ x y, K x y = K y x)
    (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) {A B : ℝ}
    (ha : ∀ x, |f x| ≤ A) (hb : ∀ x, |g x| ≤ B) :
    (∫ x, act μ K f x*g x ∂μ) = ∫ x, f x*act μ K g x ∂μ := by
  have hi : Integrable (Function.uncurry K) (μ.prod μ) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => Integrable.of_integral_ne_zero ?_,?_⟩
    · change (∫ y, K x y ∂μ) ≠ 0
      rw [hr]
      norm_num
    · simp only [Function.uncurry,Real.norm_of_nonneg (hn _ _),hr]
      exact integrable_const _
  have hj : Integrable (Function.uncurry (fun x y => K x y*f y*g x)) (μ.prod μ) := by
    apply (hi.mul_const (A*B)).mono' ((hm.mul (hf.comp measurable_snd)).mul
      (hg.comp measurable_fst)).aestronglyMeasurable
    filter_upwards with z
    change ‖K z.1 z.2*f z.2*g z.1‖ ≤ K z.1 z.2*(A*B)
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha _) (hb _) (abs_nonneg _)
      ((abs_nonneg _).trans (ha z.2))) (hn _ _)
  simp_rw [act,← integral_mul_const]
  rw [integral_integral_swap hj]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hs x y]; ring)

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure μ] in
private theorem pair_L2 {F G : Lp ℝ 2 μ} {f g : Ω → ℝ}
    (hF : (F : Ω → ℝ) =ᵐ[μ] f) (hG : (G : Ω → ℝ) =ᵐ[μ] g) :
    ⟪F,G⟫ = ∫ x, f x*g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF,hG] with x hx hy
  simp only [hx,hy,Real.inner_apply]

private theorem polyL2_coe (z : Fin d → C(Ω,ℝ)) (p : Poly d) :
    (polyL2 μ z p : Ω → ℝ) =ᵐ[μ] restrictPoly z p :=
  (restrictPoly z p).coeFn_toLp (p := 2) (𝕜 := ℝ) μ

omit [MeasurableSpace Ω] [BorelSpace Ω] in
private theorem test_bound (g : C(Ω,ℝ)) (x : Ω) : |g x| ≤ ‖g‖ :=
  g.norm_coe_le_norm x

theorem kernel_bound [T2Space Ω] [μ.WeaklyRegular] (hd : 0 < d) (z : Fin d → C(Ω,ℝ))
    (hz : ∀ x, (∑ i, z i x^2) = 1) (hs : ∀ x y : Ω, x ≠ y → ∃ i, z i x ≠ z i y)
    (k : ℕ → ℝ) (hk : ∀ i, 0 < k i) (hdec : StrictAnti k)
    (K : Ω → Ω → ℝ) (hm : Measurable (Function.uncurry K))
    (hn : ∀ x y, 0 ≤ K x y) (hr : ∀ x, (∫ y, K x y ∂μ) = 1)
    (hsym : ∀ x y, K x y = K y x)
    (he : ∀ i (p : Poly d), p.IsHomogeneous i → lap p = 0 →
      ∀ x, act μ K (restrictPoly z p) x = k i*restrictPoly z p x)
    (f : Ω → ℝ) (hf : Measurable f) {A : ℝ} (ha : ∀ x, |f x| ≤ A)
    (hlo : ∀ i (p : Poly d), i < 2 → p.IsHomogeneous i → lap p = 0 →
      (∫ x, f x*restrictPoly z p x ∂μ) = 0) :
    (∫ x, act μ K f x*f x ∂μ) ≤ k 2*(∫ x, (f x)^2 ∂μ) := by
  let U := (bounded_L2 μ f hf ha).toLp f
  obtain ⟨hm',hb'⟩ := act_bounded μ K hm hn hr f hf ha
  let Y := (bounded_L2 μ _ hm' hb').toLp (act μ K f)
  have hu : (U : Ω → ℝ) =ᵐ[μ] f := MemLp.coeFn_toLp _
  have hy : (Y : Ω → ℝ) =ᵐ[μ] act μ K f := MemLp.coeFn_toLp _
  have ho : ∀ i j (p q : Poly d), i ≠ j → p.IsHomogeneous i → lap p = 0 →
      q.IsHomogeneous j → lap q = 0 → ⟪polyL2 μ z p,polyL2 μ z q⟫ = 0 := by
    intro i j p q hij hp hp' hq hq'
    rw [pair_L2 μ (polyL2_coe μ z p) (polyL2_coe μ z q)]
    have h := symmetry μ K hm hn hr hsym _ _ (restrictPoly z p).continuous.measurable
      (restrictPoly z q).continuous.measurable (test_bound _) (test_bound _)
    simp_rw [he i p hp hp',he j q hq hq',mul_assoc (k i),mul_left_comm _ (k j),
      integral_const_mul] at h
    exact (mul_eq_mul_right_iff.mp h).resolve_left (fun h => hij (hdec.injective h))
  have h₀ : ∀ i (p : Poly d), i < 2 → p.IsHomogeneous i → lap p = 0 →
      ⟪U,polyL2 μ z p⟫ = 0 := by
    intro i p hi hp hl
    rw [pair_L2 μ hu (polyL2_coe μ z p),hlo i p hi hp hl]
  have h₁ : ∀ i (p : Poly d), p.IsHomogeneous i → lap p = 0 →
      ⟪Y,polyL2 μ z p⟫ = k i*⟪U,polyL2 μ z p⟫ := by
    intro i p hp hl
    rw [pair_L2 μ hy (polyL2_coe μ z p),pair_L2 μ hu (polyL2_coe μ z p),
      symmetry μ K hm hn hr hsym _ _ hf (restrictPoly z p).continuous.measurable ha (test_bound _)]
    simp_rw [he i p hp hl,mul_left_comm _ (k i),integral_const_mul]
  have h := degree_two_bound μ hd z hz hs k hk hdec ho U Y h₀ h₁
  rw [← real_inner_self_eq_norm_sq,pair_L2 μ hy hu,pair_L2 μ hu hu] at h
  simpa only [pow_two] using h

/-! ### The chord kernel on the actual unit sphere -/

open TfcRemark11SphereAux

abbrev Sphere (N : ℕ) := ↥(Metric.sphere (0 : Euc (N+1)) 1)

def prob (N : ℕ) : Measure (Sphere N) :=
  let σ := (volume : Measure (Euc (N+1))).toSphere
  (σ Set.univ)⁻¹ • σ

theorem probability (N : ℕ) : IsProbabilityMeasure (prob N) := by
  let σ := (volume : Measure (Euc (N+1))).toSphere
  have hn : σ Set.univ ≠ 0 := by
    unfold σ
    rw [Measure.toSphere_apply_univ,finrank_euclideanSpace_fin]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
      (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  constructor
  exact ENNReal.inv_mul_cancel hn (measure_lt_top σ Set.univ).ne

def coord (N : ℕ) (i : Fin (N+1)) : C(Sphere N,ℝ) :=
  ⟨fun x => x.val i, by fun_prop⟩

def eig (N : ℕ) (α : ℝ) (l : ℕ) :=
  let β := ((N:ℝ)-α)/2
  ∏ j ∈ Finset.range l, ((j:ℝ)+β)/((j:ℝ)+N-β)

def chord {N : ℕ} (α : ℝ) (x y : Sphere N) :=
  if x=y then 0 else ‖x.val-y.val‖^(-((N:ℝ)-α))

def row (N : ℕ) (α : ℝ) :=
  ∫ y, chord α (⟨northPole N,northPole_mem_sphere⟩ : Sphere N) y ∂prob N

def normalized {N : ℕ} (α : ℝ) (x y : Sphere N) := chord α x y / row N α

variable {N : ℕ} {α : ℝ}

private theorem coord_sq (x : Sphere N) : (∑ i, coord N i x^2) = 1 := by
  have hx : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.2
  change (∑ i, x.val i^2) = 1
  rw [← norm_sq_euc,hx,one_pow]

private theorem coord_sep (x y : Sphere N) (hxy : x ≠ y) : ∃ i, coord N i x ≠ coord N i y := by
  by_contra! h
  apply hxy
  apply Subtype.ext
  ext i
  exact h i

theorem chord_meas (N : ℕ) (α : ℝ) :
    Measurable (Function.uncurry (normalized (N := N) α)) := by
  have h : Measurable (fun x : Sphere N × Sphere N => ‖x.1.val-x.2.val‖) :=
    (show Continuous (fun x : Sphere N × Sphere N => ‖x.1.val-x.2.val‖) by fun_prop).measurable
  exact (Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet
    measurable_const (h.pow_const _)).div_const _

theorem spherical_eigen (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ)) :
    0 < row N α ∧ ∀ l (p : Poly (N+1)), p.IsHomogeneous l → lap p = 0 →
      ∀ x, act (prob N) (normalized α) (restrictPoly (coord N) p) x =
        eig N α l * restrictPoly (coord N) p x := by
  have h := (Conjectures.Tfc.Remark11SphereTransport N α hn ha han).2.2.2.2.1
    ⟨northPole N,northPole_mem_sphere⟩
  refine ⟨h.1,?_⟩
  intro l p hp hl x
  simp_rw [act,normalized,div_mul_eq_mul_div,integral_div,restrictPoly_apply]
  exact h.2 l p hp hl x

theorem rows_one (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ)) (x : Sphere N) :
    (∫ y, normalized α x y ∂prob N) = 1 := by
  have h := (spherical_eigen hn ha han).2 0 1 (isHomogeneous_one _ _)
    (lap_small (isHomogeneous_one _ _) (by decide)) x
  simpa [act,restrictPoly,eig] using h

theorem sphere_symm (α : ℝ) (x y : Sphere N) : normalized α x y = normalized α y x := by
  unfold normalized chord
  by_cases h : x = y
  · subst y; rfl
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),norm_sub_rev]

theorem normalized_nonneg (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (x y : Sphere N) : 0 ≤ normalized α x y := by
  apply div_nonneg _ (spherical_eigen hn ha han).1.le
  unfold chord
  split <;> positivity

private theorem zero_low [IsFiniteMeasure (prob N)] (f : Sphere N → ℝ)
    (hi : Integrable f (prob N)) (h₀ : (∫ x, f x ∂prob N) = 0)
    (h₁ : ∀ i, (∫ x, f x*coord N i x ∂prob N) = 0)
    (i : ℕ) (p : Poly (N+1)) (hi' : i < 2) (hp : p.IsHomogeneous i) :
    (∫ x, f x*restrictPoly (coord N) p x ∂prob N) = 0 := by
  interval_cases i
  · have he : p = C (p.coeff 0) :=
      (homogeneousComponent_eq_self hp).symm.trans (homogeneousComponent_zero _)
    rw [he]
    simp_rw [restrictPoly_apply,eval_C,integral_mul_const,h₀,zero_mul]
  · let a := fun i => (pderiv i p).coeff 0
    have he (i) : pderiv i p = C (a i) :=
      (homogeneousComponent_eq_self (hp.pderiv (i := i))).symm.trans (homogeneousComponent_zero _)
    have hj : ∀ x, f x*restrictPoly (coord N) p x = ∑ i, f x*coord N i x*a i := by
      intro x
      have h := hp.sum_X_mul_pderiv
      rw [one_smul] at h
      rw [restrictPoly_apply,← h,map_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul,he i,eval_C,eval_X,mul_assoc]
    simp_rw [hj]
    rw [integral_finsetSum]
    · simp_rw [integral_mul_const,h₁,zero_mul,Finset.sum_const_zero]
    · intro i _
      exact (hi.mul_bdd (coord N i).continuous.aestronglyMeasurable
        (ae_of_all _ (test_bound (coord N i)))).mul_const _

/-- The degree-two eigenvalue bounds the actual normalized spherical Riesz
energy of every bounded measurable test orthogonal to affine functions. -/
theorem sphere_complement (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (f : Sphere N → ℝ) (hf : Measurable f) {A : ℝ} (hb : ∀ x, |f x| ≤ A)
    (h₀ : (∫ x, f x ∂prob N) = 0)
    (h₁ : ∀ i, (∫ x, f x*coord N i x ∂prob N) = 0) :
    (∫ x, act (prob N) (normalized α) f x*f x ∂prob N) ≤
      eig N α 2*(∫ x, (f x)^2 ∂prob N) := by
  let := probability N
  have hk := k_pos_and_strictAnti ha han
  have hdec : StrictAnti (eig N α) := strictAnti_nat_of_succ_lt fun i => (hk i).2
  have hi := (bounded_L2 (prob N) f hf hb).integrable (by norm_num)
  exact kernel_bound (prob N) (Nat.succ_pos N) (coord N) coord_sq coord_sep (eig N α)
    (fun i => (hk i).1) hdec (normalized α) (chord_meas N α) (normalized_nonneg hn ha han)
    (rows_one hn ha han) (sphere_symm α) (spherical_eigen hn ha han).2 f hf hb
    (fun i p h hp _ => zero_low f hi h₀ h₁ i p h hp)

private theorem mean_zero (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (l : ℕ) (hl : 0 < l) (p : Poly (N+1)) (hp : p.IsHomogeneous l) (hlap : lap p = 0) :
    (∫ x, restrictPoly (coord N) p x ∂prob N) = 0 := by
  let := probability N
  have hk : StrictAnti (eig N α) := strictAnti_nat_of_succ_lt fun i =>
    (k_pos_and_strictAnti ha han i).2
  have h := symmetry (prob N) _ (chord_meas N α) (normalized_nonneg hn ha han)
    (rows_one hn ha han) (sphere_symm α) _ (fun _ => 1)
    (restrictPoly (coord N) p).continuous.measurable measurable_const (test_bound _)
    (fun _ => le_refl |(1:ℝ)|)
  simp_rw [(spherical_eigen hn ha han).2 l p hp hlap,act,mul_one,rows_one hn ha han,
    mul_one,integral_const_mul] at h
  have h₁ : eig N α l ≠ 1 := by simpa [eig] using (hk hl).ne
  exact (mul_eq_mul_right_iff.mp (h.trans (one_mul _).symm)).resolve_left h₁

theorem coord_mean (hn : 0 < N) (i : Fin (N+1)) :
    (∫ x, coord N i x ∂prob N) = 0 := by
  have h : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have he := mean_zero hn (half_pos h) (half_lt_self h) 1 one_pos (X i)
    (isHomogeneous_X _ _) (lap_small (isHomogeneous_X _ _) (by decide))
  simpa only [restrictPoly,aeval_X] using he

private theorem lap_ij (i j : Fin d) :
    lap (X i * X j) = if i = j then 2 else (0 : Poly d) := by
  have h (r : Fin d) : pderiv r (pderiv r (X i*X j : Poly d)) =
      if r = i ∧ i = j then 2 else 0 := by
    by_cases hi : i = r <;> by_cases hj : j = r <;>
      simp [pderiv_X,hi,hj,eq_comm]
    grind
  simp only [lap,h,ite_and]
  simp

private theorem lap_rad (d : ℕ) : lap (radSq d) = 2*(d:Poly d) := by
  unfold lap
  simp_rw [pd_radSq,pderiv_mul,pderiv_X_self,
    show ∀ i : Fin d, pderiv i (2 : Poly d) = 0 from fun i => by
      rw [show (2 : Poly d) = 1+1 by ring,map_add,pderiv_one,add_zero]]
  simp [mul_comm]

theorem coord_product (hn : 0 < N) (i j : Fin (N+1)) :
    (∫ x, coord N i x*coord N j x ∂prob N) = if i = j then 1/((N:ℝ)+1) else 0 := by
  let := probability N
  have h : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hp : (X i * X j : Poly (N+1)).IsHomogeneous 2 :=
    (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  by_cases hij : i = j
  · subst j
    have hl : lap (X i * X i - C (1/((N:ℝ)+1)) * radSq (N+1)) = 0 := by
      rw [lap_sub,lap_ij,ite_eq_left rfl,lap_scale,lap_rad,
        show 2*((N+1:ℕ):Poly (N+1)) = C (2*((N:ℝ)+1)) by simp [map_ofNat]]
      rw [← map_mul,show 1/((N:ℝ)+1)*(2*((N:ℝ)+1)) = 2 by field_simp]
      simp [map_ofNat]
    have he := mean_zero hn (half_pos h) (half_lt_self h) 2 two_pos _
      (hp.sub ((homogeneous_radSq _).C_mul _)) hl
    have hr (x : Sphere N) : eval (fun j => coord N j x) (radSq (N+1)) = 1 := by
      simp [radSq,coord_sq]
    simp_rw [restrictPoly_apply,map_sub,map_mul,eval_X,eval_C,hr,mul_one] at he
    have hc : Continuous (fun x : Sphere N => coord N i x*coord N i x) := by fun_prop
    rw [integral_sub (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _),integral_const,probReal_univ,one_smul] at he
    simpa using sub_eq_zero.mp he
  · have he := mean_zero hn (half_pos h) (half_lt_self h) 2 two_pos _ hp (by simp [lap_ij,hij])
    simp_rw [restrictPoly_apply,map_mul,eval_X] at he
    rwa [ite_eq_right hij]

omit [IsFiniteMeasure μ] in
private theorem shift_pair {f g : Ω → ℝ} (hf : Measurable f)
    {A : ℝ} (ha : ∀ x, |f x| ≤ A) (hg : Integrable g μ)
    (t : C(Ω,ℝ)) (a b : ℝ) :
    (∫ x, (f x-a-b*t x)*g x ∂μ) =
      (∫ x, f x*g x ∂μ) - a*(∫ x, g x ∂μ) - b*(∫ x, t x*g x ∂μ) := by
  have h₁ := hg.bdd_mul hf.aestronglyMeasurable (ae_of_all _ ha)
  have h₂ := hg.bdd_mul t.continuous.aestronglyMeasurable (ae_of_all _ (test_bound t))
  simp_rw [sub_mul,mul_assoc b]
  erw [integral_sub (h₁.sub (hg.const_mul a)) (h₂.const_mul b),integral_sub h₁
    (hg.const_mul a),integral_const_mul,integral_const_mul]

private theorem shift_act (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (f : Sphere N → ℝ) (hf : Measurable f) {A : ℝ} (hb : ∀ x, |f x| ≤ A)
    (i : Fin (N+1)) (a b : ℝ) (x : Sphere N) :
    act (prob N) (normalized α) (fun y => f y-a-b*coord N i y) x =
      act (prob N) (normalized α) f x - a - (b*eig N α 1)*coord N i x := by
  have he := (spherical_eigen hn ha han).2 1 (X i) (isHomogeneous_X _ _)
    (lap_small (isHomogeneous_X _ _) (by decide)) x
  simp only [restrictPoly,aeval_X] at he
  have hi : Integrable (normalized α x) (prob N) :=
    Integrable.of_integral_ne_zero (by rw [rows_one hn ha han]; norm_num)
  have h := shift_pair (prob N) hf hb hi (coord N i) a b
  simp_rw [mul_comm _ (normalized α x _)] at h
  rw [rows_one hn ha han,mul_one] at h
  unfold act at *
  rw [he] at h
  simpa only [mul_assoc] using h

private theorem off_affine (hn : 0 < N)
    (f : Sphere N → ℝ) (hf : Measurable f) {A : ℝ} (hb : ∀ x, |f x| ≤ A)
    (i : Fin (N+1)) (hz : ∀ j, j ≠ i → (∫ x, f x * coord N j x ∂prob N) = 0) :
    let a := ∫ x, f x ∂prob N
    let b := ((N:ℝ)+1)*(∫ x, f x*coord N i x ∂prob N)
    let g := fun x => f x - a - b*coord N i x
    (∫ x, g x ∂prob N) = 0 ∧ ∀ j, (∫ x, g x*coord N j x ∂prob N) = 0 := by
  let := probability N
  intro a b g
  constructor
  · have h := shift_pair (prob N) hf hb (integrable_const 1) (coord N i) a b
    simpa [a,g,coord_mean hn] using h
  · intro j
    have hi := (coord N j).continuous.integrable_of_hasCompactSupport
      (μ := prob N) (HasCompactSupport.of_compactSpace _)
    unfold g
    rw [shift_pair (prob N) hf hb hi,coord_mean hn,coord_product hn,mul_zero,sub_zero]
    by_cases he : i=j
    · subst j
      rw [ite_eq_left rfl]
      unfold b
      field_simp
      ring
    · rw [ite_eq_right he,hz j (Ne.symm he),mul_zero,sub_zero]

private theorem remove_low (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (f : Sphere N → ℝ) (hf : Measurable f) {A : ℝ} (hb : ∀ x, |f x| ≤ A)
    (i : Fin (N+1)) (a b : ℝ) :
    let g := fun x => f x-a-b*coord N i x
    (∫ x, g x ∂prob N) = 0 →
    (∫ x, g x*coord N i x ∂prob N) = 0 →
    (∫ x, act (prob N) (normalized α) g x*g x ∂prob N) =
      (∫ x, act (prob N) (normalized α) f x*f x ∂prob N) -
        a*(∫ x, f x ∂prob N) - b*(eig N α 1*(∫ x, f x*coord N i x ∂prob N)) := by
  let := probability N
  intro g h₀ h₁
  let T := act (prob N) (normalized α)
  have hT := act_bounded (prob N) _ (chord_meas N α)
    (normalized_nonneg hn ha han) (rows_one hn ha han) f hf hb
  have hsym := symmetry (prob N) _ (chord_meas N α) (normalized_nonneg hn ha han)
    (rows_one hn ha han) (sphere_symm α)
  have hmean : (∫ x, T f x ∂prob N) = ∫ x, f x ∂prob N := by
    have h := hsym f (fun _ => 1) hf measurable_const hb (fun _ => le_refl |(1:ℝ)|)
    simpa only [act,mul_one,rows_one hn ha han,T] using h
  have he : (∫ x, coord N i x*T f x ∂prob N) =
      eig N α 1*(∫ x, f x*coord N i x ∂prob N) := by
    have h := hsym _ _ (coord N i).continuous.measurable hf (test_bound _) hb
    have hl := (spherical_eigen hn ha han).2 1 (X i) (isHomogeneous_X _ _)
      (lap_small (isHomogeneous_X _ _) (by decide))
    simp only [restrictPoly,aeval_X] at hl
    simp_rw [hl,mul_assoc,integral_const_mul,show ∀ x, coord N i x*f x = f x*coord N i x from fun x => mul_comm _ _] at h
    exact h.symm
  have hif : Integrable f (prob N) := (bounded_L2 _ f hf hb).integrable (by norm_num)
  have hig : Integrable g (prob N) :=
    (hif.sub (integrable_const _)).sub
      (((bounded_L2 _ _ (coord N i).continuous.measurable (test_bound _)).integrable
        (by norm_num)).const_mul _)
  have hit := (bounded_L2 (prob N) _ hT.1 hT.2).integrable (by norm_num)
  have h₃ := shift_pair (prob N) hT.1 hT.2 hig (coord N i) a (b*eig N α 1)
  have h₄ := shift_pair (prob N) hf hb hit (coord N i) a b
  have h₅ : (∫ x, coord N i x*g x ∂prob N) = 0 := by simpa only [mul_comm] using h₁
  rw [h₀,h₅,mul_zero,mul_zero,sub_zero,sub_zero] at h₃
  change (∫ x, T g x*g x ∂prob N) = _
  have h₆ : ∀ x, T g x = T f x - a - (b*eig N α 1)*coord N i x := shift_act hn ha han f hf hb i a b
  simp_rw [h₆]
  rw [h₃]
  change (∫ x, T f x*g x ∂prob N) = (∫ x, T f x*f x ∂prob N) - _ - _
  have h₇ : (∫ x, g x*T f x ∂prob N) = (∫ x, f x*T f x ∂prob N) -
      a*(∫ x, T f x ∂prob N) - b*(∫ x, coord N i x*T f x ∂prob N) := h₄
  rw [hmean,he] at h₇
  simpa only [mul_comm] using h₇

/-- Full spherical estimate with one surviving first harmonic. In the
radial application all transverse first moments vanish by reflection. -/
theorem axial_energy (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (f : Sphere N → ℝ) (hf : Measurable f) {A : ℝ} (hb : ∀ x, |f x| ≤ A)
    (i : Fin (N+1)) (hz : ∀ j, j ≠ i → (∫ x, f x * coord N j x ∂prob N) = 0) :
    (∫ x, act (prob N) (normalized α) f x*f x ∂prob N) ≤
      eig N α 2*(∫ x, (f x)^2 ∂prob N) +
      (1-eig N α 2)*(∫ x, f x ∂prob N)^2 +
      (eig N α 1-eig N α 2)*((N:ℝ)+1)*(∫ x, f x*coord N i x ∂prob N)^2 := by
  let := probability N
  let a := ∫ x, f x ∂prob N
  let U := ∫ x, f x*coord N i x ∂prob N
  let b := ((N:ℝ)+1)*U
  let g := fun x => f x-a-b*coord N i x
  have hme : Measurable g := (hf.sub measurable_const).sub
    (measurable_const.mul (coord N i).continuous.measurable)
  have hg (x) : |g x| ≤ A+|a|+|b| * ‖coord N i‖ := by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (hb x) le_rfl)) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (test_bound _ _) (abs_nonneg _)
  obtain ⟨h₀,h₁⟩ := off_affine hn f hf hb i hz
  have h₃ := sphere_complement hn ha han g hme hg h₀ h₁
  have hE := remove_low hn ha han f hf hb i a b h₀ (h₁ i)
  erw [hE] at h₃
  have hi := (bounded_L2 (prob N) f hf hb).integrable (by norm_num)
  have hj := (bounded_L2 (prob N) g hme hg).integrable (by norm_num)
  have h₄ := shift_pair (prob N) hf hb hj (coord N i) a b
  have h₅ : (∫ x, coord N i x*g x ∂prob N) = 0 := by
    have h : (∫ x, g x*coord N i x ∂prob N) = 0 := h₁ i
    simpa only [mul_comm] using h
  have h₆ : (∫ x, coord N i x*f x ∂prob N) = U := by unfold U; simp only [mul_comm]
  have h₇ := shift_pair (prob N) hf hb hi (coord N i) a b
  rw [show (∫ x, g x ∂prob N) = 0 from h₀,h₅,mul_zero,mul_zero,sub_zero,sub_zero] at h₄
  rw [h₆] at h₇
  have hg₂ : (∫ x, (g x)^2 ∂prob N) = (∫ x, (f x)^2 ∂prob N) - a*a - b*U := by
    simp_rw [pow_two]
    exact h₄.trans ((integral_congr_ae (ae_of_all _ fun x => mul_comm (f x) (g x))).trans h₇)
  rw [hg₂] at h₃
  unfold b U a at h₃
  linarith only [h₃]

/-- Keep the axial coordinate and reverse the transverse coordinates. -/
def reflect (i : Fin (N+1)) : Euc (N+1) ≃ₗᵢ[ℝ] Euc (N+1) :=
  let R : Euc (N+1) →ₗ[ℝ] Euc (N+1) :=
    { toFun := fun x => WithLp.toLp 2 (fun j => if j=i then x j else -x j)
      map_add' := fun x y => by ext j; by_cases h : j=i <;> simp [h,add_comm]
      map_smul' := fun c x => by ext j; by_cases h : j=i <;> simp [h] }
  have hR (x : Euc (N+1)) (j : Fin (N+1)) : R x j = if j=i then x j else -x j := rfl
  have hI : Function.Involutive R := by
    intro x
    ext j
    by_cases h : j=i <;> simp [hR,h]
  { toLinearEquiv := LinearEquiv.ofInvolutive R hI
    norm_map' := fun x => by
      change ‖R x‖ = ‖x‖
      have h : ‖R x‖^2 = ‖x‖^2 := by
        rw [norm_sq_euc,norm_sq_euc]
        exact Finset.sum_congr rfl fun j _ => by rw [hR]; split <;> ring
      nlinarith [norm_nonneg (R x),norm_nonneg x] }

private theorem transverse {i j : Fin (N+1)} (hji : j ≠ i)
    {f : Sphere N → ℝ} (hf : Measurable f)
    (he : ∀ x, f (sphereMapOfIso (reflect i) x) = f x) :
    (∫ x, f x*coord N j x ∂prob N) = 0 := by
  let R := sphereMapOfIso (reflect i)
  have hR : MeasurePreserving R (prob N) (prob N) := measurePreserving_probSphere_of_iso _
  have hc (x) : coord N j (R x) = -coord N j x := by
    change (if j=i then x.val j else -x.val j) = -x.val j
    exact ite_eq_right hji
  have hm : Measurable (fun x => f x*coord N j x) :=
    hf.mul (coord N j).continuous.measurable
  have h := integral_map (μ := prob N) hR.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hR.map_eq] at h
  change ∀ x, f (R x) = f x at he
  simp_rw [hc,he,mul_neg,integral_neg] at h
  linarith

theorem reflection_energy (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (f : Sphere N → ℝ) (hf : Measurable f) {A : ℝ} (hb : ∀ x, |f x| ≤ A)
    (i : Fin (N+1)) (he : ∀ x, f (sphereMapOfIso (reflect i) x) = f x) :
    (∫ x, act (prob N) (normalized α) f x*f x ∂prob N) ≤
      eig N α 2*(∫ x, (f x)^2 ∂prob N) +
      (1-eig N α 2)*(∫ x, f x ∂prob N)^2 +
      (eig N α 1-eig N α 2)*((N:ℝ)+1)*(∫ x, f x*coord N i x ∂prob N)^2 :=
  axial_energy hn ha han f hf hb i (fun _ hj => transverse hj hf he)

end TfcTf000.SphericalTests
