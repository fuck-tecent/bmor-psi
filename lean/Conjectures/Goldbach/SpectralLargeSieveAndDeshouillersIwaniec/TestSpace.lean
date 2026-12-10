import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SoftDefs
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.HypMeasure
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.LpHolomorphic
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.EnergyOperator
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.ConformalGrad

/-!
# The test space, the energy space H1 and the operator T (blueprint 3.14)

gap_and_operator Def. 2.1, Lemma 2.2, Def. 3.1, Lemma 3.2.

* `Wsub`: the test class `W` as a complex subspace of functions on the upper half-plane.
* `J v = (v, y dX v, y dY v)` in the Hilbert sum `K3` of three copies of `L2F`.
* `H1`: the closure of the range of `J`; `piH`: the first coordinate (a contraction).
* `Top = piH ∘ piH†`; the inner product formula for `J`; the weak-solution criterion
  (`Top_weak_solution`); constants are fixed by `Top`.
-/

namespace DISoft.SR

open MeasureTheory Complex
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace

/-! ## 1. Calculus facts for `lift`, `dX`, `dY` -/

theorem ts_differentiableAt_lift {v : ℍ → ℂ}
    (hv : ContDiffOn ℝ 1 (lift v) {w : ℂ | 0 < w.im}) (z : ℍ) :
    DifferentiableAt ℝ (lift v) (z : ℂ) :=
  (hv.contDiffAt (isOpen_upper.mem_nhds (coe_mem_upper z))).differentiableAt one_ne_zero

theorem ts_fderiv_lift_add {v w : ℍ → ℂ} {z : ℍ}
    (hv : DifferentiableAt ℝ (lift v) (z : ℂ)) (hw : DifferentiableAt ℝ (lift w) (z : ℂ)) :
    fderiv ℝ (lift (v + w)) (z : ℂ) = fderiv ℝ (lift v) (z : ℂ) + fderiv ℝ (lift w) (z : ℂ) := by
  have h : lift (v + w) = lift v + lift w := rfl
  rw [h, fderiv_add hv hw]

theorem ts_fderiv_lift_smul (c : ℂ) {v : ℍ → ℂ} {z : ℍ}
    (hv : DifferentiableAt ℝ (lift v) (z : ℂ)) :
    fderiv ℝ (lift (c • v)) (z : ℂ) = c • fderiv ℝ (lift v) (z : ℂ) := by
  have h : lift (c • v) = c • lift v := rfl
  rw [h, fderiv_const_smul hv c]

theorem ts_fderiv_lift_const (c : ℂ) (z : ℍ) :
    fderiv ℝ (lift (fun _ => c)) (z : ℂ) = 0 := by
  have h : lift (fun _ : ℍ => c) = fun _ => c := rfl
  rw [h]
  exact (hasFDerivAt_const c (z : ℂ)).fderiv

theorem dX_add {v w : ℍ → ℂ} {z : ℍ}
    (hv : DifferentiableAt ℝ (lift v) (z : ℂ)) (hw : DifferentiableAt ℝ (lift w) (z : ℂ)) :
    dX (v + w) z = dX v z + dX w z := by
  unfold dX; rw [ts_fderiv_lift_add hv hw]; rfl

theorem dY_add {v w : ℍ → ℂ} {z : ℍ}
    (hv : DifferentiableAt ℝ (lift v) (z : ℂ)) (hw : DifferentiableAt ℝ (lift w) (z : ℂ)) :
    dY (v + w) z = dY v z + dY w z := by
  unfold dY; rw [ts_fderiv_lift_add hv hw]; rfl

theorem dX_smul (c : ℂ) {v : ℍ → ℂ} {z : ℍ} (hv : DifferentiableAt ℝ (lift v) (z : ℂ)) :
    dX (c • v) z = c * dX v z := by
  unfold dX; rw [ts_fderiv_lift_smul c hv]; rfl

theorem dY_smul (c : ℂ) {v : ℍ → ℂ} {z : ℍ} (hv : DifferentiableAt ℝ (lift v) (z : ℂ)) :
    dY (c • v) z = c * dY v z := by
  unfold dY; rw [ts_fderiv_lift_smul c hv]; rfl

theorem dX_const (c : ℂ) (z : ℍ) : dX (fun _ => c) z = 0 := by
  unfold dX; rw [ts_fderiv_lift_const]; rfl

theorem dY_const (c : ℂ) (z : ℍ) : dY (fun _ => c) z = 0 := by
  unfold dY; rw [ts_fderiv_lift_const]; rfl

theorem gradPair_const_left (c : ℂ) (b : ℍ → ℂ) (z : ℍ) : gradPair (fun _ => c) b z = 0 := by
  simp [gradPair, dX_const, dY_const]

/-! ## 2. Continuity of the three components of a C¹ function -/

theorem ts_continuous_of_c1 {v : ℍ → ℂ} (hv : ContDiffOn ℝ 1 (lift v) {w : ℂ | 0 < w.im}) :
    Continuous v := by
  have h : v = (lift v) ∘ (fun z : ℍ => (z : ℂ)) := by
    funext z; simp [lift, UpperHalfPlane.ofComplex_apply]
  rw [h]
  exact hv.continuousOn.comp_continuous UpperHalfPlane.continuous_coe coe_mem_upper

theorem ts_continuous_fderiv {v : ℍ → ℂ} (hv : ContDiffOn ℝ 1 (lift v) {w : ℂ | 0 < w.im}) :
    Continuous (fun z : ℍ => fderiv ℝ (lift v) (z : ℂ)) :=
  (hv.continuousOn_fderiv_of_isOpen isOpen_upper le_rfl).comp_continuous
    UpperHalfPlane.continuous_coe coe_mem_upper

theorem ts_continuous_im : Continuous (fun z : ℍ => (z.im : ℂ)) :=
  continuous_ofReal.comp UpperHalfPlane.continuous_im

theorem ts_continuous_ydX {v : ℍ → ℂ} (hv : ContDiffOn ℝ 1 (lift v) {w : ℂ | 0 < w.im}) :
    Continuous (fun z : ℍ => (z.im : ℂ) * dX v z) :=
  ts_continuous_im.mul ((ts_continuous_fderiv hv).clm_apply continuous_const)

theorem ts_continuous_ydY {v : ℍ → ℂ} (hv : ContDiffOn ℝ 1 (lift v) {w : ℂ | 0 < w.im}) :
    Continuous (fun z : ℍ => (z.im : ℂ) * dY v z) :=
  ts_continuous_im.mul ((ts_continuous_fderiv hv).clm_apply continuous_const)

/-! ## 3. The test class as a subspace -/

theorem isTest_const (c : ℂ) : IsTest (fun _ => c) where
  inv := fun _ _ => rfl
  c1 := contDiffOn_const
  bdd := ⟨‖c‖, fun _ => le_rfl⟩
  bddGrad := ⟨0, fun z => by simp [dX_const, dY_const]⟩

theorem isTest_one : IsTest (fun _ => (1 : ℂ)) := isTest_const 1

theorem isTest_add {v w : ℍ → ℂ} (hv : IsTest v) (hw : IsTest w) : IsTest (v + w) where
  inv := fun g z => by simp only [Pi.add_apply, hv.inv g z, hw.inv g z]
  c1 := hv.c1.add hw.c1
  bdd := by
    obtain ⟨B1, h1⟩ := hv.bdd
    obtain ⟨B2, h2⟩ := hw.bdd
    exact ⟨B1 + B2, fun z => (norm_add_le _ _).trans (add_le_add (h1 z) (h2 z))⟩
  bddGrad := by
    obtain ⟨B1, h1⟩ := hv.bddGrad
    obtain ⟨B2, h2⟩ := hw.bddGrad
    refine ⟨B1 + B2, fun z => ⟨?_, ?_⟩⟩
    · rw [dX_add (ts_differentiableAt_lift hv.c1 z) (ts_differentiableAt_lift hw.c1 z), mul_add]
      exact (norm_add_le _ _).trans (add_le_add (h1 z).1 (h2 z).1)
    · rw [dY_add (ts_differentiableAt_lift hv.c1 z) (ts_differentiableAt_lift hw.c1 z), mul_add]
      exact (norm_add_le _ _).trans (add_le_add (h1 z).2 (h2 z).2)

theorem isTest_smul (c : ℂ) {v : ℍ → ℂ} (hv : IsTest v) : IsTest (c • v) where
  inv := fun g z => by simp only [Pi.smul_apply, hv.inv g z]
  c1 := hv.c1.const_smul c
  bdd := by
    obtain ⟨B, h⟩ := hv.bdd
    refine ⟨‖c‖ * B, fun z => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (h z) (norm_nonneg c)
  bddGrad := by
    obtain ⟨B, h⟩ := hv.bddGrad
    refine ⟨‖c‖ * B, fun z => ⟨?_, ?_⟩⟩
    · rw [dX_smul c (ts_differentiableAt_lift hv.c1 z), mul_left_comm, norm_mul]
      exact mul_le_mul_of_nonneg_left (h z).1 (norm_nonneg c)
    · rw [dY_smul c (ts_differentiableAt_lift hv.c1 z), mul_left_comm, norm_mul]
      exact mul_le_mul_of_nonneg_left (h z).2 (norm_nonneg c)

/-- The test class `W` (Def. 2.1) as a complex subspace. -/
def Wsub : Submodule ℂ (ℍ → ℂ) :=
  { carrier := {v | IsTest v}, add_mem' := fun ha hb => isTest_add ha hb
    zero_mem' := isTest_const 0
    smul_mem' := fun c _ hv => isTest_smul c hv }

theorem isTest_of_Wsub (v : Wsub) : IsTest (v : ℍ → ℂ) := v.2

/-! ## 4. L² membership -/

theorem memLp_of_isTest {v : ℍ → ℂ} (hv : IsTest v) :
    MemLp v 2 μF ∧ MemLp (fun z => (z.im : ℂ) * dX v z) 2 μF ∧
      MemLp (fun z => (z.im : ℂ) * dY v z) 2 μF := by
  obtain ⟨B, hB⟩ := hv.bdd
  obtain ⟨C, hC⟩ := hv.bddGrad
  refine ⟨?_, ?_, ?_⟩
  · exact memLp_of_bound (ts_continuous_of_c1 hv.c1).aestronglyMeasurable
      (Filter.Eventually.of_forall hB)
  · exact memLp_of_bound (ts_continuous_ydX hv.c1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (hC z).1)
  · exact memLp_of_bound (ts_continuous_ydY hv.c1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (hC z).2)

theorem ts_integrable_conj_mul {f g : ℍ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {Bf Bg : ℝ} (hBf : ∀ z, ‖f z‖ ≤ Bf) (hBg : ∀ z, ‖g z‖ ≤ Bg) :
    Integrable (fun z => conj (f z) * g z) μF := by
  refine Integrable.of_bound ((continuous_conj.comp hf).mul hg).aestronglyMeasurable (Bf * Bg)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (hBf z) (hBg z) (norm_nonneg _) ((norm_nonneg _).trans (hBf z))

/-! ## 5. The map J and the energy space -/

/-- The Hilbert sum of three copies of `L2F`. -/
abbrev K3 : Type := PiLp 2 (fun _ : Fin 3 => L2F)

noncomputable def Jfun (v : ℍ → ℂ) : K3 :=
  WithLp.toLp 2 ![toL2 v, toL2 (fun z => (z.im : ℂ) * dX v z), toL2 (fun z => (z.im : ℂ) * dY v z)]

theorem Jfun_add {v w : ℍ → ℂ} (hv : IsTest v) (hw : IsTest w) :
    Jfun (v + w) = Jfun v + Jfun w := by
  obtain ⟨hv0, hv1, hv2⟩ := memLp_of_isTest hv
  obtain ⟨hw0, hw1, hw2⟩ := memLp_of_isTest hw
  have e0 : toL2 (v + w) = toL2 v + toL2 w := toLpOr_add hv0 hw0
  have f1 : (fun z : ℍ => (z.im : ℂ) * dX (v + w) z) =
      fun z => (z.im : ℂ) * dX v z + (z.im : ℂ) * dX w z := by
    funext z
    rw [dX_add (ts_differentiableAt_lift hv.c1 z) (ts_differentiableAt_lift hw.c1 z), mul_add]
  have f2 : (fun z : ℍ => (z.im : ℂ) * dY (v + w) z) =
      fun z => (z.im : ℂ) * dY v z + (z.im : ℂ) * dY w z := by
    funext z
    rw [dY_add (ts_differentiableAt_lift hv.c1 z) (ts_differentiableAt_lift hw.c1 z), mul_add]
  have e1 : toL2 (fun z : ℍ => (z.im : ℂ) * dX v z + (z.im : ℂ) * dX w z) =
      toL2 (fun z => (z.im : ℂ) * dX v z) + toL2 (fun z => (z.im : ℂ) * dX w z) :=
    toLpOr_add hv1 hw1
  have e2 : toL2 (fun z : ℍ => (z.im : ℂ) * dY v z + (z.im : ℂ) * dY w z) =
      toL2 (fun z => (z.im : ℂ) * dY v z) + toL2 (fun z => (z.im : ℂ) * dY w z) :=
    toLpOr_add hv2 hw2
  unfold Jfun
  rw [e0, f1, f2, e1, e2, ← WithLp.toLp_add]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem Jfun_smul (c : ℂ) {v : ℍ → ℂ} (hv : IsTest v) : Jfun (c • v) = c • Jfun v := by
  obtain ⟨hv0, hv1, hv2⟩ := memLp_of_isTest hv
  have e0 : toL2 (c • v) = c • toL2 v := toLpOr_const_mul c hv0
  have f1 : (fun z : ℍ => (z.im : ℂ) * dX (c • v) z) = fun z => c * ((z.im : ℂ) * dX v z) := by
    funext z
    rw [dX_smul c (ts_differentiableAt_lift hv.c1 z), mul_left_comm]
  have f2 : (fun z : ℍ => (z.im : ℂ) * dY (c • v) z) = fun z => c * ((z.im : ℂ) * dY v z) := by
    funext z
    rw [dY_smul c (ts_differentiableAt_lift hv.c1 z), mul_left_comm]
  have e1 : toL2 (fun z : ℍ => c * ((z.im : ℂ) * dX v z)) =
      c • toL2 (fun z => (z.im : ℂ) * dX v z) := toLpOr_const_mul c hv1
  have e2 : toL2 (fun z : ℍ => c * ((z.im : ℂ) * dY v z)) =
      c • toL2 (fun z => (z.im : ℂ) * dY v z) := toLpOr_const_mul c hv2
  unfold Jfun
  rw [e0, f1, f2, e1, e2, ← WithLp.toLp_smul]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `J v = (v, y dX v, y dY v)` (Def. 3.1). -/
noncomputable def J : Wsub →ₗ[ℂ] K3 where
  toFun := fun v => Jfun v
  map_add' := fun v w => by
    rw [Submodule.coe_add]
    exact Jfun_add v.2 w.2
  map_smul' := fun c v => by
    rw [Submodule.coe_smul, RingHom.id_apply]
    exact Jfun_smul c v.2

theorem J_apply (v : Wsub) : J v = Jfun v := rfl

theorem J_apply_zero (v : Wsub) : (J v) 0 = toL2 v := rfl

theorem J_apply_one (v : Wsub) :
    (J v) 1 = toL2 (fun z => (z.im : ℂ) * dX (v : ℍ → ℂ) z) := rfl

theorem J_apply_two (v : Wsub) :
    (J v) 2 = toL2 (fun z => (z.im : ℂ) * dY (v : ℍ → ℂ) z) := rfl

/-- The energy space: the closure of the range of `J`, a Hilbert space. -/
noncomputable def H1 : Submodule ℂ K3 := (LinearMap.range J).topologicalClosure

instance instCompleteSpaceH1 : CompleteSpace H1 :=
  Submodule.topologicalClosure.completeSpace _

/-- The first coordinate `π : H1 → L2F`. -/
noncomputable def piH : H1 →L[ℂ] L2F :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => L2F) 0).comp H1.subtypeL

/-- The operator `T = π π†` (Lemma 3.2). -/
noncomputable def Top : L2F →L[ℂ] L2F := energyOp piH

noncomputable def P1 : L2F →L[ℂ] L2F :=
  ((‖one2‖ ^ 2 : ℝ) : ℂ)⁻¹ • (innerSL ℂ one2).smulRight one2

noncomputable def Tc : L2F →L[ℂ] L2F := Top - P1

theorem J_mem_H1 (v : Wsub) : J v ∈ H1 :=
  Submodule.le_topologicalClosure _ (LinearMap.mem_range_self J v)

theorem piH_apply (h : H1) : piH h = (h : K3) 0 := rfl

theorem piH_J (v : Wsub) : piH ⟨J v, J_mem_H1 v⟩ = toL2 v := rfl

theorem norm_piH_le (h : H1) : ‖piH h‖ ≤ ‖h‖ :=
  PiLp.norm_apply_le (h : K3) 0

/-! ## 6. Inner products -/

/-- ⟪Ju,Jv⟫ = ⟨v,u⟩_doc + E(v,u) in Mathlib's convention. -/
theorem inner_J (u v : Wsub) :
    ⟪J u, J v⟫_ℂ = ⟪toL2 u, toL2 v⟫_ℂ + ∫ z, gradPair v u z ∂μF := by
  have hu := isTest_of_Wsub u
  have hv := isTest_of_Wsub v
  obtain ⟨_, hu1, hu2⟩ := memLp_of_isTest hu
  obtain ⟨_, hv1, hv2⟩ := memLp_of_isTest hv
  obtain ⟨Cu, hCu⟩ := hu.bddGrad
  obtain ⟨Cv, hCv⟩ := hv.bddGrad
  rw [PiLp.inner_apply, Fin.sum_univ_three, J_apply_zero, J_apply_zero, J_apply_one,
    J_apply_one, J_apply_two, J_apply_two, add_assoc, inner_toLpOr hu1 hv1,
    inner_toLpOr hu2 hv2]
  congr 1
  rw [← integral_add
    (ts_integrable_conj_mul (ts_continuous_ydX hu.c1) (ts_continuous_ydX hv.c1)
      (fun z => (hCu z).1) (fun z => (hCv z).1))
    (ts_integrable_conj_mul (ts_continuous_ydY hu.c1) (ts_continuous_ydY hv.c1)
      (fun z => (hCu z).2) (fun z => (hCv z).2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [gradPair, map_mul, Complex.conj_ofReal]
  ring

/-! ## 7. The Riesz characterisation on the dense range of `J` -/

theorem adjoint_piH_of_W (q : L2F) (h : H1)
    (hq : ∀ v : Wsub, ⟪(⟨J v, J_mem_H1 v⟩ : H1), h⟫_ℂ = ⟪toL2 v, q⟫_ℂ) :
    ContinuousLinearMap.adjoint piH q = h := by
  symm
  rw [DISoft.eq_adjoint_iff]
  intro h'
  have hc0 : Continuous fun x : K3 => x 0 := by fun_prop
  have hZ : IsClosed {x : K3 | ⟪x, (h : K3)⟫_ℂ = ⟪x 0, q⟫_ℂ} :=
    isClosed_eq (continuous_id.inner continuous_const) (hc0.inner continuous_const)
  have hsub : (LinearMap.range J : Set K3) ⊆ {x : K3 | ⟪x, (h : K3)⟫_ℂ = ⟪x 0, q⟫_ℂ} := by
    rintro _ ⟨v, rfl⟩
    have h1 := hq v
    rw [Submodule.coe_inner] at h1
    exact h1
  have hmem : (h' : K3) ∈ closure (LinearMap.range J : Set K3) := by
    rw [← Submodule.topologicalClosure_coe]
    exact h'.2
  have h2 := closure_minimal hsub hZ hmem
  rw [Submodule.coe_inner]
  exact h2

/-- Weak-solution criterion: if `p ∈ W` and `w ∈ L2F` satisfy `⟪J h, J p⟫ = ⟪h, w⟫` for every
test function `h`, then `T w = p`. -/
theorem Top_weak_solution (p : Wsub) (w : L2F)
    (hw : ∀ h : Wsub, ⟪J h, J p⟫_ℂ = ⟪toL2 h, w⟫_ℂ) : Top w = toL2 p := by
  have hadj : ContinuousLinearMap.adjoint piH w = ⟨J p, J_mem_H1 p⟩ :=
    adjoint_piH_of_W w _ (fun v => by rw [Submodule.coe_inner]; exact hw v)
  change piH (ContinuousLinearMap.adjoint piH w) = toL2 p
  rw [hadj, piH_J]

/-! ## 8. Constants and basic properties of `Top` -/

/-- The constant function `1` as an element of `W`. -/
def oneW : Wsub := ⟨fun _ => (1 : ℂ), isTest_one⟩

theorem toL2_oneW : toL2 (oneW : ℍ → ℂ) = one2 := rfl

theorem inner_J_oneW (h : Wsub) : ⟪J h, J oneW⟫_ℂ = ⟪toL2 h, one2⟫_ℂ := by
  rw [inner_J]
  have h0 : (fun z => gradPair (oneW : ℍ → ℂ) h z) = fun _ => (0 : ℂ) :=
    funext fun z => gradPair_const_left 1 _ z
  rw [h0, integral_zero, add_zero, toL2_oneW]

theorem Top_one : Top one2 = one2 :=
  Top_weak_solution oneW one2 inner_J_oneW

theorem norm_one2_sq : ‖one2‖ ^ 2 = (μF Set.univ).toReal := by
  have h1 : MemLp (fun _ : ℍ => (1 : ℂ)) 2 μF := memLp_const 1
  rw [one2, norm_toLpOr_sq h1]
  simp [integral_const, measureReal_def]

theorem Top_isSelfAdjoint : IsSelfAdjoint Top := energyOp_isSelfAdjoint piH

theorem Top_re_nonneg (u : L2F) : 0 ≤ (⟪Top u, u⟫_ℂ).re := energyOp_re_nonneg piH u

theorem Top_re_le (u : L2F) : (⟪Top u, u⟫_ℂ).re ≤ ‖u‖ ^ 2 :=
  energyOp_re_le norm_piH_le u

theorem norm_Top_le : ‖Top‖ ≤ 1 := energyOp_norm_le norm_piH_le

end DISoft.SR
