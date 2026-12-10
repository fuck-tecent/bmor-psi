import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SoftDefs
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.HypMeasure
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.LpHolomorphic
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.TestSpace
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Gap2D
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.EnergyOperator
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Resolvent

/-!
# The spectral gap (blueprint 3.16)

gap_and_operator Theorem 5.5 (transfer), Corollary 5.6, Proposition 6.1.

* Adapter: a test function `v` gives the Euclidean data `eF v`, `eFx v`, `eFy v` on the
  half-strip `gapR` satisfying `GapHyp` (`test_euclid_data`).
* `gap_on_W`: `(1/4) ∫ |v|^2 dμF ≤ ∫ re (gradPair v v) dμF` for mean-zero test functions.
* `gap_on_H1`: `(5/4) ‖piH h‖^2 ≤ ‖h‖^2` for `h ∈ H1` with `piH h` orthogonal to `one2`
  (closure argument after subtracting the constant component).
* `Tc = Top - P1` is self-adjoint with `0 ≤ re ⟪Tc x, x⟫ ≤ (4/5) ‖x‖^2`, equals `Top` on the
  orthogonal complement of `one2`, and its resolvent obeys `‖res Tc z‖ ≤ 1 / slitDist (1/4) z`.
-/

namespace DISoft.SR

open MeasureTheory Set Filter
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace

/-! ## 1. Euclidean data of a test function -/

/-- `v` in Euclidean coordinates: `(x, y) ↦ v (x + y i)`. -/
noncomputable def eF (v : ℍ → ℂ) (x y : ℝ) : ℂ := lift v ((x : ℂ) + (y : ℂ) * Complex.I)

/-- The `x`-derivative of `eF v`. -/
noncomputable def eFx (v : ℍ → ℂ) (x y : ℝ) : ℂ :=
  fderiv ℝ (lift v) ((x : ℂ) + (y : ℂ) * Complex.I) 1

/-- The `y`-derivative of `eF v`. -/
noncomputable def eFy (v : ℍ → ℂ) (x y : ℝ) : ℂ :=
  fderiv ℝ (lift v) ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I

theorem sg_pt_eq (z : ℍ) : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = (z : ℂ) :=
  Complex.re_add_im (z : ℂ)

theorem sg_im_pt (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

theorem eF_re_im (v : ℍ → ℂ) (z : ℍ) : eF v z.re z.im = v z := by
  unfold eF lift
  rw [sg_pt_eq, UpperHalfPlane.ofComplex_apply]

theorem eFx_re_im (v : ℍ → ℂ) (z : ℍ) : eFx v z.re z.im = dX v z := by
  unfold eFx dX
  rw [sg_pt_eq]

theorem eFy_re_im (v : ℍ → ℂ) (z : ℍ) : eFy v z.re z.im = dY v z := by
  unfold eFy dY
  rw [sg_pt_eq]

/-- The point `x + y i` of the upper half-plane. -/
noncomputable def ptH (x y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(x : ℂ) + (y : ℂ) * Complex.I, by rw [sg_im_pt]; exact hy⟩

theorem im_ptH (x y : ℝ) (hy : 0 < y) : (ptH x y hy).im = y := sg_im_pt x y

theorem eFx_pt (v : ℍ → ℂ) (x y : ℝ) (hy : 0 < y) : eFx v x y = dX v (ptH x y hy) := rfl

theorem eFy_pt (v : ℍ → ℂ) (x y : ℝ) (hy : 0 < y) : eFy v x y = dY v (ptH x y hy) := rfl

theorem sg_continuous_pt : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  fun_prop

theorem sg_mapsTo_pt :
    MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) gapR {w : ℂ | 0 < w.im} := by
  intro p hp
  have h2 : (1 / 2 : ℝ) ≤ p.2 := hp.2
  change 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im
  rw [sg_im_pt]
  linarith

theorem sg_hasFDerivAt {v : ℍ → ℂ} (hv : IsTest v) {w : ℂ} (hw : 0 < w.im) :
    HasFDerivAt (lift v) (fderiv ℝ (lift v) w) w :=
  ((hv.c1.contDiffAt (isOpen_upper.mem_nhds hw)).differentiableAt one_ne_zero).hasFDerivAt

/-- **Adapter**: an `IsTest` function gives the hypotheses of `Gap2D` on the Euclidean domain. -/
theorem test_euclid_data {v : ℍ → ℂ} (hv : IsTest v) :
    ∃ M : ℝ, GapHyp (eF v) (eFx v) (eFy v) M := by
  obtain ⟨B, hB⟩ := hv.bdd
  obtain ⟨K, hK⟩ := hv.bddGrad
  have hD := hv.c1.continuousOn_fderiv_of_isOpen isOpen_upper le_rfl
  refine ⟨B, GapHyp.of_grad_bound (K := K) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact hv.c1.continuousOn.comp sg_continuous_pt.continuousOn sg_mapsTo_pt
  · exact (hD.comp sg_continuous_pt.continuousOn sg_mapsTo_pt).clm_apply continuousOn_const
  · exact (hD.comp sg_continuous_pt.continuousOn sg_mapsTo_pt).clm_apply continuousOn_const
  · intro p hp
    have hw := sg_mapsTo_pt hp
    have hl : HasDerivAt (fun x : ℝ => (x : ℂ) + (p.2 : ℂ) * Complex.I) 1 p.1 := by
      simpa using ((hasDerivAt_id p.1).ofReal_comp).add_const ((p.2 : ℂ) * Complex.I)
    exact (sg_hasFDerivAt hv hw).comp_hasDerivAt p.1 hl
  · intro p hp
    have hw := sg_mapsTo_pt hp
    have hl : HasDerivAt (fun y : ℝ => (p.1 : ℂ) + (y : ℂ) * Complex.I) Complex.I p.2 := by
      simpa using (((hasDerivAt_id p.2).ofReal_comp).mul_const Complex.I).const_add (p.1 : ℂ)
    exact (sg_hasFDerivAt hv hw).comp_hasDerivAt p.2 hl
  · intro p _
    exact hB _
  · intro p hp
    have hy : 0 < p.2 := hp.2.2
    have h := (hK (ptH p.1 p.2 hy)).1
    rw [im_ptH, ← eFx_pt v p.1 p.2 hy, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hy.le] at h
    exact h
  · intro p hp
    have hy : 0 < p.2 := hp.2.2
    have h := (hK (ptH p.1 p.2 hy)).2
    rw [im_ptH, ← eFy_pt v p.1 p.2 hy, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hy.le] at h
    exact h

/-! ## 2. Transfer of the gap inequality -/

theorem sg_norm_im_mul_sq (z : ℍ) (a : ℂ) : ‖(z.im : ℂ) * a‖ ^ 2 = z.im ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem re_gradPair_self (v : ℍ → ℂ) (z : ℍ) :
    (gradPair v v z).re = ‖(z.im : ℂ) * dX v z‖ ^ 2 + ‖(z.im : ℂ) * dY v z‖ ^ 2 := by
  rw [sg_norm_im_mul_sq, sg_norm_im_mul_sq]
  have h : gradPair v v z = ((z.im ^ 2 * (‖dX v z‖ ^ 2 + ‖dY v z‖ ^ 2) : ℝ) : ℂ) := by
    unfold gradPair
    rw [Complex.mul_conj', Complex.mul_conj']
    push_cast
    ring
  rw [h, Complex.ofReal_re]
  ring

/-- Energy form of Theorem 5.5 on the test class (weighted-gradient integrand). -/
theorem gap_on_W' {v : ℍ → ℂ} (hv : IsTest v) (hmean : ∫ z, v z ∂μF = 0) :
    (1 / 4 : ℝ) * ∫ z, ‖v z‖ ^ 2 ∂μF ≤
      ∫ z, (‖(z.im : ℂ) * dX v z‖ ^ 2 + ‖(z.im : ℂ) * dY v z‖ ^ 2) ∂μF := by
  obtain ⟨M, hM⟩ := test_euclid_data hv
  have hm : ∫ p in gapF, eF v p.1 p.2 / (p.2 : ℂ) ^ 2 = 0 := by
    have h := setIntegral_fdo_eq_gapF (eF v)
    simp only [eF_re_im] at h
    rw [← h]
    exact hmean
  have hgap := gap_inequality hM hm
  have h1 : ∫ z, ‖v z‖ ^ 2 ∂μF = ∫ p in gapF, ‖eF v p.1 p.2‖ ^ 2 / p.2 ^ 2 := by
    have h := setIntegral_fdo_eq_gapF_real (fun x y => ‖eF v x y‖ ^ 2)
    simp only [eF_re_im] at h
    exact h
  have h2 : ∫ z, (‖(z.im : ℂ) * dX v z‖ ^ 2 + ‖(z.im : ℂ) * dY v z‖ ^ 2) ∂μF =
      ∫ p in gapF, (‖eFx v p.1 p.2‖ ^ 2 + ‖eFy v p.1 p.2‖ ^ 2) := by
    have h := setIntegral_fdo_sq_mul_eq_gapF_real (fun x y => ‖eFx v x y‖ ^ 2 + ‖eFy v x y‖ ^ 2)
    simp only [eFx_re_im, eFy_re_im] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [sg_norm_im_mul_sq, sg_norm_im_mul_sq]
    ring
  rw [h1, h2]
  exact hgap

/-- **Theorem 5.5, transferred** (blueprint form). -/
theorem gap_on_W {v : ℍ → ℂ} (hv : IsTest v) (hmean : ∫ z, v z ∂μF = 0) :
    (1 / 4 : ℝ) * ∫ z, ‖v z‖ ^ 2 ∂μF ≤ ∫ z, (gradPair v v z).re ∂μF := by
  have h : (fun z => (gradPair v v z).re) =
      fun z : ℍ => ‖(z.im : ℂ) * dX v z‖ ^ 2 + ‖(z.im : ℂ) * dY v z‖ ^ 2 :=
    funext fun z => re_gradPair_self v z
  rw [h]
  exact gap_on_W' hv hmean

/-! ## 3. The gap on the range of `J` -/

theorem sg_integrable_sq {g : ℍ → ℂ} (hg : Continuous g) {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun z => ‖g z‖ ^ 2) μF := by
  refine Integrable.of_bound ((hg.norm.pow 2).aestronglyMeasurable) (C ^ 2)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC z) 2

theorem norm_J_sq (w : Wsub) :
    ‖J w‖ ^ 2 = ∫ z, ‖(w : ℍ → ℂ) z‖ ^ 2 ∂μF +
      ∫ z, (‖(z.im : ℂ) * dX (w : ℍ → ℂ) z‖ ^ 2 + ‖(z.im : ℂ) * dY (w : ℍ → ℂ) z‖ ^ 2) ∂μF := by
  have hw := isTest_of_Wsub w
  obtain ⟨h0, h1, h2⟩ := memLp_of_isTest hw
  obtain ⟨C, hC⟩ := hw.bddGrad
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, J_apply_zero, J_apply_one, J_apply_two,
    norm_toLpOr_sq h0, norm_toLpOr_sq h1, norm_toLpOr_sq h2,
    integral_add (sg_integrable_sq (ts_continuous_ydX hw.c1) (fun z => (hC z).1))
      (sg_integrable_sq (ts_continuous_ydY hw.c1) (fun z => (hC z).2))]
  ring

theorem inner_one2_toL2 {v : ℍ → ℂ} (hv : MemLp v 2 μF) : ⟪one2, toL2 v⟫_ℂ = ∫ z, v z ∂μF := by
  have h1 : MemLp (fun _ : ℍ => (1 : ℂ)) 2 μF := memLp_const 1
  rw [one2, inner_toLpOr h1 hv]
  simp

theorem gap_on_J (w : Wsub) (hw : ⟪one2, toL2 (w : ℍ → ℂ)⟫_ℂ = 0) :
    (5 / 4 : ℝ) * ‖toL2 (w : ℍ → ℂ)‖ ^ 2 ≤ ‖J w‖ ^ 2 := by
  have hv := isTest_of_Wsub w
  obtain ⟨h0, _, _⟩ := memLp_of_isTest hv
  rw [inner_one2_toL2 h0] at hw
  have hg := gap_on_W' hv hw
  rw [norm_J_sq, norm_toLpOr_sq h0]
  linarith

/-! ## 4. Extension to `H1` by closure -/

theorem norm_one2_sq_pos : 0 < ‖one2‖ ^ 2 := by
  rw [norm_one2_sq]
  exact ENNReal.toReal_pos μF_univ_pos.ne' (measure_ne_top μF Set.univ)

theorem norm_one2_ne_zero : ‖one2‖ ≠ 0 := by
  intro h
  have h1 := norm_one2_sq_pos
  rw [h] at h1
  norm_num at h1

/-- The coefficient of the constant component of the first coordinate. -/
noncomputable def cOne (x : K3) : ℂ := ((‖one2‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪one2, x 0⟫_ℂ

theorem inner_one2_self : ⟪one2, one2⟫_ℂ = ((‖one2‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) one2
  · rw [Complex.ofReal_im]
    exact inner_self_im (𝕜 := ℂ) one2

theorem norm_one2_sq_ne_zero : ((‖one2‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast norm_one2_sq_pos.ne'

theorem inner_one2_sub_cOne (x : K3) : ⟪one2, x 0 - cOne x • one2⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_one2_self, cOne, mul_right_comm,
    inv_mul_cancel₀ norm_one2_sq_ne_zero, one_mul, sub_self]

/-- **Corollary 5.6** on the energy space: `(5/4) ‖π h‖^2 ≤ ‖h‖^2` when `π h ⊥ 1`. -/
theorem gap_on_H1 (h : H1) (hh : ⟪one2, piH h⟫_ℂ = 0) : (5 / 4 : ℝ) * ‖piH h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  set S : Set K3 :=
    {x | (5 / 4 : ℝ) * ‖x 0 - cOne x • one2‖ ^ 2 ≤ ‖x - cOne x • J oneW‖ ^ 2} with hS
  have hc0 : Continuous fun x : K3 => x 0 := by fun_prop
  have hc : Continuous fun x : K3 => cOne x :=
    continuous_const.mul (continuous_const.inner hc0)
  have hclosed : IsClosed S :=
    isClosed_le (continuous_const.mul ((hc0.sub (hc.smul continuous_const)).norm.pow 2))
      ((continuous_id.sub (hc.smul continuous_const)).norm.pow 2)
  have hsub : (LinearMap.range J : Set K3) ⊆ S := by
    rintro _ ⟨v, rfl⟩
    set w : Wsub := v - cOne (J v) • oneW with hwdef
    have hJw : J w = J v - cOne (J v) • J oneW := by
      rw [hwdef, map_sub, map_smul]
    have e1 : (J v) 0 - cOne (J v) • one2 = toL2 (w : ℍ → ℂ) := by
      rw [← J_apply_zero w, hJw]
      rfl
    have horth : ⟪one2, toL2 (w : ℍ → ℂ)⟫_ℂ = 0 := by
      rw [← e1]
      exact inner_one2_sub_cOne (J v)
    change (5 / 4 : ℝ) * ‖(J v) 0 - cOne (J v) • one2‖ ^ 2 ≤ ‖J v - cOne (J v) • J oneW‖ ^ 2
    rw [e1, ← hJw]
    exact gap_on_J w horth
  have hmem : (h : K3) ∈ closure (LinearMap.range J : Set K3) := by
    rw [← Submodule.topologicalClosure_coe]
    exact h.2
  have hS' := closure_minimal hsub hclosed hmem
  have hc0' : cOne (h : K3) = 0 := by
    unfold cOne
    rw [← piH_apply, hh, mul_zero]
  have hS2 : (5 / 4 : ℝ) * ‖(h : K3) 0 - cOne (h : K3) • one2‖ ^ 2 ≤
      ‖(h : K3) - cOne (h : K3) • J oneW‖ ^ 2 := hS'
  rw [hc0', zero_smul, zero_smul, sub_zero, sub_zero, ← piH_apply] at hS2
  exact hS2

/-! ## 5. The operator `Tc = Top - P1` (Proposition 6.1) -/

theorem P1_apply (x : L2F) : P1 x = (((‖one2‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪one2, x⟫_ℂ) • one2 := by
  simp [P1, smul_smul]

theorem P1_isSelfAdjoint : IsSelfAdjoint P1 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪P1 x, y⟫_ℂ = ⟪x, P1 y⟫_ℂ
  rw [P1_apply, P1_apply, inner_smul_left, inner_smul_right, map_mul, map_inv₀,
    Complex.conj_ofReal, inner_conj_symm]
  ring

theorem Tc_isSelfAdjoint : IsSelfAdjoint Tc := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪Top x - P1 x, y⟫_ℂ = ⟪x, Top y - P1 y⟫_ℂ
  have h1 : ⟪Top x, y⟫_ℂ = ⟪x, Top y⟫_ℂ := Top_isSelfAdjoint.isSymmetric x y
  have h2 : ⟪P1 x, y⟫_ℂ = ⟪x, P1 y⟫_ℂ := P1_isSelfAdjoint.isSymmetric x y
  rw [inner_sub_left, inner_sub_right, h1, h2]

theorem Top_P1 (x : L2F) : Top (P1 x) = P1 x := by
  rw [P1_apply, map_smul, Top_one]

theorem inner_one2_sub_P1 (x : L2F) : ⟪one2, x - P1 x⟫_ℂ = 0 := by
  rw [P1_apply, inner_sub_right, inner_smul_right, inner_one2_self, mul_right_comm,
    inv_mul_cancel₀ norm_one2_sq_ne_zero, one_mul, sub_self]

theorem inner_P1_eq_zero {u : L2F} (hu : ⟪one2, u⟫_ℂ = 0) (x : L2F) : ⟪u, P1 x⟫_ℂ = 0 := by
  rw [P1_apply, inner_smul_right, ← inner_conj_symm u one2, hu, map_zero, mul_zero]

theorem Tc_apply (x : L2F) : Tc x = Top (x - P1 x) := by
  rw [map_sub, Top_P1]
  rfl

theorem Tc_eq_Top {u : L2F} (hu : ⟪one2, u⟫_ℂ = 0) : Tc u = Top u := by
  have h : P1 u = 0 := by rw [P1_apply, hu, mul_zero, zero_smul]
  rw [Tc_apply, h, sub_zero]

theorem inner_Tc_self (x : L2F) : ⟪Tc x, x⟫_ℂ = ⟪Top (x - P1 x), x - P1 x⟫_ℂ := by
  have hx0 := inner_one2_sub_P1 x
  have hsym : ⟪Top (x - P1 x), P1 x⟫_ℂ = ⟪x - P1 x, Top (P1 x)⟫_ℂ :=
    Top_isSelfAdjoint.isSymmetric (x - P1 x) (P1 x)
  have h2 : ⟪Top (x - P1 x), P1 x⟫_ℂ = 0 := by
    rw [hsym, Top_P1]
    exact inner_P1_eq_zero hx0 x
  conv_lhs => rw [Tc_apply, ← sub_add_cancel x (P1 x)]
  rw [inner_add_right, sub_add_cancel, h2, add_zero]

theorem Tc_re_inner_nonneg (x : L2F) : 0 ≤ (⟪Tc x, x⟫_ℂ).re := by
  rw [inner_Tc_self]
  exact Top_re_nonneg _

theorem Top_maps_orth (u : L2F) (hu : u ∈ (ℂ ∙ one2)ᗮ) : Top u ∈ (ℂ ∙ one2)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hu ⊢
  have hsym : ⟪Top one2, u⟫_ℂ = ⟪one2, Top u⟫_ℂ := Top_isSelfAdjoint.isSymmetric one2 u
  rw [← hsym, Top_one, hu]

/-- **Proposition 6.1**: `re ⟪T u, u⟫ ≤ (4/5) ‖u‖^2` for `u ⊥ 1`. -/
theorem Top_re_le_of_orth {u : L2F} (hu : ⟪one2, u⟫_ℂ = 0) :
    (⟪Top u, u⟫_ℂ).re ≤ (4 / 5) * ‖u‖ ^ 2 := by
  have hgap : ∀ h : H1, piH h ∈ (ℂ ∙ one2)ᗮ → ‖piH h‖ ^ 2 ≤ (4 / 5) * ‖h‖ ^ 2 := by
    intro h hh
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hh
    have := gap_on_H1 h hh
    linarith
  have hu' : u ∈ (ℂ ∙ one2)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu
  exact energyOp_gap (π := piH) (ℂ ∙ one2)ᗮ (by norm_num) hgap Top_maps_orth u hu'

theorem Tc_re_inner_le (x : L2F) : (⟪Tc x, x⟫_ℂ).re ≤ (4 / 5) * ‖x‖ ^ 2 := by
  rw [inner_Tc_self]
  have h1 := Top_re_le_of_orth (inner_one2_sub_P1 x)
  have horth : ⟪x - P1 x, P1 x⟫_ℂ = 0 := inner_P1_eq_zero (inner_one2_sub_P1 x) x
  have hpy : ‖x‖ ^ 2 = ‖x - P1 x‖ ^ 2 + ‖P1 x‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (x - P1 x) (P1 x)
    rw [sub_add_cancel, horth, map_zero, mul_zero, add_zero] at h
    exact h
  have h3 : 0 ≤ ‖P1 x‖ ^ 2 := sq_nonneg _
  linarith

/-! ## 6. The resolvent of `Tc` -/

theorem slit_Tc_eq : (1 / (4 / 5 : ℝ) - 1) = 1 / 4 := by norm_num

/-- The three hypotheses of `Resolvent.lean` for `Tc` with `b = 4/5`. -/
theorem Tc_hyps : IsSelfAdjoint Tc ∧ (∀ x, 0 ≤ (⟪Tc x, x⟫_ℂ).re) ∧
    (∀ x, (⟪Tc x, x⟫_ℂ).re ≤ (4 / 5) * ‖x‖ ^ 2) :=
  ⟨Tc_isSelfAdjoint, Tc_re_inner_nonneg, Tc_re_inner_le⟩

theorem mem_slit_Tc {z : ℂ} (hz : z ∈ slit (1 / 4)) : z ∈ slit (1 / (4 / 5 : ℝ) - 1) := by
  rw [slit_Tc_eq]
  exact hz

theorem norm_res_Tc_le {z : ℂ} (hz : z ∈ slit (1 / 4)) :
    ‖res Tc z‖ ≤ 1 / slitDist (1 / 4) z := by
  have h := norm_res_le Tc_isSelfAdjoint Tc_re_inner_nonneg Tc_re_inner_le (by norm_num)
    (mem_slit_Tc hz)
  rw [slit_Tc_eq] at h
  exact h

end DISoft.SR
