import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.GreenStrip
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.PoincareC1
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.PoincareL2
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SpectralGap
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.ScalarStep5

/-!
# Green identity for Poincare series and the resolvent identity (blueprint 3.18)

gap_and_operator Prop. 4.3, Cor. 4.4, Cor. 6.5.

* `energy_poinc`: the energy pairing of `poinc m s` with a test function `v` equals the
  pairing of `lam s * P_s + 4 pi m s * P_(s+1)` with `v`.
* `Top_poinc`: `T ((lam s + 1) P_s + 4 pi m s P_(s+1)) = P_s` in `L2F`.
* `PL2_eq_res`: `P_s = 4 pi m s * res Tc (lam s) P_(s+1)` in `L2F`.

Route: unfold the energy integral to the horocycle strip (`integral_gradPair_poinc`), pass to
Euclidean coordinates (`setIntegral_eq_euclid`), apply `green_strip` to the Euclidean data
`eF v, eFx v, eFy v` of `v`, and fold the right side back with `unfold_cosets`.
-/

namespace DISoft.SR

open MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate InnerProductSpace ENNReal
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

/-! ## 1. Euclidean data of a test function -/

theorem gp_eF_at (v : ℍ → ℂ) {x y : ℝ} (hy : 0 < y) :
    eF v x y = v (upperHalfPlaneAt (x, y)) := by
  unfold eF lift
  rw [← upperHalfPlaneAt_coe hy, UpperHalfPlane.ofComplex_apply]

theorem gp_eFx_at (v : ℍ → ℂ) {x y : ℝ} (hy : 0 < y) :
    eFx v x y = dX v (upperHalfPlaneAt (x, y)) := by
  unfold eFx dX
  rw [upperHalfPlaneAt_coe hy]

theorem gp_eFy_at (v : ℍ → ℂ) {x y : ℝ} (hy : 0 < y) :
    eFy v x y = dY v (upperHalfPlaneAt (x, y)) := by
  unfold eFy dY
  rw [upperHalfPlaneAt_coe hy]

theorem gp_seed_at (m : ℕ) (s : ℂ) {x y : ℝ} (hy : 0 < y) :
    seed m s (upperHalfPlaneAt (x, y)) = pE m s x y := by
  rw [seed_eq, upperHalfPlaneAt_coe hy, upperHalfPlaneAt_im (p := (x, y)) hy]
  rfl

theorem gp_lift_add_one {v : ℍ → ℂ} (hv : IsModInv v) {w : ℂ} (hw : 0 < w.im) :
    lift v (w + 1) = lift v w := by
  have hw1 : 0 < (w + 1).im := by simpa using hw
  unfold lift
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw1, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have h : (⟨w + 1, hw1⟩ : ℍ) = (1 : ℝ) +ᵥ (⟨w, hw⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_vadd]
    push_cast
    ring
  rw [h, periodic_of_isModInv hv]

/-- A test function gives the hypotheses `StripData` of `GreenStrip`. -/
theorem stripData_of_isTest {v : ℍ → ℂ} (hv : IsTest v) :
    ∃ B : ℝ, StripData (eF v) (eFx v) (eFy v) B := by
  obtain ⟨B, hB⟩ := hv.bdd
  obtain ⟨K, hK⟩ := hv.bddGrad
  have hD := hv.c1.continuousOn_fderiv_of_isOpen isOpen_upper le_rfl
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
      {p : ℝ × ℝ | 0 < p.2} {w : ℂ | 0 < w.im} := by
    intro p hp
    show 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im
    rw [sg_im_pt]
    exact hp
  have hpt : ∀ x y : ℝ, 0 < y → 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by
    intro x y hy
    rw [sg_im_pt]
    exact hy
  refine ⟨max B K, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y hy
    unfold eF
    have e : (((x + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        ((x : ℂ) + (y : ℂ) * Complex.I) + 1 := by
      push_cast
      ring
    rw [e, gp_lift_add_one hv.inv (hpt x y hy)]
  · intro x y hy
    unfold eFx
    have e : (((x + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        ((x : ℂ) + (y : ℂ) * Complex.I) + 1 := by
      push_cast
      ring
    rw [e, ← fderiv_comp_add_right (𝕜 := ℝ) (f := lift v) (x := (x : ℂ) + (y : ℂ) * Complex.I)
      (1 : ℂ)]
    have hev : (fun w : ℂ => lift v (w + 1)) =ᶠ[nhds ((x : ℂ) + (y : ℂ) * Complex.I)] lift v := by
      filter_upwards [isOpen_upper.mem_nhds (hpt x y hy)] with w hw
      exact gp_lift_add_one hv.inv hw
    rw [hev.fderiv_eq]
  · intro x y hy
    have hl : HasDerivAt (fun x' : ℝ => (x' : ℂ) + (y : ℂ) * Complex.I) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * Complex.I)
    have h := HasFDerivAt.comp_hasDerivAt (f := fun x' : ℝ => (x' : ℂ) + (y : ℂ) * Complex.I) x
      (sg_hasFDerivAt hv (hpt x y hy)) hl
    unfold eF eFx
    exact h
  · intro x y hy
    have hl : HasDerivAt (fun y' : ℝ => (x : ℂ) + (y' : ℂ) * Complex.I) Complex.I y := by
      simpa using (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add (x : ℂ)
    have h := HasFDerivAt.comp_hasDerivAt (f := fun y' : ℝ => (x : ℂ) + (y' : ℂ) * Complex.I) y
      (sg_hasFDerivAt hv (hpt x y hy)) hl
    unfold eF eFy
    exact h
  · have h0 : ContinuousOn (fun p : ℝ × ℝ => eF v p.1 p.2) {p : ℝ × ℝ | 0 < p.2} :=
      hv.c1.continuousOn.comp sg_continuous_pt.continuousOn hmaps
    have h1 : ContinuousOn (fun p : ℝ × ℝ => eFx v p.1 p.2) {p : ℝ × ℝ | 0 < p.2} :=
      (hD.comp sg_continuous_pt.continuousOn hmaps).clm_apply continuousOn_const
    have h2 : ContinuousOn (fun p : ℝ × ℝ => eFy v p.1 p.2) {p : ℝ × ℝ | 0 < p.2} :=
      (hD.comp sg_continuous_pt.continuousOn hmaps).clm_apply continuousOn_const
    exact h0.prodMk (h1.prodMk h2)
  · intro x y hy
    have hat : (upperHalfPlaneAt (x, y)).im = y := upperHalfPlaneAt_im (p := (x, y)) hy
    refine ⟨?_, ?_, ?_⟩
    · rw [gp_eF_at v hy]
      exact (hB _).trans (le_max_left _ _)
    · have h := (hK (upperHalfPlaneAt (x, y))).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hat, abs_of_pos hy] at h
      rw [gp_eFx_at v hy]
      exact h.trans (le_max_right _ _)
    · have h := (hK (upperHalfPlaneAt (x, y))).2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hat, abs_of_pos hy] at h
      rw [gp_eFy_at v hy]
      exact h.trans (le_max_right _ _)

/-! ## 2. The energy side in Euclidean coordinates -/

theorem gradPair_seed_at (m : ℕ) (s : ℂ) (v : ℍ → ℂ) {x y : ℝ} (hy : 0 < y) :
    ((y ^ 2)⁻¹ : ℝ) • gradPair (seed m s) v (upperHalfPlaneAt (x, y)) =
      2 * Real.pi * Complex.I * m * pE m s x y * conj (eFx v x y)
        + (s / y - 2 * Real.pi * m) * pE m s x y * conj (eFy v x y) := by
  unfold gradPair
  rw [dX_seed, dY_seed, gp_seed_at m s hy, upperHalfPlaneAt_im (p := (x, y)) hy,
    ← gp_eFx_at v hy, ← gp_eFy_at v hy]
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  rw [Complex.real_smul]
  push_cast
  field_simp

theorem energy_strip_euclid (m : ℕ) (s : ℂ) (v : ℍ → ℂ) :
    ∫ z in unitHorocycleStrip, gradPair (seed m s) v z
      = ∫ p in Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi 0,
        (2 * Real.pi * Complex.I * m * pE m s p.1 p.2 * conj (eFx v p.1 p.2)
          + (s / p.2 - 2 * Real.pi * m) * pE m s p.1 p.2 * conj (eFy v p.1 p.2)) := by
  rw [setIntegral_eq_euclid measurableSet_strip, image_strip]
  refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioi) (fun p hp => ?_)
  obtain ⟨x, y⟩ := p
  have hy : 0 < y := hp.2
  exact gradPair_seed_at m s v hy

/-! ## 3. Unfolding the pairing of a Poincare series with a test function -/

theorem unfold_poinc_mul_conj {m : ℕ} (hm : 1 ≤ m) {t : ℂ} (ht : 1 < t.re) {v : ℍ → ℂ}
    (hv : IsTest v) :
    MeasureTheory.IntegrableOn (fun z => seed m t z * conj (v z)) unitHorocycleStrip ∧
      ∫ z, poinc m t z * conj (v z) ∂μF = ∫ z in unitHorocycleStrip, seed m t z * conj (v z) := by
  obtain ⟨B, hB⟩ := hv.bdd
  have hum : StronglyMeasurable v := (ts_continuous_of_c1 hv.c1).stronglyMeasurable
  let W : ℍ → ℂ := fun z => seed m t z * conj (v z)
  have hWm : StronglyMeasurable W :=
    (seed_continuous m t).stronglyMeasurable.mul (Complex.continuous_conj.comp_stronglyMeasurable hum)
  have hWp : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z := by
    intro z
    simp only [W, seed_periodic, periodic_of_isModInv hv.inv z]
  obtain ⟨Bp, hBp⟩ := poinc_bdd hm (σ₀ := t.re) (σ₁ := t.re) ht
  have hT : ∀ z : ℍ, ∑' r : CosetIdx, ‖seed m t (r.out⁻¹ • z)‖ ≤ Bp :=
    fun z => (hBp t le_rfl le_rfl z).2
  have hpt : ∀ z : ℍ, ∑' r : CosetIdx, ‖W (r.out⁻¹ • z)‖ₑ ≤ ENNReal.ofReal (Bp * B) := by
    intro z
    have hS := (summable_norm_seed hm ht z).mul_right ‖v z‖
    have he : ∀ r : CosetIdx, ‖W (r.out⁻¹ • z)‖ₑ =
        ENNReal.ofReal (‖seed m t (r.out⁻¹ • z)‖ * ‖v z‖) := by
      intro r
      rw [← ofReal_norm]
      simp only [W, norm_mul, Complex.norm_conj, isModInv_gamma0 hv.inv]
    simp only [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hS,
      tsum_mul_right]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul (hT z) (hB z) (norm_nonneg _) ((tsum_nonneg fun _ => norm_nonneg _).trans (hT z)))
  have hfin : ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, ‖W (r.out⁻¹ • z)‖ₑ < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_fdo_lt_top
  obtain ⟨hInt, hEq⟩ := unfold_cosets hWm hWp hfin
  refine ⟨hInt, ?_⟩
  rw [← hEq]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
  simp only [W, isModInv_gamma0 hv.inv, poinc_eq_tsum]
  rw [tsum_mul_right]

theorem integrable_poinc_mul_conj {m : ℕ} (hm : 1 ≤ m) {t : ℂ} (ht : 1 < t.re) {v : ℍ → ℂ}
    (hv : IsTest v) : Integrable (fun z => poinc m t z * conj (v z)) μF := by
  obtain ⟨B, hB⟩ := poinc_bdd hm (σ₀ := t.re) (σ₁ := t.re) ht
  obtain ⟨C, hC⟩ := hv.bdd
  refine Integrable.of_bound ((stronglyMeasurable_poinc hm ht).aestronglyMeasurable.mul
    (Complex.continuous_conj.comp (ts_continuous_of_c1 hv.c1)).aestronglyMeasurable) (B * C)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (hB t le_rfl le_rfl z).1 (hC z) (norm_nonneg _)
    ((norm_nonneg _).trans (hB t le_rfl le_rfl z).1)

theorem rhs_strip_euclid {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {v : ℍ → ℂ}
    (hv : IsTest v) :
    lam s * ∫ z, poinc m s z * conj (v z) ∂μF
        + 4 * Real.pi * m * s * ∫ z, poinc m (s + 1) z * conj (v z) ∂μF
      = ∫ p in Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi 0,
        (s * (1 - s) * pE m s p.1 p.2 + 4 * Real.pi * m * s * pE m (s + 1) p.1 p.2)
          * conj (eF v p.1 p.2) / (p.2 : ℂ) ^ 2 := by
  have hs1 : 1 < (s + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  obtain ⟨i0, e0⟩ := unfold_poinc_mul_conj hm hs hv
  obtain ⟨i1, e1⟩ := unfold_poinc_mul_conj hm hs1 hv
  rw [e0, e1, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i0.const_mul (lam s)) (i1.const_mul (4 * Real.pi * m * s)),
    setIntegral_eq_euclid measurableSet_strip, image_strip]
  refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioi) (fun p hp => ?_)
  obtain ⟨x, y⟩ := p
  have hy : 0 < y := hp.2
  show ((y ^ 2)⁻¹ : ℝ) • (lam s * (seed m s (upperHalfPlaneAt (x, y)) *
      conj (v (upperHalfPlaneAt (x, y)))) + 4 * Real.pi * m * s *
      (seed m (s + 1) (upperHalfPlaneAt (x, y)) * conj (v (upperHalfPlaneAt (x, y))))) = _
  rw [gp_seed_at m s hy, gp_seed_at m (s + 1) hy, ← gp_eF_at v hy, Complex.real_smul]
  unfold lam
  push_cast
  ring

/-! ## 4. Prop. 4.3 / Cor. 4.4 -/

/-- Prop. 4.3 in split form. -/
theorem energy_poinc_split {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {v : ℍ → ℂ}
    (hv : IsTest v) :
    ∫ z, gradPair (poinc m s) v z ∂μF
      = lam s * ∫ z, poinc m s z * conj (v z) ∂μF
        + 4 * Real.pi * m * s * ∫ z, poinc m (s + 1) z * conj (v z) ∂μF := by
  obtain ⟨B, hSD⟩ := stripData_of_isTest hv
  rw [rhs_strip_euclid hm hs hv, integral_gradPair_poinc hm hs hv, energy_strip_euclid]
  exact green_strip hm hs hSD

/-- Prop. 4.3 (Green identity for the Poincare series against a test function). -/
theorem energy_poinc {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {v : ℍ → ℂ} (hv : IsTest v) :
    ∫ z, gradPair (poinc m s) v z ∂μF
      = ∫ z, (lam s * poinc m s z + 4 * Real.pi * m * s * poinc m (s + 1) z) * conj (v z) ∂μF := by
  have hs1 : 1 < (s + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  rw [energy_poinc_split hm hs hv, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_poinc_mul_conj hm hs hv).const_mul _)
      ((integrable_poinc_mul_conj hm hs1 hv).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
  simp only
  ring

/-- Cor. 4.4: `T ((λ + 1) P_s + 4 π m s P_(s+1)) = P_s`. -/
theorem Top_poinc {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    Top ((lam s + 1) • PL2 m s + (4 * Real.pi * m * s) • PL2 m (s + 1)) = PL2 m s := by
  have hs1 : 1 < (s + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  let p : Wsub := ⟨poinc m s, isTest_poinc hm hs⟩
  refine Top_weak_solution p _ (fun h => ?_)
  have hh := isTest_of_Wsub h
  have hh2 := (memLp_of_isTest hh).1
  rw [inner_J]
  change ⟪toL2 (h : ℍ → ℂ), toL2 (poinc m s)⟫_ℂ + ∫ z, gradPair (poinc m s) (h : ℍ → ℂ) z ∂μF = _
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  unfold PL2
  rw [inner_toLpOr hh2 (memLp_poinc hm hs), inner_toLpOr hh2 (memLp_poinc hm hs1),
    energy_poinc_split hm hs hh]
  have e : ∀ t : ℂ, ∫ z, poinc m t z * conj ((h : ℍ → ℂ) z) ∂μF
      = ∫ z, conj ((h : ℍ → ℂ) z) * poinc m t z ∂μF := fun t => by
    simp only [mul_comm]
  rw [e, e]
  ring

/-- Cor. 6.5 in `L2F`: `P_s = 4 π m s · R(λ_s) P_(s+1)`, with `R = res Tc`. -/
theorem PL2_eq_res {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    PL2 m s = (4 * Real.pi * m * s) • res Tc (lam s) (PL2 m (s + 1)) := by
  have hs1 : 1 < (s + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hz : lam s ∈ slit (1 / (4 / 5 : ℝ) - 1) :=
    mem_slit_Tc (lam_mem_slit (by intro h; linarith))
  have key : PL2 m s = res Tc (lam s) ((4 * Real.pi * m * s : ℂ) • PL2 m (s + 1)) := by
    refine eq_res_of_S Tc_isSelfAdjoint Tc_re_inner_nonneg Tc_re_inner_le (by norm_num) hz ?_
    have hT := Top_poinc hm hs
    rw [map_add, map_smul, map_smul] at hT
    rw [map_smul, Tc_eq_Top (inner_one2_PL2 hm hs1), ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply,
      Tc_eq_Top (inner_one2_PL2 hm hs), sub_eq_iff_eq_add']
    exact hT.symm
  exact key.trans (map_smul _ _ _)

end DISoft.SR
