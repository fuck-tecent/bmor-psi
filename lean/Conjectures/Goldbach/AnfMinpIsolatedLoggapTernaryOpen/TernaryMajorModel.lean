import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryMajorCoefficients
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryMajorIntegration
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryMajorKernel

open scoped BigOperators
open MeasureTheory
open IsolatedGoldbachFourier

namespace IsolatedGoldbach.TernaryMajor

noncomputable def majorArcIntegral (N Q W : ℕ) [NeZero W] (B : ℝ)
    (b₁ b₂ b₃ : (ZMod W)ˣ) : ℂ :=
  ∑ i ∈ arcIndices Q W, ∫ β in (-B / N)..(B / N),
    restrictedSum W b₁ N (arcCenter W i + β) *
    restrictedSum W b₂ N (arcCenter W i + β) *
    restrictedSum W b₃ N (arcCenter W i + β) * phase (-(N : ℝ) * (arcCenter W i + β))

theorem majorArcIntegral_eq_sum_intervals (N Q W : ℕ) [NeZero W] (B : ℝ)
    (b₁ b₂ b₃ : (ZMod W)ˣ) :
    majorArcIntegral N Q W B b₁ b₂ b₃ =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => q.Coprime a),
        ∑ j ∈ Finset.range W,
          ∫ α in ((a + q * j : ℕ) : ℝ) / (q * W : ℕ) - B / N..
            ((a + q * j : ℕ) : ℝ) / (q * W : ℕ) + B / N,
            restrictedSum W b₁ N α * restrictedSum W b₂ N α *
              restrictedSum W b₃ N α * phase (-(N : ℝ) * α) := by
  let F (α : ℝ) := restrictedSum W b₁ N α * restrictedSum W b₂ N α *
    restrictedSum W b₃ N α * phase (-(N : ℝ) * α)
  unfold majorArcIntegral
  change (∑ i ∈ arcIndices Q W, ∫ β in (-B / (N : ℝ))..(B / (N : ℝ)),
    F (arcCenter W i + β)) = _
  simp_rw [intervalIntegral.integral_comp_add_left, neg_div, ← sub_eq_add_neg, arcCenter]
  exact sum_arcIndices_eq_lifts Q W (fun q a =>
    ∫ α in (a : ℝ) / (q * W : ℕ) - B / N..(a : ℝ) / (q * W : ℕ) + B / N, F α)

private theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

private theorem continuous_restrictedSum (W N : ℕ) (b : ZMod W) :
    Continuous (restrictedSum W b N) := by
  unfold restrictedSum
  apply continuous_finsetSum
  intro n _
  split_ifs
  · exact continuous_const.mul (continuous_phase.comp (continuous_id.mul continuous_const))
  · exact continuous_const

private theorem uniform_model_pointwise (C : ℝ) (hC : 1 ≤ C) (hAP : APBound C)
    {N Q W : ℕ} [NeZero W] (hN : 0 < N) {B : ℝ} (hB : 0 ≤ B)
    {i : Σ _ : ℕ, ℕ × ℕ} (hi : i ∈ arcIndices Q W) (b : (ZMod W)ˣ)
    {β : ℝ} (hβ : β ∈ Set.uIoc (-B / (N : ℝ)) (B / (N : ℝ))) :
    ‖restrictedSum W b N (arcCenter W i + β) -
      projectedCoeff i.1 W (arcNumerator i) b * kernel N β‖ ≤
      errorBound C N (Q * W) (B / (N : ℝ)) := by
  have hiq : 1 ≤ i.1 ∧ i.1 ≤ Q := Finset.mem_Icc.mp (Finset.mem_sigma.mp hi).1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hR : 0 ≤ B / N := div_nonneg hB hNr.le
  have hRle : -B / (N : ℝ) ≤ B / (N : ℝ) := by rw [neg_div]; linarith
  rw [Set.uIoc_of_le hRle, neg_div] at hβ
  have hβabs : |β| ≤ B / (N : ℝ) := abs_le.mpr ⟨hβ.1.le, hβ.2⟩
  have Wpos : 0 < W := NeZero.pos W
  have hlog : 0 ≤ Real.log (8 * ((i.1 * W : ℕ) : ℝ) * ((N : ℝ) + 1)) := by
    have hqiW : (1 : ℝ) ≤ ((i.1 * W : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hiq.1 Wpos
    apply Real.log_nonneg
    nlinarith
  refine (projected_major_arc C hC hAP N i.1 W (arcNumerator i) hN hiq.1 b β).trans ?_
  unfold errorBound
  have hC₀ : 0 ≤ C := by linarith
  rw [abs_of_nonneg hR]
  have hiW : (((i.1 * W : ℕ) : ℝ)) ≤ ((Q * W : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right W hiq.2
  have hiWpos : (0 : ℝ) < ((i.1 * W : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hiq.1 Wpos
  gcongr

private theorem uniform_model_norm {N Q W : ℕ} [NeZero W]
    {i : Σ _ : ℕ, ℕ × ℕ} (hi : i ∈ arcIndices Q W) (b : (ZMod W)ˣ) (β : ℝ) :
    ‖projectedCoeff i.1 W (arcNumerator i) b * kernel N β‖ ≤ 3 * (N : ℝ) / W.totient := by
  have hkernel : kernel N β = (N : ℂ) * normalizedKernel ((N : ℝ) * β) := rfl
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hV : ‖normalizedKernel ((N : ℝ) * β)‖ ≤ 3 :=
    (norm_normalizedKernel_le _).trans (by linarith)
  rw [hkernel, norm_mul, norm_mul, Complex.norm_natCast]
  have h := mul_le_mul (projectedCoeff_norm_le i.1 W (arcNumerator i) b (arcNumerator_coprime hi))
    (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg N))
    (by positivity : 0 ≤ (N : ℝ) * ‖normalizedKernel ((N : ℝ) * β)‖) (by positivity)
  exact h.trans_eq (by ring)



theorem majorArcIntegral_model (C : ℝ) (hC : 1 ≤ C) (hAP : APBound C)
    {N Q W : ℕ} [NeZero W] (hN : 0 < N) {B : ℝ} (hB : 0 ≤ B)
    (b₁ b₂ b₃ : (ZMod W)ˣ) :
    let M := 3 * (N : ℝ) / W.totient
    let E := errorBound C N (Q * W) (B / (N : ℝ))
    ‖majorArcIntegral N Q W B b₁ b₂ b₃ -
      (∑ i ∈ arcIndices Q W, arcCoefficient i.1 W N (arcNumerator i) b₁ b₂ b₃) *
        ((N : ℂ) ^ 2 * singularIntegral B)‖ ≤
    (W : ℝ) * (Q : ℝ) ^ 2 * (3 * E * (M + E) ^ 2 * (2 * B / (N : ℝ))) := by
  dsimp only
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let M := 3 * (N : ℝ) / W.totient
  let E := errorBound C N (Q * W) (B / (N : ℝ))
  have hC₀ : 0 ≤ C := by linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hE : 0 ≤ E := by dsimp [E, errorBound]; positivity
  let S (b : (ZMod W)ˣ) (i : Σ _ : ℕ, ℕ × ℕ) (β : ℝ) :=
    restrictedSum W b N (arcCenter W i + β)
  let U (b : (ZMod W)ˣ) (i : Σ _ : ℕ, ℕ × ℕ) (β : ℝ) :=
    projectedCoeff i.1 W (arcNumerator i) b * kernel N β
  let P (i : Σ _ : ℕ, ℕ × ℕ) (β : ℝ) := phase (-(N : ℝ) * (arcCenter W i + β))
  have hS (b : (ZMod W)ˣ) (i : Σ _ : ℕ, ℕ × ℕ) : Continuous (S b i) :=
    (continuous_restrictedSum W N b).comp (continuous_const.add continuous_id)
  have hU (b : (ZMod W)ˣ) (i : Σ _ : ℕ, ℕ × ℕ) : Continuous (U b i) :=
    continuous_const.mul (continuous_const.mul (continuous_normalizedKernel.comp
      (continuous_const.mul continuous_id)))
  have hP (i : Σ _ : ℕ, ℕ × ℕ) : Continuous (P i) :=
    continuous_phase.comp (continuous_const.mul (continuous_const.add continuous_id))
  have her := major_arc_integral_error (T := arcIndices Q W)
    (S₁ := S b₁) (S₂ := S b₂) (S₃ := S b₃) (U₁ := U b₁) (U₂ := U b₂) (U₃ := U b₃)
    (P := P) (a := -B / N) (b := B / N) hM hE
    (fun i _ => ((((hS b₁ i).mul (hS b₂ i)).mul (hS b₃ i)).mul (hP i)).intervalIntegrable _ _)
    (fun i _ => ((((hU b₁ i).mul (hU b₂ i)).mul (hU b₃ i)).mul (hP i)).intervalIntegrable _ _)
    (fun _ _ _ _ => (norm_phase _).le)
    (fun _ hi β _ => ⟨uniform_model_norm hi b₁ β, uniform_model_norm hi b₂ β,
      uniform_model_norm hi b₃ β⟩)
    (fun _ hi _ hβ => ⟨uniform_model_pointwise C hC hAP hN hB hi b₁ hβ,
      uniform_model_pointwise C hC hAP hN hB hi b₂ hβ,
      uniform_model_pointwise C hC hAP hN hB hi b₃ hβ⟩)
  have hfact : (∑ i ∈ arcIndices Q W, ∫ β in (-B / (N : ℝ))..(B / (N : ℝ)),
      U b₁ i β * U b₂ i β * U b₃ i β * P i β) =
      (∑ i ∈ arcIndices Q W, arcCoefficient i.1 W N (arcNumerator i) b₁ b₂ b₃) *
        ((N : ℂ) ^ 2 * singularIntegral B) := by
    simp_rw [P, mul_add, phase_add]
    unfold U
    rw [model_arc_integral, singularIntegral_scale hN B]
    rfl
  have hlen : |B / (N : ℝ) - -B / (N : ℝ)| = 2 * B / (N : ℝ) := by
    rw [← sub_div, sub_neg_eq_add]
    rw [abs_of_nonneg (by positivity)]
    ring
  rw [hfact, hlen] at her
  change _ ≤ (W : ℝ) * (Q : ℝ) ^ 2 * (3 * E * (M + E) ^ 2 * (2 * B / (N : ℝ)))
  refine her.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast arcIndices_card_le Q W



theorem majorArcIntegral_re_lower (C : ℝ) (hC : 1 ≤ C) (hAP : APBound C)
    {N Q W : ℕ} [NeZero W] (hN : 0 < N) (hQ : 1 ≤ Q) (hW : 2 ∣ W)
    {B j : ℝ} (hB : 0 ≤ B) (hj : 0 ≤ j) (hJ : j ≤ (singularIntegral B).re)
    (b₁ b₂ b₃ : (ZMod W)ˣ) (hclasses : (b₁ : ZMod W) + b₂ + b₃ = (N : ZMod W)) :
    let M := 3 * (N : ℝ) / W.totient
    let E := errorBound C N (Q * W) (B / (N : ℝ))
    ((W : ℝ) / (W.totient : ℝ) ^ 3) * (N : ℝ) ^ 2 * (j / 4) -
      (W : ℝ) * (Q : ℝ) ^ 2 * (3 * E * (M + E) ^ 2 * (2 * B / (N : ℝ))) ≤
      (majorArcIntegral N Q W B b₁ b₂ b₃).re := by
  dsimp only
  let A := ∑ i ∈ arcIndices Q W, arcCoefficient i.1 W N (arcNumerator i) b₁ b₂ b₃
  let J := (N : ℂ) ^ 2 * singularIntegral B
  let coeff := (W : ℝ) / (W.totient : ℝ) ^ 3
  have hAc : ‖A - (coeff : ℂ)‖ ≤ 3 / 4 * coeff := by
    simpa only [A, coeff, Complex.ofReal_div, Complex.ofReal_pow] using
      arc_coefficient_sum_error (N := N) (W := W) (Q := Q) b₁ b₂ b₃ hQ hW hclasses
  have hj' : 0 ≤ (N : ℝ) ^ 2 * j := by positivity
  have hJ' : (N : ℝ) ^ 2 * j ≤ J.re := by
    unfold J
    change _ ≤ (((N : ℝ) : ℂ) ^ 2 * singularIntegral B).re
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hJ (sq_nonneg _)
  have hIm : J.im = 0 := by
    unfold J
    change (((N : ℝ) : ℂ) ^ 2 * singularIntegral B).im = 0
    rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      singularIntegral_im B hB]
    ring
  have hcoeff : 3 / 4 * coeff ≤ coeff := by
    have h : 0 ≤ coeff := by dsimp [coeff]; positivity
    linarith
  have hmodel := model_arc_re_lower hj' hJ' hIm hAc hcoeff
  have herr := majorArcIntegral_model C hC hAP (N := N) (Q := Q) (W := W) hN hB b₁ b₂ b₃
  have hre := (Complex.abs_re_le_norm _).trans herr
  rw [Complex.sub_re] at hre
  change (coeff * (N : ℝ) ^ 2 * (j / 4)) - _ ≤ _
  linarith only [hre, neg_abs_le ((majorArcIntegral N Q W B b₁ b₂ b₃).re - (A * J).re), hmodel]

end IsolatedGoldbach.TernaryMajor
