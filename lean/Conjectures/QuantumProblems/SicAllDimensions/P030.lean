import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Conjectures.QuantumProblems.SicAllDimensions.P022
import Conjectures.QuantumProblems.SicAllDimensions.P027
import Conjectures.QuantumProblems.SicAllDimensions.P028
import Conjectures.QuantumProblems.SicAllDimensions.P029

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Real
open scoped MatrixGroups
namespace SIC
private lemma modular_growth_period_data (γ : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im) :
    0 < (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im ∧
      0 < ‖fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ‖ :=
  ⟨flt_im_pos γ hτ, norm_pos_iff.mpr
    (fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ))⟩
private lemma denominator_zero_distance (γ : SL(2, ℤ)) (n : ℤ) (τ : ℂ)
    (hτ : 0 < τ.im) (δ : ℝ) (z : ℂ)
    (hz : τ.im / 2 ≤ (z + n * τ).im)
    (haway : ∀ u ∈ faddeevModularUHPPoles γ n τ, δ ≤ ‖z - u‖)
    (k : ℤ) (j : ℕ) :
    min δ (τ.im / 2) / ‖fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ‖ ≤
      ‖z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
        ((k : ℂ) - j * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)‖ := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let v : ℂ := (k : ℂ) - j * σ
  let u : ℂ := ε * v
  have hε : ε ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ)
  have hεnorm : 0 < ‖ε‖ := norm_pos_iff.mpr hε
  have hdiv : u / ε = v := by simp [u, hε]
  have hden : qPochhammer (u / ε) σ = 0 := by
    rw [hdiv]
    exact qPochhammer_intCast_sub_natCast_mul_eq_zero k j σ
  have hd : min δ (τ.im / 2) ≤ ‖z - u‖ := by
    by_cases hnum : qPochhammer (u + n * τ) τ = 0
    · have him := im_nonpos_of_qPochhammer_eq_zero hτ hnum
      have hshift : (z - u).im = (z + n * τ).im - (u + n * τ).im := by
        simp only [Complex.sub_im, Complex.add_im]
        ring
      have hheight : τ.im / 2 ≤ (z - u).im := by rw [hshift]; linarith
      exact (min_le_right _ _).trans
        (hheight.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _)))
    · exact (min_le_left _ _).trans
        (haway u ⟨hden, hnum⟩)
  have hscale : ‖z - u‖ = ‖ε‖ * ‖z / ε - v‖ := by
    have heq : z - u = ε * (z / ε - v) := by
      dsimp [u]
      field_simp [hε]
    rw [heq, norm_mul]
  rw [hscale] at hd
  apply (div_le_iff₀ hεnorm).mpr
  simpa [mul_comm] using hd
private lemma numerator_zero_distance (γ : SL(2, ℤ)) (n : ℤ) (τ : ℂ)
    (hτ : 0 < τ.im) (δ : ℝ) (z : ℂ)
    (hz : (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im / 2 ≤
      (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (haway : ∀ u ∈ faddeevModularUHPZeros γ n τ, δ ≤ ‖z - u‖)
    (k : ℤ) (j : ℕ) :
    min δ (‖fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ‖ *
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im / 2) ≤
      ‖z + n * τ - ((k : ℂ) - j * τ)‖ := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let v : ℂ := (k : ℂ) - j * τ
  let u : ℂ := v - n * τ
  have hε : ε ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ)
  have hεnorm : 0 < ‖ε‖ := norm_pos_iff.mpr hε
  have hnum : qPochhammer (u + n * τ) τ = 0 := by
    have heq : u + n * τ = v := by dsimp [u]; ring
    rw [heq]
    exact qPochhammer_intCast_sub_natCast_mul_eq_zero k j τ
  have hd : min δ (‖ε‖ * σ.im / 2) ≤ ‖z - u‖ := by
    by_cases hden : qPochhammer (u / ε) σ = 0
    · have him := im_nonpos_of_qPochhammer_eq_zero (flt_im_pos γ hτ) hden
      have hheight : σ.im / 2 ≤ (z / ε - u / ε).im := by
        rw [Complex.sub_im]
        linarith
      have hdist : σ.im / 2 ≤ ‖z / ε - u / ε‖ :=
        hheight.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      have heq : z - u = ε * (z / ε - u / ε) := by
        field_simp [hε]
      rw [heq, norm_mul]
      have hmul := mul_le_mul_of_nonneg_left hdist hεnorm.le
      exact (min_le_right _ _).trans (by nlinarith)
    · exact (min_le_left _ _).trans (haway u ⟨hnum, hden⟩)
  have heq : z + n * τ - v = z - u := by dsimp [u]; ring
  rwa [heq]
private lemma qPochhammer_zero_distance_of_half_height (τ y : ℂ) (hτ : 0 < τ.im)
    (hy : τ.im / 2 ≤ y.im) (k : ℤ) (j : ℕ) :
    τ.im / 2 ≤ ‖y - ((k : ℂ) - j * τ)‖ := by
  have him : (y - ((k : ℂ) - j * τ)).im = y.im + (j : ℝ) * τ.im := by
    simp [Complex.sub_im, Complex.mul_im]
  have hnonneg : 0 ≤ (j : ℝ) * τ.im := mul_nonneg (Nat.cast_nonneg _) hτ.le
  calc
    τ.im / 2 ≤ (y - ((k : ℂ) - j * τ)).im := by rw [him]; linarith
    _ ≤ |(y - ((k : ℂ) - j * τ)).im| := le_abs_self _
    _ ≤ ‖y - ((k : ℂ) - j * τ)‖ := Complex.abs_im_le_norm _
private lemma norm_qTheta_shift_comparison (τ₁ τ₂ a a' b b' : ℂ) (B : ℝ)
    (hbase : ‖qTheta a τ₁‖ ≤
      B * Real.exp (qThetaGrowth a τ₁ - qThetaGrowth b τ₂) * ‖qTheta b τ₂‖)
    (ha : ‖qTheta a' τ₁‖ =
      Real.exp (qThetaGrowth a' τ₁ - qThetaGrowth a τ₁) * ‖qTheta a τ₁‖)
    (hb : ‖qTheta b' τ₂‖ =
      Real.exp (qThetaGrowth b' τ₂ - qThetaGrowth b τ₂) * ‖qTheta b τ₂‖) :
    ‖qTheta a' τ₁‖ ≤
      max B 1 * Real.exp (qThetaGrowth a' τ₁ - qThetaGrowth b' τ₂) *
        ‖qTheta b' τ₂‖ := by
  have hbase' : ‖qTheta a τ₁‖ ≤
      max B 1 * Real.exp (qThetaGrowth a τ₁ - qThetaGrowth b τ₂) *
        ‖qTheta b τ₂‖ := by
    calc
      _ ≤ B * Real.exp (qThetaGrowth a τ₁ - qThetaGrowth b τ₂) *
          ‖qTheta b τ₂‖ := hbase
      _ ≤ _ := by gcongr; exact le_max_left _ _
  rw [ha]
  calc
    _ ≤ Real.exp (qThetaGrowth a' τ₁ - qThetaGrowth a τ₁) *
        (max B 1 * Real.exp (qThetaGrowth a τ₁ - qThetaGrowth b τ₂) *
          ‖qTheta b τ₂‖) :=
      mul_le_mul_of_nonneg_left hbase' (Real.exp_nonneg _)
    _ = max B 1 * Real.exp (qThetaGrowth a' τ₁ - qThetaGrowth b' τ₂) *
        ‖qTheta b' τ₂‖ := by
      have hexp : Real.exp (qThetaGrowth a' τ₁ - qThetaGrowth a τ₁) *
          Real.exp (qThetaGrowth a τ₁ - qThetaGrowth b τ₂) =
          Real.exp (qThetaGrowth a' τ₁ - qThetaGrowth b' τ₂) *
            Real.exp (qThetaGrowth b' τ₂ - qThetaGrowth b τ₂) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [hb]
      calc
        _ = max B 1 * (Real.exp (qThetaGrowth a' τ₁ - qThetaGrowth a τ₁) *
            Real.exp (qThetaGrowth a τ₁ - qThetaGrowth b τ₂)) *
            ‖qTheta b τ₂‖ := by ring
        _ = _ := by rw [hexp]; ring
private lemma bound_of_three_height_regions (x y : ℂ) (t₁ t₂ E V C₁ C₂ C₃ : ℝ)
    (hden : t₂ / 2 ≤ y.im → V ≤ C₁ * Real.exp E)
    (hnum : t₁ / 2 ≤ x.im → V ≤ C₂ * Real.exp E)
    (htheta : x.im ≤ t₁ / 2 → y.im ≤ t₂ / 2 → V ≤ C₃ * Real.exp E) :
    V ≤ max C₁ (max C₂ C₃) * Real.exp E := by
  by_cases hy : t₂ / 2 ≤ y.im
  · exact (hden hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · by_cases hx : t₁ / 2 ≤ x.im
    · exact (hnum hx).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_nonneg _))
    · exact (htheta (le_of_lt (lt_of_not_ge hx))
        (le_of_lt (lt_of_not_ge hy))).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_nonneg _))
theorem exists_norm_faddeevModularUHP_le (γ : SL(2, ℤ)) (n : ℤ) (τ : ℂ) (hτ : 0 < τ.im)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C, ∀ z : ℂ, (∀ u ∈ faddeevModularUHPPoles γ n τ, δ ≤ ‖z - u‖) →
      ‖faddeevModularUHP γ n 0 z τ‖ ≤
        C * Real.exp (qPochhammerGrowth (z + n * τ) τ -
          qPochhammerGrowth (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  obtain ⟨hσ, hε⟩ := modular_growth_period_data γ τ hτ
  let d := min δ (τ.im / 2) / ‖ε‖
  have hd : 0 < d := div_pos (lt_min hδ (by positivity)) hε
  obtain ⟨C₁, h₁⟩ := exists_norm_qPochhammer_div_le_exp τ σ hτ hσ (σ.im / 2)
    (by positivity)
  obtain ⟨C₂, h₂⟩ := exists_norm_qPochhammer_div_le_exp τ σ hτ hσ d hd
  obtain ⟨Cq, hq⟩ := exists_norm_qPochhammer_div_le_of_norm_qTheta_le τ σ hτ hσ
  obtain ⟨B, hB⟩ := exists_norm_qTheta_le_flt γ τ hτ
  let K := max B 1
  have hK : 0 ≤ K := le_trans zero_le_one (le_max_right _ _)
  refine ⟨max C₁ (max C₂ (Cq * K)), ?_⟩
  intro z haway
  let x := z + n * τ
  let y := z / ε
  let E := qPochhammerGrowth x τ - qPochhammerGrowth y σ
  apply bound_of_three_height_regions x y τ.im σ.im E
    ‖faddeevModularUHP γ n 0 z τ‖ C₁ C₂ (Cq * K)
  · intro hy
    simpa [faddeevModularUHP] using h₁ x y
      (qPochhammer_zero_distance_of_half_height σ y hσ hy)
  · intro hx
    simpa [faddeevModularUHP] using h₂ x y (by
      intro k j
      exact denominator_zero_distance γ n τ hτ δ z hx haway k j)
  · intro hx hy
    simpa [faddeevModularUHP] using hq K x y hK hx hy
      (norm_qTheta_shift_comparison τ σ z x y y B (hB z)
        (norm_qTheta_add_intCast_mul z τ hτ n) (by simp))
theorem exists_norm_inv_faddeevModularUHP_le (γ : SL(2, ℤ)) (n : ℤ) (τ : ℂ) (hτ : 0 < τ.im)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C, ∀ z : ℂ, (∀ u ∈ faddeevModularUHPZeros γ n τ, δ ≤ ‖z - u‖) →
      ‖(faddeevModularUHP γ n 0 z τ)⁻¹‖ ≤
        C * Real.exp (qPochhammerGrowth (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
            (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) - qPochhammerGrowth (z + n * τ) τ) := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  obtain ⟨hσ, hε⟩ := modular_growth_period_data γ τ hτ
  let d := min δ (‖ε‖ * σ.im / 2)
  have hd : 0 < d := lt_min hδ (by positivity)
  obtain ⟨C₁, h₁⟩ := exists_norm_qPochhammer_div_le_exp σ τ hσ hτ (τ.im / 2)
    (by positivity)
  obtain ⟨C₂, h₂⟩ := exists_norm_qPochhammer_div_le_exp σ τ hσ hτ d hd
  obtain ⟨Cq, hq⟩ := exists_norm_qPochhammer_div_le_of_norm_qTheta_le σ τ hσ hτ
  obtain ⟨B, hB⟩ := exists_norm_qTheta_flt_le γ τ hτ
  let K := max B 1
  have hK : 0 ≤ K := le_trans zero_le_one (le_max_right _ _)
  refine ⟨max C₁ (max C₂ (Cq * K)), ?_⟩
  intro z haway
  let x := z + n * τ
  let y := z / ε
  let E := qPochhammerGrowth y σ - qPochhammerGrowth x τ
  apply bound_of_three_height_regions y x σ.im τ.im E
    ‖(faddeevModularUHP γ n 0 z τ)⁻¹‖ C₁ C₂ (Cq * K)
  · intro hx
    simpa [faddeevModularUHP, inv_div] using h₁ y x
      (qPochhammer_zero_distance_of_half_height τ x hτ hx)
  · intro hy
    simpa [faddeevModularUHP, inv_div] using h₂ y x (by
      intro k j
      exact numerator_zero_distance γ n τ hτ δ z hy haway k j)
  · intro hy hx
    simpa [faddeevModularUHP, inv_div] using hq K y x hK hy hx
      (norm_qTheta_shift_comparison σ τ y y z x B (hB z)
        (by simp) (norm_qTheta_add_intCast_mul z τ hτ n))
end SIC
end
end

section
noncomputable section
open Complex Real Filter
open scoped MatrixGroups Topology
namespace SIC
private lemma fiveTermKernel_phase (γ : SL(2, ℤ)) (ℓ m : ℤ) (w τ z : ℂ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    ((((γ 1 0 : ℤ) : ℂ) * z + fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (z + m * τ)) =
      (((γ 1 0 : ℤ) : ℂ) * w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ) * z +
        m * (ℓ * τ + w) := by
  field_simp [hε]
  ring
private lemma three_exp_mul (A B E F G b T : ℝ) (h : E + F + G = b + T) :
    (A * Real.exp E) * (B * Real.exp F) * Real.exp G =
      (A * B * Real.exp b) * Real.exp T := by
  calc
    _ = A * B * Real.exp (E + F + G) := by rw [Real.exp_add, Real.exp_add]; ring
    _ = _ := by rw [h, Real.exp_add]; ring
private lemma norm_sub_ge_im (z u : ℂ) : |z.im - u.im| ≤ ‖z - u‖ := by
  simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z - u)
private lemma norm_sub_ge_scaled_im (e z u : ℂ) (he : e ≠ 0) :
    ‖e‖ * |(z / e).im - (u / e).im| ≤ ‖z - u‖ := by
  have h := Complex.abs_im_le_norm ((z - u) / e)
  rw [sub_div, Complex.sub_im, ← sub_div, Complex.norm_div] at h
  have he' : 0 < ‖e‖ := norm_pos_iff.mpr he
  calc
    _ ≤ ‖e‖ * (‖z - u‖ / ‖e‖) := mul_le_mul_of_nonneg_left h he'.le
    _ = _ := by field_simp
private lemma fiveTerm_norm_of_im_gap (z u : ℂ) {δ : ℝ}
    (hgap : δ ≤ z.im - u.im) : δ ≤ ‖z - u‖ := by
  calc
    δ ≤ z.im - u.im := hgap
    _ ≤ |z.im - u.im| := le_abs_self _
    _ ≤ ‖z - u‖ := norm_sub_ge_im z u
private lemma fiveTerm_norm_of_scaled_im_gap (e z u : ℂ) (he : e ≠ 0) {δ : ℝ}
    (hgap : δ / ‖e‖ ≤ (z / e).im - (u / e).im) : δ ≤ ‖z - u‖ := by
  have hen : 0 < ‖e‖ := norm_pos_iff.mpr he
  calc
    δ = ‖e‖ * (δ / ‖e‖) := by field_simp
    _ ≤ ‖e‖ * ((z / e).im - (u / e).im) :=
      mul_le_mul_of_nonneg_left hgap hen.le
    _ ≤ ‖e‖ * |(z / e).im - (u / e).im| := by
      gcongr
      exact le_abs_self _
    _ ≤ ‖z - u‖ := norm_sub_ge_scaled_im e z u he
private lemma fiveTerm_neg_norm_le_im (a : ℂ) : -‖a‖ ≤ a.im := by
  simpa using (neg_le_neg (Complex.im_le_norm (-a)))
private lemma fiveTerm_kernel_norm (γ : SL(2, ℤ)) (ℓ p m : ℤ) (w y τ z : ℂ)
    (he : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    ‖fiveTermKernelUHP γ ℓ p w y τ m z‖ =
      ‖faddeevModularUHP γ (m + 1) 0 z τ‖ *
      ‖(faddeevModularUHP γ (m + p) 0 (z + y) τ)⁻¹‖ *
      Real.exp (-2 * π *
        (((((γ 1 0 : ℤ) : ℂ) * w /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ) * z) +
          m * (ℓ * τ + w)).im) := by
  unfold fiveTermKernelUHP
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_exp_two_pi_I_mul,
    fiveTermKernel_phase γ ℓ m w τ z he]
private lemma fiveTerm_two_growth {x y A B E F : ℝ}
    (hx : x ≤ A * Real.exp E) (hy : y ≤ B * Real.exp F) (hy0 : 0 ≤ y) :
    x * y ≤ (|A| * Real.exp E) * (|B| * Real.exp F) := by
  have hx' := hx.trans
    (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le)
  have hy' := hy.trans
    (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos _).le)
  exact mul_le_mul hx' hy' hy0 (by positivity)
def fiveTermGrowthExponent (γ : SL(2, ℤ)) (ℓ p m : ℤ)
    (w y τ z : ℂ) : ℝ :=
  -2 * π * ((((γ 1 0 : ℤ) : ℂ) * w /
    fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ) * z).im +
    qPochhammerGrowth (z + ((m + 1 : ℤ) : ℂ) * τ) τ -
    qPochhammerGrowth (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) +
    qPochhammerGrowth ((z + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) -
    qPochhammerGrowth (z + y + ((m + p : ℤ) : ℂ) * τ) τ
theorem exists_norm_fiveTermKernelUHP_le (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ)
    (hτ : 0 < τ.im) (m : ℤ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C, ∀ z : ℂ, (∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, δ ≤ ‖z - u‖) →
      (∀ u ∈ faddeevModularUHPZeros γ (m + p) τ, δ ≤ ‖z + y - u‖) →
      ‖fiveTermKernelUHP γ ℓ p w y τ m z‖ ≤
        C * Real.exp (fiveTermGrowthExponent γ ℓ p m w y τ z) := by
  obtain ⟨A, hA⟩ := exists_norm_faddeevModularUHP_le γ (m + 1) τ hτ δ hδ
  obtain ⟨B, hB⟩ := exists_norm_inv_faddeevModularUHP_le γ (m + p) τ hτ δ hδ
  let b : ℝ := -2 * π * (m * (ℓ * τ + w)).im
  refine ⟨|A| * |B| * Real.exp b, ?_⟩
  intro z hp hz
  have he := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  let E := qPochhammerGrowth (z + ((m + 1 : ℤ) : ℂ) * τ) τ -
    qPochhammerGrowth (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
  let F := qPochhammerGrowth ((z + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) -
    qPochhammerGrowth (z + y + ((m + p : ℤ) : ℂ) * τ) τ
  let G := -2 * π * (((((γ 1 0 : ℤ) : ℂ) * w /
    fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ) * z) + m * (ℓ * τ + w)).im
  have hprod : ‖faddeevModularUHP γ (m + 1) 0 z τ‖ *
      ‖(faddeevModularUHP γ (m + p) 0 (z + y) τ)⁻¹‖ ≤
      (|A| * Real.exp E) * (|B| * Real.exp F) :=
    fiveTerm_two_growth (hA z hp) (hB (z + y) hz) (norm_nonneg _)
  rw [fiveTerm_kernel_norm γ ℓ p m w y τ z he]
  calc
    _ ≤ (|A| * Real.exp E) * (|B| * Real.exp F) * Real.exp G :=
      mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = _ := by
      apply three_exp_mul
      dsimp [fiveTermGrowthExponent, E, F, G, b]
      ring
theorem continuous_fiveTermKernelUHP_growthExponent
    (γ : SL(2, ℤ)) (ℓ p m : ℤ) (w y τ : ℂ) :
    Continuous (fun z : ℂ => fiveTermGrowthExponent γ ℓ p m w y τ z) := by
  have h₁ := (continuous_qPochhammerGrowth τ).comp
    (show Continuous (fun z : ℂ => z + ((m + 1 : ℤ) : ℂ) * τ) by fun_prop)
  have h₂ := (continuous_qPochhammerGrowth (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)).comp
    (show Continuous (fun z : ℂ => z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) by fun_prop)
  have h₃ := (continuous_qPochhammerGrowth (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)).comp
    (show Continuous (fun z : ℂ => (z + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) by fun_prop)
  have h₄ := (continuous_qPochhammerGrowth τ).comp
    (show Continuous (fun z : ℂ => z + y + ((m + p : ℤ) : ℂ) * τ) by fun_prop)
  have hphase : Continuous (fun z : ℂ => -2 * π *
      (((((γ 1 0 : ℤ) : ℂ) * w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ) * z)).im) :=
    by fun_prop
  exact (((hphase.add h₁).sub h₂).add h₃).sub h₄
private lemma exists_eventually_norm_sub_ge_of_isClosed {S : Set ℂ} (hS : IsClosed S)
    {e : ℂ} (he : e ∉ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 e, ∀ u ∈ S, δ ≤ ‖z - u‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl e he
  refine ⟨r / 2, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds e (by positivity : 0 < r / 2)] with z hz u hu
  have heu : r ≤ dist u e := by
    by_contra h
    exact (hball (Metric.mem_ball.mpr (lt_of_not_ge h))) hu
  have hze : dist z e < r / 2 := Metric.mem_ball.mp hz
  have hzu : r / 2 ≤ dist z u := by
    have htri := dist_triangle u z e
    rw [dist_comm u z] at htri
    linarith
  simpa only [dist_eq_norm] using hzu
private lemma fiveTerm_punctured_separation (γ : SL(2, ℤ)) (p m : ℤ)
    (y τ e : ℂ) (hτ : 0 < τ.im)
    (hR : e ∉ faddeevModularUHPPoles γ (m + 1) τ)
    (hL : e + y ∉ faddeevModularUHPZeros γ (m + p) τ) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ᶠ z in 𝓝 e, ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, δ ≤ ‖z - u‖) ∧
      (∀ᶠ z in 𝓝 e, ∀ u ∈ faddeevModularUHPZeros γ (m + p) τ,
        δ ≤ ‖z + y - u‖) := by
  obtain ⟨δR, hδR, hnearR⟩ := exists_eventually_norm_sub_ge_of_isClosed
    (isClosed_faddeevModularUHPPoles γ (m + 1) τ hτ) hR
  obtain ⟨δL, hδL, hnearL⟩ := exists_eventually_norm_sub_ge_of_isClosed
    (isClosed_faddeevModularUHPZeros γ (m + p) τ hτ) hL
  refine ⟨min δR δL, lt_min hδR hδL, ?_, ?_⟩
  · filter_upwards [hnearR] with z hz u hu
    exact (min_le_left _ _).trans (hz u hu)
  · have hnearL' := ((continuous_add_const y).tendsto e).eventually hnearL
    filter_upwards [hnearL'] with z hz u hu
    exact (min_le_right _ _).trans (hz u hu)
theorem isBoundedUnder_fiveTermKernelUHP_punctured
    (γ : SL(2, ℤ)) (ℓ p m : ℤ) (w y τ e : ℂ) (hτ : 0 < τ.im)
    (hR : e ∉ faddeevModularUHPPoles γ (m + 1) τ)
    (hL : e + y ∉ faddeevModularUHPZeros γ (m + p) τ) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] e)
      (fun z => ‖fiveTermKernelUHP γ ℓ p w y τ m z‖) := by
  obtain ⟨δ, hδ, hnearR, hnearL⟩ :=
    fiveTerm_punctured_separation γ p m y τ e hτ hR hL
  obtain ⟨C, hC⟩ := exists_norm_fiveTermKernelUHP_le
    γ ℓ p w y τ hτ m δ hδ
  let E : ℂ → ℝ := fiveTermGrowthExponent γ ℓ p m w y τ
  have hE : Continuous E :=
    continuous_fiveTermKernelUHP_growthExponent γ ℓ p m w y τ
  have hB : IsBoundedUnder (· ≤ ·) (𝓝 e) (fun z => C * Real.exp (E z)) :=
    (continuous_const.mul (Real.continuous_exp.comp hE)).continuousAt.isBoundedUnder_le
  obtain ⟨B, hB⟩ := hB
  have hnear : ∀ᶠ z in 𝓝 e,
      ‖fiveTermKernelUHP γ ℓ p w y τ m z‖ ≤ B := by
    filter_upwards [hnearR, hnearL, hB] with z hzR hzL hzB
    exact (hC z hzR hzL).trans hzB
  exact ⟨B, hnear.filter_mono nhdsWithin_le_nhds⟩
private lemma fiveTerm_high_poles_far (γ : SL(2, ℤ)) (m : ℤ) (τ : ℂ)
    (hτ : 0 < τ.im) (T : ℝ) (z : ℂ)
    (hT : 1 / ‖fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ‖ ≤ T)
    (hz : T ≤ (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im) :
    ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, 1 ≤ ‖z - u‖ := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have he : e ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  intro u hu
  have hu0 : (u / e).im ≤ 0 :=
    im_nonpos_of_qPochhammer_eq_zero (flt_im_pos γ hτ) hu.1
  exact fiveTerm_norm_of_scaled_im_gap e z u he (by linarith)
private lemma fiveTerm_high_zeros_far (γ : SL(2, ℤ)) (m p : ℤ) (y τ : ℂ)
    (hτ : 0 < τ.im) (δ T : ℝ) (z : ℂ)
    (hT : δ + ‖y + ((m + p : ℤ) : ℂ) * τ‖ ≤ T) (hz : T ≤ z.im) :
    ∀ u ∈ faddeevModularUHPZeros γ (m + p) τ, δ ≤ ‖z + y - u‖ := by
  intro u hu
  have hu0 : (u + ((m + p : ℤ) : ℂ) * τ).im ≤ 0 :=
    im_nonpos_of_qPochhammer_eq_zero hτ hu.1
  have hb := fiveTerm_neg_norm_le_im (y + ((m + p : ℤ) : ℂ) * τ)
  simp only [add_im] at hb
  apply fiveTerm_norm_of_im_gap (z + y) u
  simp only [add_im] at hu0 ⊢
  linarith
private lemma fiveTerm_high_tau_growth (m p : ℤ) (y τ z : ℂ) (T : ℝ)
    (hT : ‖((m + 1 : ℤ) : ℂ) * τ‖ +
      ‖y + ((m + p : ℤ) : ℂ) * τ‖ ≤ T) (hz : T ≤ z.im) :
    qPochhammerGrowth (z + ((m + 1 : ℤ) : ℂ) * τ) τ = 0 ∧
      qPochhammerGrowth (z + y + ((m + p : ℤ) : ℂ) * τ) τ = 0 := by
  have ha := fiveTerm_neg_norm_le_im (((m + 1 : ℤ) : ℂ) * τ)
  have hb := fiveTerm_neg_norm_le_im (y + ((m + p : ℤ) : ℂ) * τ)
  simp only [add_im] at hb
  have h1 : 0 ≤ (z + ((m + 1 : ℤ) : ℂ) * τ).im := by
    simp only [add_im]
    linarith [norm_nonneg (y + ((m + p : ℤ) : ℂ) * τ)]
  have h2 : 0 ≤ (z + y + ((m + p : ℤ) : ℂ) * τ).im := by
    simp only [add_im]
    linarith [norm_nonneg (((m + 1 : ℤ) : ℂ) * τ)]
  exact ⟨qPochhammerGrowth_of_nonneg τ h1, qPochhammerGrowth_of_nonneg τ h2⟩
private lemma fiveTerm_high_sigma_growth (γ : SL(2, ℤ)) (y τ z : ℂ) (T : ℝ)
    (hT0 : 0 ≤ T) (hTy : ‖y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ‖ ≤ T)
    (hz : T ≤ (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im) :
    qPochhammerGrowth (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) = 0 ∧
      qPochhammerGrowth ((z + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) = 0 := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hy := fiveTerm_neg_norm_le_im (y / e)
  have h1 : 0 ≤ (z / e).im := le_trans hT0 hz
  have h2 : 0 ≤ ((z + y) / e).im := by
    rw [add_div, add_im]
    linarith
  exact ⟨qPochhammerGrowth_of_nonneg _ h1, qPochhammerGrowth_of_nonneg _ h2⟩
theorem exists_norm_fiveTermKernelUHP_le_upper (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ)
    (hτ : 0 < τ.im) (m : ℤ) :
    ∃ C T : ℝ, ∀ z : ℂ, T ≤ z.im → T ≤ (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im →
      ‖fiveTermKernelUHP γ ℓ p w y τ m z‖ ≤
        C * Real.exp (-2 * π * ((((γ 1 0 : ℤ) : ℂ) * w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          ℓ) * z).im) := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let α : ℂ := ((m + 1 : ℤ) : ℂ) * τ
  let β : ℂ := y + ((m + p : ℤ) : ℂ) * τ
  have he : e ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  have hen : 0 < ‖e‖ := norm_pos_iff.mpr he
  obtain ⟨C, hC⟩ :=
    exists_norm_fiveTermKernelUHP_le γ ℓ p w y τ hτ m 1 (by norm_num)
  let T : ℝ := max (1 / ‖e‖) (1 + ‖α‖ + ‖β‖ + ‖y / e‖)
  refine ⟨C, T, ?_⟩
  intro z hz hze
  have hTε : 1 / ‖e‖ ≤ T := le_max_left _ _
  have hT : 1 + ‖α‖ + ‖β‖ + ‖y / e‖ ≤ T := le_max_right _ _
  have hT0 : 0 ≤ T := le_trans (one_div_pos.mpr hen).le hTε
  have hp := fiveTerm_high_poles_far γ m τ hτ T z hTε hze
  have hz' := fiveTerm_high_zeros_far γ m p y τ hτ 1 T z
    (by dsimp [β] at hT ⊢; linarith [norm_nonneg α, norm_nonneg (y / e)]) hz
  obtain ⟨h1, h4⟩ := fiveTerm_high_tau_growth m p y τ z T
    (by dsimp [α, β] at hT ⊢; linarith [norm_nonneg (y / e)]) hz
  obtain ⟨h2, h3⟩ := fiveTerm_high_sigma_growth γ y τ z T hT0
    (by dsimp [α, β, e] at hT ⊢; linarith [norm_nonneg α, norm_nonneg β]) hze
  simpa only [fiveTermGrowthExponent, h1, h2, h3, h4, sub_zero, add_zero] using hC z hp hz'
private lemma fiveTerm_im_mul_identity (e a b : ℂ) :
    (e * a).im * (e * b).im - Complex.normSq e * a.im * b.im =
      e.im * (e * a * b).im := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring
private lemma fiveTerm_im_div_identity (e y z : ℂ) (he : e ≠ 0) :
    y.im * z.im - Complex.normSq e * (y / e).im * (z / e).im =
      e.im * (y * z / e).im := by
  have hy : e * (y / e) = y := by field_simp
  have hz : e * (z / e) = z := by field_simp
  simpa only [hy, hz, mul_div_assoc] using fiveTerm_im_mul_identity e (y / e) (z / e)
private lemma fiveTerm_im_c_mul_div (c : ℝ) (e y z τ : ℂ) (he : e ≠ 0)
    (hτ : 0 < τ.im) (he_im : e.im = c * τ.im) :
    (((c : ℂ) * y / e) * z).im =
      (y.im * z.im - Complex.normSq e * (y / e).im * (z / e).im) / τ.im := by
  have hcx : (((c : ℂ) * y / e) * z) = (c : ℂ) * (y * z / e) := by ring
  rw [hcx, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hi := fiveTerm_im_div_identity e y z he
  rw [he_im] at hi
  apply (eq_div_iff hτ.ne').mpr
  nlinarith
private lemma fiveTerm_linear_generic (c ℓ p : ℝ) (e w y z τ σ : ℂ)
    (he : e ≠ 0) (hτ : 0 < τ.im) (he_im : e.im = c * τ.im)
    (hσ : σ.im = τ.im / Complex.normSq e) :
    ((((c : ℂ) * w / e + ℓ) * z).im -
        z.im * ((((1 - p : ℝ) : ℂ) * τ - y).im) / τ.im -
        (z / e).im * (y / e).im / σ.im) =
      ((((c : ℂ) * (w + y) / e + ℓ + p - 1) * z).im) := by
  have hcx : (((c : ℂ) * (w + y) / e + ℓ + p - 1) * z) =
      (((c : ℂ) * w / e + ℓ) * z) + (((c : ℂ) * y / e) * z) +
        (((p - 1 : ℝ) : ℂ) * z) := by push_cast; ring
  have hmu : (((c : ℂ) * (w + y) / e + ℓ + p - 1) * z).im =
      (((c : ℂ) * w / e + ℓ) * z).im + (((c : ℂ) * y / e) * z).im +
        (p - 1) * z.im := by
    rw [hcx]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  have ha : ((((1 - p : ℝ) : ℂ) * τ - y).im) = (1 - p) * τ.im - y.im := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  have hs : (z / e).im * (y / e).im / σ.im =
      Complex.normSq e * (z / e).im * (y / e).im / τ.im := by
    rw [hσ]
    field_simp [hτ.ne', (Complex.normSq_pos.mpr he).ne']
  rw [hmu, ha, hs, fiveTerm_im_c_mul_div c e y z τ he hτ he_im]
  field_simp [hτ.ne']
  ring
private lemma fiveTerm_linear_identity (γ : SL(2, ℤ)) (ℓ p m : ℤ) (w y z τ : ℂ)
    (hτ : 0 < τ.im) :
    ((((γ 1 0 : ℤ) : ℂ) * w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ) * z).im -
      z.im * (((((m + 1 : ℤ) : ℂ) * τ) -
        (y + ((m + p : ℤ) : ℂ) * τ)).im) / τ.im -
      (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im *
        (y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im /
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im =
      ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1) * z).im := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have he : e ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  have hei : e.im = (γ 1 0 : ℝ) * τ.im := fltDenominator_im (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hs : σ.im = τ.im / Complex.normSq e := flt_im γ τ
  have h := fiveTerm_linear_generic (γ 1 0 : ℝ) (ℓ : ℝ) (p : ℝ)
    e w y z τ σ he hτ hei hs
  have hshift : ((((m + 1 : ℤ) : ℂ) * τ) -
      (y + ((m + p : ℤ) : ℂ) * τ)) = (((1 - (p : ℝ)) : ℂ) * τ - y) := by
    push_cast
    ring
  rw [hshift]
  simpa only [e, σ, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_intCast] using h
private lemma fiveTerm_lower_theta_exponent (γ : SL(2, ℤ)) (ℓ p m : ℤ)
    (w y z τ : ℂ) (hτ : 0 < τ.im) :
    -2 * π * ((((γ 1 0 : ℤ) : ℂ) * w /
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ) * z).im +
      qThetaGrowth (z + ((m + 1 : ℤ) : ℂ) * τ) τ -
      qThetaGrowth (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) +
      qThetaGrowth ((z + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) -
      qThetaGrowth (z + y + ((m + p : ℤ) : ℂ) * τ) τ =
    -2 * π * ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1) * z).im +
      (qThetaGrowth (((m + 1 : ℤ) : ℂ) * τ) τ -
        qThetaGrowth (y + ((m + p : ℤ) : ℂ) * τ) τ +
        qThetaGrowth (y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let α : ℂ := ((m + 1 : ℤ) : ℂ) * τ
  let β : ℂ := y + ((m + p : ℤ) : ℂ) * τ
  let a := y / e
  let u := z / e
  have hα := qThetaGrowth_add z α τ
  have hβ := qThetaGrowth_add z β τ
  have hs := qThetaGrowth_add u a σ
  have harg : (z + y) / e = u + a := by dsimp [u, a]; ring
  rw [← harg] at hs
  have hlin := fiveTerm_linear_identity γ ℓ p m w y z τ hτ
  have hβarg : z + β = z + y + ((m + p : ℤ) : ℂ) * τ := by
    dsimp [β]
    ring
  rw [hβarg] at hβ
  dsimp [α, β, e, σ, a, u] at hα hβ hs hlin ⊢
  linear_combination -2 * π * hlin + hα - hβ + hs
private lemma fiveTerm_low_poles_far (γ : SL(2, ℤ)) (m : ℤ) (τ : ℂ)
    (hτ : 0 < τ.im) (T : ℝ) (z : ℂ)
    (hT : 1 + ‖((m + 1 : ℤ) : ℂ) * τ‖ ≤ T) (hz : z.im ≤ -T) :
    ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, 1 ≤ ‖z - u‖ := by
  intro u hu
  have hui := im_le_im_add_of_mem_faddeevModularUHPPoles γ (m + 1) hτ hu
  have ha := Complex.im_le_norm (((m + 1 : ℤ) : ℂ) * τ)
  have hgap : 1 ≤ u.im - z.im := by
    simp only [add_im] at hui
    linarith
  simpa only [norm_sub_rev] using fiveTerm_norm_of_im_gap u z hgap
private lemma fiveTerm_low_zeros_far (γ : SL(2, ℤ)) (m p : ℤ) (y τ : ℂ)
    (hτ : 0 < τ.im) (T : ℝ) (z : ℂ)
    (hT : 1 / ‖fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ‖ +
      ‖y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ‖ ≤ T)
    (hz : (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im ≤ -T) :
    ∀ u ∈ faddeevModularUHPZeros γ (m + p) τ, 1 ≤ ‖z + y - u‖ := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have he : e ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  intro u hu
  have hui := im_le_im_div_of_mem_faddeevModularUHPZeros γ (m + p) hτ hu
  have hy := Complex.im_le_norm (y / e)
  have hgap : 1 / ‖e‖ ≤ (u / e).im - ((z + y) / e).im := by
    rw [add_div, add_im]
    linarith [flt_im_pos γ hτ]
  simpa only [norm_sub_rev] using
    fiveTerm_norm_of_scaled_im_gap e u (z + y) he hgap
private lemma fiveTerm_low_growth (γ : SL(2, ℤ)) (m p : ℤ) (y τ z : ℂ) (T : ℝ)
    (hT : ‖((m + 1 : ℤ) : ℂ) * τ‖ +
      ‖y + ((m + p : ℤ) : ℂ) * τ‖ +
      ‖y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ‖ ≤ T)
    (hz : z.im ≤ -T)
    (hze : (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im ≤ -T) :
    qPochhammerGrowth (z + ((m + 1 : ℤ) : ℂ) * τ) τ =
        qThetaGrowth (z + ((m + 1 : ℤ) : ℂ) * τ) τ ∧
      qPochhammerGrowth (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
        qThetaGrowth (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ∧
      qPochhammerGrowth ((z + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
        qThetaGrowth ((z + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ∧
      qPochhammerGrowth (z + y + ((m + p : ℤ) : ℂ) * τ) τ =
        qThetaGrowth (z + y + ((m + p : ℤ) : ℂ) * τ) τ := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have ha := Complex.im_le_norm (((m + 1 : ℤ) : ℂ) * τ)
  have hb := Complex.im_le_norm (y + ((m + p : ℤ) : ℂ) * τ)
  simp only [add_im] at hb
  have hy := Complex.im_le_norm (y / e)
  have h1 : (z + ((m + 1 : ℤ) : ℂ) * τ).im ≤ 0 := by
    simp only [add_im]
    linarith [norm_nonneg (y + ((m + p : ℤ) : ℂ) * τ), norm_nonneg (y / e)]
  have h4 : (z + y + ((m + p : ℤ) : ℂ) * τ).im ≤ 0 := by
    simp only [add_im]
    linarith [norm_nonneg (((m + 1 : ℤ) : ℂ) * τ), norm_nonneg (y / e)]
  have h2 : (z / e).im ≤ 0 := by
    linarith [norm_nonneg (((m + 1 : ℤ) : ℂ) * τ),
      norm_nonneg (y + ((m + p : ℤ) : ℂ) * τ), norm_nonneg (y / e)]
  have h3 : ((z + y) / e).im ≤ 0 := by
    rw [add_div, add_im]
    linarith [norm_nonneg (((m + 1 : ℤ) : ℂ) * τ),
      norm_nonneg (y + ((m + p : ℤ) : ℂ) * τ)]
  exact ⟨qPochhammerGrowth_of_nonpos τ h1,
    qPochhammerGrowth_of_nonpos _ h2, qPochhammerGrowth_of_nonpos _ h3,
    qPochhammerGrowth_of_nonpos τ h4⟩
private lemma fiveTerm_absorb_exponent {N C E F H : ℝ} (h : N ≤ C * Real.exp E)
    (hE : E ≤ F + H) : N ≤ (|C| * Real.exp H) * Real.exp F := by
  calc
    N ≤ C * Real.exp E := h
    _ ≤ |C| * Real.exp E :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (F + H) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (abs_nonneg C)
    _ = _ := by rw [Real.exp_add]; ring
theorem exists_norm_fiveTermKernelUHP_le_lower (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ)
    (hτ : 0 < τ.im) (m : ℤ) :
    ∃ C T : ℝ, ∀ z : ℂ, z.im ≤ -T → (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im ≤ -T →
      ‖fiveTermKernelUHP γ ℓ p w y τ m z‖ ≤
        C * Real.exp (-2 * π * ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1) * z).im) := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let α : ℂ := ((m + 1 : ℤ) : ℂ) * τ
  let β : ℂ := y + ((m + p : ℤ) : ℂ) * τ
  obtain ⟨C, hC⟩ :=
    exists_norm_fiveTermKernelUHP_le γ ℓ p w y τ hτ m 1 (by norm_num)
  let B : ℝ := qThetaGrowth α τ - qThetaGrowth β τ + qThetaGrowth (y / e) σ
  let T : ℝ := 1 / ‖e‖ + 1 + ‖α‖ + ‖β‖ + ‖y / e‖ + ‖τ‖ + ‖σ‖
  refine ⟨|C| * Real.exp B, T, ?_⟩
  intro z hz hze
  have he : e ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  have hT1 : 1 + ‖α‖ ≤ T := by
    dsimp [T]
    linarith [norm_nonneg β, norm_nonneg (y / e), norm_nonneg τ,
      norm_nonneg σ, (one_div_pos.mpr (norm_pos_iff.mpr he))]
  have hT2 : 1 / ‖e‖ + ‖y / e‖ ≤ T := by
    dsimp [T]
    linarith [norm_nonneg α, norm_nonneg β, norm_nonneg τ, norm_nonneg σ]
  have hT3 : ‖α‖ + ‖β‖ + ‖y / e‖ ≤ T := by
    dsimp [T]
    linarith [norm_nonneg τ, norm_nonneg σ,
      (one_div_pos.mpr (norm_pos_iff.mpr he))]
  have hp := fiveTerm_low_poles_far γ m τ hτ T z hT1 hz
  have hz' := fiveTerm_low_zeros_far γ m p y τ hτ T z hT2 hze
  obtain ⟨h1, h2, h3, h4⟩ := fiveTerm_low_growth γ m p y τ z T hT3 hz hze
  have hbase := hC z hp hz'
  unfold fiveTermGrowthExponent at hbase
  rw [h1, h2, h3, h4, fiveTerm_lower_theta_exponent γ ℓ p m w y z τ hτ]
    at hbase
  exact fiveTerm_absorb_exponent hbase (le_refl _)
private lemma fiveTerm_shift_bound (a σ : ℂ) (hσ : 0 < σ.im) :
    ∃ D, ∀ u : ℂ, qPochhammerGrowth (u + a) σ - qPochhammerGrowth u σ ≤
      2 * π * a.im * min u.im 0 / σ.im + D := by
  obtain ⟨D, hD⟩ := exists_abs_qPochhammerGrowth_add_sub_le a σ hσ
  refine ⟨D, fun u => ?_⟩
  linarith [hD u, le_abs_self (qPochhammerGrowth (u + a) σ -
    qPochhammerGrowth u σ - 2 * π * a.im * min u.im 0 / σ.im)]
theorem exists_norm_fiveTermKernelUHP_le_top (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ)
    (hτ : 0 < τ.im) (m : ℤ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C T : ℝ, ∀ z : ℂ, T ≤ z.im →
      (∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, δ ≤ ‖z - u‖) →
      ‖fiveTermKernelUHP γ ℓ p w y τ m z‖ ≤
        C * Real.exp (-2 * π * ((((γ 1 0 : ℤ) : ℂ) * w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
            ℓ) * z).im +
          2 * π * (y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im *
            min (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im 0 / (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im) := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let α : ℂ := ((m + 1 : ℤ) : ℂ) * τ
  let β : ℂ := y + ((m + p : ℤ) : ℂ) * τ
  obtain ⟨C, hC⟩ :=
    exists_norm_fiveTermKernelUHP_le γ ℓ p w y τ hτ m δ hδ
  obtain ⟨D, hD⟩ := fiveTerm_shift_bound (y / e) σ (flt_im_pos γ hτ)
  let T : ℝ := δ + 1 + ‖α‖ + ‖β‖
  refine ⟨|C| * Real.exp D, T, ?_⟩
  intro z hz hp
  have hz' := fiveTerm_high_zeros_far γ m p y τ hτ δ T z
    (by dsimp [T, β]; linarith [norm_nonneg α]) hz
  obtain ⟨h1, h4⟩ := fiveTerm_high_tau_growth m p y τ z T
    (by dsimp [T, α, β]; linarith [hδ]) hz
  have harg : (z + y) / e = z / e + y / e := by ring
  have hdiff := hD (z / e)
  rw [← harg] at hdiff
  have hbase := hC z hp hz'
  have hE : fiveTermGrowthExponent γ ℓ p m w y τ z ≤
      (-2 * π * ((((γ 1 0 : ℤ) : ℂ) * w / e + ℓ) * z).im +
        2 * π * (y / e).im * min (z / e).im 0 / σ.im) + D := by
    unfold fiveTermGrowthExponent
    rw [h1, h4]
    linarith [hdiff]
  exact fiveTerm_absorb_exponent hbase hE
private lemma fiveTerm_right_phase_generic (c : ℝ) (e σ L w y z τ : ℂ)
    (he : e ≠ 0) (hτ : 0 < τ.im) (he_im : e.im = c * τ.im)
    (hσ : σ.im = τ.im / Complex.normSq e) (hL : L.im = c * (w / e).im) :
    -2 * π * (L * z).im + 2 * π * (y / e).im * (z / e).im / σ.im =
      -2 * π * c * ((w + y) / e).im * z.re +
        (2 * π * ((y / e).im * e.re / τ.im - L.re)) * z.im := by
  have hdiv : (z / e).im / σ.im =
      (z.im * e.re - z.re * e.im) / τ.im := by
    rw [Complex.div_im, hσ]
    field_simp [hτ.ne', (Complex.normSq_pos.mpr he).ne']
  have hwy : ((w + y) / e).im = (w / e).im + (y / e).im := by
    rw [add_div, Complex.add_im]
  rw [Complex.mul_im, hwy, hL, mul_div_assoc, hdiv, he_im]
  field_simp [hτ.ne']
  ring
theorem fiveTerm_right_phase (γ : SL(2, ℤ)) (ℓ : ℤ) (w y z τ : ℂ)
    (hτ : 0 < τ.im) :
    -2 * π * ((((γ 1 0 : ℤ) : ℂ) * w /
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ) * z).im +
      2 * π * (y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im *
        (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im /
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im =
      -2 * π * (γ 1 0 : ℝ) *
        ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im * z.re +
      (2 * π * ((y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im *
        (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re / τ.im -
        (((γ 1 0 : ℤ) : ℂ) * w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ).re)) * z.im := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let L : ℂ := ((γ 1 0 : ℤ) : ℂ) * w / e + ℓ
  have he : e ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  have hei : e.im = (γ 1 0 : ℝ) * τ.im := fltDenominator_im (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hs : σ.im = τ.im / Complex.normSq e := flt_im γ τ
  have hL : L.im = (γ 1 0 : ℝ) * (w / e).im := by
    dsimp [L]
    rw [mul_div_assoc, Complex.mul_im]
    simp only [Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
  have h := fiveTerm_right_phase_generic (γ 1 0 : ℝ) e σ L w y z τ
    he hτ hei hs hL
  simpa only [e, σ, L] using h
private lemma fiveTerm_right_div_im (e z : ℂ) (Y A : ℝ)
    (he : 0 < e.im) (hn : 0 < Complex.normSq e)
    (hx : (|e.re| * Y + Complex.normSq e * A) / e.im ≤ z.re)
    (hy : |z.im| ≤ Y) : (z / e).im ≤ -A := by
  have hreal : z.im * e.re ≤ |e.re| * Y := by
    calc
      z.im * e.re ≤ |z.im * e.re| := le_abs_self _
      _ = |z.im| * |e.re| := abs_mul _ _
      _ ≤ Y * |e.re| := mul_le_mul_of_nonneg_right hy (abs_nonneg _)
      _ = |e.re| * Y := by ring
  have hXmul : |e.re| * Y + Complex.normSq e * A ≤ z.re * e.im :=
    (div_le_iff₀ he).mp hx
  rw [show (z / e).im =
    (z.im * e.re - z.re * e.im) / Complex.normSq e by
      rw [Complex.div_im]
      ring]
  apply (div_le_iff₀ hn).mpr
  nlinarith [hreal, hXmul]
private lemma fiveTerm_right_zeros_far (γ : SL(2, ℤ)) (m p : ℤ) (y τ z : ℂ)
    (hτ : 0 < τ.im) (δ : ℝ)
    (hz : ((z + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im ≤
      -(flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im -
        δ / ‖fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ‖) :
    ∀ u ∈ faddeevModularUHPZeros γ (m + p) τ, δ ≤ ‖z + y - u‖ := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have he : e ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  intro u hu
  have hui := im_le_im_div_of_mem_faddeevModularUHPZeros γ (m + p) hτ hu
  change (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im ≤ (u / e).im at hui
  change ((z + y) / e).im ≤
    -(flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im - δ / ‖e‖ at hz
  have hgap : δ / ‖e‖ ≤ (u / e).im - ((z + y) / e).im := by
    linarith [flt_im_pos γ hτ]
  simpa only [norm_sub_rev] using
    fiveTerm_norm_of_scaled_im_gap e u (z + y) he hgap
private lemma fiveTerm_right_geometry (γ : SL(2, ℤ)) (hc : 0 < γ 1 0)
    (m p : ℤ) (y τ : ℂ) (hτ : 0 < τ.im) (δ Y : ℝ) (hδ : 0 < δ) :
    ∃ X : ℝ, ∀ z : ℂ, X ≤ z.re → |z.im| ≤ Y →
      (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im ≤ 0 ∧
      (∀ u ∈ faddeevModularUHPZeros γ (m + p) τ, δ ≤ ‖z + y - u‖) := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let a := y / e
  let A : ℝ := σ.im + δ / ‖e‖ + ‖a‖ + 1
  have he : e ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  have hei : e.im = (γ 1 0 : ℝ) * τ.im := fltDenominator_im (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hepos : 0 < e.im := by
    rw [hei]
    exact mul_pos (by exact_mod_cast hc) hτ
  refine ⟨(|e.re| * Y + Complex.normSq e * A) / e.im, ?_⟩
  intro z hx hy
  have hze := fiveTerm_right_div_im e z Y A hepos (Complex.normSq_pos.mpr he) hx hy
  have hA : 0 ≤ A := by
    dsimp [A]
    have hen : 0 < ‖e‖ := norm_pos_iff.mpr he
    have hσ : 0 < σ.im := flt_im_pos γ hτ
    positivity
  have hσz : (z / e).im ≤ 0 := by linarith
  have hzy : ((z + y) / e).im ≤ -σ.im - δ / ‖e‖ := by
    rw [add_div, add_im]
    have hay := Complex.im_le_norm a
    dsimp [A] at hze
    linarith
  exact ⟨hσz, fiveTerm_right_zeros_far γ m p y τ z hτ δ hzy⟩
private lemma fiveTerm_right_num_growth (m : ℤ) (τ z : ℂ) (hτ : 0 < τ.im)
    (Y : ℝ) (hy : |z.im| ≤ Y) :
    qPochhammerGrowth (z + ((m + 1 : ℤ) : ℂ) * τ) τ ≤
      π * (Y + ‖((m + 1 : ℤ) : ℂ) * τ‖) ^ 2 / τ.im +
        π * (Y + ‖((m + 1 : ℤ) : ℂ) * τ‖) := by
  let α : ℂ := ((m + 1 : ℤ) : ℂ) * τ
  let M : ℝ := Y + ‖α‖
  have hstrip : |(z + α).im| ≤ M := by
    rw [add_im]
    calc
      |z.im + α.im| ≤ |z.im| + |α.im| := abs_add_le _ _
      _ ≤ Y + ‖α‖ := add_le_add hy (Complex.abs_im_le_norm α)
  exact qPochhammerGrowth_le_of_abs_im_le τ (z + α) hτ hstrip
private lemma fiveTerm_right_exponent (γ : SL(2, ℤ)) (ℓ p m : ℤ)
    (w y τ z : ℂ) (hτ : 0 < τ.im) (B D Y : ℝ)
    (hnum : qPochhammerGrowth (z + ((m + 1 : ℤ) : ℂ) * τ) τ ≤ B)
    (hshift : qPochhammerGrowth ((z + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) -
        qPochhammerGrowth (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≤
      2 * π * (y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im *
        (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im /
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im + D)
    (hy : |z.im| ≤ Y) :
    fiveTermGrowthExponent γ ℓ p m w y τ z ≤
    -2 * π * (γ 1 0 : ℝ) *
      ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im * z.re +
      (B + D + |2 * π *
        ((y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im *
          (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re / τ.im -
          (((γ 1 0 : ℤ) : ℂ) * w /
            fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ).re)| * Y) := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let α : ℂ := ((m + 1 : ℤ) : ℂ) * τ
  let a := y / e
  let L : ℂ := ((γ 1 0 : ℤ) : ℂ) * w / e + ℓ
  let k : ℝ := 2 * π * (a.im * e.re / τ.im - L.re)
  have hden : -qPochhammerGrowth (z + y + ((m + p : ℤ) : ℂ) * τ) τ ≤ 0 :=
    neg_nonpos.mpr (qPochhammerGrowth_nonneg τ _ hτ)
  have hphase := fiveTerm_right_phase γ ℓ w y z τ hτ
  have hE : fiveTermGrowthExponent γ ℓ p m w y τ z ≤
      -2 * π * (γ 1 0 : ℝ) * ((w + y) / e).im * z.re + B + D + k * z.im := by
    unfold fiveTermGrowthExponent
    dsimp [L, α, e, σ, a, k] at hphase hnum hden hshift ⊢
    linear_combination hnum + hshift + hden + hphase
  have hk : k * z.im ≤ |k| * Y := by
    calc
      k * z.im ≤ |k * z.im| := le_abs_self _
      _ = |k| * |z.im| := abs_mul _ _
      _ ≤ |k| * Y := mul_le_mul_of_nonneg_left hy (abs_nonneg k)
  dsimp [L, α, e, σ, a, k] at hE hk ⊢
  linarith
theorem exists_norm_fiveTermKernelUHP_le_right (γ : SL(2, ℤ)) (hc : 0 < γ 1 0)
    (ℓ p : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im) (m : ℤ) (δ : ℝ) (hδ : 0 < δ) (Y : ℝ) :
    ∃ C X : ℝ, ∀ z : ℂ, X ≤ z.re → |z.im| ≤ Y →
      (∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, δ ≤ ‖z - u‖) →
      ‖fiveTermKernelUHP γ ℓ p w y τ m z‖ ≤
        C * Real.exp (-2 * π * (γ 1 0 : ℝ) *
          ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im * z.re) := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let α : ℂ := ((m + 1 : ℤ) : ℂ) * τ
  let a := y / e
  let L : ℂ := ((γ 1 0 : ℤ) : ℂ) * w / e + ℓ
  let k : ℝ := 2 * π * (a.im * e.re / τ.im - L.re)
  let M : ℝ := Y + ‖α‖
  let B : ℝ := π * M ^ 2 / τ.im + π * M
  obtain ⟨C, hC⟩ :=
    exists_norm_fiveTermKernelUHP_le γ ℓ p w y τ hτ m δ hδ
  obtain ⟨D, hD⟩ := fiveTerm_shift_bound a σ (flt_im_pos γ hτ)
  obtain ⟨X, hgeometry⟩ := fiveTerm_right_geometry γ hc m p y τ hτ δ Y hδ
  refine ⟨|C| * Real.exp (B + D + |k| * Y), X, ?_⟩
  intro z hx hy hp
  obtain ⟨hσz, hz'⟩ := hgeometry z hx hy
  have hnum := fiveTerm_right_num_growth m τ z hτ Y hy
  have harg : (z + y) / e = z / e + a := by dsimp [a]; ring
  have hshift := hD (z / e)
  rw [← harg, min_eq_left hσz] at hshift
  have hE := fiveTerm_right_exponent γ ℓ p m w y τ z hτ B D Y hnum hshift hy
  exact fiveTerm_absorb_exponent (hC z hp hz') hE
end SIC
end
end

section
noncomputable section
open Complex Real
namespace SIC
private def qBinomialProd (b q : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - b * q ^ j)
private def qBinomialCoeff (a q : ℂ) (n : ℕ) : ℂ :=
  qBinomialProd a q n / qBinomialProd q q n
private def qBinomialSeries (a q x : ℂ) : ℂ :=
  ∑' n : ℕ, qBinomialCoeff a q n * x ^ n
private lemma qBinomialProd_tendsto (b q : ℂ) (hq : ‖q‖ < 1) :
    Filter.Tendsto (qBinomialProd b q) Filter.atTop
      (nhds (∏' j : ℕ, (1 - b * q ^ j))) := by
  have hs : Summable (fun j : ℕ => -(b * q ^ j)) :=
    ((summable_geometric_of_norm_lt_one hq).mul_left b).neg
  have hm : Multipliable (fun j : ℕ => 1 - b * q ^ j) := by
    simpa only [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hs
  change Filter.Tendsto (fun n => ∏ i ∈ Finset.range n, (1 - b * q ^ i))
    Filter.atTop (nhds (∏' i : ℕ, (1 - b * q ^ i)))
  exact hm.tendsto_prod_tprod_nat
private lemma qBinomial_factor_ne_zero (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ‖b‖ < 1) (j : ℕ) : 1 - b * q ^ j ≠ 0 := by
  have hqpow : ‖q‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
  have hsmall : ‖b * q ^ j‖ < 1 := by
    calc
      ‖b * q ^ j‖ = ‖b‖ * ‖q‖ ^ j := by rw [norm_mul, norm_pow]
      _ ≤ ‖b‖ := by nlinarith [norm_nonneg b]
      _ < 1 := hb
  intro h
  have heq : b * q ^ j = 1 := (sub_eq_zero.mp h).symm
  rw [heq, norm_one] at hsmall
  exact (lt_irrefl (1 : ℝ)) hsmall
private lemma qBinomial_tprod_ne_zero (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ‖b‖ < 1) : (∏' j : ℕ, (1 - b * q ^ j)) ≠ 0 := by
  have hs : Summable (fun j : ℕ => ‖-(b * q ^ j)‖) := by
    simpa only [norm_neg, norm_mul, norm_pow] using
      ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left ‖b‖)
  simpa only [sub_eq_add_neg] using
    tprod_one_add_ne_zero_of_summable
      (f := fun j : ℕ => -(b * q ^ j))
      (fun j => by simpa only [sub_eq_add_neg] using qBinomial_factor_ne_zero b q hq hb j)
      hs
private lemma qBinomialCoeff_bounded (a q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖qBinomialCoeff a q n‖ ≤ C := by
  have ht : Filter.Tendsto (qBinomialCoeff a q) Filter.atTop
      (nhds ((∏' j : ℕ, (1 - a * q ^ j)) /
        (∏' j : ℕ, (1 - q * q ^ j)))) := by
    change Filter.Tendsto
      (fun n => qBinomialProd a q n / qBinomialProd q q n) Filter.atTop _
    exact (qBinomialProd_tendsto a q hq).div
      (qBinomialProd_tendsto q q hq) (qBinomial_tprod_ne_zero q q hq hq)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
private lemma qBinomialSeries_summable (a q x : ℂ) (hq : ‖q‖ < 1)
    (hx : ‖x‖ < 1) : Summable (fun n : ℕ => qBinomialCoeff a q n * x ^ n) := by
  obtain ⟨C, hC⟩ := qBinomialCoeff_bounded a q hq
  apply ((summable_geometric_of_lt_one (norm_nonneg _) hx).mul_left C).of_norm_bounded
  intro n
  calc
    ‖qBinomialCoeff a q n * x ^ n‖ = ‖qBinomialCoeff a q n‖ * ‖x‖ ^ n :=
      by rw [norm_mul, norm_pow]
    _ ≤ C * ‖x‖ ^ n := mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (norm_nonneg _) _)
private lemma qBinomialProd_succ (b q : ℂ) (n : ℕ) :
    qBinomialProd b q (n + 1) = qBinomialProd b q n * (1 - b * q ^ n) := by
  simp [qBinomialProd, Finset.prod_range_succ]
private lemma qBinomialCoeff_succ (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qBinomialCoeff a q (n + 1) * (1 - q * q ^ n) =
      qBinomialCoeff a q n * (1 - a * q ^ n) := by
  have hf := qBinomial_factor_ne_zero q q hq hq n
  simp only [qBinomialCoeff, qBinomialProd_succ]
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hf]
  ring
private lemma qBinomialSeries_heine_term (a q x : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qBinomialCoeff a q (n + 1) * x ^ (n + 1) -
      qBinomialCoeff a q (n + 1) * (q * x) ^ (n + 1) =
    x * (qBinomialCoeff a q n * x ^ n -
      a * (qBinomialCoeff a q n * (q * x) ^ n)) := by
  calc
    _ = (qBinomialCoeff a q (n + 1) * (1 - q * q ^ n)) * x ^ (n + 1) := by
      rw [mul_pow, pow_succ]
      ring
    _ = (qBinomialCoeff a q n * (1 - a * q ^ n)) * x ^ (n + 1) := by
      rw [qBinomialCoeff_succ a q hq n]
    _ = _ := by rw [mul_pow, pow_succ]; ring
private lemma qBinomialSeries_heine (a q x : ℂ) (hq : ‖q‖ < 1)
    (hx : ‖x‖ < 1) :
    (1 - x) * qBinomialSeries a q x =
      (1 - a * x) * qBinomialSeries a q (q * x) := by
  have hqx : ‖q * x‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg x]
  have hsx := qBinomialSeries_summable a q x hq hx
  have hsqx := qBinomialSeries_summable a q (q * x) hq hqx
  have hshift :
      (∑' n : ℕ, (qBinomialCoeff a q n * x ^ n -
        qBinomialCoeff a q n * (q * x) ^ n)) =
      ∑' n : ℕ, (qBinomialCoeff a q (n + 1) * x ^ (n + 1) -
        qBinomialCoeff a q (n + 1) * (q * x) ^ (n + 1)) := by
    simpa using (hsx.sub hsqx).tsum_eq_zero_add
  have hdiff := hsx.sub (hsqx.mul_left a)
  have hseries : qBinomialSeries a q x - qBinomialSeries a q (q * x) =
      x * (qBinomialSeries a q x - a * qBinomialSeries a q (q * x)) := by
    change (∑' n, qBinomialCoeff a q n * x ^ n) -
      (∑' n, qBinomialCoeff a q n * (q * x) ^ n) =
      x * ((∑' n, qBinomialCoeff a q n * x ^ n) -
        a * (∑' n, qBinomialCoeff a q n * (q * x) ^ n))
    calc
      _ = ∑' n, (qBinomialCoeff a q n * x ^ n -
          qBinomialCoeff a q n * (q * x) ^ n) := (hsx.tsum_sub hsqx).symm
      _ = ∑' n, (qBinomialCoeff a q (n + 1) * x ^ (n + 1) -
          qBinomialCoeff a q (n + 1) * (q * x) ^ (n + 1)) := hshift
      _ = ∑' n, x * (qBinomialCoeff a q n * x ^ n -
          a * (qBinomialCoeff a q n * (q * x) ^ n)) :=
            tsum_congr (qBinomialSeries_heine_term a q x hq)
      _ = _ := by rw [hdiff.tsum_mul_left, hsx.tsum_sub (hsqx.mul_left a),
          hsqx.tsum_mul_left]
  linear_combination hseries
private lemma qBinomialSeries_zero (a q : ℂ) (hq : ‖q‖ < 1) :
    qBinomialSeries a q 0 = 1 := by
  have hs := qBinomialSeries_summable a q 0 hq (by simp)
  unfold qBinomialSeries
  rw [hs.tsum_eq_zero_add]
  simp [qBinomialCoeff, qBinomialProd]
private lemma qBinomialSeries_tendsto_zero (a q : ℂ) (hq : ‖q‖ < 1) :
    Filter.Tendsto (qBinomialSeries a q) (nhds 0) (nhds 1) := by
  obtain ⟨C, hC⟩ := qBinomialCoeff_bounded a q hq
  have hmajor : Summable (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hterm (n : ℕ) : Filter.Tendsto
      (fun y : ℂ => qBinomialCoeff a q n * y ^ n) (nhds 0)
      (nhds (qBinomialCoeff a q n * (0 : ℂ) ^ n)) := by
    exact ((continuous_const.mul (continuous_id.pow n)).tendsto 0)
  have hsmall : ∀ᶠ y : ℂ in nhds 0, ‖y‖ ≤ (1 / 2 : ℝ) := by
    have h := (continuous_norm.tendsto (0 : ℂ)).eventually
      (eventually_lt_nhds (by norm_num : ‖(0 : ℂ)‖ < (1 / 2 : ℝ)))
    exact h.mono (fun y hy => hy.le)
  have hbound : ∀ᶠ y : ℂ in nhds 0, ∀ n : ℕ,
      ‖qBinomialCoeff a q n * y ^ n‖ ≤ C * (1 / 2 : ℝ) ^ n := by
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    filter_upwards [hsmall] with y hy n
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hC n) (pow_le_pow_left₀ (norm_nonneg _) hy n)
      (pow_nonneg (by norm_num) n) hC0
  have ht := tendsto_tsum_of_dominated_convergence hmajor hterm hbound
  change Filter.Tendsto (qBinomialSeries a q) (nhds (0 : ℂ))
    (nhds (qBinomialSeries a q 0)) at ht
  rwa [qBinomialSeries_zero a q hq] at ht
private lemma qBinomialSeries_finite_identity (a q x : ℂ) (hq : ‖q‖ < 1)
    (hx : ‖x‖ < 1) (n : ℕ) :
    qBinomialProd x q n * qBinomialSeries a q x =
      qBinomialProd (a * x) q n * qBinomialSeries a q (q ^ n * x) := by
  induction n with
  | zero => simp [qBinomialProd]
  | succ n ih =>
    have hpow : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
    have hqx : ‖q ^ n * x‖ < 1 := by
      rw [norm_mul, norm_pow]
      nlinarith [norm_nonneg x]
    have hheine := qBinomialSeries_heine a q (q ^ n * x) hq hqx
    have harg : q * (q ^ n * x) = q ^ (n + 1) * x := by rw [pow_succ]; ring
    rw [harg] at hheine
    calc
      qBinomialProd x q (n + 1) * qBinomialSeries a q x =
          (qBinomialProd x q n * qBinomialSeries a q x) * (1 - x * q ^ n) := by
            rw [qBinomialProd_succ]; ring
      _ = (qBinomialProd (a * x) q n * qBinomialSeries a q (q ^ n * x)) *
            (1 - x * q ^ n) := by rw [ih]
      _ = qBinomialProd (a * x) q n *
            ((1 - q ^ n * x) * qBinomialSeries a q (q ^ n * x)) := by ring
      _ = qBinomialProd (a * x) q n *
            ((1 - a * (q ^ n * x)) * qBinomialSeries a q (q ^ (n + 1) * x)) := by
              rw [hheine]
      _ = qBinomialProd (a * x) q (n + 1) *
            qBinomialSeries a q (q ^ (n + 1) * x) := by
              rw [qBinomialProd_succ]
              ring
theorem hasSum_qBinomial (a q x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ =>
      (∏ j ∈ Finset.range n, (1 - a * q ^ j)) /
        (∏ j ∈ Finset.range n, (1 - q * q ^ j)) * x ^ n)
      ((∏' j : ℕ, (1 - (a * x) * q ^ j)) /
        (∏' j : ℕ, (1 - x * q ^ j))) := by
  have hpow : Filter.Tendsto (fun n : ℕ => q ^ n * x) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const x
  have hseries : Filter.Tendsto
      (fun n : ℕ => qBinomialSeries a q (q ^ n * x)) Filter.atTop (nhds 1) :=
    (qBinomialSeries_tendsto_zero a q hq).comp hpow
  have hleft := (qBinomialProd_tendsto x q hq).mul_const (qBinomialSeries a q x)
  have hright := (qBinomialProd_tendsto (a * x) q hq).mul hseries
  have hlim : (∏' j : ℕ, (1 - x * q ^ j)) * qBinomialSeries a q x =
      (∏' j : ℕ, (1 - (a * x) * q ^ j)) * 1 := by
    apply tendsto_nhds_unique ?_ hright
    exact hleft.congr' (Filter.Eventually.of_forall fun n =>
      qBinomialSeries_finite_identity a q x hq hx n)
  have hvalue : qBinomialSeries a q x =
      (∏' j : ℕ, (1 - (a * x) * q ^ j)) /
        (∏' j : ℕ, (1 - x * q ^ j)) := by
    apply (eq_div_iff (qBinomial_tprod_ne_zero x q hq hx)).mpr
    simpa [mul_comm] using hlim
  rw [← hvalue]
  exact qBinomialSeries_summable a q x hq hx |>.hasSum
private lemma qBinomial_exp_finite (n : ℕ) (w τ : ℂ) :
    qPochhammerFin (n : ℤ) w τ =
      qBinomialProd (Complex.exp (2 * π * I * w))
        (Complex.exp (2 * π * I * τ)) n := by
  rw [qPochhammerFin_natCast]
  unfold qBinomialProd
  apply Finset.prod_congr rfl
  intro j _
  rw [qPochhammer_exp_add_nat_mul]
private lemma qBinomial_exp_infinite (w τ : ℂ) :
    qPochhammer w τ =
      ∏' j : ℕ, (1 - Complex.exp (2 * π * I * w) *
        Complex.exp (2 * π * I * τ) ^ j) := by
  unfold qPochhammer
  exact tprod_congr (fun j => by rw [qPochhammer_exp_add_nat_mul])
theorem hasSum_qPochhammerFin_div (a z τ : ℂ) (hτ : 0 < τ.im) (hz : 0 < z.im) :
    HasSum (fun n : ℕ => qPochhammerFin (n : ℤ) a τ /
      qPochhammerFin (n : ℤ) τ τ * Complex.exp (2 * π * I * z) ^ n)
      (qPochhammer (a + z) τ / qPochhammer z τ) := by
  have heaz : Complex.exp (2 * π * I * (a + z)) =
      Complex.exp (2 * π * I * a) * Complex.exp (2 * π * I * z) := by
    rw [show (2 : ℂ) * π * I * (a + z) =
      2 * π * I * a + 2 * π * I * z by ring, Complex.exp_add]
  have h := hasSum_qBinomial
    (Complex.exp (2 * π * I * a)) (Complex.exp (2 * π * I * τ))
    (Complex.exp (2 * π * I * z))
    (qPochhammer_exp_period_norm_lt_one τ hτ)
    (qPochhammer_exp_period_norm_lt_one z hz)
  have hprod :
      (∏' j : ℕ, (1 - (Complex.exp (2 * π * I * a) *
        Complex.exp (2 * π * I * z)) * Complex.exp (2 * π * I * τ) ^ j)) /
        (∏' j : ℕ, (1 - Complex.exp (2 * π * I * z) *
          Complex.exp (2 * π * I * τ) ^ j)) =
      qPochhammer (a + z) τ / qPochhammer z τ := by
    rw [qBinomial_exp_infinite (a + z) τ, qBinomial_exp_infinite z τ, heaz]
  rw [hprod] at h
  exact h.congr_fun (fun n => by
    rw [qBinomial_exp_finite n a τ, qBinomial_exp_finite n τ τ]
    rfl)
private lemma qBinomial_backward_div_algebra (A B : ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hB1 : B ≠ 1) :
    (1 - A / B) / (1 - B⁻¹) = A * ((1 - B / A) / (1 - B)) := by
  field_simp
  ring
private lemma qBinomial_backward_factor_exp (y u : ℂ) (hu : 0 < u.im) :
    (1 - Complex.exp (2 * π * I * (y - u))) /
      (1 - Complex.exp (2 * π * I * (-u))) =
    Complex.exp (2 * π * I * y) *
      ((1 - Complex.exp (2 * π * I * (u - y))) /
        (1 - Complex.exp (2 * π * I * u))) := by
  let A : ℂ := Complex.exp (2 * π * I * y)
  let B : ℂ := Complex.exp (2 * π * I * u)
  have hA : A ≠ 0 := Complex.exp_ne_zero _
  have hB : B ≠ 0 := Complex.exp_ne_zero _
  have hBsmall : ‖B‖ < 1 := qPochhammer_exp_period_norm_lt_one u hu
  have hB1 : B ≠ 1 := by
    intro h
    rw [h, norm_one] at hBsmall
    exact (lt_irrefl (1 : ℝ)) hBsmall
  rw [show (2 : ℂ) * π * I * (y - u) =
      2 * π * I * y - 2 * π * I * u by ring,
    show (2 : ℂ) * π * I * (-u) = -(2 * π * I * u) by ring,
    show (2 : ℂ) * π * I * (u - y) =
      2 * π * I * u - 2 * π * I * y by ring]
  simp only [Complex.exp_sub, Complex.exp_neg]
  exact qBinomial_backward_div_algebra A B hA hB hB1
private lemma qBinomial_backward_factor_div (y τ : ℂ) (hτ : 0 < τ.im) (k : ℕ) :
    (1 - Complex.exp (2 * π * I * (y - ((k + 1 : ℕ) : ℂ) * τ))) /
      (1 - Complex.exp (2 * π * I * (-((k + 1 : ℕ) : ℂ) * τ))) =
    Complex.exp (2 * π * I * y) *
      ((1 - Complex.exp (2 * π * I * (τ - y + (k : ℂ) * τ))) /
        (1 - Complex.exp (2 * π * I * (τ + (k : ℂ) * τ)))) := by
  have him : 0 < (τ + (k : ℂ) * τ).im := by
    simp only [Complex.add_im, Complex.mul_im]
    simp
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have harg : (((k + 1 : ℕ) : ℂ) * τ) = τ + (k : ℂ) * τ := by
    push_cast
    ring
  have harg1 : y - ((k + 1 : ℕ) : ℂ) * τ = y - (τ + (k : ℂ) * τ) := by
    rw [harg]
  have harg2 : -((k + 1 : ℕ) : ℂ) * τ = -(τ + (k : ℂ) * τ) := by
    rw [neg_mul, harg]
  have harg3 : τ - y + (k : ℂ) * τ = (τ + (k : ℂ) * τ) - y := by ring
  rw [harg1, harg2, harg3]
  exact qBinomial_backward_factor_exp y (τ + (k : ℂ) * τ) him
private lemma qPochhammerFin_backward_succ (n : ℕ) (w τ : ℂ) :
    qPochhammerFin ((n + 1 : ℕ) : ℤ) (w - ((n + 1 : ℕ) : ℂ) * τ) τ =
      (1 - Complex.exp (2 * π * I * (w - ((n + 1 : ℕ) : ℂ) * τ))) *
        qPochhammerFin (n : ℤ) (w - (n : ℂ) * τ) τ := by
  rw [qPochhammerFin_natCast, qPochhammerFin_natCast, Finset.prod_range_succ']
  have hprod :
      (∏ j ∈ Finset.range n, (1 - Complex.exp
        (2 * π * I * (w - ((n + 1 : ℕ) : ℂ) * τ + (j + 1 : ℕ) * τ)))) =
      ∏ j ∈ Finset.range n, (1 - Complex.exp
        (2 * π * I * (w - (n : ℂ) * τ + (j : ℂ) * τ))) := by
    apply Finset.prod_congr rfl
    intro j _
    have harg : w - ((n + 1 : ℕ) : ℂ) * τ + (j + 1 : ℕ) * τ =
        w - (n : ℂ) * τ + (j : ℂ) * τ := by
      push_cast
      ring
    rw [harg]
  rw [hprod]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  exact mul_comm _ _
private lemma qBinomial_backward_coefficient (y τ : ℂ) (hτ : 0 < τ.im) (n : ℕ) :
    qPochhammerFin (n : ℤ) (y - (n : ℂ) * τ) τ /
      qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ =
    Complex.exp (2 * π * I * y) ^ n *
      (qPochhammerFin (n : ℤ) (τ - y) τ / qPochhammerFin (n : ℤ) τ τ) := by
  induction n with
  | zero => simp [qPochhammerFin]
  | succ n ih =>
    have hden :
        qPochhammerFin ((n + 1 : ℕ) : ℤ) (-((n + 1 : ℕ) : ℂ) * τ) τ =
          (1 - Complex.exp (2 * π * I * (-((n + 1 : ℕ) : ℂ) * τ))) *
            qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ := by
      simpa only [zero_sub, neg_mul] using (qPochhammerFin_backward_succ n 0 τ)
    have hforward (w : ℂ) :
        qPochhammerFin ((n + 1 : ℕ) : ℤ) w τ =
          qPochhammerFin (n : ℤ) w τ *
            (1 - Complex.exp (2 * π * I * (w + (n : ℂ) * τ))) := by
      simpa only [Nat.cast_add, Nat.cast_one, Int.cast_natCast] using
        (qPochhammerFin_add_one (n : ℤ) w τ (by omega))
    rw [qPochhammerFin_backward_succ n y τ, hden,
      hforward (τ - y), hforward τ, pow_succ]
    calc
      _ = (qPochhammerFin (n : ℤ) (y - (n : ℂ) * τ) τ /
            qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ) *
          ((1 - Complex.exp (2 * π * I * (y - ((n + 1 : ℕ) : ℂ) * τ))) /
            (1 - Complex.exp (2 * π * I * (-((n + 1 : ℕ) : ℂ) * τ)))) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
      _ = _ := by
          rw [ih, qBinomial_backward_factor_div y τ hτ n]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
theorem hasSum_qPochhammerFin_backward_div (y z τ : ℂ) (hτ : 0 < τ.im)
    (hyz : 0 < (y + z).im) :
    HasSum (fun n : ℕ => qPochhammerFin (n : ℤ) (y - (n : ℂ) * τ) τ /
      qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ * Complex.exp (2 * π * I * z) ^ n)
      (qPochhammer (τ + z) τ / qPochhammer (y + z) τ) := by
  have hsum := hasSum_qPochhammerFin_div (τ - y) (y + z) τ hτ hyz
  have harg : (τ - y) + (y + z) = τ + z := by ring
  rw [harg] at hsum
  have heyz : Complex.exp (2 * π * I * (y + z)) =
      Complex.exp (2 * π * I * y) * Complex.exp (2 * π * I * z) := by
    rw [show (2 : ℂ) * π * I * (y + z) =
      2 * π * I * y + 2 * π * I * z by ring, Complex.exp_add]
  exact hsum.congr_fun (fun n => by
    rw [qBinomial_backward_coefficient y τ hτ n, heyz, mul_pow]
    ring)
end SIC
end
end

section
noncomputable section
open Complex Real
namespace SIC
private lemma qPochhammer_residue_forward_coefficient (a τ : ℂ)
    (hτ : 0 < τ.im) (ha : qPochhammer a τ ≠ 0) (n : ℕ) :
    qPochhammer (((n : ℂ) + 1) * τ) τ /
      qPochhammer (a + (n : ℂ) * τ) τ =
    (qPochhammer τ τ / qPochhammer a τ) *
      (qPochhammerFin (n : ℤ) a τ / qPochhammerFin (n : ℤ) τ τ) := by
  have hτsplit := qPochhammerFin_natCast_mul_qPochhammer_add n τ τ hτ
  have hasplit := qPochhammerFin_natCast_mul_qPochhammer_add n a τ hτ
  have harg : τ + (n : ℂ) * τ = ((n : ℂ) + 1) * τ := by ring
  rw [harg] at hτsplit
  have hτprod : qPochhammerFin (n : ℤ) τ τ *
      qPochhammer (((n : ℂ) + 1) * τ) τ ≠ 0 := by rw [hτsplit]; exact qPochhammer_tau_ne_zero τ hτ
  have hfinτ := (mul_ne_zero_iff.mp hτprod).1
  have hshiftA : qPochhammer (a + (n : ℂ) * τ) τ ≠ 0 :=
    qPochhammer_add_natCast_mul_ne_zero n a τ hτ ha
  field_simp [ha, hfinτ, hshiftA]
  rw [← hτsplit, ← hasplit]
  ring
private lemma qPochhammer_residue_backward_coefficient (b σ : ℂ)
    (hσ : 0 < σ.im) (m : ℕ) :
    qPochhammer (b - (m : ℂ) * σ) σ /
      (qPochhammerFin (m : ℤ) (-(m : ℂ) * σ) σ * qPochhammer σ σ) =
    (qPochhammer b σ / qPochhammer σ σ) *
      (qPochhammerFin (m : ℤ) (b - (m : ℂ) * σ) σ /
        qPochhammerFin (m : ℤ) (-(m : ℂ) * σ) σ) := by
  have hsplit := qPochhammerFin_natCast_mul_qPochhammer_add
    m (b - (m : ℂ) * σ) σ hσ
  have harg : b - (m : ℂ) * σ + (m : ℂ) * σ = b := by ring
  rw [harg] at hsplit
  rw [← hsplit]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
private lemma qPochhammer_residue_exp_add (n m : ℕ) (u v : ℂ) :
    Complex.exp (2 * π * I * ((n : ℂ) * u + (m : ℂ) * v)) =
    Complex.exp (2 * π * I * u) ^ n * Complex.exp (2 * π * I * v) ^ m := by
  rw [show 2 * π * I * ((n : ℂ) * u + (m : ℂ) * v) =
      (n : ℂ) * (2 * π * I * u) + (m : ℂ) * (2 * π * I * v) by ring,
    Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul]
theorem hasSum_qPochhammer_residue_series (a b u v τ σ ε : ℂ)
    (hτ : 0 < τ.im) (hσ : 0 < σ.im) (hu : 0 < u.im) (hbv : 0 < (b + v).im)
    (ha : qPochhammer a τ ≠ 0) :
    HasSum (fun nk : ℕ × ℕ =>
      ε * (qPochhammer (((nk.1 : ℂ) + 1) * τ) τ /
        qPochhammer (a + (nk.1 : ℂ) * τ) τ) *
        (qPochhammer (b - (nk.2 : ℂ) * σ) σ /
          (qPochhammerFin (nk.2 : ℤ) (-(nk.2 : ℂ) * σ) σ * qPochhammer σ σ)) *
        Complex.exp (2 * π * I * ((nk.1 : ℂ) * u + (nk.2 : ℂ) * v)))
      (ε * (qPochhammer τ τ * qPochhammer b σ * qPochhammer (a + u) τ *
        qPochhammer (σ + v) σ) /
        (qPochhammer σ σ * qPochhammer a τ * qPochhammer u τ *
          qPochhammer (b + v) σ)) := by
  let f : ℕ → ℂ := fun n => qPochhammerFin (n : ℤ) a τ /
    qPochhammerFin (n : ℤ) τ τ * Complex.exp (2 * π * I * u) ^ n
  let g : ℕ → ℂ := fun n => qPochhammerFin (n : ℤ) (b - (n : ℂ) * σ) σ /
    qPochhammerFin (n : ℤ) (-(n : ℂ) * σ) σ * Complex.exp (2 * π * I * v) ^ n
  have hf := hasSum_qPochhammerFin_div a u τ hτ hu
  have hg := hasSum_qPochhammerFin_backward_div b v σ hσ hbv
  have hfg : Summable (fun nk : ℕ × ℕ => f nk.1 * g nk.2) :=
    summable_mul_of_summable_norm hf.summable.norm hg.summable.norm
  have hprod := (hf.mul hg hfg).mul_left
      (ε * (qPochhammer τ τ / qPochhammer a τ) *
        (qPochhammer b σ / qPochhammer σ σ))
  have hvalue :
      (ε * (qPochhammer τ τ / qPochhammer a τ) *
        (qPochhammer b σ / qPochhammer σ σ)) *
        ((qPochhammer (a + u) τ / qPochhammer u τ) *
          (qPochhammer (σ + v) σ / qPochhammer (b + v) σ)) =
      ε * (qPochhammer τ τ * qPochhammer b σ * qPochhammer (a + u) τ *
        qPochhammer (σ + v) σ) /
        (qPochhammer σ σ * qPochhammer a τ * qPochhammer u τ *
          qPochhammer (b + v) σ) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hvalue] at hprod
  exact hprod.congr_fun (fun nk => by
    rw [qPochhammer_residue_forward_coefficient a τ hτ ha nk.1,
      qPochhammer_residue_backward_coefficient b σ hσ nk.2,
      qPochhammer_residue_exp_add nk.1 nk.2 u v]
    ring)
end SIC
end
end
