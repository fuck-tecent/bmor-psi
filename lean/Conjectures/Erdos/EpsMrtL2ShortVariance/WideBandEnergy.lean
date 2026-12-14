import Conjectures.Erdos.EpsMrtL2ShortVariance.AuxiliaryBand
import Conjectures.Erdos.EpsMrtL2ShortVariance.Products

namespace MrtShortVariance

open Filter Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

private theorem wide_small_values_budget {X T a : ℝ} {N : ℕ}
    (hX : 0 < X) (hL : 1 ≤ Real.log X) (hT : 0 ≤ T) (hTX : T ≤ X)
    (hN : X / 2 ≤ (N : ℝ)) (ha : 0 ≤ a) (haX : a ≤ X ^ (1 / 60 : ℝ)) :
    2 * (1 + Real.log (2 * T + 1)) + X ^ (9 / 20 : ℝ) * Real.sqrt (2 * T) * a / N ≤
      12 * Real.log X := by
  have hX₁ : 1 ≤ X := by linarith [Real.log_le_sub_one_of_pos hX]
  have hroot : Real.sqrt (2 * T) ≤ 2 * X ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by norm_num,
          Real.sqrt_eq_rpow]
  have hnum : X ^ (9 / 20 : ℝ) * Real.sqrt (2 * T) * a ≤ 2 * X := by
    calc
      _ ≤ X ^ (9 / 20 : ℝ) * (2 * X ^ (1 / 2 : ℝ)) * X ^ (1 / 60 : ℝ) := by gcongr
      _ = 2 * X ^ (29 / 30 : ℝ) := by
        rw [show X ^ (9 / 20 : ℝ) * (2 * X ^ (1 / 2 : ℝ)) * X ^ (1 / 60 : ℝ) =
          2 * (X ^ (9 / 20 : ℝ) * X ^ (1 / 2 : ℝ) * X ^ (1 / 60 : ℝ)) by ring,
          ← Real.rpow_add hX, ← Real.rpow_add hX]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hX₁ (by norm_num)) (by norm_num)
  have hden : 0 < (N : ℝ) := by linarith
  have hpart : X ^ (9 / 20 : ℝ) * Real.sqrt (2 * T) * a / N ≤ 4 :=
    (div_le_iff₀ hden).mpr (by linarith)
  linarith [auxiliary_frequency_log hL hX hT hTX]

private theorem wide_product_rpow_budget :
    ∀ᶠ L : ℝ in atTop,
      1 ≤ L ∧ (Real.log L) * L ^ (-(203 / 10000 : ℝ)) ≤ 1 / L ^ (1 / 50 : ℝ) := by
  have hh := (log_power_div_power_tendsto_zero 1 (by norm_num : (0 : ℝ) < 3 / 10000)).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with L hL hL₁
  have hL₀ : 0 < L := by linarith
  change Real.log L ^ (1 : ℝ) / L ^ (3 / 10000 : ℝ) ≤ 1 at hL
  rw [Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hL₀ _), one_mul] at hL
  refine ⟨hL₁, (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL₀.le _)).trans_eq ?_⟩
  rw [← Real.rpow_add hL₀, show (3 / 10000 : ℝ) + -(203 / 10000) = -(1 / 50) by norm_num,
    Real.rpow_neg hL₀.le]
  ring

set_option maxHeartbeats 1000000 in
theorem wide_band_products_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (N : ℕ), X / 2 ≤ (N : ℝ) →
      ∀ (P : Finset ℕ) (K : Finset ℕ) (Q : ℕ → Finset ℕ) (a : ℕ → ℝ)
        (F f : ℕ → ℂ), OneBounded F → OneBounded f →
      let L := Real.log X
      let w := fun k => (Real.log (a k))⁻¹ ^ 3
      (K.card : ℝ) ≤ 2 * L ^ 2 →
      (∑ k ∈ K, w k) ≤ 4 * L ^ (1 / 50 : ℝ) / (L ^ auxiliaryAlpha) ^ 2 →
      (∑ k ∈ K, ∑ p ∈ Q k, 1 / (p : ℝ)) ≤ 2 * Real.log L →
      (∀ k ∈ K, Real.exp (L ^ (9 / 10 : ℝ)) ≤ a k ∧
        a k ≤ X ^ (1 / 60 : ℝ) ∧ 2 ≤ (N : ℝ) / a k) →
      (∀ k ∈ K, ∀ p ∈ Q k, p.Prime ∧ a k ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * a k) →
      ∀ (E : Set ℝ) (T b : ℝ), MeasurableSet E → 0 ≤ T → T ≤ X → 0 ≤ b →
      E ⊆ Set.Ioc (-T) T →
      (∀ U : Finset ℝ, (∀ t ∈ U, t ∈ E) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x - y|) → (U.card : ℝ) ≤ X ^ (9 / 20 : ℝ)) →
      (∀ k ∈ K, ∀ t ∈ E, ‖mrtCofactorPolynomial P F N (a k) t‖ ≤
        b * L ^ (-(809 / 20000 : ℝ))) →
      (∑ k ∈ K, w k) * ∑ k ∈ K,
        (∫ t in E,
          ‖mrtExponentialPolynomial (Q k) (fun p => f p / (p : ℂ))
            (fun p => -Real.log (p : ℝ)) t * mrtCofactorPolynomial P F N (a k) t‖ ^ 2) / w k ≤
        (10 ^ 7 + 16 * C * b ^ 2) / L ^ (1 / 50 : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := wide_product_integral
  refine ⟨C, hC, ?_⟩
  filter_upwards [hprod, Real.tendsto_log_atTop.eventually wide_product_rpow_budget,
    eventually_ge_atTop (2 : ℝ)] with X hprod hbudget hX₂
  intro N hN P K Q a F f hF hf
  dsimp only
  intro hcard hweight hmass hscale hQ E T b hEm hT hTX hb hET hfreq hcof
  let L := Real.log X
  let w := fun k => (Real.log (a k))⁻¹ ^ 3
  let W := ∑ k ∈ K, w k
  let mass := fun k => ∑ p ∈ Q k, 1 / (p : ℝ)
  let b₀ := b * L ^ (-(809 / 20000 : ℝ))
  let G := fun k t => mrtExponentialPolynomial (Q k) (fun p => f p / (p : ℂ))
    (fun p => -Real.log (p : ℝ)) t * mrtCofactorPolynomial P F N (a k) t
  have hX : 0 < X := by linarith
  have hX₁ : 1 ≤ X := by linarith
  have hL : 1 ≤ L := hbudget.1
  have hL₀ : 0 < L := by linarith
  have hlog (k : ℕ) (hk : k ∈ K) : 0 < Real.log (a k) := by
    have hh := Real.log_le_log (Real.exp_pos _) (hscale k hk).1
    rw [Real.log_exp] at hh
    exact (Real.rpow_pos_of_pos hL₀ _).trans_le hh
  have hw (k : ℕ) (hk : k ∈ K) : 0 < w k := by
    dsimp [w]
    exact pow_pos (inv_pos.mpr (hlog k hk)) 3
  have hW : 0 ≤ W := sum_nonneg fun k hk => (hw k hk).le
  have hW₁ : W ≤ 4 * L := by
    apply hweight.trans
    have hh := Real.one_le_rpow hL (show 0 ≤ auxiliaryAlpha by norm_num [auxiliaryAlpha])
    exact (div_le_self (by positivity) (one_le_pow₀ hh)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hL (by norm_num)) (by norm_num))
  have hG (k : ℕ) (hk : k ∈ K) :
      (∫ t in E, ‖G k t‖ ^ 2) / w k ≤
        2 * (576000 / L ^ 16 + b₀ ^ 2 * (C * L ^ 2) * mass k) := by
    have hlo := (hscale k hk).1
    have hau := (hscale k hk).2.1
    have ha₀ : 0 < a k := (Real.exp_pos _).trans_le hlo
    have haX := hau.trans (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num : (1 / 60 : ℝ) ≤ 1 / 10))
    have hsq := hprod (a k) N hlo haX (hscale k hk).2.2 P (Q k) F f hF hf (hQ k hk)
      E T b₀ (X ^ (9 / 20 : ℝ)) hEm hT hTX hET hfreq (hcof k hk)
    have hsmall := wide_small_values_budget hX hL hT hTX hN ha₀.le hau
    have haLog : Real.log (a k) ≤ L := by
      exact Real.log_le_log ha₀ (hau.trans (Real.rpow_le_self_of_one_le hX₁ (by norm_num)))
    apply (div_le_div_of_nonneg_right hsq (hw k hk).le).trans
    have he : w k = (Real.log (a k) ^ 3)⁻¹ := by unfold w; rw [inv_pow]
    rw [he, div_inv_eq_mul]
    have hterm :
        (L ^ 10)⁻¹ ^ 2 *
          (48000 * (2 * (1 + Real.log (2 * T + 1)) + X ^ (9 / 20 : ℝ) * Real.sqrt (2 * T) * a k / N)) *
            Real.log (a k) ^ 3 ≤ 576000 / L ^ 16 := by
      calc
        _ ≤ (L ^ 10)⁻¹ ^ 2 * (48000 * (12 * L)) * L ^ 3 := by
          have hln := (hlog k hk).le
          gcongr
        _ = _ := by field_simp; ring
    calc
      _ = 2 * ((L ^ 10)⁻¹ ^ 2 *
            (48000 * (2 * (1 + Real.log (2 * T + 1)) + X ^ (9 / 20 : ℝ) * Real.sqrt (2 * T) * a k / N)) *
              Real.log (a k) ^ 3 + b₀ ^ 2 * (C * L ^ 2) * mass k) := by
        have hpos := (hlog k hk).ne'
        change _ * Real.log (a k) ^ 3 = _
        dsimp only [L, mass]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hterm le_rfl) (by norm_num)
  have hs : (∑ k ∈ K, (∫ t in E, ‖G k t‖ ^ 2) / w k) ≤
      2 * ((K.card : ℝ) * (576000 / L ^ 16) + (b₀ ^ 2 * (C * L ^ 2)) * ∑ k ∈ K, mass k) := by
    simpa only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] using sum_le_sum hG
  have hfirst : 2 * W * ((K.card : ℝ) * (576000 / L ^ 16)) ≤ (10 : ℝ) ^ 7 / L ^ (1 / 50 : ℝ) := by
    calc
      _ ≤ 2 * (4 * L) * ((2 * L ^ 2) * (576000 / L ^ 16)) := by gcongr
      _ = 9216000 / L ^ 13 := by field_simp; ring
      _ ≤ _ := by
        apply (div_le_div_of_nonneg_right (by norm_num : (9216000 : ℝ) ≤ 10 ^ 7)
          (pow_nonneg hL₀.le _)).trans
        apply div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hL₀ _)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hlast : 2 * W * ((b₀ ^ 2 * (C * L ^ 2)) * ∑ k ∈ K, mass k) ≤
      16 * C * b ^ 2 / L ^ (1 / 50 : ℝ) := by
    have hcalc : 4 * L ^ (1 / 50 : ℝ) / (L ^ auxiliaryAlpha) ^ 2 *
        (L ^ (-(809 / 20000 : ℝ))) ^ 2 * L ^ 2 = 4 * L ^ (-(203 / 10000 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hL₀.le, ← Real.rpow_mul_natCast hL₀.le,
        show L ^ (2 : ℕ) = L ^ (2 : ℝ) by norm_num,
        div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc 4, mul_assoc 4,
        ← Real.rpow_add hL₀, ← Real.rpow_add hL₀, mul_div_assoc, ← Real.rpow_sub hL₀]
      norm_num [auxiliaryAlpha]
    calc
      _ ≤ 2 * (4 * L ^ (1 / 50 : ℝ) / (L ^ auxiliaryAlpha) ^ 2) *
          ((b₀ ^ 2 * (C * L ^ 2)) * (2 * Real.log L)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hweight (by norm_num)) _
          (by unfold mass; positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = 16 * C * b ^ 2 * (Real.log L * L ^ (-(203 / 10000 : ℝ))) := by
        unfold b₀
        rw [mul_pow]
        linear_combination (4 * C * b ^ 2 * Real.log L) * hcalc
      _ ≤ _ := by
        rw [show 16 * C * b ^ 2 / L ^ (1 / 50 : ℝ) = (16 * C * b ^ 2) * (1 / L ^ (1 / 50 : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left hbudget.2 (by positivity)
  change W * _ ≤ _
  calc
    _ ≤ W * (2 * ((K.card : ℝ) * (576000 / L ^ 16) +
        (b₀ ^ 2 * (C * L ^ 2)) * ∑ k ∈ K, mass k)) := mul_le_mul_of_nonneg_left hs hW
    _ ≤ _ := by
      rw [add_div]
      linear_combination hfirst + hlast

end

end MrtShortVariance
