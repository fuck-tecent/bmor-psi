import Conjectures.TriangleLogSaving.SV3.LargeH

open Real Filter Finset Set MeasureTheory
open scoped Topology Classical
open LixiangAnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.SV3Aux

theorem Conjectures.TriangleLogSaving.SV3 : (
let v : ℕ → ℕ → ℝ := fun a q =>
  if Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)
let rad : ℕ → ℝ := fun a => ∏ p ∈ a.primeFactors, (p:ℝ)
let P : ℝ → ℕ → ℝ := fun s a => ∏ p ∈ a.primeFactors, (1 - (p:ℝ)^(-s))⁻¹
RiemannHypothesis →
∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → ∃ C : ℝ, 0 < C ∧
∀ a X H : ℕ, 0 < a → 2 ≤ X → 1 ≤ H → (H:ℝ) ≤ (X:ℝ)^(1-ε) →
  let V : ℝ := (∑ x ∈ Finset.Ico X (2*X),
    ((∑ q ∈ Finset.Ioc x (x+H), v a q) - (H:ℝ)*m a)^2) / (X:ℝ)
  Summable (fun d : ℕ => c a d / (d:ℝ)) ∧
  V ≤ C*(H:ℝ)^((1/2:ℝ)+δ)*P (1/4) a^2 ∧
  (rad a ≤ Real.exp ((Real.log (2*(H:ℝ)))^(4/3:ℝ)) → V ≤ C*(H:ℝ)^((1/2:ℝ)+δ))) := by
  dsimp only
  intro hRH_m ε δ hε0 hε1 hδ
  have hRH : RiemannHypothesisProp := riemannHypothesisProp_iff_mathlib.mpr hRH_m
  obtain ⟨C_sm, hCsm, H_sm⟩ := sv_small_h_variance
  obtain ⟨C_lg1, hClg1, H_lg1⟩ := sv_large_h_variance hRH hδ
  obtain ⟨C_lg2, hClg2, H_lg2⟩ := sv_large_h_variance hRH (half_pos hδ)
  have hDelta1 : ∀ {Y h : ℝ}, 1 ≤ h → h ≤ Y →
      (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) / Y ≤
        max C_sm C_lg1 * h ^ ((1 / 2 : ℝ) + δ) := by
    intro Y h hh1 hhY
    by_cases hle : h ≤ Y ^ (1 / 6 : ℝ)
    · have h1 := H_sm (hh1.trans hhY) hh1 hle
      have hpow : Real.sqrt h ≤ h ^ ((1 / 2 : ℝ) + δ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
      exact h1.trans (mul_le_mul (le_max_left _ _) hpow (Real.sqrt_nonneg _)
        (lt_of_lt_of_le hCsm (le_max_left _ _)).le)
    · exact (H_lg1 hh1 hhY (not_le.mp hle).le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hDelta2 : ∀ {Y h : ℝ}, 1 ≤ h → h ≤ Y →
      (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) / Y ≤
        max C_sm C_lg2 * h ^ ((1 / 2 : ℝ) + δ / 2) := by
    intro Y h hh1 hhY
    by_cases hle : h ≤ Y ^ (1 / 6 : ℝ)
    · have h1 := H_sm (hh1.trans hhY) hh1 hle
      have hpow : Real.sqrt h ≤ h ^ ((1 / 2 : ℝ) + δ / 2) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
      exact h1.trans (mul_le_mul (le_max_left _ _) hpow (Real.sqrt_nonneg _)
        (lt_of_lt_of_le hCsm (le_max_left _ _)).le)
    · exact (H_lg2 hh1 hhY (not_le.mp hle).le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨C₁, hC₁, H₁⟩ := sv_minkowski_reduction hδ (lt_of_lt_of_le hCsm (le_max_left _ _)) hDelta1
  obtain ⟨C₂, hC₂, H₂⟩ := sv_minkowski_reduction (half_pos hδ) (lt_of_lt_of_le hCsm (le_max_left _ _)) hDelta2
  obtain ⟨C_p, hCp, H_p⟩ := sv_rad_to_P (show 0 < δ / 4 by linarith)
  refine ⟨max C₁ (C₂ * C_p ^ 2), lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro a X H ha hX hH hH_eps
  have hHX : H ≤ X := by
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hpow : (X : ℝ) ^ (1 - ε) ≤ (X : ℝ) := by
      calc (X : ℝ) ^ (1 - ε) ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast (hH_eps.trans hpow)
  refine ⟨svC_div_summable ha, ?_, ?_⟩
  · change svVar a X H ≤ max C₁ (C₂ * C_p ^ 2) * (H : ℝ) ^ ((1 / 2 : ℝ) + δ) * svP (1 / 4) a ^ 2
    exact (H₁ a X H ha hX hH hHX).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (sq_nonneg _))
  · intro hrad
    change svVar a X H ≤ max C₁ (C₂ * C_p ^ 2) * (H : ℝ) ^ ((1 / 2 : ℝ) + δ)
    have hV2 := H₂ a X H ha hX hH hHX
    have hP_bd := H_p a H ha hH hrad
    have hP2 : svP (1 / 4) a ^ 2 ≤ C_p ^ 2 * (H : ℝ) ^ (δ / 2) := by
      have hsq := pow_le_pow_left₀ (le_trans zero_le_one (svP_ge_one (by norm_num) a)) hP_bd 2
      have hH2 : ((H : ℝ) ^ (δ / 4)) ^ (2 : ℕ) = (H : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg H)]
        congr 1; push_cast; ring
      rw [mul_pow, hH2] at hsq
      exact hsq
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hpow_comb : (H : ℝ) ^ ((1 / 2 : ℝ) + δ / 2) * (H : ℝ) ^ (δ / 2) = (H : ℝ) ^ ((1 / 2 : ℝ) + δ) := by
      rw [← Real.rpow_add hH_pos]; congr 1; ring
    calc svVar a X H ≤ C₂ * (H : ℝ) ^ ((1 / 2 : ℝ) + δ / 2) * svP (1 / 4) a ^ 2 := hV2
      _ ≤ C₂ * (H : ℝ) ^ ((1 / 2 : ℝ) + δ / 2) * (C_p ^ 2 * (H : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left hP2 (by positivity)
      _ = (C₂ * C_p ^ 2) * ((H : ℝ) ^ ((1 / 2 : ℝ) + δ / 2) * (H : ℝ) ^ (δ / 2)) := by ring
      _ = (C₂ * C_p ^ 2) * (H : ℝ) ^ ((1 / 2 : ℝ) + δ) := by rw [hpow_comb]
      _ ≤ max C₁ (C₂ * C_p ^ 2) * (H : ℝ) ^ ((1 / 2 : ℝ) + δ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
