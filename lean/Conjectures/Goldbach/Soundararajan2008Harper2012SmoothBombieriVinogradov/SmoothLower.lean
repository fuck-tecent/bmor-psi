import Mathlib
import Conjectures.Goldbach.CanfieldErdosPomerance1983SmoothNumbersUniform

namespace SoundararajanHarperBV

open Finset
open scoped Classical

def isSmooth (Y n : ℕ) : Prop := ∀ p ∈ Nat.primeFactors n, p ≤ Y

noncomputable def psiSmooth (N Y : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter (fun n => isSmooth Y n)).card : ℝ)

theorem psiSmooth_mono {N Y₁ Y₂ : ℕ} (hY : Y₁ ≤ Y₂) :
    psiSmooth N Y₁ ≤ psiSmooth N Y₂ := by
  unfold psiSmooth
  exact_mod_cast Finset.card_le_card fun n hn => by
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun p hp => (hn.2 p hp).trans hY⟩

theorem psiSmooth_lower (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ N Y : ℕ, X₀ ≤ N → (N : ℝ) ^ δ ≤ (Y : ℝ) → Y ≤ N →
        c * (N : ℝ) ≤ psiSmooth N Y := by
  have _ : δ ≤ 1 := hδ1
  have hcep := Conjectures.Goldbach.CanfieldErdosPomerance1983SmoothNumbersUniform
  dsimp only at hcep
  obtain ⟨X_cep, _hX_cep16, U₀, hU₀3, hCEP⟩ := hcep (1 / 4) (by norm_num) (by norm_num)
  let U : ℝ := max U₀ (2 / δ)
  have hU₀_le : U₀ ≤ U := le_max_left _ _
  have hU3 : 3 ≤ U := hU₀3.trans hU₀_le
  have hU_pos : 0 < U := by linarith
  have h2δ_le : 2 / δ ≤ U := le_max_right _ _
  have hinvU_le_δ : 1 / U ≤ δ := by
    have h1 : 2 ≤ U * δ := (div_le_iff₀ hδ).mp h2δ_le
    have h2 : 1 ≤ δ * U := by linarith
    exact (div_le_iff₀ hU_pos).mpr h2
  let p : ℝ := 1 + 1 / 4
  have hp_pos : 0 < p := by dsimp [p]; norm_num
  let α : ℝ := 1 / (2 * U * p)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hlog_bound :=
    (isLittleO_log_rpow_atTop hα_pos).bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨B_log, hB_log⟩ := Filter.eventually_atTop.mp hlog_bound
  let c : ℝ := (2 * U) ^ (-p * (2 * U))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by linarith) _
  let X₀ : ℕ := max (max 16 X_cep) (max ⌈B_log⌉₊ ⌈(2 : ℝ) ^ (2 * U)⌉₊)
  refine ⟨c, hc_pos, X₀, (le_max_left 16 X_cep).trans (le_max_left _ _), ?_⟩
  intro N Y hN hNY _hYN
  have hN16 : 16 ≤ N :=
    ((le_max_left 16 X_cep).trans (le_max_left _ _)).trans hN
  have hN_cep : X_cep ≤ N :=
    ((le_max_right 16 X_cep).trans (le_max_left _ _)).trans hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNB : B_log ≤ (N : ℝ) := by
    have h1 : ⌈B_log⌉₊ ≤ N :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    exact (Nat.le_ceil B_log).trans (by exact_mod_cast h1)
  have hN2U : (2 : ℝ) ^ (2 * U) ≤ (N : ℝ) := by
    have h1 : ⌈(2 : ℝ) ^ (2 * U)⌉₊ ≤ N :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let B : ℝ := (N : ℝ) ^ (1 / (2 * U))
  let A : ℝ := (N : ℝ) ^ (1 / U)
  have hB2 : 2 ≤ B := by
    have h1 : ((2 : ℝ) ^ (2 * U)) ^ (1 / (2 * U)) ≤ B :=
      Real.rpow_le_rpow (by positivity) hN2U (by positivity)
    have h2 : ((2 : ℝ) ^ (2 * U)) ^ (1 / (2 * U)) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      have hmul : 2 * U * (1 / (2 * U)) = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    linarith
  have hA_eq : A = B * B := by
    dsimp [A, B]
    rw [← Real.rpow_add hN_pos]
    congr 1
    field_simp
    ring
  let Y' : ℕ := ⌊A⌋₊
  have hY'_le_A : (Y' : ℝ) ≤ A := Nat.floor_le (by dsimp [A]; positivity)
  have hA_lt_Y' : A < (Y' : ℝ) + 1 := Nat.lt_floor_add_one A
  have hA2 : 2 ≤ A := by nlinarith
  have hY'2 : 2 ≤ Y' := Nat.le_floor hA2
  have hB_le_Y' : B ≤ (Y' : ℝ) := by nlinarith
  have hY'_le_Y : Y' ≤ Y := by
    have h1 : A ≤ (N : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hN1 hinvU_le_δ
    have h2 : (Y' : ℝ) ≤ (Y : ℝ) := hY'_le_A.trans (h1.trans hNY)
    exact_mod_cast h2
  have hlogN_le_B : (Real.log (N : ℝ)) ^ p ≤ B := by
    have hb := hB_log (N : ℝ) hNB
    simp only [Real.norm_eq_abs, one_mul] at hb
    have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ α := by
      rw [abs_of_nonneg hlog_nonneg, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hb
      exact hb
    calc
      (Real.log (N : ℝ)) ^ p ≤ ((N : ℝ) ^ α) ^ p :=
        Real.rpow_le_rpow hlog_nonneg hlog_le hp_pos.le
      _ = (N : ℝ) ^ (α * p) := (Real.rpow_mul hN_pos.le α p).symm
      _ = B := by
        dsimp [B, α]
        congr 1
        field_simp
  have hscale : (Real.log (N : ℝ)) ^ (1 + 1 / 4 : ℝ) ≤ (Y' : ℝ) :=
    hlogN_le_B.trans hB_le_Y'
  have hY'_gt1 : (1 : ℝ) < (Y' : ℝ) := by exact_mod_cast (show 1 < Y' by omega)
  have hY'_pos : (0 : ℝ) < (Y' : ℝ) := by linarith
  have hlogY'_pos : 0 < Real.log (Y' : ℝ) := Real.log_pos hY'_gt1
  let u' : ℝ := Real.log (N : ℝ) / Real.log (Y' : ℝ)
  have hU_le_u' : U ≤ u' := by
    have hlogY'_le : Real.log (Y' : ℝ) ≤ (1 / U) * Real.log (N : ℝ) := by
      calc
        Real.log (Y' : ℝ) ≤ Real.log A := Real.log_le_log hY'_pos hY'_le_A
        _ = (1 / U) * Real.log (N : ℝ) := Real.log_rpow hN_pos (1 / U)
    have hmul : U * Real.log (Y' : ℝ) ≤ Real.log (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlogY'_le hU_pos.le
      have hcancel : U * ((1 / U) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
        field_simp
      linarith
    exact (le_div_iff₀ hlogY'_pos).mpr hmul
  have hu'_le_2U : u' ≤ 2 * U := by
    have hB_pos : 0 < B := by linarith
    have hlogB_le : (1 / (2 * U)) * Real.log (N : ℝ) ≤ Real.log (Y' : ℝ) := by
      calc
        (1 / (2 * U)) * Real.log (N : ℝ) = Real.log B :=
          (Real.log_rpow hN_pos (1 / (2 * U))).symm
        _ ≤ Real.log (Y' : ℝ) := Real.log_le_log hB_pos hB_le_Y'
    have hmul : Real.log (N : ℝ) ≤ (2 * U) * Real.log (Y' : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlogB_le (by linarith : (0 : ℝ) ≤ 2 * U)
      have hcancel : (2 * U) * ((1 / (2 * U)) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
        field_simp
      linarith
    exact (div_le_iff₀ hlogY'_pos).mpr hmul
  have hU₀_le_u' : U₀ ≤ u' := hU₀_le.trans hU_le_u'
  have hu'_ge1 : 1 ≤ u' := by linarith
  have hu'_pos : 0 < u' := by linarith
  have hc_le : c ≤ u' ^ (-(1 + 1 / 4 : ℝ) * u') := by
    have hstep1 : (2 * U) ^ (-p * (2 * U)) ≤ u' ^ (-p * (2 * U)) := by
      have heq1 : -p * (2 * U) = -(p * (2 * U)) := by ring
      rw [heq1, Real.rpow_neg (by linarith), Real.rpow_neg hu'_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu'_pos _)
        (Real.rpow_le_rpow hu'_pos.le hu'_le_2U (by positivity))
    have hstep2 : u' ^ (-p * (2 * U)) ≤ u' ^ (-p * u') :=
      Real.rpow_le_rpow_of_exponent_le hu'_ge1 (by nlinarith)
    have hstep := hstep1.trans hstep2
    simpa only [c, p, neg_mul] using hstep
  have hcep_app := (hCEP N Y' hN_cep hY'2 hscale hU₀_le_u').1
  have hlower_Y' : (N : ℝ) * u' ^ (-(1 + 1 / 4 : ℝ) * u') ≤ psiSmooth N Y' := by
    refine hcep_app.trans (le_of_eq ?_)
    unfold psiSmooth
    congr 2
  calc
    c * (N : ℝ) = (N : ℝ) * c := mul_comm _ _
    _ ≤ (N : ℝ) * u' ^ (-(1 + 1 / 4 : ℝ) * u') :=
      mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg N)
    _ ≤ psiSmooth N Y' := hlower_Y'
    _ ≤ psiSmooth N Y := psiSmooth_mono hY'_le_Y

end SoundararajanHarperBV
