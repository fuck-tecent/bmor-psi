import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9
Adapted for Goldbach Proofs.
-/

namespace OnePlusA.Numerics

open MeasureTheory intervalIntegral Filter
open scoped Topology

def scaleS : ℕ := 10 ^ 12

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma scaleS_pos : (0 : ℝ) < (scaleS : ℝ) := by
  unfold scaleS
  positivity

lemma floorDiv_le_real {a b : ℕ} (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

def logRatioLo (num den : ℕ) : ℕ :=
  let a := num - den
  let b := num + den
  (2 * scaleS * a) / b + (2 * scaleS * a ^ 3) / (3 * b ^ 3)

def logRatioHi (num den : ℕ) : ℕ :=
  let a := num - den
  let b := num + den
  ceilDiv (2 * scaleS * a) b +
    ceilDiv (2 * scaleS * a ^ 3) (3 * b ^ 3) +
    ceilDiv (scaleS * a ^ 5) (10 * num * den * b ^ 3)

private lemma real_le_ceilDiv' {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((ceilDiv a b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h3 : a ≤ ceilDiv a b * b := by
    by_cases ha : a = 0
    · subst ha; simp
    · unfold ceilDiv
      have h1 := Nat.div_add_mod (a + b - 1) b
      have h2 := Nat.mod_lt (a + b - 1) hb
      have hcomm : b * ((a + b - 1) / b) = (a + b - 1) / b * b := Nat.mul_comm _ _
      omega
  exact_mod_cast h3

private lemma log_ratio_hasSum {num den : ℕ} (hden : 0 < den) (hlo : den ≤ num) (hhi : num ≤ 2 * den) :
    let a : ℕ := num - den
    let b : ℕ := num + den
    let u : ℝ := (a : ℝ) / (b : ℝ)
    0 ≤ u ∧ u ≤ (1 / 3 : ℝ) ∧ |u| < 1 ∧
      HasSum (fun j : ℕ => (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1))
        (Real.log ((num : ℝ) / (den : ℝ))) := by
  set a : ℕ := num - den
  set b : ℕ := num + den
  set u : ℝ := (a : ℝ) / (b : ℝ)
  have hb_pos : 0 < b := by omega
  have hu_nn : 0 ≤ u := by positivity
  have hu_le : u ≤ (1 / 3 : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hb_pos) (by norm_num)]
    exact_mod_cast (by omega : a * 3 ≤ 1 * b)
  have hu_abs : |u| < 1 := by rw [abs_of_nonneg hu_nn]; linarith
  have hlog_eq : Real.log ((num : ℝ) / (den : ℝ)) = Real.log (1 + u) - Real.log (1 - u) := by
    have hb_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have ha_real : (a : ℝ) = (num : ℝ) - (den : ℝ) := Nat.cast_sub hlo
    have hb_eq : (b : ℝ) = (num : ℝ) + (den : ℝ) := by push_cast [b]; rfl
    have h1pu : 1 + u = (2 * (num : ℝ)) / (b : ℝ) := by
      simp only [u]; rw [one_add_div hb_real.ne', ha_real, hb_eq]; ring
    have h1mu : 1 - u = (2 * (den : ℝ)) / (b : ℝ) := by
      simp only [u]; rw [one_sub_div hb_real.ne', ha_real, hb_eq]; ring
    have hnum_pos : (0 : ℝ) < (num : ℝ) := by exact_mod_cast lt_of_lt_of_le hden hlo
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
    rw [← Real.log_div (by rw [h1pu]; positivity) (by rw [h1mu]; positivity), h1pu, h1mu]
    congr 1; field_simp
  exact ⟨hu_nn, hu_le, hu_abs, hlog_eq ▸ Real.hasSum_log_sub_log_of_abs_lt_one hu_abs⟩

lemma logRatioLo_sound {num den : ℕ} (hden : 0 < den) (hlo : den ≤ num) (hhi : num ≤ 2 * den) :
    ((logRatioLo num den : ℕ) : ℝ) / (scaleS : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  obtain ⟨hu_nn, _, _, hhasSum⟩ := log_ratio_hasSum hden hlo hhi
  set a : ℕ := num - den
  set b : ℕ := num + den
  set u : ℝ := (a : ℝ) / (b : ℝ)
  have hb_pos : 0 < b := by omega
  have hb3_pos : 0 < 3 * b ^ 3 := by positivity
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hsum_le : ∑ j ∈ Finset.range 2, (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1) ≤
      Real.log ((num : ℝ) / (den : ℝ)) :=
    sum_le_hasSum (Finset.range 2) (fun j _ => by positivity) hhasSum
  have hsum_eval : ∑ j ∈ Finset.range 2, (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1) =
      2 * (a : ℝ) / (b : ℝ) + 2 * (a : ℝ) ^ 3 / (3 * (b : ℝ) ^ 3) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, u]
    push_cast
    ring
  have ht1 : (((2 * scaleS * a) / b : ℕ) : ℝ) / (scaleS : ℝ) ≤ 2 * (a : ℝ) / (b : ℝ) := by
    have h1 := floorDiv_le_real (a := 2 * scaleS * a) hb_pos
    have h2 : ((2 * (scaleS : ℝ) * (a : ℝ)) / (b : ℝ)) / (scaleS : ℝ) =
        2 * (a : ℝ) / (b : ℝ) := by field_simp [hS.ne']
    exact (div_le_div_of_nonneg_right (by simpa [Nat.cast_mul] using h1) hS.le).trans_eq h2
  have ht2 : (((2 * scaleS * a ^ 3) / (3 * b ^ 3) : ℕ) : ℝ) / (scaleS : ℝ) ≤
      2 * (a : ℝ) ^ 3 / (3 * (b : ℝ) ^ 3) := by
    have h1 := floorDiv_le_real (a := 2 * scaleS * a ^ 3) hb3_pos
    have h2 : ((2 * (scaleS : ℝ) * (a : ℝ) ^ 3) / (3 * (b : ℝ) ^ 3)) / (scaleS : ℝ) =
        2 * (a : ℝ) ^ 3 / (3 * (b : ℝ) ^ 3) := by field_simp [hS.ne']
    exact (div_le_div_of_nonneg_right (by simpa [Nat.cast_mul, Nat.cast_pow] using h1) hS.le).trans_eq h2
  unfold logRatioLo
  push_cast
  rw [add_div]
  linarith

lemma logRatioHi_sound {num den : ℕ} (hden : 0 < den) (hlo : den ≤ num) (hhi : num ≤ 2 * den) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ ((logRatioHi num den : ℕ) : ℝ) / (scaleS : ℝ) := by
  obtain ⟨hu_nn, hu_le, _, hhasSum⟩ := log_ratio_hasSum hden hlo hhi
  set a : ℕ := num - den
  set b : ℕ := num + den
  set u : ℝ := (a : ℝ) / (b : ℝ)
  have hb_pos : 0 < b := by omega
  have hb3_pos : 0 < 3 * b ^ 3 := by positivity
  have hnum_pos : 0 < num := lt_of_lt_of_le hden hlo
  have hden10_pos : 0 < 10 * num * den * b ^ 3 := by positivity
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  set f : ℕ → ℝ := fun j => (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1)
  have hsplit := hhasSum.summable.sum_add_tsum_nat_add 2
  have hu2_lt1 : u ^ 2 < 1 := by nlinarith
  have hgeom : HasSum (fun m : ℕ => (u ^ 2) ^ m) (1 - u ^ 2)⁻¹ :=
    hasSum_geometric_of_lt_one (sq_nonneg u) hu2_lt1
  have htail_le : ∀ m : ℕ, f (m + 2) ≤ ((2 / 5 : ℝ) * u ^ 5) * (u ^ 2) ^ m := by
    intro m
    have hden_le : (1 : ℝ) / (2 * ((m + 2 : ℕ) : ℝ) + 1) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith)
    dsimp only [f]
    rw [show u ^ (2 * (m + 2) + 1) = u ^ 5 * (u ^ 2) ^ m by ring]
    have hpow_nn : 0 ≤ u ^ 5 * (u ^ 2) ^ m := by positivity
    calc (2 : ℝ) * (1 / (2 * ((m + 2 : ℕ) : ℝ) + 1)) * (u ^ 5 * (u ^ 2) ^ m)
        ≤ (2 : ℝ) * (1 / 5) * (u ^ 5 * (u ^ 2) ^ m) := by gcongr
      _ = ((2 / 5 : ℝ) * u ^ 5) * (u ^ 2) ^ m := by ring
  have htsum_bound : ∑' m : ℕ, f (m + 2) ≤ ((2 / 5 : ℝ) * u ^ 5) * (1 - u ^ 2)⁻¹ := by
    have hsum_m := hhasSum.summable.comp_injective (add_left_injective 2)
    have h1 := Summable.tsum_le_tsum htail_le hsum_m (hgeom.summable.mul_left _)
    rwa [tsum_mul_left, hgeom.tsum_eq] at h1
  have htail_id : ((2 / 5 : ℝ) * u ^ 5) * (1 - u ^ 2)⁻¹ =
      (a : ℝ) ^ 5 / (10 * (num : ℝ) * (den : ℝ) * (b : ℝ) ^ 3) := by
    have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
    have hnum_ne : (num : ℝ) ≠ 0 := by exact_mod_cast hnum_pos.ne'
    have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
    have hba : (b : ℝ) ^ 2 - (a : ℝ) ^ 2 = 4 * (num : ℝ) * (den : ℝ) := by
      have ha_r : (a : ℝ) = (num : ℝ) - (den : ℝ) := Nat.cast_sub hlo
      have hb_r : (b : ℝ) = (num : ℝ) + (den : ℝ) := by push_cast [b]; rfl
      rw [ha_r, hb_r]; ring
    have h1mu2 : 1 - u ^ 2 = (4 * (num : ℝ) * (den : ℝ)) / (b : ℝ) ^ 2 := by
      dsimp only [u]; rw [div_pow, one_sub_div (pow_ne_zero 2 hb_ne), hba]
    rw [h1mu2, inv_div]
    dsimp only [u]
    field_simp [hb_ne, hnum_ne, hden_ne]
    ring
  have hsum2_eval : ∑ j ∈ Finset.range 2, f j =
      2 * (a : ℝ) / (b : ℝ) + 2 * (a : ℝ) ^ 3 / (3 * (b : ℝ) ^ 3) := by
    simp only [f, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, u]
    push_cast; ring
  have ht1 : 2 * (a : ℝ) / (b : ℝ) ≤
      ((ceilDiv (2 * scaleS * a) b : ℕ) : ℝ) / (scaleS : ℝ) := by
    have h1 := real_le_ceilDiv' (a := 2 * scaleS * a) hb_pos
    have h2 : 2 * (a : ℝ) / (b : ℝ) = ((2 * (scaleS : ℝ) * (a : ℝ)) / (b : ℝ)) / (scaleS : ℝ) := by
      field_simp [hS.ne']
    rw [h2]; exact div_le_div_of_nonneg_right (by simpa [Nat.cast_mul] using h1) hS.le
  have ht2 : 2 * (a : ℝ) ^ 3 / (3 * (b : ℝ) ^ 3) ≤
      ((ceilDiv (2 * scaleS * a ^ 3) (3 * b ^ 3) : ℕ) : ℝ) / (scaleS : ℝ) := by
    have h1 := real_le_ceilDiv' (a := 2 * scaleS * a ^ 3) hb3_pos
    have h2 : 2 * (a : ℝ) ^ 3 / (3 * (b : ℝ) ^ 3) =
        ((2 * (scaleS : ℝ) * (a : ℝ) ^ 3) / (3 * (b : ℝ) ^ 3)) / (scaleS : ℝ) := by
      field_simp [hS.ne']
    rw [h2]; exact div_le_div_of_nonneg_right (by simpa [Nat.cast_mul, Nat.cast_pow] using h1) hS.le
  have ht3 : (a : ℝ) ^ 5 / (10 * (num : ℝ) * (den : ℝ) * (b : ℝ) ^ 3) ≤
      ((ceilDiv (scaleS * a ^ 5) (10 * num * den * b ^ 3) : ℕ) : ℝ) / (scaleS : ℝ) := by
    have h1 := real_le_ceilDiv' (a := scaleS * a ^ 5) hden10_pos
    have h2 : (a : ℝ) ^ 5 / (10 * (num : ℝ) * (den : ℝ) * (b : ℝ) ^ 3) =
        (((scaleS : ℝ) * (a : ℝ) ^ 5) / (10 * (num : ℝ) * (den : ℝ) * (b : ℝ) ^ 3)) /
          (scaleS : ℝ) := by
      field_simp [hS.ne']
    rw [h2]; exact div_le_div_of_nonneg_right (by simpa [Nat.cast_mul, Nat.cast_pow] using h1) hS.le
  unfold logRatioHi
  push_cast
  rw [add_div, add_div]
  linarith [hsplit, hhasSum.tsum_eq]

def expGeAuxGo (num yDen : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | k + 1, t, s =>
    let j := 8 - (k + 1)
    let t' := (t * num) / (yDen * (j + 1))
    expGeAuxGo num yDen k t' (s + t')

def expGeAux (num den : ℕ) : ℕ :=
  expGeAuxGo num (32 * den) 8 scaleS scaleS

def expGe (num den : ℕ) : ℕ :=
  let r0 := expGeAux num den
  let r1 := (r0 * r0) / scaleS
  let r2 := (r1 * r1) / scaleS
  let r3 := (r2 * r2) / scaleS
  let r4 := (r3 * r3) / scaleS
  (r4 * r4) / scaleS

def expNegUb (num den : ℕ) : ℕ :=
  if num == 0 then scaleS
  else if 40 * den ≤ num then 1
  else ceilDiv (scaleS * scaleS) (expGe num den)

private lemma expGeAuxGo_ge_scaleS (num den : ℕ) :
    ∀ k t s : ℕ, scaleS ≤ s → scaleS ≤ expGeAuxGo num (32 * den) k t s := by
  intro k
  induction k with
  | zero => intro _ s hs; simpa [expGeAuxGo] using hs
  | succ k ih =>
    intro t s hs
    dsimp [expGeAuxGo]
    exact ih _ _ (le_trans hs (Nat.le_add_right _ _))

private lemma expGe_ge_scaleS (num den : ℕ) : scaleS ≤ expGe num den := by
  have hsq : ∀ r : ℕ, scaleS ≤ r → scaleS ≤ (r * r) / scaleS := by
    intro r hr
    have hS : 0 < scaleS := by unfold scaleS; omega
    exact (Nat.le_div_iff_mul_le hS).mpr (Nat.mul_le_mul hr hr)
  have h0 : scaleS ≤ expGeAux num den := expGeAuxGo_ge_scaleS num den 8 scaleS scaleS le_rfl
  exact hsq _ (hsq _ (hsq _ (hsq _ (hsq _ h0))))

private lemma expGeAuxGo_sound (num den : ℕ) (hden : 0 < den) :
    ∀ k j t s : ℕ, k + j = 8 →
      (t : ℝ) / (scaleS : ℝ) ≤ ((num : ℝ) / (32 * (den : ℝ))) ^ j / (j.factorial : ℝ) →
      (s : ℝ) / (scaleS : ℝ) ≤
        ∑ m ∈ Finset.range (j + 1), ((num : ℝ) / (32 * (den : ℝ))) ^ m / (m.factorial : ℝ) →
      (expGeAuxGo num (32 * den) k t s : ℝ) / (scaleS : ℝ) ≤
        Real.exp ((num : ℝ) / (32 * (den : ℝ))) := by
  intro k
  induction k with
  | zero =>
    intro j t s _ _ hs
    dsimp [expGeAuxGo]
    exact hs.trans (Real.sum_le_exp_of_nonneg (by positivity) (j + 1))
  | succ k ih =>
    intro j t s hkj ht hs
    have hj_eq : 8 - (k + 1) = j := by omega
    set yDen : ℕ := 32 * den
    set t' : ℕ := (t * num) / (yDen * (j + 1))
    have ht'_le : (t' : ℝ) / (scaleS : ℝ) ≤
        ((num : ℝ) / (32 * (den : ℝ))) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
      have hden_pos : 0 < yDen * (j + 1) := Nat.mul_pos (Nat.mul_pos (by norm_num) hden) (by omega)
      have h1 := floorDiv_le_real (a := t * num) hden_pos
      have hy : (yDen : ℝ) = 32 * (den : ℝ) := by dsimp [yDen]; push_cast; ring
      have h2 : (((t * num : ℕ) : ℝ) / ((yDen * (j + 1) : ℕ) : ℝ)) / (scaleS : ℝ) =
          ((t : ℝ) / (scaleS : ℝ)) * ((num : ℝ) / (32 * (den : ℝ))) / ((j : ℝ) + 1) := by
        push_cast; rw [hy]; field_simp [scaleS_pos.ne']
      have h3 : ((t : ℝ) / (scaleS : ℝ)) * ((num : ℝ) / (32 * (den : ℝ))) / ((j : ℝ) + 1) ≤
          (((num : ℝ) / (32 * (den : ℝ))) ^ j / (j.factorial : ℝ)) *
            ((num : ℝ) / (32 * (den : ℝ))) / ((j : ℝ) + 1) := by gcongr
      have h4 : (((num : ℝ) / (32 * (den : ℝ))) ^ j / (j.factorial : ℝ)) *
            ((num : ℝ) / (32 * (den : ℝ))) / ((j : ℝ) + 1) =
          ((num : ℝ) / (32 * (den : ℝ))) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        rw [div_mul_eq_mul_div, div_div, mul_comm (j.factorial : ℝ) ((j : ℝ) + 1)]
      exact (div_le_div_of_nonneg_right h1 scaleS_pos.le).trans (h2 ▸ h3.trans_eq h4)
    have hs'_le : ((s + t' : ℕ) : ℝ) / (scaleS : ℝ) ≤
        ∑ m ∈ Finset.range (j + 1 + 1),
          ((num : ℝ) / (32 * (den : ℝ))) ^ m / (m.factorial : ℝ) := by
      rw [Finset.sum_range_succ]
      push_cast
      rw [add_div]
      exact add_le_add hs ht'_le
    dsimp [expGeAuxGo]
    rw [hj_eq]
    exact ih (j + 1) t' (s + t') (by omega) ht'_le hs'_le

lemma expGe_sound {num den : ℕ} (hden : 0 < den) :
    ((expGe num den : ℕ) : ℝ) / (scaleS : ℝ) ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have h0 : (expGeAux num den : ℝ) / (scaleS : ℝ) ≤ Real.exp ((num : ℝ) / (32 * (den : ℝ))) := by
    unfold expGeAux
    exact expGeAuxGo_sound num den hden 8 0 scaleS scaleS rfl
      (by simp [div_self hS.ne']) (by simp [div_self hS.ne'])
  have hstep : ∀ (r : ℕ) (y : ℝ), (r : ℝ) / (scaleS : ℝ) ≤ y →
      (((r * r) / scaleS : ℕ) : ℝ) / (scaleS : ℝ) ≤ y ^ 2 := by
    intro r y hry
    have h1 := floorDiv_le_real (a := r * r) (b := scaleS) (by unfold scaleS; omega)
    have h2 : (((r * r : ℕ) : ℝ) / (scaleS : ℝ)) / (scaleS : ℝ) = ((r : ℝ) / (scaleS : ℝ)) ^ 2 := by
      push_cast; ring
    have h3 : ((r : ℝ) / (scaleS : ℝ)) ^ 2 ≤ y ^ 2 :=
      pow_le_pow_left₀ (by positivity) hry 2
    exact (div_le_div_of_nonneg_right h1 hS.le).trans (h2 ▸ h3)
  set r0 := expGeAux num den
  set r1 := (r0 * r0) / scaleS
  set r2 := (r1 * r1) / scaleS
  set r3 := (r2 * r2) / scaleS
  set r4 := (r3 * r3) / scaleS
  have h1 := hstep r0 _ h0
  have h2 := hstep r1 _ h1
  have h3 := hstep r2 _ h2
  have h4 := hstep r3 _ h3
  have h5 := hstep r4 _ h4
  have hexp32 : ((((Real.exp ((num : ℝ) / (32 * (den : ℝ))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 =
      Real.exp ((num : ℝ) / (den : ℝ)) := by
    have hp : ((((Real.exp ((num : ℝ) / (32 * (den : ℝ))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 =
        Real.exp ((num : ℝ) / (32 * (den : ℝ))) ^ (32 : ℕ) := by ring
    rw [hp, ← Real.exp_nat_mul]
    congr 1
    have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
    push_cast; field_simp [hden_ne]
  exact h5.trans_eq hexp32

lemma expNegUb_sound {num den : ℕ} (hden : 0 < den) :
    Real.exp (-((num : ℝ) / (den : ℝ))) ≤ ((expNegUb num den : ℕ) : ℝ) / (scaleS : ℝ) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  unfold expNegUb
  split_ifs with h0 h40
  · have hnum0 : num = 0 := beq_iff_eq.mp h0
    subst hnum0
    simp [div_self hS.ne']
  · have hge40 : (40 : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hden)]
      exact_mod_cast h40
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp40 : (scaleS : ℝ) ≤ Real.exp 40 := by
      have hpow : (2 : ℝ) ^ 40 ≤ Real.exp 1 ^ 40 := pow_le_pow_left₀ (by norm_num) hexp_ge2 40
      have he40 : Real.exp 1 ^ 40 = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
      have h240 : (scaleS : ℝ) ≤ (2 : ℝ) ^ 40 := by unfold scaleS; norm_num
      linarith
    have hexp_ge_S : (scaleS : ℝ) ≤ Real.exp ((num : ℝ) / (den : ℝ)) :=
      hexp40.trans (Real.exp_le_exp.mpr hge40)
    rw [Real.exp_neg]
    simpa [one_div] using one_div_le_one_div_of_le hS hexp_ge_S
  · have hE_pos : 0 < expGe num den := lt_of_lt_of_le (by unfold scaleS; omega) (expGe_ge_scaleS num den)
    have hE_real_pos : (0 : ℝ) < (expGe num den : ℝ) := by exact_mod_cast hE_pos
    have hE := expGe_sound (num := num) hden
    have hinv : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ (scaleS : ℝ) / (expGe num den : ℝ) := by
      rw [Real.exp_neg, ← one_div]
      have h1 := one_div_le_one_div_of_le (div_pos hE_real_pos hS) hE
      rwa [one_div_div] at h1
    have hceil := real_le_ceilDiv' (a := scaleS * scaleS) hE_pos
    have hdiv : (scaleS : ℝ) / (expGe num den : ℝ) =
        (((scaleS : ℝ) * (scaleS : ℝ)) / (expGe num den : ℝ)) / (scaleS : ℝ) := by
      field_simp [hS.ne', hE_real_pos.ne']
    refine hinv.trans ?_
    rw [hdiv]
    exact div_le_div_of_nonneg_right (by simpa [Nat.cast_mul] using hceil) hS.le

def log14Aux (a2 b2 : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, tHi, sLo, sHi =>
      let tailHi := ceilDiv (9 * tHi) (8 * 29)
      (sLo, sHi + tailHi)
  | rem + 1, j, tLo, tHi, sLo, sHi =>
      let d := 2 * j + 1
      let sLo' := sLo + tLo / d
      let sHi' := sHi + ceilDiv tHi d
      let tLo' := (tLo * a2) / b2
      let tHi' := ceilDiv (tHi * a2) b2
      log14Aux a2 b2 rem (j + 1) tLo' tHi' sLo' sHi'

def log14Lo (num den : Nat) : Nat :=
  let a := num - den
  let b := num + den
  let t0Lo := (2 * scaleS * a) / b
  let t0Hi := ceilDiv (2 * scaleS * a) b
  (log14Aux (a * a) (b * b) 14 0 t0Lo t0Hi 0 0).1

def log14Hi (num den : Nat) : Nat :=
  let a := num - den
  let b := num + den
  let t0Lo := (2 * scaleS * a) / b
  let t0Hi := ceilDiv (2 * scaleS * a) b
  (log14Aux (a * a) (b * b) 14 0 t0Lo t0Hi 0 0).2

private lemma log_tail_tsum (N : Nat) {u L : ℝ} (hu0 : 0 ≤ u) (hu2 : u ^ 2 ≤ 1 / 9)
    (hs : HasSum (fun m : Nat => 2 * (1 / (2 * (m : ℝ) + 1)) * u ^ (2 * m + 1)) L) :
    L ≤ (∑ m ∈ Finset.range N, 2 * (1 / (2 * (m : ℝ) + 1)) * u ^ (2 * m + 1)) +
      (9 / 8 : ℝ) * ((1 / (2 * (N : ℝ) + 1)) * (2 * u ^ (2 * N + 1))) := by
  set c : ℝ := (1 / (2 * (N : ℝ) + 1)) * (2 * u ^ (2 * N + 1))
  have hgeom : Summable (fun k : Nat => c * (1 / 9 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c
  have hterm : ∀ k : Nat,
      2 * (1 / (2 * ((k + N : Nat) : ℝ) + 1)) * u ^ (2 * (k + N) + 1) ≤ c * (1 / 9 : ℝ) ^ k := by
    intro k
    have hpow : u ^ (2 * (k + N) + 1) = u ^ (2 * N + 1) * (u ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hpow_le : u ^ (2 * (k + N) + 1) ≤ u ^ (2 * N + 1) * (1 / 9 : ℝ) ^ k := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg u) hu2 k) (pow_nonneg hu0 _)
    have hd_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    have hd_le : (1 : ℝ) / (2 * ((k + N : Nat) : ℝ) + 1) ≤ 1 / (2 * (N : ℝ) + 1) :=
      one_div_le_one_div_of_le hd_pos (by push_cast; linarith)
    have h1 : 2 * ((1 : ℝ) / (2 * ((k + N : Nat) : ℝ) + 1)) ≤ 2 * (1 / (2 * (N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hd_le (by norm_num)
    calc 2 * (1 / (2 * ((k + N : Nat) : ℝ) + 1)) * u ^ (2 * (k + N) + 1)
        ≤ (2 * (1 / (2 * (N : ℝ) + 1))) * (u ^ (2 * N + 1) * (1 / 9 : ℝ) ^ k) :=
          mul_le_mul h1 hpow_le (pow_nonneg hu0 _) (by positivity)
      _ = c * (1 / 9 : ℝ) ^ k := by dsimp [c]; ring
  have hsumm_shift : Summable (fun k : Nat =>
      2 * (1 / (2 * ((k + N : Nat) : ℝ) + 1)) * u ^ (2 * (k + N) + 1)) :=
    (summable_nat_add_iff N).mpr hs.summable
  have htsum : ∑' k : Nat, 2 * (1 / (2 * ((k + N : Nat) : ℝ) + 1)) * u ^ (2 * (k + N) + 1) ≤
      (9 / 8 : ℝ) * c := by
    calc ∑' k : Nat, 2 * (1 / (2 * ((k + N : Nat) : ℝ) + 1)) * u ^ (2 * (k + N) + 1)
        ≤ ∑' k : Nat, c * (1 / 9 : ℝ) ^ k := Summable.tsum_le_tsum hterm hsumm_shift hgeom
      _ = c * (1 - (1 / 9 : ℝ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (9 / 8 : ℝ) * c := by ring
  have hsplit := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at hsplit
  exact hsplit.symm.le.trans (add_le_add le_rfl htsum)

private lemma log14Aux_sound {num den : Nat} (hden : 0 < den) (hlo : den ≤ num) (hhi : num ≤ 2 * den) :
    ∀ (rem j tLo tHi sLo sHi : Nat),
      (tLo : ℝ) / (scaleS : ℝ) ≤ 2 * (((num - den : Nat) : ℝ) / ((num + den : Nat) : ℝ)) ^ (2 * j + 1) →
      2 * (((num - den : Nat) : ℝ) / ((num + den : Nat) : ℝ)) ^ (2 * j + 1) ≤ (tHi : ℝ) / (scaleS : ℝ) →
      (sLo : ℝ) / (scaleS : ℝ) ≤
        ∑ m ∈ Finset.range j, 2 * (1 / (2 * (m : ℝ) + 1)) *
          (((num - den : Nat) : ℝ) / ((num + den : Nat) : ℝ)) ^ (2 * m + 1) →
      ∑ m ∈ Finset.range j, 2 * (1 / (2 * (m : ℝ) + 1)) *
          (((num - den : Nat) : ℝ) / ((num + den : Nat) : ℝ)) ^ (2 * m + 1) ≤
        (sHi : ℝ) / (scaleS : ℝ) →
      j + rem = 14 →
      let res := log14Aux ((num - den) * (num - den)) ((num + den) * (num + den)) rem j tLo tHi sLo sHi
      (res.1 : ℝ) / (scaleS : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) ∧
      Real.log ((num : ℝ) / (den : ℝ)) ≤ (res.2 : ℝ) / (scaleS : ℝ) := by
  intro rem
  obtain ⟨hu_nn, hu_le, hu_abs, hhasSum⟩ := log_ratio_hasSum hden hlo hhi
  set a : Nat := num - den
  set b : Nat := num + den
  set u : ℝ := (a : ℝ) / (b : ℝ)
  have hb_pos : 0 < b := by omega
  have hb2_pos : 0 < b * b := Nat.mul_pos hb_pos hb_pos
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hu2_le : u ^ 2 ≤ (1 / 9 : ℝ) := by
    have : (0 : ℝ) ≤ u := hu_nn
    nlinarith
  have hhasSum2 : HasSum (fun m : Nat => 2 * (1 / (2 * (m : ℝ) + 1)) * u ^ (2 * m + 1))
      (Real.log ((num : ℝ) / (den : ℝ))) := by
    simpa [mul_assoc] using hhasSum
  induction rem with
  | zero =>
      intro j tLo tHi sLo sHi htLo htHi hsLo hsHi hj
      have hj14 : j = 14 := by omega
      subst hj14
      dsimp only [log14Aux]
      constructor
      · have hpart := sum_le_hasSum (Finset.range 14) (fun m _ => by positivity) hhasSum2
        exact hsLo.trans hpart
      · have hL := log_tail_tsum 14 hu_nn hu2_le hhasSum2
        have hnorm14 : (9 / 8 : ℝ) * ((1 / (2 * ((14 : Nat) : ℝ) + 1)) * (2 * u ^ (2 * 14 + 1))) =
            (9 / 8 : ℝ) * ((1 / 29 : ℝ) * (2 * u ^ 29)) := by norm_num
        rw [hnorm14] at hL
        have htail_ceil : (9 / 8 : ℝ) * ((1 / 29 : ℝ) * (2 * u ^ 29)) ≤
            ((ceilDiv (9 * tHi) 232 : Nat) : ℝ) / (scaleS : ℝ) := by
          have h29 : 2 * u ^ (2 * 14 + 1) = 2 * u ^ 29 := by norm_num
          have htHi' : 2 * u ^ 29 ≤ (tHi : ℝ) / (scaleS : ℝ) := h29 ▸ htHi
          have hstep : (9 / 8 : ℝ) * ((1 / 29 : ℝ) * (2 * u ^ 29)) ≤
              ((9 * (tHi : ℝ)) / 232) / (scaleS : ℝ) := by
            calc (9 / 8 : ℝ) * ((1 / 29 : ℝ) * (2 * u ^ 29))
                ≤ (9 / 8 : ℝ) * ((1 / 29 : ℝ) * ((tHi : ℝ) / (scaleS : ℝ))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left htHi' (by norm_num : (0 : ℝ) ≤ 1 / 29))
                    (by norm_num : (0 : ℝ) ≤ 9 / 8)
              _ = ((9 * (tHi : ℝ)) / 232) / (scaleS : ℝ) := by ring
          have hceil := real_le_ceilDiv' (a := 9 * tHi) (b := 232) (by omega)
          have hceil2 : ((9 * (tHi : ℝ)) / 232) / (scaleS : ℝ) ≤
              ((ceilDiv (9 * tHi) 232 : Nat) : ℝ) / (scaleS : ℝ) :=
            div_le_div_of_nonneg_right (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hceil) hS.le
          exact hstep.trans hceil2
        have htail_eq : (9 / 8 : ℝ) * ((1 / 29 : ℝ) * (2 * u ^ 29)) =
            (9 / 8 : ℝ) * ((1 / 29 : ℝ) * (2 * u ^ 29)) := rfl
        have hdiv_eq : ceilDiv (9 * tHi) (8 * 29) = ceilDiv (9 * tHi) 232 := rfl
        push_cast
        rw [add_div, hdiv_eq]
        exact hL.trans (add_le_add hsHi htail_ceil)
  | succ rem ih =>
      intro j tLo tHi sLo sHi htLo htHi hsLo hsHi hj
      set d : Nat := 2 * j + 1
      have hd_pos : 0 < d := by omega
      have htermLo : ((tLo / d : Nat) : ℝ) / (scaleS : ℝ) ≤ 2 * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1) := by
        have h1 := floorDiv_le_real (a := tLo) hd_pos
        have h2 : ((tLo : ℝ) / (d : ℝ)) / (scaleS : ℝ) = (1 / (2 * (j : ℝ) + 1)) * ((tLo : ℝ) / (scaleS : ℝ)) := by
          push_cast [d]; ring
        calc ((tLo / d : Nat) : ℝ) / (scaleS : ℝ) ≤ ((tLo : ℝ) / (d : ℝ)) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right h1 hS.le
          _ = (1 / (2 * (j : ℝ) + 1)) * ((tLo : ℝ) / (scaleS : ℝ)) := h2
          _ ≤ (1 / (2 * (j : ℝ) + 1)) * (2 * u ^ (2 * j + 1)) := by gcongr
          _ = 2 * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1) := by ring
      have htermHi : 2 * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1) ≤
          ((ceilDiv tHi d : Nat) : ℝ) / (scaleS : ℝ) := by
        have h1 := real_le_ceilDiv' (a := tHi) hd_pos
        have h2 : ((tHi : ℝ) / (d : ℝ)) / (scaleS : ℝ) = (1 / (2 * (j : ℝ) + 1)) * ((tHi : ℝ) / (scaleS : ℝ)) := by
          push_cast [d]; ring
        calc 2 * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1)
            = (1 / (2 * (j : ℝ) + 1)) * (2 * u ^ (2 * j + 1)) := by ring
          _ ≤ (1 / (2 * (j : ℝ) + 1)) * ((tHi : ℝ) / (scaleS : ℝ)) := by gcongr
          _ = ((tHi : ℝ) / (d : ℝ)) / (scaleS : ℝ) := h2.symm
          _ ≤ ((ceilDiv tHi d : Nat) : ℝ) / (scaleS : ℝ) := div_le_div_of_nonneg_right h1 hS.le
      have htLo' : (((tLo * (a * a)) / (b * b) : Nat) : ℝ) / (scaleS : ℝ) ≤
          2 * u ^ (2 * (j + 1) + 1) := by
        have h1 := floorDiv_le_real (a := tLo * (a * a)) hb2_pos
        have h2 : ((tLo * (a * a) : Nat) : ℝ) / ((b * b : Nat) : ℝ) / (scaleS : ℝ) =
            ((tLo : ℝ) / (scaleS : ℝ)) * u ^ 2 := by
          push_cast [u]; ring
        have hpow : 2 * u ^ (2 * j + 1) * u ^ 2 = 2 * u ^ (2 * (j + 1) + 1) := by ring
        calc (((tLo * (a * a)) / (b * b) : Nat) : ℝ) / (scaleS : ℝ)
            ≤ (((tLo * (a * a) : Nat) : ℝ) / ((b * b : Nat) : ℝ)) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right h1 hS.le
          _ = ((tLo : ℝ) / (scaleS : ℝ)) * u ^ 2 := h2
          _ ≤ (2 * u ^ (2 * j + 1)) * u ^ 2 := by gcongr
          _ = 2 * u ^ (2 * (j + 1) + 1) := hpow
      have htHi' : 2 * u ^ (2 * (j + 1) + 1) ≤
          ((ceilDiv (tHi * (a * a)) (b * b) : Nat) : ℝ) / (scaleS : ℝ) := by
        have h1 := real_le_ceilDiv' (a := tHi * (a * a)) hb2_pos
        have h2 : ((tHi * (a * a) : Nat) : ℝ) / ((b * b : Nat) : ℝ) / (scaleS : ℝ) =
            ((tHi : ℝ) / (scaleS : ℝ)) * u ^ 2 := by
          push_cast [u]; ring
        have hpow : 2 * u ^ (2 * (j + 1) + 1) = (2 * u ^ (2 * j + 1)) * u ^ 2 := by ring
        rw [hpow]
        calc (2 * u ^ (2 * j + 1)) * u ^ 2
            ≤ ((tHi : ℝ) / (scaleS : ℝ)) * u ^ 2 := by gcongr
          _ = (((tHi * (a * a) : Nat) : ℝ) / ((b * b : Nat) : ℝ)) / (scaleS : ℝ) := h2.symm
          _ ≤ ((ceilDiv (tHi * (a * a)) (b * b) : Nat) : ℝ) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right h1 hS.le
      have hsLo' : ((sLo + tLo / d : Nat) : ℝ) / (scaleS : ℝ) ≤
          ∑ m ∈ Finset.range (j + 1), 2 * (1 / (2 * (m : ℝ) + 1)) * u ^ (2 * m + 1) := by
        rw [Finset.sum_range_succ]; push_cast; rw [add_div]; exact add_le_add hsLo htermLo
      have hsHi' : ∑ m ∈ Finset.range (j + 1), 2 * (1 / (2 * (m : ℝ) + 1)) * u ^ (2 * m + 1) ≤
          ((sHi + ceilDiv tHi d : Nat) : ℝ) / (scaleS : ℝ) := by
        rw [Finset.sum_range_succ]; push_cast; rw [add_div]; exact add_le_add hsHi htermHi
      exact ih (j + 1) ((tLo * (a * a)) / (b * b)) (ceilDiv (tHi * (a * a)) (b * b))
        (sLo + tLo / d) (sHi + ceilDiv tHi d) htLo' htHi' hsLo' hsHi' (by omega)

lemma log14Lo_sound {num den : Nat} (hden : 0 < den) (hlo : den ≤ num) (hhi : num ≤ 2 * den) :
    ((log14Lo num den : Nat) : ℝ) / (scaleS : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  set a := num - den
  set b := num + den
  have hb_pos : 0 < b := by omega
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have h1 : (((2 * scaleS * a) / b : Nat) : ℝ) / (scaleS : ℝ) ≤
      2 * ((a : ℝ) / (b : ℝ)) ^ 1 := by
    have := floorDiv_le_real (a := 2 * scaleS * a) hb_pos
    calc (((2 * scaleS * a) / b : Nat) : ℝ) / (scaleS : ℝ)
        ≤ (((2 * scaleS * a : Nat) : ℝ) / (b : ℝ)) / (scaleS : ℝ) := div_le_div_of_nonneg_right this hS.le
      _ = 2 * ((a : ℝ) / (b : ℝ)) ^ 1 := by push_cast; field_simp [hS.ne']
  have h2 : 2 * ((a : ℝ) / (b : ℝ)) ^ 1 ≤
      ((ceilDiv (2 * scaleS * a) b : Nat) : ℝ) / (scaleS : ℝ) := by
    have := real_le_ceilDiv' (a := 2 * scaleS * a) hb_pos
    calc 2 * ((a : ℝ) / (b : ℝ)) ^ 1
        = (((2 * scaleS * a : Nat) : ℝ) / (b : ℝ)) / (scaleS : ℝ) := by push_cast; field_simp [hS.ne']
      _ ≤ ((ceilDiv (2 * scaleS * a) b : Nat) : ℝ) / (scaleS : ℝ) := div_le_div_of_nonneg_right this hS.le
  exact (log14Aux_sound hden hlo hhi 14 0 _ _ 0 0 h1 h2 (by simp) (by simp) rfl).1

lemma log14Hi_sound {num den : Nat} (hden : 0 < den) (hlo : den ≤ num) (hhi : num ≤ 2 * den) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ ((log14Hi num den : Nat) : ℝ) / (scaleS : ℝ) := by
  set a := num - den
  set b := num + den
  have hb_pos : 0 < b := by omega
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have h1 : (((2 * scaleS * a) / b : Nat) : ℝ) / (scaleS : ℝ) ≤
      2 * ((a : ℝ) / (b : ℝ)) ^ 1 := by
    have := floorDiv_le_real (a := 2 * scaleS * a) hb_pos
    calc (((2 * scaleS * a) / b : Nat) : ℝ) / (scaleS : ℝ)
        ≤ (((2 * scaleS * a : Nat) : ℝ) / (b : ℝ)) / (scaleS : ℝ) := div_le_div_of_nonneg_right this hS.le
      _ = 2 * ((a : ℝ) / (b : ℝ)) ^ 1 := by push_cast; field_simp [hS.ne']
  have h2 : 2 * ((a : ℝ) / (b : ℝ)) ^ 1 ≤
      ((ceilDiv (2 * scaleS * a) b : Nat) : ℝ) / (scaleS : ℝ) := by
    have := real_le_ceilDiv' (a := 2 * scaleS * a) hb_pos
    calc 2 * ((a : ℝ) / (b : ℝ)) ^ 1
        = (((2 * scaleS * a : Nat) : ℝ) / (b : ℝ)) / (scaleS : ℝ) := by push_cast; field_simp [hS.ne']
      _ ≤ ((ceilDiv (2 * scaleS * a) b : Nat) : ℝ) / (scaleS : ℝ) := div_le_div_of_nonneg_right this hS.le
  exact (log14Aux_sound hden hlo hhi 14 0 _ _ 0 0 h1 h2 (by simp) (by simp) rfl).2

def logAnyAux : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, num, den =>
      if num ≤ 2 * den then (log14Lo num den, log14Hi num den)
      else
        let r := logAnyAux fuel num (2 * den)
        (log14Lo 2 1 + r.1, log14Hi 2 1 + r.2)

def logAnyLo (num den : Nat) : Nat := (logAnyAux 64 num den).1
def logAnyHi (num den : Nat) : Nat := (logAnyAux 64 num den).2

lemma logAnyAux_sound :
    ∀ (fuel num den : Nat), 0 < den → den ≤ num → num ≤ 2 ^ fuel * den →
      ((logAnyAux fuel num den).1 : ℝ) / (scaleS : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) ∧
      Real.log ((num : ℝ) / (den : ℝ)) ≤ ((logAnyAux fuel num den).2 : ℝ) / (scaleS : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
      intro num den hden hlo hhi
      have heq : num = den := by simp at hhi; omega
      rw [heq]
      have hne : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
      simp [logAnyAux, div_self hne]
  | succ k ih =>
      intro num den hden hlo hhi
      by_cases h2 : num ≤ 2 * den
      · simp only [logAnyAux, h2, ite_true]
        exact ⟨log14Lo_sound hden hlo h2, log14Hi_sound hden hlo h2⟩
      · have hgt : 2 * den < num := lt_of_not_ge h2
        have hsub := ih num (2 * den) (by omega) hgt.le (by rw [pow_succ'] at hhi; linarith)
        have h21_lo := log14Lo_sound (num := 2) (den := 1) (by omega) (by omega) (by omega)
        have h21_hi := log14Hi_sound (num := 2) (den := 1) (by omega) (by omega) (by omega)
        have hlog : Real.log ((num : ℝ) / (den : ℝ)) =
            Real.log ((2 : ℝ) / 1) + Real.log ((num : ℝ) / ((2 * den : Nat) : ℝ)) := by
          have hn : (0 : ℝ) < (num : ℝ) := by exact_mod_cast lt_of_lt_of_le hden hlo
          have hd : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
          rw [← Real.log_mul (by positivity) (by positivity)]
          congr 1; push_cast; field_simp
        simp only [logAnyAux, h2, ite_false]
        rw [hlog, Nat.cast_add, Nat.cast_add, add_div, add_div]
        exact ⟨add_le_add h21_lo hsub.1, add_le_add h21_hi hsub.2⟩

def expLeAuxGo (num yDen : Nat) : Nat → Nat → Nat → Nat
  | 0, _, s => s + ceilDiv scaleS 167215104
  | rem + 1, t, s =>
      let j := 7 - rem
      let t' := ceilDiv (t * num) ((j + 1) * yDen)
      expLeAuxGo num yDen rem t' (s + t')

def expLeAux (num den : Nat) : Nat :=
  expLeAuxGo num (32 * den) 8 scaleS scaleS

def expLe (num den : Nat) : Nat :=
  let r0 := expLeAux num den
  let r1 := ceilDiv (r0 * r0) scaleS
  let r2 := ceilDiv (r1 * r1) scaleS
  let r3 := ceilDiv (r2 * r2) scaleS
  let r4 := ceilDiv (r3 * r3) scaleS
  ceilDiv (r4 * r4) scaleS

private lemma expLeAuxGo_sound (num den : Nat) (hden : 0 < den) (hle : num ≤ 16 * den) :
    ∀ (rem : Nat) (t s : Nat), rem ≤ 8 →
      ((num : ℝ) / (32 * (den : ℝ))) ^ (8 - rem) / ((8 - rem).factorial : ℝ) ≤ (t : ℝ) / (scaleS : ℝ) →
      ∑ m ∈ Finset.range (8 - rem + 1),
          ((num : ℝ) / (32 * (den : ℝ))) ^ m / (m.factorial : ℝ) ≤ (s : ℝ) / (scaleS : ℝ) →
      Real.exp ((num : ℝ) / (32 * (den : ℝ))) ≤
        (expLeAuxGo num (32 * den) rem t s : ℝ) / (scaleS : ℝ) := by
  intro rem
  induction rem with
  | zero =>
      intro t s _ _ hs
      dsimp [expLeAuxGo]
      set y : ℝ := (num : ℝ) / (32 * (den : ℝ))
      have hy0 : 0 ≤ y := by positivity
      have hy_half : y ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (by omega : num * 2 ≤ 1 * (32 * den))
      have hy1 : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
      have hy9 : |y| ^ 9 ≤ (1 / 2 : ℝ) ^ 9 := by
        rw [abs_of_nonneg hy0]
        exact pow_le_pow_left₀ hy0 hy_half 9
      have hb := Real.exp_bound hy1 (n := 9) (by omega)
      have hexp_le : Real.exp y ≤ (∑ m ∈ Finset.range 9, y ^ m / (m.factorial : ℝ)) +
          (1 : ℝ) / 167215104 := by
        have h1 : Real.exp y - ∑ m ∈ Finset.range 9, y ^ m / (m.factorial : ℝ) ≤
            |y| ^ 9 * ((10 : ℝ) / (362880 * 9 : ℝ)) := by
          have := (abs_le.mp hb).2
          simpa [Nat.factorial] using this
        have h2 : |y| ^ 9 * ((10 : ℝ) / (362880 * 9 : ℝ)) ≤ (1 : ℝ) / 167215104 := by
          calc |y| ^ 9 * ((10 : ℝ) / (362880 * 9 : ℝ))
              ≤ (1 / 2 : ℝ) ^ 9 * ((10 : ℝ) / (362880 * 9 : ℝ)) := by gcongr
            _ = (1 : ℝ) / 167215104 := by norm_num
        linarith
      have hceil : (1 : ℝ) / 167215104 ≤ ((ceilDiv scaleS 167215104 : Nat) : ℝ) / (scaleS : ℝ) := by
        have hc := real_le_ceilDiv' (a := scaleS) (b := 167215104) (by omega)
        have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
        calc (1 : ℝ) / 167215104 = ((scaleS : ℝ) / 167215104) / (scaleS : ℝ) := by
              field_simp [hS.ne']
          _ ≤ ((ceilDiv scaleS 167215104 : Nat) : ℝ) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right hc hS.le
      push_cast
      rw [add_div]
      exact hexp_le.trans (add_le_add hs hceil)
  | succ rem ih =>
      intro t s hrem ht hs
      set j := 8 - (rem + 1)
      have hj_def : j = 7 - rem := by omega
      have hj_eq : j + 1 = 8 - rem := by omega
      have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
      set t' := ceilDiv (t * num) ((j + 1) * (32 * den))
      have hden' : 0 < (j + 1) * (32 * den) := by positivity
      have ht'_le : ((num : ℝ) / (32 * (den : ℝ))) ^ (j + 1) / ((j + 1).factorial : ℝ) ≤
          (t' : ℝ) / (scaleS : ℝ) := by
        have hc := real_le_ceilDiv' (a := t * num) hden'
        have h1 : (((t * num : Nat) : ℝ) / (((j + 1) * (32 * den) : Nat) : ℝ)) / (scaleS : ℝ) =
            ((t : ℝ) / (scaleS : ℝ)) * ((num : ℝ) / (32 * (den : ℝ))) / ((j : ℝ) + 1) := by
          push_cast; field_simp [hS.ne']
        have h2 : (((num : ℝ) / (32 * (den : ℝ))) ^ j / (j.factorial : ℝ)) *
              ((num : ℝ) / (32 * (den : ℝ))) / ((j : ℝ) + 1) ≤
            ((t : ℝ) / (scaleS : ℝ)) * ((num : ℝ) / (32 * (den : ℝ))) / ((j : ℝ) + 1) := by
          gcongr
        have h3 : (((num : ℝ) / (32 * (den : ℝ))) ^ j / (j.factorial : ℝ)) *
              ((num : ℝ) / (32 * (den : ℝ))) / ((j : ℝ) + 1) =
            ((num : ℝ) / (32 * (den : ℝ))) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, pow_succ]
          push_cast
          rw [div_mul_eq_mul_div, div_div, mul_comm (j.factorial : ℝ) ((j : ℝ) + 1)]
        exact (h3 ▸ h2).trans (h1 ▸ div_le_div_of_nonneg_right hc hS.le)
      have hs'_le : ∑ m ∈ Finset.range (j + 1 + 1),
            ((num : ℝ) / (32 * (den : ℝ))) ^ m / (m.factorial : ℝ) ≤
          ((s + t' : Nat) : ℝ) / (scaleS : ℝ) := by
        rw [Finset.sum_range_succ]; push_cast; rw [add_div]; exact add_le_add hs ht'_le
      dsimp [expLeAuxGo]
      rw [← hj_def]
      exact ih t' (s + t') (by omega)
        (by simpa [← hj_eq] using ht'_le) (by simpa [← hj_eq] using hs'_le)

lemma expLe_sound {num den : Nat} (hden : 0 < den) (hle : num ≤ 16 * den) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ ((expLe num den : Nat) : ℝ) / (scaleS : ℝ) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have h0 : Real.exp ((num : ℝ) / (32 * (den : ℝ))) ≤ (expLeAux num den : ℝ) / (scaleS : ℝ) := by
    unfold expLeAux
    exact expLeAuxGo_sound num den hden hle 8 scaleS scaleS (le_refl 8)
      (by simp [div_self hS.ne']) (by simp [div_self hS.ne'])
  have hstep : ∀ (r : Nat) (y : ℝ), 0 ≤ y → y ≤ (r : ℝ) / (scaleS : ℝ) →
      y ^ 2 ≤ ((ceilDiv (r * r) scaleS : Nat) : ℝ) / (scaleS : ℝ) := by
    intro r y hy0 hyr
    have h1 := real_le_ceilDiv' (a := r * r) (b := scaleS) (by unfold scaleS; omega)
    have h2 : ((r : ℝ) / (scaleS : ℝ)) ^ 2 = (((r * r : Nat) : ℝ) / (scaleS : ℝ)) / (scaleS : ℝ) := by
      push_cast; ring
    have h3 : y ^ 2 ≤ ((r : ℝ) / (scaleS : ℝ)) ^ 2 := pow_le_pow_left₀ hy0 hyr 2
    exact h3.trans (h2 ▸ div_le_div_of_nonneg_right h1 hS.le)
  set r0 := expLeAux num den
  set r1 := ceilDiv (r0 * r0) scaleS
  set r2 := ceilDiv (r1 * r1) scaleS
  set r3 := ceilDiv (r2 * r2) scaleS
  set r4 := ceilDiv (r3 * r3) scaleS
  have h1 := hstep r0 _ (Real.exp_pos _).le h0
  have h2 := hstep r1 _ (by positivity) h1
  have h3 := hstep r2 _ (by positivity) h2
  have h4 := hstep r3 _ (by positivity) h3
  have h5 := hstep r4 _ (by positivity) h4
  have hexp32 : ((((Real.exp ((num : ℝ) / (32 * (den : ℝ))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 =
      Real.exp ((num : ℝ) / (den : ℝ)) := by
    have hp : ((((Real.exp ((num : ℝ) / (32 * (den : ℝ))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 =
        Real.exp ((num : ℝ) / (32 * (den : ℝ))) ^ (32 : Nat) := by ring
    rw [hp, ← Real.exp_nat_mul]; congr 1
    have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
    push_cast; field_simp [hden_ne]
  exact hexp32 ▸ h5

lemma expNegLb_sound {num den : Nat} (hden : 0 < den) (hle : num ≤ 16 * den) :
    ((scaleS * scaleS / expLe num den : Nat) : ℝ) / (scaleS : ℝ) ≤ Real.exp (-((num : ℝ) / (den : ℝ))) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hE := expLe_sound hden hle
  have hE_pos : 0 < expLe num den := by
    have hr : (0 : ℝ) < (expLe num den : ℝ) / (scaleS : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hE
    exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right hS).mp hr)
  have hE_real_pos : (0 : ℝ) < (expLe num den : ℝ) := by exact_mod_cast hE_pos
  have hinv : (scaleS : ℝ) / (expLe num den : ℝ) ≤ Real.exp (-((num : ℝ) / (den : ℝ))) := by
    rw [Real.exp_neg, ← one_div]
    have h1 := one_div_le_one_div_of_le (Real.exp_pos _) hE
    rwa [one_div_div] at h1
  have hf := floorDiv_le_real (a := scaleS * scaleS) hE_pos
  have hdiv : (((scaleS * scaleS : Nat) : ℝ) / (expLe num den : ℝ)) / (scaleS : ℝ) =
      (scaleS : ℝ) / (expLe num den : ℝ) := by
    push_cast; field_simp [hS.ne', hE_real_pos.ne']
  exact (div_le_div_of_nonneg_right hf hS.le).trans (hdiv ▸ hinv)

private noncomputable def gammaSeqD (n : Nat) : ℝ :=
  (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)

private lemma log_one_add_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx14 : x ≤ 1 / 4) :
    0 ≤ Real.log ((1 + x) / (1 - x)) - 2 * x ∧
    Real.log ((1 + x) / (1 - x)) - 2 * x ≤ x ^ 3 := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * t
  have hderiv : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx0] at ht
    have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    have hpos : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1pt h1mt
    have hd1 : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h1mt
    have hdlog := hd1.log hpos
    have hdsub := hdlog.sub ((hasDerivAt_id t).const_mul 2)
    refine hdsub.congr_deriv ?_
    have hdiff : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [h1pt, h1mt, hdiff]
    ring
  have hcont : ContinuousOn (fun t : ℝ => 2 * t ^ 2 / (1 - t ^ 2)) (Set.uIcc 0 x) := by
    refine (continuousOn_const.mul (continuousOn_pow 2)).div
      (continuousOn_const.sub (continuousOn_pow 2)) ?_
    intro t ht
    rw [Set.uIcc_of_le hx0] at ht
    have h2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2, hx14]
    exact ne_of_gt (sub_pos.mpr h2)
  have hint := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hint
  change 0 ≤ g x ∧ g x ≤ x ^ 3
  rw [← hint]
  constructor
  · refine intervalIntegral.integral_nonneg hx0 fun t ht => ?_
    have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hx14]
    exact div_nonneg (by positivity) hden.le
  · have hup : ∀ t ∈ Set.Icc 0 x, 2 * t ^ 2 / (1 - t ^ 2) ≤ 3 * t ^ 2 := by
      intro t ht
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hx14]
      have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith [ht.1, ht.2, hx14]
      have hsq0 : 0 ≤ t ^ 2 := sq_nonneg t
      rw [div_le_iff₀ hden]
      nlinarith
    have hi3 : ∫ t in (0 : ℝ)..x, 3 * t ^ 2 = x ^ 3 := by
      have hd : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        intro t _; simpa using hasDerivAt_pow 3 t
      rw [integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 x)]
      simp
    rw [← hi3]
    exact intervalIntegral.integral_mono_on hx0 hcont.intervalIntegrable
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 x) hup

private lemma gammaSeqD_step {n : Nat} (hn : 1 ≤ n) :
    gammaSeqD (n + 1) ≤ gammaSeqD n ∧
    gammaSeqD n - 1 / (16 * (n : ℝ) ^ 2) ≤ gammaSeqD (n + 1) - 1 / (16 * ((n + 1 : Nat) : ℝ) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  set x : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hx0 : 0 ≤ x := by positivity
  have hx14 : x ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ⟨hx_lo, hx_hi⟩ := log_one_add_sub_bounds hx0 hx14
  have hdiff_eq : gammaSeqD n - gammaSeqD (n + 1) = Real.log ((1 + x) / (1 - x)) - 2 * x := by
    dsimp [gammaSeqD]
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv]
    push_cast
    have h1px : (1 + x) / (1 - x) = ((n : ℝ) + 1 + 1 / 2) / ((n : ℝ) + 1 / 2) := by
      rw [div_eq_div_iff (by linarith [hx14]) (by positivity)]
      dsimp [x]; field_simp [hn1_pos.ne']; ring
    have h2x : 2 * x = ((n : ℝ) + 1)⁻¹ := by
      dsimp [x]; field_simp [hn1_pos.ne']
    rw [h1px, h2x, Real.log_div (by positivity) (by positivity)]
    ring
  constructor
  · linarith
  · have hcub : x ^ 3 ≤ 1 / (16 * (n : ℝ) ^ 2) - 1 / (16 * ((n + 1 : Nat) : ℝ) ^ 2) := by
      dsimp [x]
      push_cast
      rw [le_sub_iff_add_le, one_div_pow, mul_pow,
        div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma gammaSeqD_enclosure {n : Nat} (hn : 1 ≤ n) :
    gammaSeqD n - 1 / (16 * (n : ℝ) ^ 2) ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ gammaSeqD n := by
  have htend : Filter.Tendsto gammaSeqD Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have h1 := Real.tendsto_harmonic_sub_log
    have h2 := (Real.tendsto_log_comp_add_sub_log (1 / 2 : ℝ)).comp tendsto_natCast_atTop_atTop
    have hsub := h1.sub h2
    simp only [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    dsimp [gammaSeqD]
    ring
  have htend_lo : Filter.Tendsto (fun m : Nat => gammaSeqD m - 1 / (16 * (m : ℝ) ^ 2))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have hz : Filter.Tendsto (fun m : Nat => (1 : ℝ) / (16 * (m : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have hsq : Filter.Tendsto (fun m : Nat => (m : ℝ) ^ 2) Filter.atTop Filter.atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      exact (Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 16) hsq).congr
        (fun m => mul_comm _ _)
    simpa using htend.sub hz
  have hanti : ∀ m, n ≤ m → gammaSeqD m ≤ gammaSeqD n := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
        rcases eq_or_lt_of_le hm with rfl | hlt
        · exact le_rfl
        · exact (gammaSeqD_step (by omega : 1 ≤ k)).1.trans (ih (Nat.lt_succ_iff.mp hlt))
  have hmono : ∀ m, n ≤ m → gammaSeqD n - 1 / (16 * (n : ℝ) ^ 2) ≤
      gammaSeqD m - 1 / (16 * (m : ℝ) ^ 2) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
        rcases eq_or_lt_of_le hm with rfl | hlt
        · exact le_rfl
        · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (gammaSeqD_step (by omega : 1 ≤ k)).2
  constructor
  · exact ge_of_tendsto htend_lo (Filter.eventually_atTop.mpr ⟨n, hmono⟩)
  · exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n, hanti⟩)

def harmBinLo : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | _, a, 1 => scaleS / (a + 1)
  | 0, _, _ => 0
  | fuel + 1, a, len =>
      let h := len / 2
      harmBinLo fuel a h + harmBinLo fuel (a + h) (len - h)

def harmBinHi : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | _, a, 1 => ceilDiv scaleS (a + 1)
  | 0, _, _ => 0
  | fuel + 1, a, len =>
      let h := len / 2
      harmBinHi fuel a h + harmBinHi fuel (a + h) (len - h)

private lemma harmonic_eq_sum (n : Nat) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv]
      push_cast
      rw [one_div, ih]

private lemma harmBinLo_sound :
    ∀ (fuel a len : Nat), len ≤ 2 ^ fuel →
      ((harmBinLo fuel a len : Nat) : ℝ) / (scaleS : ℝ) ≤
        ∑ k ∈ Finset.range len, (1 : ℝ) / ((a : ℝ) + (k : ℝ) + 1) := by
  intro fuel
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  induction fuel with
  | zero =>
      intro a len hlen
      have h1 : len = 0 ∨ len = 1 := by simp at hlen; omega
      rcases h1 with rfl | rfl
      · simp [harmBinLo]
      · simp only [harmBinLo, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]
        have hf := floorDiv_le_real (a := scaleS) (b := a + 1) (by omega)
        calc ((scaleS / (a + 1) : Nat) : ℝ) / (scaleS : ℝ)
            ≤ ((scaleS : ℝ) / ((a + 1 : Nat) : ℝ)) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right hf hS.le
          _ = 1 / ((a : ℝ) + 1) := by push_cast; field_simp [hS.ne']
  | succ f ih =>
      intro a len hlen
      rcases le_or_gt len 1 with hle1 | hgt1
      · rcases Nat.eq_zero_or_pos len with rfl | hpos
        · simp [harmBinLo]
        · have heq : len = 1 := by omega
          subst heq
          simp only [harmBinLo, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]
          have hf := floorDiv_le_real (a := scaleS) (b := a + 1) (by omega)
          calc ((scaleS / (a + 1) : Nat) : ℝ) / (scaleS : ℝ)
              ≤ ((scaleS : ℝ) / ((a + 1 : Nat) : ℝ)) / (scaleS : ℝ) :=
                div_le_div_of_nonneg_right hf hS.le
            _ = 1 / ((a : ℝ) + 1) := by push_cast; field_simp [hS.ne']
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ len)
        have hsum_add : ∑ x ∈ Finset.range (k + 2), (1 : ℝ) / ((a : ℝ) + (x : ℝ) + 1) =
            (∑ x ∈ Finset.range ((k + 2) / 2), (1 : ℝ) / ((a : ℝ) + (x : ℝ) + 1)) +
              ∑ x ∈ Finset.range ((k + 2) - (k + 2) / 2), (1 : ℝ) / (((a + (k + 2) / 2 : Nat) : ℝ) + (x : ℝ) + 1) := by
          have hadd : (k + 2) / 2 + ((k + 2) - (k + 2) / 2) = k + 2 := Nat.add_sub_cancel' (Nat.div_le_self _ 2)
          conv_lhs => rw [← hadd, Finset.sum_range_add]
          congr 1; refine Finset.sum_congr rfl fun x _ => ?_
          push_cast; ring_nf
        have hlen1 : (k + 2) / 2 ≤ 2 ^ f := by rw [pow_succ] at hlen; omega
        have hlen2 : (k + 2) - (k + 2) / 2 ≤ 2 ^ f := by rw [pow_succ] at hlen; omega
        have hL := ih a ((k + 2) / 2) hlen1
        have hR := ih (a + (k + 2) / 2) ((k + 2) - (k + 2) / 2) hlen2
        simp only [harmBinLo]
        push_cast
        rw [add_div, hsum_add]
        exact add_le_add hL hR

private lemma harmBinHi_sound :
    ∀ (fuel a len : Nat), len ≤ 2 ^ fuel →
      ∑ k ∈ Finset.range len, (1 : ℝ) / ((a : ℝ) + (k : ℝ) + 1) ≤
        ((harmBinHi fuel a len : Nat) : ℝ) / (scaleS : ℝ) := by
  intro fuel
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  induction fuel with
  | zero =>
      intro a len hlen
      have h1 : len = 0 ∨ len = 1 := by simp at hlen; omega
      rcases h1 with rfl | rfl
      · simp [harmBinHi]
      · simp only [harmBinHi, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]
        have hc := real_le_ceilDiv' (a := scaleS) (b := a + 1) (by omega)
        calc 1 / ((a : ℝ) + 1)
            = ((scaleS : ℝ) / ((a + 1 : Nat) : ℝ)) / (scaleS : ℝ) := by push_cast; field_simp [hS.ne']
          _ ≤ ((ceilDiv scaleS (a + 1) : Nat) : ℝ) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right hc hS.le
  | succ f ih =>
      intro a len hlen
      rcases le_or_gt len 1 with hle1 | hgt1
      · rcases Nat.eq_zero_or_pos len with rfl | hpos
        · simp [harmBinHi]
        · have heq : len = 1 := by omega
          subst heq
          simp only [harmBinHi, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]
          have hc := real_le_ceilDiv' (a := scaleS) (b := a + 1) (by omega)
          calc 1 / ((a : ℝ) + 1)
              = ((scaleS : ℝ) / ((a + 1 : Nat) : ℝ)) / (scaleS : ℝ) := by push_cast; field_simp [hS.ne']
            _ ≤ ((ceilDiv scaleS (a + 1) : Nat) : ℝ) / (scaleS : ℝ) :=
                div_le_div_of_nonneg_right hc hS.le
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ len)
        have hsum_add : ∑ x ∈ Finset.range (k + 2), (1 : ℝ) / ((a : ℝ) + (x : ℝ) + 1) =
            (∑ x ∈ Finset.range ((k + 2) / 2), (1 : ℝ) / ((a : ℝ) + (x : ℝ) + 1)) +
              ∑ x ∈ Finset.range ((k + 2) - (k + 2) / 2), (1 : ℝ) / (((a + (k + 2) / 2 : Nat) : ℝ) + (x : ℝ) + 1) := by
          have hadd : (k + 2) / 2 + ((k + 2) - (k + 2) / 2) = k + 2 := Nat.add_sub_cancel' (Nat.div_le_self _ 2)
          conv_lhs => rw [← hadd, Finset.sum_range_add]
          congr 1; refine Finset.sum_congr rfl fun x _ => ?_
          push_cast; ring_nf
        have hlen1 : (k + 2) / 2 ≤ 2 ^ f := by rw [pow_succ] at hlen; omega
        have hlen2 : (k + 2) - (k + 2) / 2 ≤ 2 ^ f := by rw [pow_succ] at hlen; omega
        have hL := ih a ((k + 2) / 2) hlen1
        have hR := ih (a + (k + 2) / 2) ((k + 2) - (k + 2) / 2) hlen2
        simp only [harmBinHi]
        push_cast
        rw [add_div, hsum_add]
        exact add_le_add hL hR

def gammaLoNat : Nat :=
  harmBinLo 12 0 1000 - logAnyHi 2001 2 - ceilDiv scaleS 16000000
def gammaHiNat : Nat :=
  harmBinHi 12 0 1000 - logAnyLo 2001 2

set_option maxRecDepth 200000 in
theorem gammaLoNat_check : 577214500000 ≤ gammaLoNat := by decide
set_option maxRecDepth 200000 in
theorem gammaHiNat_check : gammaHiNat ≤ 577216800000 := by decide

private lemma nat_sub_sub_le_of_pos (a b c : Nat) (h : 0 < a - b - c) :
    ((a - b - c : Nat) : ℝ) ≤ (a : ℝ) - b - c := by
  exact_mod_cast (by omega : ((a - b - c : Nat) : ℤ) ≤ (a : ℤ) - b - c)

private lemma sub_le_nat_sub_real (a b : Nat) :
    (a : ℝ) - b ≤ ((a - b : Nat) : ℝ) := by
  exact_mod_cast (by omega : (a : ℤ) - b ≤ ((a - b : Nat) : ℤ))

theorem gammaEM_bounds :
    (5772145 / 10000000 : ℝ) ≤ gammaEM ∧ gammaEM ≤ (5772168 / 10000000 : ℝ) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hhl : ((harmBinLo 12 0 1000 : Nat) : ℝ) / (scaleS : ℝ) ≤ (harmonic 1000 : ℝ) := by
    rw [harmonic_eq_sum]
    simpa using harmBinLo_sound 12 0 1000 (by norm_num)
  have hhh : (harmonic 1000 : ℝ) ≤ ((harmBinHi 12 0 1000 : Nat) : ℝ) / (scaleS : ℝ) := by
    rw [harmonic_eq_sum]
    simpa using harmBinHi_sound 12 0 1000 (by norm_num)
  obtain ⟨hll, hlh⟩ := logAnyAux_sound 64 2001 2 (by omega) (by omega) (by norm_num)
  obtain ⟨hgl, hgh⟩ := gammaSeqD_enclosure (n := 1000) (by omega)
  have henc := gammaLoNat_check
  have hhenc := gammaHiNat_check
  have hsub_log : ((2001 : Nat) : ℝ) / ((2 : Nat) : ℝ) = (1000 : ℝ) + 1 / 2 := by norm_num
  have hc16 : (1 : ℝ) / (16 * (1000 : ℝ) ^ 2) ≤
      ((ceilDiv scaleS 16000000 : Nat) : ℝ) / (scaleS : ℝ) := by
    have hc := real_le_ceilDiv' (a := scaleS) (b := 16000000) (by omega)
    calc (1 : ℝ) / (16 * (1000 : ℝ) ^ 2) = ((scaleS : ℝ) / 16000000) / (scaleS : ℝ) := by
          field_simp [hS.ne']; ring
      _ ≤ ((ceilDiv scaleS 16000000 : Nat) : ℝ) / (scaleS : ℝ) := div_le_div_of_nonneg_right hc hS.le
  have hhl' : ((harmBinLo 12 0 1000 : Nat) : ℝ) / (scaleS : ℝ) ≤ (harmonic 1000 : ℝ) := hhl
  have hhh' : (harmonic 1000 : ℝ) ≤ ((harmBinHi 12 0 1000 : Nat) : ℝ) / (scaleS : ℝ) := hhh
  dsimp [gammaSeqD] at hgl hgh
  rw [← hsub_log] at hgl hgh
  constructor
  · have hpos : 0 < harmBinLo 12 0 1000 - logAnyHi 2001 2 - ceilDiv scaleS 16000000 :=
      lt_of_lt_of_le (by norm_num) henc
    have h1 : (577214500000 : ℝ) / (scaleS : ℝ) ≤ (gammaLoNat : ℝ) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast henc) hS.le
    have h2 : (gammaLoNat : ℝ) / (scaleS : ℝ) ≤
        ((harmBinLo 12 0 1000 : ℝ) - (logAnyHi 2001 2 : ℝ) - (ceilDiv scaleS 16000000 : ℝ)) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (nat_sub_sub_le_of_pos _ _ _ hpos) hS.le
    have hnorm : (577214500000 : ℝ) / (scaleS : ℝ) = 5772145 / 10000000 := by
      unfold scaleS; norm_num
    have hlh' : Real.log ((2001 : Nat) / (2 : Nat)) ≤ ((logAnyHi 2001 2 : Nat) : ℝ) / (scaleS : ℝ) := hlh
    have hdiv : ((harmBinLo 12 0 1000 : ℝ) - (logAnyHi 2001 2 : ℝ) - (ceilDiv scaleS 16000000 : ℝ)) / (scaleS : ℝ) =
        (harmBinLo 12 0 1000 : ℝ) / (scaleS : ℝ) - (logAnyHi 2001 2 : ℝ) / (scaleS : ℝ) -
          (ceilDiv scaleS 16000000 : ℝ) / (scaleS : ℝ) := by ring
    unfold gammaEM
    linarith [h1, h2, hdiv, hhl', hlh', hc16, hgl, hnorm]
  · have h1 : (gammaHiNat : ℝ) / (scaleS : ℝ) ≤ (577216800000 : ℝ) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhenc) hS.le
    have h2 : ((harmBinHi 12 0 1000 : ℝ) - (logAnyLo 2001 2 : ℝ)) / (scaleS : ℝ) ≤
        (gammaHiNat : ℝ) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (sub_le_nat_sub_real _ _) hS.le
    have hnorm : (577216800000 : ℝ) / (scaleS : ℝ) = 5772168 / 10000000 := by
      unfold scaleS; norm_num
    have hll' : ((logAnyLo 2001 2 : Nat) : ℝ) / (scaleS : ℝ) ≤ Real.log ((2001 : Nat) / (2 : Nat)) := hll
    have hdiv : ((harmBinHi 12 0 1000 : ℝ) - (logAnyLo 2001 2 : ℝ)) / (scaleS : ℝ) =
        (harmBinHi 12 0 1000 : ℝ) / (scaleS : ℝ) - (logAnyLo 2001 2 : ℝ) / (scaleS : ℝ) := by ring
    unfold gammaEM
    linarith [h1, h2, hdiv, hhh', hll', hgh, hnorm]

theorem eGamma_check_lo : 1781070000000 ≤ expGe 5772145 10000000 := by decide
theorem eGamma_check_hi : expLe 5772168 10000000 ≤ 1781075000000 := by decide

theorem eGamma_bounds :
    (1781070 / 1000000 : ℝ) ≤ eGamma ∧ eGamma ≤ (1781075 / 1000000 : ℝ) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  obtain ⟨hg_lo, hg_hi⟩ := gammaEM_bounds
  constructor
  · have h0 := expGe_sound (num := 5772145) (den := 10000000) (by omega)
    have h1 : (1781070000000 : ℝ) / (scaleS : ℝ) ≤ (expGe 5772145 10000000 : ℝ) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast eGamma_check_lo) hS.le
    have h2 : Real.exp (5772145 / 10000000 : ℝ) ≤ Real.exp gammaEM :=
      Real.exp_le_exp.mpr hg_lo
    have hnorm : (1781070000000 : ℝ) / (scaleS : ℝ) = 1781070 / 1000000 := by
      unfold scaleS; norm_num
    unfold eGamma
    push_cast at h0
    linarith
  · have h0 := expLe_sound (num := 5772168) (den := 10000000) (by omega) (by omega)
    have h1 : (expLe 5772168 10000000 : ℝ) / (scaleS : ℝ) ≤ (1781075000000 : ℝ) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast eGamma_check_hi) hS.le
    have h2 : Real.exp gammaEM ≤ Real.exp (5772168 / 10000000 : ℝ) :=
      Real.exp_le_exp.mpr hg_hi
    have hnorm : (1781075000000 : ℝ) / (scaleS : ℝ) = 1781075 / 1000000 := by
      unfold scaleS; norm_num
    unfold eGamma
    push_cast at h0
    linarith

theorem cBuchstab_bounds :
    (3562140 / 1000000 : ℝ) ≤ cBuchstab ∧ cBuchstab ≤ (3562150 / 1000000 : ℝ) := by
  obtain ⟨hl, hh⟩ := eGamma_bounds
  unfold cBuchstab
  constructor <;> linarith

theorem eNegGamma_bounds :
    (561458 / 1000000 : ℝ) ≤ eNegGamma ∧ eNegGamma ≤ (561461 / 1000000 : ℝ) := by
  obtain ⟨hl, hh⟩ := eGamma_bounds
  have he_eq : eNegGamma = (eGamma)⁻¹ := by unfold eNegGamma eGamma; rw [Real.exp_neg]
  rw [he_eq]
  constructor
  · have h1 := inv_anti₀ (by unfold eGamma; positivity : (0 : ℝ) < eGamma) hh
    linarith [h1, (by norm_num : (561458 / 1000000 : ℝ) ≤ (1781075 / 1000000 : ℝ)⁻¹)]
  · have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1781070 / 1000000) hl
    linarith [h1, (by norm_num : (1781070 / 1000000 : ℝ)⁻¹ ≤ (561461 / 1000000 : ℝ))]

theorem twoENegGamma_bounds :
    (1122916 / 1000000 : ℝ) ≤ twoENegGamma ∧ twoENegGamma ≤ (1122922 / 1000000 : ℝ) := by
  obtain ⟨hl, hh⟩ := eNegGamma_bounds
  unfold twoENegGamma
  constructor <;> linarith

end OnePlusA.Numerics
