import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBox

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from modules below under
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach

Subpower bounds for the switched prime boxes.
Adapted from Goldbach-Proofs, Dyadic2kLitHighModulusGhClosure/Part005.lean
(HighModulus.FiniteReduction, Apache-2.0). Here we keep an arbitrary
logarithmic saving, since the boxes are narrower than a fixed dyadic interval.
-/
noncomputable section
namespace ChenBox
open Finset Filter Goldbach.Dyadic2k.HighModulus

/-- The ambient real scale. -/
def radius (k : ℕ) : ℝ := (2^k : ℕ)

def cutoff (k : ℕ) : ℕ := ⌊radius k ^ (49999/100000:ℝ)⌋₊
def level (k : ℕ) : ℕ := ⌊radius k ^ (565/1000:ℝ)⌋₊

def mods (T L : ℕ) : Finset ℕ := (oddInterval 0 T).filter fun r => Nat.Coprime L r

def budget (k A : ℕ) : ℝ := radius k / (Real.log (radius k))^A

theorem radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

theorem radius_one (k : ℕ) : 1 ≤ radius k := by
  unfold radius
  exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) : 1 ≤ (2:ℕ)^k)

theorem radius_top : Tendsto radius atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))

theorem log_radius_top : Tendsto (fun k => Real.log (radius k)) atTop atTop :=
  Real.tendsto_log_atTop.comp radius_top

theorem cutoff_le_level (k : ℕ) : cutoff k ≤ level k :=
  Nat.floor_mono <| Real.rpow_le_rpow_of_exponent_le (radius_one k) (by norm_num)

theorem level_le (k : ℕ) : level k ≤ 2^k := by
  have h := (Nat.floor_le (Real.rpow_nonneg (radius_pos k).le (565/1000:ℝ))).trans
    (Real.rpow_le_rpow_of_exponent_le (radius_one k) (show (565/1000:ℝ) ≤ 1 by norm_num))
  rw [Real.rpow_one] at h
  exact Nat.cast_le.mp h

theorem mem_mods {r T L : ℕ} :
    r ∈ mods T L ↔ ((0 < r ∧ r ≤ T) ∧ Odd r) ∧ Nat.Coprime L r := by
  simp only [mods, oddInterval, mem_filter, mem_Ioc]

theorem polylog {a C : ℝ} (ha : a < 1) (hC : 0 < C) (m A : ℕ) :
    ∀ᶠ k : ℕ in atTop, C * radius k ^ a * (Real.log (radius k))^m ≤ budget k A := by
  have he := (isLittleO_log_rpow_rpow_atTop ((m+A:ℕ):ℝ)
    (sub_pos.mpr ha)).bound (inv_pos.mpr hC)
  filter_upwards [radius_top.eventually he, radius_top.eventually_gt_atTop 1] with k h hk
  have hx := radius_pos k
  have hl := Real.log_pos hk
  have hh : Real.log (radius k) ^ (m+A) ≤ C⁻¹ * radius k ^ (1-a) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl.le _),
      abs_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_natCast,
      abs_of_nonneg (pow_nonneg hl.le _)] using h
  unfold budget
  rw [le_div_iff₀ (by positivity), mul_assoc (C * _), ← pow_add]
  calc
    _ ≤ C * radius k ^ a * (C⁻¹ * radius k ^ (1-a)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = C * C⁻¹ * (radius k ^ a * radius k ^ (1-a)) := by ring
    _ = _ := by rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one,
      mul_inv_cancel₀ hC.ne', one_mul]

theorem divisor_envelope (J : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k r : ℕ), 0 < r → r ≤ 2^k →
      (r.divisors.card : ℝ)^J ≤ C * radius k ^ η := by
  obtain ⟨B,hB'⟩ := exists_nat_gt ((J:ℝ)/η)
  have hB : 0 < B := by
    exact_mod_cast (div_nonneg (Nat.cast_nonneg J) hη.le).trans_lt hB'
  have hJ : 1 / (B:ℝ) * (J:ℝ) ≤ η := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity : 0 < (B:ℝ))).mpr
      (by simpa only [mul_comm] using ((div_lt_iff₀ hη).mp hB').le)
  refine ⟨((B:ℝ) ^ (2^B:ℕ))^J, by positivity, ?_⟩
  intro k r hr hr'
  have hh := radius_pos k
  have hrr : (r:ℝ) ≤ radius k := Nat.cast_le.mpr hr'
  calc
    _ ≤ ((B:ℝ) ^ (2^B:ℕ) * radius k ^ (1 / (B:ℝ))) ^ J := by
      gcongr
      exact (card_divisors_le_rpow B r hB hr.ne').trans (by gcongr)
    _ = ((B:ℝ) ^ (2^B:ℕ))^J * radius k ^ (1 / (B:ℝ) * (J:ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (radius k ^ (1 / (B:ℝ))), ← Real.rpow_mul hh.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (radius_one k) hJ) (by positivity)

theorem sum_mods_le {T L D : ℕ} {w : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hT : T ≤ D) (hw : ∀ r ∈ mods T L, |w r| ≤ C) :
    (∑ r ∈ mods T L, |w r| * (r.totient : ℝ)⁻¹) ≤ C * (1 + Real.log D)^2 := by
  have hs : mods T L ⊆ Ioc 0 D := fun r h => by
    have hr := (mem_mods.mp h).1.1
    exact mem_Ioc.mpr ⟨hr.1,hr.2.trans hT⟩
  calc
    _ ≤ ∑ r ∈ mods T L, C * (r.totient : ℝ)⁻¹ := sum_le_sum fun r hr =>
      mul_le_mul_of_nonneg_right (hw r hr) (by positivity)
    _ = C * (∑ r ∈ mods T L, (r.totient : ℝ)⁻¹) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
        (reciprocal_totient_sum_le D)) hC

theorem triple_budget :
    ∀ᶠ k : ℕ in atTop, budget k 21 + budget k 21 + budget k 21 ≤ budget k 20 := by
  filter_upwards [log_radius_top.eventually_ge_atTop 3] with k h
  have hl : 0 < Real.log (radius k) := by linarith
  have hx := radius_pos k
  unfold budget
  rw [show 21 = 20 + 1 by rfl, pow_succ]
  field_simp
  linarith

end ChenBox
end
