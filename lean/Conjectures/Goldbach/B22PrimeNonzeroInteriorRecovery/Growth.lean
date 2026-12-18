import Conjectures.Goldbach.B22PrimeNonzeroInteriorRecovery.Rows
namespace GBNZ
noncomputable section
open Finset Filter
open scoped Classical Topology

def V (n : ℕ) := (n:ℝ)^(1/1000:ℝ)
def Z (n : ℕ) := (n:ℝ)^(2/3:ℝ) / logBudget n ^ 262
def budget (n : ℕ) := 7 * Z n * logBudget n ^ 2
lemma zn (n : ℕ) : 0 ≤ Z n := by unfold Z; positivity
lemma bn (n : ℕ) : 0 ≤ budget n := by
  have := zn n
  unfold budget
  positivity

lemma logs_grow : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+2)) atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  exact tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => le_add_of_nonneg_right (by norm_num))
    tendsto_natCast_atTop_atTop

lemma V_bound : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Icc 1 n, T j ≤ V n := by
  obtain ⟨C,hc,h⟩ := card_divisors_le_rpow (by norm_num : (0:ℝ)<1/2000)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop C),eventually_ge_atTop (1:ℕ)] with n hC hn
  change C ≤ (n:ℝ)^(1/2000:ℝ) at hC
  intro j hj
  obtain ⟨hj,hjn⟩ := mem_Icc.mp hj
  refine (h j (by omega)).trans ?_
  unfold V
  rw [show (1/1000:ℝ) = 1/2000 + 1/2000 by norm_num,Real.rpow_add (by positivity)]
  gcongr

lemma log_bound : ∀ᶠ n : ℕ in atTop, logBudget n ^ 262 ≤ V n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  have he := (isLittleO_log_rpow_rpow_atTop (262:ℕ) (by norm_num : (0:ℝ)<1/2000)).def
    (by positivity : (0:ℝ) < (2^262)⁻¹)
  filter_upwards [ht.eventually he,logs_grow.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (2:ℕ)] with n h hl hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (n:ℝ) + 2 ≤ (n:ℝ)^2 := by nlinarith only [hn']
  rw [Real.rpow_natCast,Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at h
  calc
    logBudget n ^ 262 ≤ (2 * Real.log ((n:ℝ)+2))^262 :=
      pow_le_pow_left₀ (lp n).le (by unfold logBudget; linarith only [hl]) _
    _ ≤ ((n:ℝ)+2)^(1/2000:ℝ) := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_inv_cancel_left₀ (by positivity) _)
    _ ≤ ((n:ℝ)^2)^(1/2000:ℝ) := Real.rpow_le_rpow (by positivity) hh (by norm_num)
    _ = V n := by
      unfold V
      rw [← Real.rpow_natCast_mul (by positivity)]
      norm_num

lemma savings {n : ℕ} (hn : 1 ≤ n) (hl : logBudget n ^ 262 ≤ V n) :
    V n * ((n:ℝ)^(1/32:ℝ) * (n:ℝ)^(5/8:ℝ)) * V n ≤ Z n := by
  have h := lp n
  rw [Z, le_div_iff₀ (by positivity)]
  unfold V at *
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  simp only [← Real.rpow_add (by positivity : (0:ℝ) < n)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

lemma Z_le {n : ℕ} (hn : 1 ≤ n) : logCutoff n ≤ n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := lp n
  have h : (logCutoff n:ℝ) ≤ Z n := Nat.floor_le (by positivity)
  apply Nat.cast_le (α := ℝ) |>.mp
  refine h.trans ((div_le_self (by positivity) (one_le_pow₀ (lone n))).trans ?_)
  simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (2/3:ℝ) ≤ 1)

lemma scalar_bounds {n : ℕ} (hn : 1 ≤ n) (hl : logBudget n ^ 262 ≤ V n) :
    floorLow n ≤ logCutoff n ∧
    2 * (logCutoff n * logBudget n ^ 2 + V n * floorLow n * V n) +
      V n * ((2*(radius n:ℝ)+1)*floorLow n) * V n ≤ budget n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hv : 1 ≤ V n := Real.one_le_rpow hn' (by norm_num)
  have hr : 1 ≤ (n:ℝ)^(1/32:ℝ) := Real.one_le_rpow hn' (by norm_num)
  have hr' : (radius n:ℝ) ≤ (n:ℝ)^(1/32:ℝ) := Nat.floor_le (by positivity)
  have hf : (floorLow n:ℝ) ≤ (n:ℝ)^(5/8:ℝ) := Nat.floor_le (by positivity)
  have hs := savings hn hl
  have hv0 := zero_lt_one.trans_le hv
  have hc : V n * (floorLow n:ℝ) * V n ≤ Z n := by
    refine le_trans ?_ hs
    have hle := hf.trans (le_mul_of_one_le_left (by positivity) hr)
    gcongr
  have hz := zn n
  have hlog : Z n ≤ Z n * logBudget n ^ 2 := le_mul_of_one_le_right hz (one_le_pow₀ (lone n))
  have hc' : (logCutoff n:ℝ) ≤ Z n := Nat.floor_le hz
  have ha : V n * ((2*(radius n:ℝ)+1)*floorLow n) * V n ≤ 3 * Z n := by
    have he : 2*(radius n:ℝ)+1 ≤ 3*(n:ℝ)^(1/32:ℝ) := by linarith
    calc
      _ ≤ V n * ((3*(n:ℝ)^(1/32:ℝ))*(n:ℝ)^(5/8:ℝ)) * V n := by gcongr
      _ = 3 * (V n * ((n:ℝ)^(1/32:ℝ) * (n:ℝ)^(5/8:ℝ)) * V n) := by ring
      _ ≤ _ := by gcongr
  constructor
  · apply Nat.le_floor
    change (floorLow n:ℝ) ≤ Z n
    refine le_trans ?_ hc
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hv).trans
      (le_mul_of_one_le_right (by positivity) hv)
  · unfold budget
    linarith only [hlog, hc, ha, mul_le_mul_of_nonneg_right hc' (sq_nonneg (logBudget n))]

lemma scale_bound {n : ℕ} (hn : 1 ≤ n) :
    scale n * (n:ℝ)^(2/3:ℝ) ≤ 2048 * logBudget n ^ 3 := by
  have hl := lp n
  have hh := (qbounds hn).2.2
  unfold scale
  calc
    _ ≤ 2 * (1024 * (n:ℝ)^(1/3:ℝ) * logBudget n ^ 2) / n * logBudget n * (n:ℝ)^(2/3:ℝ) := by
      gcongr
    _ = 2048 * logBudget n ^ 3 := by
      have he : (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ) = (n:ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        norm_num
      field_simp
      nlinarith only [he]

lemma final_budget {n : ℕ} (hn : 1 ≤ n) :
    2 * scale n * logBudget n ^ 2 * (2 * ((n:ℝ) * logBudget n ^ 64) * budget n) ≤
      (57344 / logBudget n) * n := by
  have hl := lp n
  have hg := lone n
  have hs := scale_bound hn
  unfold budget Z
  calc
    _ = (28 * (scale n * (n:ℝ)^(2/3:ℝ)) * logBudget n ^ 68 * n) / logBudget n ^ 262 := by ring
    _ ≤ (28 * (2048 * logBudget n ^ 3) * logBudget n ^ 68 * n) / logBudget n ^ 262 := by
      have := scale_nn n
      gcongr
    _ = 57344 / logBudget n ^ 191 * n := by
      rw [show 262 = 191 + (71:ℕ) by decide,pow_add]
      field_simp
      ring
    _ ≤ _ := by
      have h : logBudget n ≤ logBudget n ^ 191 := le_self_pow₀ hg (by decide)
      gcongr
end
end GBNZ
