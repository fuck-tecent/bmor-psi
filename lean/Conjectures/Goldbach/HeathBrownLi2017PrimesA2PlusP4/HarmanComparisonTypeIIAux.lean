import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeToSmoothTypeII

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators
open Filter

section AsymptoticHelpers

/-- For every natural number `n`, `0 ≤ Real.log (n : ℝ) + 1` (including `n = 0`). -/
lemma log_natCast_add_one_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) + 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, Real.log_zero]; norm_num
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    linarith [Real.log_nonneg h1]

/-- For every `n ≤ X` (`1 ≤ X`), `Real.log (n : ℝ) + 1 ≤ Real.log (X : ℝ) + 1`. -/
lemma log_natCast_add_one_le {n X : ℕ} (hX : 1 ≤ X) (hn : n ≤ X) :
    Real.log (n : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Nat.cast_zero, Real.log_zero]
    have h1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
    linarith [Real.log_nonneg h1]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hle : (n : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hn
    linarith [Real.log_le_log hpos hle]

/-- Elementary factorial lower bound: `(n / 3)^n ≤ n!`. -/
lemma pow_div_three_le_factorial (n : ℕ) : ((n : ℝ) / 3) ^ n ≤ (Nat.factorial n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hratio : (((m : ℝ) + 1) / (m : ℝ)) ^ m ≤ 3 := by
        have h1 : ((m : ℝ) + 1) / (m : ℝ) = 1 / (m : ℝ) + 1 := by field_simp; ring
        rw [h1]
        have h2 : (1 / (m : ℝ) + 1) ^ m ≤ Real.exp 1 := by
          calc (1 / (m : ℝ) + 1) ^ m
              ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
                pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (m : ℝ))) m
            _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := by
                rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by congr 1; field_simp
        exact le_trans h2 ((le_of_lt Real.exp_one_lt_d9).trans (by norm_num))
      have hstep : (((m + 1 : ℕ) : ℝ) / 3) ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * ((m : ℝ) / 3) ^ m := by
        push_cast
        have hpow : (((m : ℝ) + 1) / 3) ^ (m + 1) =
            (((m : ℝ) + 1) / 3) * ((((m : ℝ) + 1) / (m : ℝ)) ^ m * ((m : ℝ) / 3) ^ m) := by
          rw [pow_succ', ← mul_pow]
          congr 2
          field_simp
        rw [hpow]
        have hnn : 0 ≤ ((m : ℝ) / 3) ^ m := by positivity
        have hm1_nn : 0 ≤ ((m : ℝ) + 1) / 3 := by positivity
        calc (((m : ℝ) + 1) / 3) * ((((m : ℝ) + 1) / (m : ℝ)) ^ m * ((m : ℝ) / 3) ^ m)
            ≤ (((m : ℝ) + 1) / 3) * (3 * ((m : ℝ) / 3) ^ m) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hnn) hm1_nn
          _ = ((m : ℝ) + 1) * ((m : ℝ) / 3) ^ m := by ring
      calc (((m + 1 : ℕ) : ℝ) / 3) ^ (m + 1)
          ≤ ((m + 1 : ℕ) : ℝ) * ((m : ℝ) / 3) ^ m := hstep
        _ ≤ ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) :=
            mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
        _ = (Nat.factorial (m + 1) : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring

/-- Any power of `log x + 1` is eventually bounded by `x ^ α` for any `α > 0`. -/
lemma eventually_mul_log_add_one_pow_le_rpow (C : ℝ) (A : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      C * (Real.log (X : ℝ) + 1) ^ A ≤ (X : ℝ) ^ α := by
  have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ A / x ^ α) atTop (nhds 0) := by
    by_cases hA : A = 0
    · subst hA
      simp only [pow_zero]
      refine (tendsto_rpow_neg_atTop hα).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.rpow_neg hx.le, one_div]
    · have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA
      have h1 := (isLittleO_log_rpow_atTop (show 0 < α / (A : ℝ) by positivity)).tendsto_div_nhds_zero
      have h2 : Tendsto (fun x : ℝ => (Real.log x / x ^ (α / (A : ℝ))) ^ A) atTop (nhds (0 ^ A)) :=
        h1.pow A
      rw [zero_pow hA] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (α / (A : ℝ))) A, ← Real.rpow_mul hx.le]
      congr 2
      field_simp
  have hC1 : 0 < max C 1 * (2 : ℝ) ^ A := by positivity
  have hev : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ A / x ^ α ≤ 1 / (max C 1 * (2 : ℝ) ^ A) :=
    hlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / (max C 1 * (2 : ℝ) ^ A) by positivity))
  have hev2 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  have hev3 : ∀ᶠ x : ℝ in atTop, (100000 : ℝ) ≤ x := eventually_ge_atTop 100000
  obtain ⟨R, hR⟩ := (hev.and (hev2.and hev3)).exists_forall_of_atTop
  refine ⟨max 100000 (Nat.ceil R), le_max_left _ _, fun X hX => ?_⟩
  have hXR : R ≤ (X : ℝ) := le_trans (Nat.le_ceil R) (by exact_mod_cast le_trans (le_max_right _ _) hX)
  obtain ⟨hdiv, hlog1, hX100⟩ := hR (X : ℝ) hXR
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hxα_pos : (0 : ℝ) < (X : ℝ) ^ α := Real.rpow_pos_of_pos hX_pos α
  have hlog_le : Real.log (X : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by linarith
  have hpow_le : (Real.log (X : ℝ) + 1) ^ A ≤ (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hlog_le A
  have hmul : (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) ^ α / (max C 1 * (2 : ℝ) ^ A) := by
    rw [le_div_iff₀ hC1]
    have h1 := (div_le_iff₀ hxα_pos).mp hdiv
    calc (Real.log (X : ℝ)) ^ A * (max C 1 * (2 : ℝ) ^ A)
        ≤ (1 / (max C 1 * (2 : ℝ) ^ A) * (X : ℝ) ^ α) * (max C 1 * (2 : ℝ) ^ A) :=
          mul_le_mul_of_nonneg_right h1 hC1.le
      _ = (X : ℝ) ^ α := by field_simp
  calc C * (Real.log (X : ℝ) + 1) ^ A
      ≤ max C 1 * ((2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ A) := by
        by_cases hCnn : 0 ≤ C
        · exact mul_le_mul (le_max_left _ _) hpow_le (by positivity) (by positivity)
        · have hle0 : C * (Real.log (X : ℝ) + 1) ^ A ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hCnn) (by positivity)
          exact le_trans hle0 (by positivity)
    _ = (max C 1 * (2 : ℝ) ^ A) * (Real.log (X : ℝ)) ^ A := by ring
    _ ≤ (max C 1 * (2 : ℝ) ^ A) * ((X : ℝ) ^ α / (max C 1 * (2 : ℝ) ^ A)) :=
        mul_le_mul_of_nonneg_left hmul hC1.le
    _ = (X : ℝ) ^ α := by field_simp

/-- `boxP2 X ≤ X^(1/4)` and `boxK X ≤ X^(1/2)` for `X ≥ 100000`. -/
lemma boxP2_le_rpow_quarter {X : ℕ} (_hX : 100000 ≤ X) :
    (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
  unfold boxP2
  have h1 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) :=
    Nat.div_le_self _ _
  exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))

lemma boxP2_le_X_nat {X : ℕ} (hX : 100000 ≤ X) : boxP2 X ≤ X := by
  have h1 : (boxP2 X : ℝ) ≤ (X : ℝ) :=
    le_trans (boxP2_le_rpow_quarter hX)
      (le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
        (show ((1 : ℝ) / 4) ≤ 1 by norm_num)) (by rw [Real.rpow_one]))
  exact_mod_cast h1

lemma boxP2_pow4_le_X {X : ℕ} (hX : 100000 ≤ X) :
    (boxP2 X : ℝ) ^ 4 ≤ (X : ℝ) := by
  have h1 := boxP2_le_rpow_quarter hX
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
  calc (boxP2 X : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
    _ = (X : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_nn]; norm_num

lemma boxP1_ge_rpow_quarter_div_8 {X : ℕ} (hX : 100000 ≤ X) :
    (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (boxP1 X : ℝ) := by
  have h16 : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h164 : (16 : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) := by
      have : (16 : ℝ) ^ (4 : ℕ) = 65536 := by norm_num
      rw [this]; exact_mod_cast (by omega : 65536 ≤ X)
    calc (16 : ℝ) = ((16 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h164 (by norm_num)
  unfold boxP1
  set F := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))
  have hF_gt : (X : ℝ) ^ ((1 : ℝ) / 4) - 1 < (F : ℝ) := by
    have := Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 4)); linarith
  have hdiv : F ≤ 4 * (F / 4) + 3 := by omega
  have hdivR : (F : ℝ) ≤ 4 * ((F / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hdiv
  linarith

lemma boxP2_sub_boxP1_ge_rpow_quarter_div_8 {X : ℕ} (hX : 100000 ≤ X) :
    (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) := by
  have h1 : boxP1 X ≤ boxP2 X - (boxP1 X - 1) := by
    unfold boxP1 boxP2; omega
  have h2 : (boxP1 X : ℝ) ≤ ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) := by exact_mod_cast h1
  linarith [boxP1_ge_rpow_quarter_div_8 hX]

lemma boxK_le_rpow_half {X : ℕ} (_hX : 100000 ≤ X) :
    (boxK X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
  have h2 : ((boxK X : ℝ)) ^ (2 : ℕ) ≤ (X : ℝ) := by
    have hnat : (boxK X) ^ 2 ≤ X := by
      have hk : boxK X ≤ Nat.sqrt X := Nat.div_le_self _ _
      calc (boxK X) ^ 2 ≤ (Nat.sqrt X) ^ 2 := Nat.pow_le_pow_left hk 2
        _ ≤ X := by rw [sq]; exact Nat.sqrt_le X
    exact_mod_cast hnat
  have h1 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast (boxK X : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
  norm_num at h1
  exact h1

lemma log_X_ge_ten {X : ℕ} (hX : 100000 ≤ X) : 10 ≤ Real.log (X : ℝ) := by
  have h1 : (100000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have h2 : Real.exp 10 ≤ 100000 := by
    have he := Real.exp_one_lt_d9
    have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h10]
    have hp : (Real.exp 1) ^ 10 ≤ (2.72 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 10
    linarith [show (2.72 : ℝ) ^ 10 ≤ 100000 by norm_num]
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) (le_trans h2 h1)

/-- Bounds on the Brun truncation error `E` and `z₀^(2k)` for
    `z₀ = ⌊(log X)^30⌋` and `k = ⌊log X / (2000 * log (log X))⌋`. -/
lemma typeII_E_and_z0_pow_bounds :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let k := Nat.floor (Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ))))
      let E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
      3 ≤ z₀ ∧ z₀ ≤ boxP1 X ∧
      ((Real.log (X : ℝ)) ^ 15) / 2 ≤ (Nat.sqrt z₀ : ℝ) ∧
      ((Real.log (X : ℝ)) ^ 30) / 2 ≤ (z₀ : ℝ) ∧
      (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 ∧
      (z₀ : ℝ) ^ (2 * k) ≤ (X : ℝ) ^ ((3 : ℝ) / 100) ∧
      E ≤ (X : ℝ) ^ (-(1 : ℝ) / 2002) := by
  obtain ⟨X_log, hX_log_100, hX_log⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 8 30 (show (0 : ℝ) < 1 / 4 by norm_num)
  have hll_tend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hratio_tend : Tendsto (fun x : ℝ => Real.log x / (Real.log (Real.log x)) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun u : ℝ => u / (Real.log u) ^ 2) atTop atTop := by
      have h0 : Tendsto (fun u : ℝ => (Real.log u) ^ 2 / u ^ (1 : ℝ)) atTop (nhds 0) := by
        have ha := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
        have hb := ha.pow 2
        rw [zero_pow (by norm_num)] at hb
        refine hb.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        rw [div_pow, ← Real.rpow_natCast (u ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hu.le]
        norm_num
      have hpos : ∀ᶠ u : ℝ in atTop, 0 < (Real.log u) ^ 2 / u := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
        have hlu : 0 < Real.log u := Real.log_pos hu
        positivity
      have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
          simpa [Real.rpow_one] using h0) hpos)
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u _
      simp [inv_div]
    exact h1.comp Real.tendsto_log_atTop
  have hev1 : ∀ᶠ x : ℝ in atTop, (100 : ℝ) ≤ Real.log (Real.log x) :=
    hll_tend.eventually (eventually_ge_atTop 100)
  have hev2 : ∀ᶠ x : ℝ in atTop, (10 ^ 20 : ℝ) ≤ Real.log x / (Real.log (Real.log x)) ^ 2 :=
    hratio_tend.eventually (eventually_ge_atTop (10 ^ 20))
  have hev3 : ∀ᶠ x : ℝ in atTop, (Real.log (Real.log x)) ^ 2 ≤ (Real.log x) ^ ((1 : ℝ) / 4) := by
    have h1 : Tendsto (fun u : ℝ => (Real.log u) ^ 2 / u ^ ((1 : ℝ) / 4)) atTop (nhds 0) := by
      have ha := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).tendsto_div_nhds_zero
      have hb := ha.pow 2
      rw [zero_pow (by norm_num)] at hb
      refine hb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [div_pow, ← Real.rpow_natCast (u ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hu.le]
      norm_num
    have h2 := (h1.comp Real.tendsto_log_atTop).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h2, Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with x hx hlx
    have hpos : 0 < (Real.log x) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
    exact (div_le_one hpos).mp hx
  obtain ⟨R, hR⟩ := (hev1.and (hev2.and hev3)).exists_forall_of_atTop
  refine ⟨max X_log (Nat.ceil R), le_trans hX_log_100 (le_max_left _ _), fun X hX => ?_⟩
  have hX_ge_log : X_log ≤ X := le_trans (le_max_left _ _) hX
  have hX100 : 100000 ≤ X := le_trans hX_log_100 hX_ge_log
  have hXR : R ≤ (X : ℝ) := le_trans (Nat.le_ceil R) (by exact_mod_cast le_trans (le_max_right _ _) hX)
  obtain ⟨hll100, hrat12, hll_rpow⟩ := hR (X : ℝ) hXR
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hll_pos : 0 < Real.log (Real.log (X : ℝ)) := by linarith
  have hlogX_big : 100 ≤ Real.log (X : ℝ) := by
    have h2 := Real.exp_le_exp.mpr hll100
    rw [Real.exp_log hlogX_pos] at h2
    linarith [Real.add_one_le_exp (100 : ℝ)]
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set k := Nat.floor (Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ))))
  set E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
  have hz₀_le : (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := Nat.floor_le (by positivity)
  have hz₀_gt : (Real.log (X : ℝ)) ^ 30 - 1 < (z₀ : ℝ) := by
    have := Nat.lt_floor_add_one ((Real.log (X : ℝ)) ^ 30); linarith
  have hlog30_ge : (100 : ℝ) ^ 30 ≤ (Real.log (X : ℝ)) ^ 30 :=
    pow_le_pow_left₀ (by norm_num) hlogX_big 30
  have hz₀_half : (Real.log (X : ℝ)) ^ 30 / 2 ≤ (z₀ : ℝ) := by
    have : (2 : ℝ) ≤ (100 : ℝ) ^ 30 := by norm_num
    linarith
  have hz₀_ge3 : 3 ≤ z₀ := by
    have : (3 : ℝ) ≤ (z₀ : ℝ) := by
      have : (6 : ℝ) ≤ (100 : ℝ) ^ 30 := by norm_num
      linarith
    exact_mod_cast this
  have hsqrt_z0 : (Real.log (X : ℝ)) ^ 15 / 2 ≤ (Nat.sqrt z₀ : ℝ) := by
    have hsq1 : (z₀ : ℝ) < ((Nat.sqrt z₀ : ℝ) + 1) ^ 2 := by
      have hnat : z₀ < (Nat.sqrt z₀ + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt z₀
      exact_mod_cast hnat
    have h1 : Real.sqrt (z₀ : ℝ) < (Nat.sqrt z₀ : ℝ) + 1 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Nat.sqrt z₀ : ℝ) + 1)]
      exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hsq1
    have h2 : (Real.log (X : ℝ)) ^ 15 / Real.sqrt 2 ≤ Real.sqrt (z₀ : ℝ) := by
      have hsq : ((Real.log (X : ℝ)) ^ 15 / Real.sqrt 2) ^ 2 = (Real.log (X : ℝ)) ^ 30 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num), ← pow_mul]
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ 15 / Real.sqrt 2), hsq]
      exact Real.sqrt_le_sqrt hz₀_half
    have hsqrt2_lt : Real.sqrt 2 < (3 : ℝ) / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h3 : (2 : ℝ) / 3 * (Real.log (X : ℝ)) ^ 15 ≤ (Real.log (X : ℝ)) ^ 15 / Real.sqrt 2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hnn : 0 ≤ (Real.log (X : ℝ)) ^ 15 := by positivity
      nlinarith
    have h4 : (1 : ℝ) ≤ (1 : ℝ) / 6 * (Real.log (X : ℝ)) ^ 15 := by
      have : (100 : ℝ) ^ 15 ≤ (Real.log (X : ℝ)) ^ 15 := pow_le_pow_left₀ (by norm_num) hlogX_big 15
      have : (6 : ℝ) ≤ (100 : ℝ) ^ 15 := by norm_num
      linarith
    linarith
  have hz₀_le_P1 : z₀ ≤ boxP1 X := by
    have hP1 : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (boxP1 X : ℝ) := boxP1_ge_rpow_quarter_div_8 hX100
    have hlog_bnd := hX_log X hX_ge_log
    have hz_r : (z₀ : ℝ) ≤ (boxP1 X : ℝ) := by
      have h1 : (Real.log (X : ℝ)) ^ 30 ≤ (Real.log (X : ℝ) + 1) ^ 30 :=
        pow_le_pow_left₀ hlogX_pos.le (by linarith) 30
      linarith
    exact_mod_cast hz_r
  have hz₀_pow_2k : (z₀ : ℝ) ^ (2 * k) ≤ (X : ℝ) ^ ((3 : ℝ) / 100) := by
    have hk_le : (k : ℝ) ≤ Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ))) :=
      Nat.floor_le (by positivity)
    have hz_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
    have hlog_z0 : Real.log (z₀ : ℝ) ≤ 30 * Real.log (Real.log (X : ℝ)) := by
      calc Real.log (z₀ : ℝ) ≤ Real.log ((Real.log (X : ℝ)) ^ 30) := Real.log_le_log hz_pos hz₀_le
        _ = 30 * Real.log (Real.log (X : ℝ)) := by rw [Real.log_pow]; norm_num
    have hexp_le : (2 * k : ℝ) * Real.log (z₀ : ℝ) ≤ ((3 : ℝ) / 100) * Real.log (X : ℝ) := by
      have h1 : (2 * (k : ℝ)) * Real.log (z₀ : ℝ) ≤
          (2 * (Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ))))) *
            (30 * Real.log (Real.log (X : ℝ))) := by
        have hlogz_nn : 0 ≤ Real.log (z₀ : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))
        exact mul_le_mul (by linarith) hlog_z0 hlogz_nn (by positivity)
      have h2 : (2 * (Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ))))) *
          (30 * Real.log (Real.log (X : ℝ))) = ((3 : ℝ) / 100) * Real.log (X : ℝ) := by
        field_simp; ring
      linarith
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    rw [Real.rpow_def_of_pos hX_pos]
    calc (z₀ : ℝ) ^ (2 * k) = Real.exp ((2 * k : ℝ) * Real.log (z₀ : ℝ)) := by
          rw [← Real.rpow_natCast (z₀ : ℝ) (2 * k), Real.rpow_def_of_pos hz_pos]
          push_cast; ring_nf
      _ ≤ Real.exp (Real.log (X : ℝ) * ((3 : ℝ) / 100)) := Real.exp_le_exp.mpr (by linarith)
  have hE_le : E ≤ (X : ℝ) ^ (-(1 : ℝ) / 2002) := by
    have hk_gt : Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ))) - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one (Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ))))
      linarith
    have h2k1_ge : Real.log (X : ℝ) / (1001 * Real.log (Real.log (X : ℝ))) ≤ (2 * k + 1 : ℝ) := by
      have h1 : (10 ^ 20 : ℝ) * (Real.log (Real.log (X : ℝ))) ^ 2 ≤ Real.log (X : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hrat12
      have hdiff : Real.log (X : ℝ) / (1000 * Real.log (Real.log (X : ℝ))) -
          Real.log (X : ℝ) / (1001 * Real.log (Real.log (X : ℝ))) =
          Real.log (X : ℝ) / (1001000 * Real.log (Real.log (X : ℝ))) := by
        field_simp; ring
      have hdiff_ge1 : 1 ≤ Real.log (X : ℝ) / (1001000 * Real.log (Real.log (X : ℝ))) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : 100 * Real.log (Real.log (X : ℝ)) ≤ (Real.log (Real.log (X : ℝ))) ^ 2 := by nlinarith
        nlinarith
      have h2k_eq : 2 * (Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ)))) =
          Real.log (X : ℝ) / (1000 * Real.log (Real.log (X : ℝ))) := by ring
      linarith
    have h2k1_pos : (0 : ℝ) < (2 * k + 1 : ℝ) := by
      have : 0 < Real.log (X : ℝ) / (1001 * Real.log (Real.log (X : ℝ))) := by positivity
      linarith
    have hfac_cast : ((2 * k + 1 : ℝ) / 3) ^ (2 * k + 1) ≤ ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) := by
      simpa using pow_div_three_le_factorial (2 * k + 1)
    have hlogz_le : Real.log (z₀ : ℝ) + 1 ≤ 31 * Real.log (Real.log (X : ℝ)) := by
      have hz_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
      have h1 : Real.log (z₀ : ℝ) ≤ 30 * Real.log (Real.log (X : ℝ)) := by
        calc Real.log (z₀ : ℝ) ≤ Real.log ((Real.log (X : ℝ)) ^ 30) := Real.log_le_log hz_pos hz₀_le
          _ = 30 * Real.log (Real.log (X : ℝ)) := by rw [Real.log_pow]; norm_num
      linarith
    have hbase_le : (Real.log (z₀ : ℝ) + 1) / ((2 * k + 1 : ℝ) / 3) ≤
        (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 2) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) / (3003 * Real.log (Real.log (X : ℝ))) ≤
          (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 2) * ((2 * k + 1 : ℝ) / 3) := by
        have ha : (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 2) * (Real.log (X : ℝ)) =
            (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) := by
          conv_lhs => rhs; rw [← Real.rpow_one (Real.log (X : ℝ))]
          rw [← Real.rpow_add hlogX_pos]; norm_num
        have hb : (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 2) *
            (Real.log (X : ℝ) / (1001 * Real.log (Real.log (X : ℝ))) / 3) =
            (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) / (3003 * Real.log (Real.log (X : ℝ))) := by
          rw [div_div, ← mul_div_assoc, ha]; ring
        rw [← hb]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 31 * Real.log (Real.log (X : ℝ)) ≤
          (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) / (3003 * Real.log (Real.log (X : ℝ))) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) =
            (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hlogX_pos]; norm_num
        have h1' : (10 ^ 20 : ℝ) * (Real.log (Real.log (X : ℝ))) ^ 2 ≤ Real.log (X : ℝ) :=
          (le_div_iff₀ (by positivity)).mp hrat12
        have hq4 : (10 ^ 5 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
          have hbig : (10 ^ 20 : ℝ) ≤ Real.log (X : ℝ) := by
            have hll_sq : (1 : ℝ) ≤ (Real.log (Real.log (X : ℝ))) ^ 2 := by nlinarith
            nlinarith
          have h3 := Real.rpow_le_rpow (by positivity) hbig (by norm_num : (0 : ℝ) ≤ 1 / 4)
          have h4 : ((10 ^ 20 : ℝ)) ^ ((1 : ℝ) / 4) = 10 ^ 5 := by
            rw [show (10 ^ 20 : ℝ) = ((10 ^ 5 : ℝ)) ^ (4 : ℕ) by norm_num,
                ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          linarith
        have hprod : (93093 : ℝ) * (Real.log (Real.log (X : ℝ))) ^ 2 ≤
            (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
          mul_le_mul (by linarith) hll_rpow (by positivity) (by positivity)
        have hrew : 31 * Real.log (Real.log (X : ℝ)) * (3003 * Real.log (Real.log (X : ℝ))) =
            93093 * (Real.log (Real.log (X : ℝ))) ^ 2 := by ring
        rw [hsq, hrew]; exact hprod
      linarith
    have hE1 : E ≤ ((Real.log (z₀ : ℝ) + 1) / ((2 * k + 1 : ℝ) / 3)) ^ (2 * k + 1) := by
      dsimp only [E]; rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_cast
    have hE2 : ((Real.log (z₀ : ℝ) + 1) / ((2 * k + 1 : ℝ) / 3)) ^ (2 * k + 1) ≤
        ((Real.log (X : ℝ)) ^ (-(1 : ℝ) / 2)) ^ (2 * k + 1) :=
      pow_le_pow_left₀ (by positivity) hbase_le (2 * k + 1)
    have hE3 : ((Real.log (X : ℝ)) ^ (-(1 : ℝ) / 2)) ^ (2 * k + 1) ≤ (X : ℝ) ^ (-(1 : ℝ) / 2002) := by
      rw [← Real.rpow_natCast _ (2 * k + 1), ← Real.rpow_mul hlogX_pos.le]
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      rw [Real.rpow_def_of_pos hlogX_pos, Real.rpow_def_of_pos hX_pos]
      apply Real.exp_le_exp.mpr
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = (2 * k + 1 : ℝ) := by push_cast; ring
      rw [hcast]
      have hmul := mul_le_mul_of_nonneg_left h2k1_ge hll_pos.le
      have hsimp : Real.log (Real.log (X : ℝ)) * (Real.log (X : ℝ) / (1001 * Real.log (Real.log (X : ℝ)))) =
          Real.log (X : ℝ) / 1001 := by field_simp
      rw [hsimp] at hmul
      linarith
    exact le_trans hE1 (le_trans hE2 hE3)
  exact ⟨hz₀_ge3, hz₀_le_P1, hsqrt_z0, hz₀_half, hz₀_le, hz₀_pow_2k, hE_le⟩

end AsymptoticHelpers

section OffdiagL2Instantiation

/-- Atomic-parameter algebraic bound for `offdiagL2Term` (eliminates `let`-unfolding overhead). -/
lemma offdiagL2Term_bound_of_atomic {δ : ℝ} {X z₀ M k Q₀ : ℕ}
    (hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 1000) (hX100 : 100000 ≤ X)
    (hz₀_le_X : (z₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100))
    (hz₀_2k : (z₀ : ℝ) ^ (2 * k) ≤ (X : ℝ) ^ ((3 : ℝ) / 100))
    (hE_le : (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) ≤
      (X : ℝ) ^ (-(1 : ℝ) / 2002))
    (hQ₀_le : (Q₀ : ℝ) ≤ (X : ℝ) ^ (δ / 10))
    (hQ₀_ge : (X : ℝ) ^ (δ / 10) / 2 ≤ (Q₀ : ℝ))
    (hQ₀_le_X : Q₀ ≤ X)
    (hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ))
    (hQ4_le_X : 4 * M ≤ X)
    (hlog_bnd_a : 100 * (Real.log (X : ℝ) + 1) ^ 6 ≤ (X : ℝ) ^ (δ / 1000)) :
    offdiagL2Term (δ / 200) X z₀ M k Q₀ ≤ (X : ℝ) ^ (1 - 7 * δ / 100) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX1 : 1 ≤ X := by omega
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith [Real.log_nonneg hX_ge1]
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := boxP2_le_rpow_quarter hX100
  have hP2_4 : (boxP2 X : ℝ) ^ 4 ≤ (X : ℝ) := boxP2_pow4_le_X hX100
  have hlog_Q0 : Real.log (Q₀ : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 := log_natCast_add_one_le hX1 hQ₀_le_X
  have hlog_P2 : Real.log (boxP2 X : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 :=
    log_natCast_add_one_le hX1 (boxP2_le_X_nat hX100)
  have hlog_Q4 : Real.log ((4 * M : ℕ) : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 :=
    log_natCast_add_one_le hX1 hQ4_le_X
  have hQ4_le : ((4 * M : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := by push_cast; linarith
  have hQ4_rpow_3eps : ((4 * M : ℕ) : ℝ) ^ (3 * (δ / 200)) ≤ (X : ℝ) ^ (3 * δ / 200) := by
    calc ((4 * M : ℕ) : ℝ) ^ (3 * (δ / 200)) ≤ (X : ℝ) ^ (3 * (δ / 200)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hQ4_le_X) (by positivity)
      _ = (X : ℝ) ^ (3 * δ / 200) := by congr 1; ring
  have hP2_6eps : (boxP2 X : ℝ) ^ (6 * (δ / 200)) ≤ (X : ℝ) ^ (3 * δ / 400) := by
    calc (boxP2 X : ℝ) ^ (6 * (δ / 200)) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (6 * (δ / 200)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hP2_le (by positivity)
      _ = (X : ℝ) ^ (3 * δ / 400) := by rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
  have hinner_1 : (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (boxP2 X : ℝ) ^ ((25 : ℝ) / 8) ≤
      20 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by
    have h1 : (Q₀ : ℝ) ^ 6 ≤ (X : ℝ) ^ (6 * δ / 10) := by
      calc (Q₀ : ℝ) ^ 6 ≤ ((X : ℝ) ^ (δ / 10)) ^ (6 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ₀_le 6
        _ = (X : ℝ) ^ (6 * δ / 10) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; ring
    have h2 : (boxP2 X : ℝ) ^ ((25 : ℝ) / 8) ≤ (X : ℝ) ^ ((25 : ℝ) / 32) := by
      calc (boxP2 X : ℝ) ^ ((25 : ℝ) / 8) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((25 : ℝ) / 8) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hP2_le (by norm_num)
        _ = (X : ℝ) ^ ((25 : ℝ) / 32) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
    have h3 : (Real.log (Q₀ : ℝ) + 1) ^ 4 ≤ (Real.log (X : ℝ) + 1) ^ 5 :=
      le_trans (pow_le_pow_left₀ (log_natCast_add_one_nonneg Q₀) hlog_Q0 4)
        (pow_le_pow_right₀ hlog_ge1 (by norm_num))
    have hexp : (X : ℝ) ^ (6 * δ / 10) * (X : ℝ) ^ ((25 : ℝ) / 32) ≤ (X : ℝ) ^ (1 - 92 * δ / 1000) := by
      rw [← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    calc (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (boxP2 X : ℝ) ^ ((25 : ℝ) / 8)
        = (Real.log (Q₀ : ℝ) + 1) ^ 4 * ((Q₀ : ℝ) ^ 6 * (boxP2 X : ℝ) ^ ((25 : ℝ) / 8)) := by ring
      _ ≤ (Real.log (X : ℝ) + 1) ^ 5 * ((X : ℝ) ^ (6 * δ / 10) * (X : ℝ) ^ ((25 : ℝ) / 32)) :=
          mul_le_mul h3 (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity) (by positivity)
      _ ≤ (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 20 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by
          have : 0 ≤ (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by positivity
          linarith
  have hinner_2 : (Q₀ : ℝ) * ((boxP2 X : ℝ) *
      ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ))) ^ 4 ≤
      20 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by
    have hE_nn : 0 ≤ (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) :=
      div_nonneg (pow_nonneg (log_natCast_add_one_nonneg z₀) _) (Nat.cast_nonneg _)
    have hE_4 : ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) ^ 4 ≤
        (X : ℝ) ^ (-(4 : ℝ) / 2002) := by
      calc _ ≤ ((X : ℝ) ^ (-(1 : ℝ) / 2002)) ^ (4 : ℕ) := pow_le_pow_left₀ hE_nn hE_le 4
        _ = (X : ℝ) ^ (-(4 : ℝ) / 2002) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hexp : (X : ℝ) ^ (δ / 10) * ((X : ℝ) * (X : ℝ) ^ (-(4 : ℝ) / 2002)) ≤
        (X : ℝ) ^ (1 - 92 * δ / 1000) := by
      conv_lhs => rw [show (X : ℝ) * (X : ℝ) ^ (-(4 : ℝ) / 2002) =
        (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(4 : ℝ) / 2002) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    calc (Q₀ : ℝ) * ((boxP2 X : ℝ) *
            ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ))) ^ 4
        = (Q₀ : ℝ) * ((boxP2 X : ℝ) ^ 4 *
            ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) ^ 4) := by ring
      _ ≤ (X : ℝ) ^ (δ / 10) * ((X : ℝ) * (X : ℝ) ^ (-(4 : ℝ) / 2002)) :=
          mul_le_mul hQ₀_le (mul_le_mul hP2_4 hE_4 (by positivity) (by positivity)) (by positivity) (by positivity)
      _ ≤ (X : ℝ) ^ (1 - 92 * δ / 1000) := hexp
      _ ≤ 20 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) :=
          le_mul_of_one_le_left (by positivity) (by
            have := one_le_pow₀ hlog_ge1 (n := 5); linarith)
  have hinner_3 : (Q₀ : ℝ) * (Real.log (boxP2 X : ℝ) + 1) *
      (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 ≤
      20 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by
    have hQz : (Q₀ : ℝ) + (z₀ : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 100) := by
      have hQ1 : (Q₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) :=
        le_trans hQ₀_le (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith))
      linarith
    have hprod : ((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 100) := by
      calc ((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)
          ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 100)) * (X : ℝ) ^ ((3 : ℝ) / 100) :=
            mul_le_mul hQz hz₀_2k (by positivity) (by positivity)
        _ = 2 * ((X : ℝ) ^ ((1 : ℝ) / 100) * (X : ℝ) ^ ((3 : ℝ) / 100)) := by ring
        _ = 2 * (X : ℝ) ^ ((4 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hpow4 : (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 ≤ 16 * (X : ℝ) ^ ((16 : ℝ) / 100) := by
      calc _ ≤ (2 * (X : ℝ) ^ ((4 : ℝ) / 100)) ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) hprod 4
        _ = 16 * ((X : ℝ) ^ ((4 : ℝ) / 100)) ^ (4 : ℕ) := by ring
        _ = 16 * (X : ℝ) ^ ((16 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hexp : (X : ℝ) ^ (δ / 10) * (X : ℝ) ^ ((16 : ℝ) / 100) ≤ (X : ℝ) ^ (1 - 92 * δ / 1000) := by
      rw [← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have hlogP2_5 : Real.log (boxP2 X : ℝ) + 1 ≤ (Real.log (X : ℝ) + 1) ^ 5 :=
      le_trans hlog_P2 (by simpa using pow_le_pow_right₀ hlog_ge1 (show 1 ≤ 5 by norm_num))
    calc (Q₀ : ℝ) * (Real.log (boxP2 X : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4
        = (Real.log (boxP2 X : ℝ) + 1) * ((Q₀ : ℝ) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) := by ring
      _ ≤ (Real.log (X : ℝ) + 1) ^ 5 * ((X : ℝ) ^ (δ / 10) * (16 * (X : ℝ) ^ ((16 : ℝ) / 100))) :=
          mul_le_mul hlogP2_5 (mul_le_mul hQ₀_le hpow4 (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 16 * (Real.log (X : ℝ) + 1) ^ 5 * ((X : ℝ) ^ (δ / 10) * (X : ℝ) ^ ((16 : ℝ) / 100)) := by ring
      _ ≤ 16 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 20 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by
          have : 0 ≤ (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by positivity
          linarith
  have hinner_4 : (boxP2 X : ℝ) ^ (6 * (δ / 200)) *
      ((boxP2 X : ℝ) ^ 4 / (Q₀ : ℝ) + ((4 * M : ℕ) : ℝ) * (boxP2 X : ℝ) ^ 2) ≤
      20 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by
    have hP2_2 : (boxP2 X : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (boxP2 X : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hP2_le 2
        _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have ht4a : (boxP2 X : ℝ) ^ 4 / (Q₀ : ℝ) ≤ 2 * (X : ℝ) ^ (1 - δ / 10) := by
      calc (boxP2 X : ℝ) ^ 4 / (Q₀ : ℝ) ≤ (X : ℝ) / ((X : ℝ) ^ (δ / 10) / 2) :=
            div_le_div₀ (by positivity) hP2_4 (by positivity) hQ₀_ge
        _ = 2 * ((X : ℝ) / (X : ℝ) ^ (δ / 10)) := by ring
        _ = 2 * (X : ℝ) ^ (1 - δ / 10) := by congr 1; rw [Real.rpow_sub hX_pos, Real.rpow_one]
    have ht4b : ((4 * M : ℕ) : ℝ) * (boxP2 X : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ (1 - δ / 10) := by
      have h1 : ((4 * M : ℕ) : ℝ) * (boxP2 X : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ (1 - δ) := by
        calc ((4 * M : ℕ) : ℝ) * (boxP2 X : ℝ) ^ 2
            ≤ (4 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ)) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul hQ4_le hP2_2 (by positivity) (by positivity)
          _ = 4 * ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = 4 * (X : ℝ) ^ (1 - δ) := by rw [← Real.rpow_add hX_pos]; congr 2; ring
      exact le_trans h1 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)) (by norm_num))
    have hsum4 : (boxP2 X : ℝ) ^ 4 / (Q₀ : ℝ) + ((4 * M : ℕ) : ℝ) * (boxP2 X : ℝ) ^ 2 ≤
        6 * (X : ℝ) ^ (1 - δ / 10) := by linarith
    have hexp : (X : ℝ) ^ (3 * δ / 400) * (X : ℝ) ^ (1 - δ / 10) ≤ (X : ℝ) ^ (1 - 92 * δ / 1000) := by
      rw [← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    calc (boxP2 X : ℝ) ^ (6 * (δ / 200)) *
          ((boxP2 X : ℝ) ^ 4 / (Q₀ : ℝ) + ((4 * M : ℕ) : ℝ) * (boxP2 X : ℝ) ^ 2)
        ≤ (X : ℝ) ^ (3 * δ / 400) * (6 * (X : ℝ) ^ (1 - δ / 10)) :=
          mul_le_mul hP2_6eps hsum4 (by positivity) (by positivity)
      _ = 6 * ((X : ℝ) ^ (3 * δ / 400) * (X : ℝ) ^ (1 - δ / 10)) := by ring
      _ ≤ 6 * (X : ℝ) ^ (1 - 92 * δ / 1000) := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ ≤ 20 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by
          have h1 : (6 : ℝ) ≤ 20 * (Real.log (X : ℝ) + 1) ^ 5 := by
            have hp5 : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 5 := one_le_pow₀ hlog_ge1
            linarith only [hp5]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hinner_5 : ((4 * M : ℕ) : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 ≤
      20 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by
    have hlog4_5 : (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 ≤ (Real.log (X : ℝ) + 1) ^ 5 :=
      le_trans (pow_le_pow_left₀ (log_natCast_add_one_nonneg (4 * M)) hlog_Q4 4)
        (pow_le_pow_right₀ hlog_ge1 (by norm_num))
    have hQ4_exp : 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ 20 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by
      have he1 : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ (X : ℝ) ^ (1 - 92 * δ / 1000) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
      have he2 : 0 < (X : ℝ) ^ (1 - 92 * δ / 1000) := Real.rpow_pos_of_pos hX_pos _
      linarith only [he1, he2]
    calc ((4 * M : ℕ) : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4
        ≤ (4 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ)) * (Real.log (X : ℝ) + 1) ^ 5 :=
          mul_le_mul hQ4_le hlog4_5 (pow_nonneg (log_natCast_add_one_nonneg _) _) (by positivity)
      _ ≤ (20 * (X : ℝ) ^ (1 - 92 * δ / 1000)) * (Real.log (X : ℝ) + 1) ^ 5 :=
          mul_le_mul_of_nonneg_right hQ4_exp (by positivity)
      _ = 20 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by ring
  unfold offdiagL2Term
  dsimp only
  have hsum5 :
      (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (boxP2 X : ℝ) ^ ((25 : ℝ) / 8) +
      (Q₀ : ℝ) * ((boxP2 X : ℝ) *
        ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ))) ^ 4 +
      (Q₀ : ℝ) * (Real.log (boxP2 X : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
      (boxP2 X : ℝ) ^ (6 * (δ / 200)) *
        ((boxP2 X : ℝ) ^ 4 / (Q₀ : ℝ) + ((4 * M : ℕ) : ℝ) * (boxP2 X : ℝ) ^ 2) +
      ((4 * M : ℕ) : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 ≤
      100 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000) := by
    linarith [hinner_1, hinner_2, hinner_3, hinner_4, hinner_5]
  have hpref : ((4 * M : ℕ) : ℝ) ^ (3 * (δ / 200)) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ≤
      (X : ℝ) ^ (3 * δ / 200) * (Real.log (X : ℝ) + 1) :=
    mul_le_mul hQ4_rpow_3eps hlog_Q4 (log_natCast_add_one_nonneg _) (by positivity)
  have hinner_nn : 0 ≤
      (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (boxP2 X : ℝ) ^ ((25 : ℝ) / 8) +
      (Q₀ : ℝ) * ((boxP2 X : ℝ) *
        ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ))) ^ 4 +
      (Q₀ : ℝ) * (Real.log (boxP2 X : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
      (boxP2 X : ℝ) ^ (6 * (δ / 200)) *
        ((boxP2 X : ℝ) ^ 4 / (Q₀ : ℝ) + ((4 * M : ℕ) : ℝ) * (boxP2 X : ℝ) ^ 2) +
      ((4 * M : ℕ) : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 := by
    have := log_natCast_add_one_nonneg Q₀
    have := log_natCast_add_one_nonneg z₀
    have := log_natCast_add_one_nonneg (boxP2 X)
    have := log_natCast_add_one_nonneg (4 * M)
    positivity
  calc ((4 * M : ℕ) : ℝ) ^ (3 * (δ / 200)) * (Real.log ((4 * M : ℕ) : ℝ) + 1) * _
      ≤ ((X : ℝ) ^ (3 * δ / 200) * (Real.log (X : ℝ) + 1)) *
          (100 * (Real.log (X : ℝ) + 1) ^ 5 * (X : ℝ) ^ (1 - 92 * δ / 1000)) :=
        mul_le_mul hpref hsum5 hinner_nn (by positivity)
    _ = (100 * (Real.log (X : ℝ) + 1) ^ 6) *
          ((X : ℝ) ^ (3 * δ / 200) * (X : ℝ) ^ (1 - 92 * δ / 1000)) := by ring
    _ ≤ (X : ℝ) ^ (δ / 1000) * ((X : ℝ) ^ (3 * δ / 200) * (X : ℝ) ^ (1 - 92 * δ / 1000)) :=
        mul_le_mul_of_nonneg_right hlog_bnd_a (by positivity)
    _ = (X : ℝ) ^ (δ / 1000 + (3 * δ / 200 + (1 - 92 * δ / 1000))) := by
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    _ ≤ (X : ℝ) ^ (1 - 7 * δ / 100) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)

/-- Instantiated `offdiagL2Term` upper bound for `M ∈ [X^(0.2504), X^(1/2 - δ)]`. -/
lemma offdiagL2Term_instantiated_bound (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 1000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let ε := δ / 200
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let k := Nat.floor (Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ))))
      let Q₀ := Nat.floor ((X : ℝ) ^ (δ / 10))
      ∀ M : ℕ,
        Nat.floor ((X : ℝ) ^ ((2504 : ℝ) / 10000)) ≤ M →
        M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
        offdiagL2Term ε X z₀ M k Q₀ ≤ (X : ℝ) ^ (1 - 7 * δ / 100) := by
  obtain ⟨X_E, hXE_100, hXE⟩ := typeII_E_and_z0_pow_bounds
  obtain ⟨X_a, hXa_100, hXa⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 100000 6 (show 0 < δ / 1000 by positivity)
  obtain ⟨X_b, hXb_100, hXb⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 1 30 (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨max X_E (max X_a X_b), le_trans hXE_100 (le_max_left _ _), fun X hX => ?_⟩
  have hX_E : X_E ≤ X := le_trans (le_max_left _ _) hX
  have hX_a : X_a ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hX_b : X_b ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
  have hX100 : 100000 ≤ X := le_trans hXE_100 hX_E
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
  obtain ⟨_, _, _, _, hz₀_le, hz₀_2k, hE_le⟩ := hXE X hX_E
  dsimp only
  intro M _ hM_hi
  have hz₀_le_X : (Nat.floor ((Real.log (X : ℝ)) ^ 30) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
    have hb := hXb X hX_b
    have h1 : (Real.log (X : ℝ)) ^ 30 ≤ (Real.log (X : ℝ) + 1) ^ 30 :=
      pow_le_pow_left₀ hlogX_nn (by linarith) 30
    linarith
  have hQ₀_le : (Nat.floor ((X : ℝ) ^ (δ / 10)) : ℝ) ≤ (X : ℝ) ^ (δ / 10) :=
    Nat.floor_le (by positivity)
  have hQ₀_ge : (X : ℝ) ^ (δ / 10) / 2 ≤ (Nat.floor ((X : ℝ) ^ (δ / 10)) : ℝ) := by
    have h1 : (X : ℝ) ^ (δ / 10) - 1 < (Nat.floor ((X : ℝ) ^ (δ / 10)) : ℝ) := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ (δ / 10)); linarith
    have ha := hXa X hX_a
    have hpow1 : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 6 := one_le_pow₀ (by linarith)
    have h3 : (100000 : ℝ) ≤ (X : ℝ) ^ (δ / 1000) := by linarith only [ha, hpow1]
    have h4 : (X : ℝ) ^ (δ / 1000) ≤ (X : ℝ) ^ (δ / 10) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    linarith
  have hQ₀_le_X : Nat.floor ((X : ℝ) ^ (δ / 10)) ≤ X := by
    have h1 : (Nat.floor ((X : ℝ) ^ (δ / 10)) : ℝ) ≤ (X : ℝ) :=
      le_trans hQ₀_le (le_trans (Real.rpow_le_rpow_of_exponent_le hX_ge1
        (show δ / 10 ≤ (1 : ℝ) by linarith)) (by rw [Real.rpow_one]))
    exact_mod_cast h1
  have hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
    le_trans (by exact_mod_cast hM_hi) (Nat.floor_le (by positivity))
  have hQ4_le_X : 4 * M ≤ X := by
    have h1 : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have h16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 16 ≤ X)
      have h2 := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h3 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have h3 : ((4 * M : ℕ) : ℝ) ≤ (X : ℝ) := by
      calc ((4 * M : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := by push_cast; linarith
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    exact_mod_cast h3
  have hlog6 : 100 * (Real.log (X : ℝ) + 1) ^ 6 ≤ (X : ℝ) ^ (δ / 1000) := by
    have ha := hXa X hX_a
    have hnn : 0 ≤ (Real.log (X : ℝ) + 1) ^ 6 := by positivity
    linarith
  exact offdiagL2Term_bound_of_atomic hδ hδ_le hX100 hz₀_le_X hz₀_2k hE_le
    hQ₀_le hQ₀_ge hQ₀_le_X hM_le hQ4_le_X hlog6

end OffdiagL2Instantiation

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
