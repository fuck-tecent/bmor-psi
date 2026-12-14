import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityT3
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxPiecewiseRough

/-!
# Harman Net-Positivity Assembly: T1, T3, Type I Errors, and Diagonal Reduction

This module proves:
1. `boxPrimeCount_eq_zero_of_lt_boxP1_pow4` and `boxRoughSeqPiecewise_eq_zero_of_lt_boxP1_pow4`:
   vanishing of `f_A` and `f_B` below `(boxP1 X)^4`, so the Term 3 diagonal prime sum vanishes.
2. `t1_sift_diff_bound`: two-stage Rosser-Iwaniec comparison at `z₁ = floor(X^(1/100))` and
   `D_B = floor(X^(498/1000))`, bounding `|S(f_A, z₁) - S(f_B, z₁)|` by
   `(1/1000) * sieveProd (Nat.sqrt X + 1) * M_X + Err_A(D_B) + Err_B(D_B)`.
3. `harman_rough_fi_net_positivity_of_fB_lower`: reduces the target `harman_rough_fi_net_positivity`
   inequality (with constant `25/1000`) to a lower bound `(88/100) * sieveProd (sqrt X + 1) * boxMainTerm X`
   on `∑ n ∈ siftSet X (Nat.sqrt X + 1), boxRoughSeqPiecewise X z₀ H n`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section SupportVanishing

lemma boxPrimeCount_eq_zero_of_lt_boxP1_pow4 {X n : ℕ} (hn : n < (boxP1 X) ^ 4) :
    boxPrimeCount X n = 0 := by
  unfold boxPrimeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro kp hkp heq
  rw [Finset.mem_product] at hkp
  have hp1 : boxP1 X ≤ kp.2 := by
    have hmem := (mem_boxPrimes_iff.mp hkp.2).1
    exact (Finset.mem_Icc.mp hmem).1
  have hpow : (boxP1 X) ^ 4 ≤ kp.2 ^ 4 := Nat.pow_le_pow_left hp1 4
  omega

lemma boxRoughCountOn_eq_zero_of_lt_boxP1_pow4 {X z₀ H j n : ℕ}
    (hX : 100000 ≤ X) (hn : n < (boxP1 X) ^ 4) :
    boxRoughCountOn X z₀ H j n = 0 := by
  unfold boxRoughCountOn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro kb hkb heq
  rw [Finset.mem_product] at hkb
  have hb_mem : kb.2 ∈ subRoughs X z₀ H j := hkb.2
  unfold subRoughs roughInterval at hb_mem
  simp only [Finset.mem_filter, Finset.mem_Icc] at hb_mem
  have hb1 : boxP1 X ≤ kb.2 := le_trans (boxP1_le_subLeft_add_one hX) hb_mem.1.1
  have hpow : (boxP1 X) ^ 4 ≤ kb.2 ^ 4 := Nat.pow_le_pow_left hb1 4
  omega

lemma boxRoughSeqPiecewise_eq_zero_of_lt_boxP1_pow4 {X z₀ H n : ℕ}
    (hX : 100000 ≤ X) (hn : n < (boxP1 X) ^ 4) :
    boxRoughSeqPiecewise X z₀ H n = 0 := by
  unfold boxRoughSeqPiecewise
  apply Finset.sum_eq_zero
  intro j _
  rw [boxRoughCountOn_eq_zero_of_lt_boxP1_pow4 hX hn]
  simp

end SupportVanishing

section T1Comparison

/-- Elementary exponential decay: `U_exp s <= 1 / 1000000` for `s >= 40`. -/
private lemma U_exp_le_inv_million {s : ℝ} (hs : 40 ≤ s) :
    U_exp s ≤ (1 : ℝ) / 1000000 := by
  have h1 := U_exp_le_poly8 (by linarith : 0 ≤ s)
  have hbase : (20 : ℝ) ≤ 1 + 7 / 5 * s / 8 + (7 / 5 * s / 8) ^ 2 / 2 + (7 / 5 * s / 8) ^ 3 / 6 := by
    have hts : (7 : ℝ) ≤ 7 / 5 * s / 8 := by linarith
    have hsq : (49 : ℝ) / 2 ≤ (7 / 5 * s / 8) ^ 2 / 2 := by nlinarith
    have hcb : (0 : ℝ) ≤ (7 / 5 * s / 8) ^ 3 / 6 := by positivity
    linarith
  have hpow : (20 : ℝ) ^ 8 ≤ (1 + 7 / 5 * s / 8 + (7 / 5 * s / 8) ^ 2 / 2 +
      (7 / 5 * s / 8) ^ 3 / 6) ^ 8 := pow_le_pow_left₀ (by norm_num) hbase 8
  have hdiv : 26 / (1 + 7 / 5 * s / 8 + (7 / 5 * s / 8) ^ 2 / 2 +
      (7 / 5 * s / 8) ^ 3 / 6) ^ 8 ≤ 26 / (20 : ℝ) ^ 8 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
  have hnum : (26 : ℝ) / (20 : ℝ) ^ 8 ≤ (1 : ℝ) / 1000000 := by norm_num
  linarith

set_option maxHeartbeats 400000 in
/-- Two-stage Rosser-Iwaniec comparison at `z₁ = floor(X^(1/100))` and `D_B = floor(X^(498/1000))`:
    `|S(f_A, z₁) - S(f_B, z₁)| <= (1/1000) * sieveProd (sqrt X + 1) * M_X + Err_A(D_B) + Err_B(D_B)`. -/
theorem t1_sift_diff_bound :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
      let D_B := Nat.floor ((X : ℝ) ^ ((498 : ℝ) / 1000))
      ∀ (f_A f_B : ℕ → ℝ) (M_X : ℝ),
        (∀ n, 0 ≤ f_A n) → (∀ n, 0 ≤ f_B n) →
        (∀ n, 2 ∣ n → f_A n = 0) → (∀ n, 2 ∣ n → f_B n = 0) →
        0 ≤ M_X →
        |(∑ n ∈ siftSet X z₁, f_A n) - (∑ n ∈ siftSet X z₁, f_B n)| ≤
          ((1 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * M_X +
          (∑ d ∈ oddSqfModuli D_B,
            |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_A n) -
              ((rho d : ℝ) / (d : ℝ)) * M_X|) +
          (∑ d ∈ oddSqfModuli D_B,
            |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_B n) -
              ((rho d : ℝ) / (d : ℝ)) * M_X|) := by
  obtain ⟨y₀, hy₀_big, hrosser⟩ := rosser_err_between_bounds
  obtain ⟨C_mert, hCmert_pos, hmert⟩ := sieveProd_ratio_bounds
  set P₀ : ℕ := (oddPrimesList y₀).prod
  have hP₀_pos : 0 < P₀ := by
    have hgen : ∀ l : List ℕ, (∀ q ∈ l, 0 < q) → 0 < l.prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro h; rw [List.prod_cons]
        exact Nat.mul_pos (h a List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem a hq)))
    exact hgen _ (fun q hq => (oddPrimesList_props hq).1.pos)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (100000 : ℝ) ≤ x ∧
      (y₀ : ℝ) + 2 ≤ x ^ ((1 : ℝ) / 100) ∧
      2 * (P₀ : ℝ) + 10 ≤ x ^ ((5 : ℝ) / 100) ∧
      C_mert * (x ^ ((1 : ℝ) / 100) - 1) ^ (-(7 : ℝ) / 32) ≤ Real.log (11 / 10) ∧
      Real.log (2 * (P₀ : ℝ)) + 2 ≤ ((4 : ℝ) / 100) * Real.log x ∧
      Real.log 2 ≤ ((1 : ℝ) / 1000) * Real.log x := by
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, (100000 : ℝ) ≤ x := Filter.eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, (y₀ : ℝ) + 2 ≤ x ^ ((1 : ℝ) / 100) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, 2 * (P₀ : ℝ) + 10 ≤ x ^ ((5 : ℝ) / 100) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 100)).eventually_ge_atTop _
    have h4 : ∀ᶠ x : ℝ in Filter.atTop,
        C_mert * (x ^ ((1 : ℝ) / 100) - 1) ^ (-(7 : ℝ) / 32) ≤ Real.log (11 / 10) := by
      have ht1 : Filter.Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 100) - 1) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).atTop_add tendsto_const_nhds
      have ht2 : Filter.Tendsto (fun u : ℝ => C_mert * u ^ (-(7 : ℝ) / 32)) Filter.atTop (nhds 0) := by
        have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 32)).const_mul C_mert
        rw [mul_zero] at h
        refine h.congr (fun u => ?_)
        congr 2; ring
      exact (ht2.comp ht1).eventually (Iic_mem_nhds (Real.log_pos (by norm_num)))
    have h5 : ∀ᶠ x : ℝ in Filter.atTop,
        Real.log (2 * (P₀ : ℝ)) + 2 ≤ ((4 : ℝ) / 100) * Real.log x := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
        ((Real.log (2 * (P₀ : ℝ)) + 2) * 25)] with x hx
      linarith
    have h6 : ∀ᶠ x : ℝ in Filter.atTop, Real.log 2 ≤ ((1 : ℝ) / 1000) * Real.log x := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1000 * Real.log 2)] with x hx
      linarith
    filter_upwards [h1, h2, h3, h4, h5, h6] with x a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X_r, hX_r⟩ := hev
  set X₀ : ℕ := max 100000 (Nat.ceil X_r)
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hXr_le : X_r ≤ (X : ℝ) :=
    (Nat.le_ceil X_r).trans (by exact_mod_cast le_trans (le_max_right 100000 _) hX)
  obtain ⟨hX100k_r, hz1_big, hP0_big, hmert_small, hlogP0, hlog2⟩ := hX_r (X : ℝ) hXr_le
  have hX100k : 100000 ≤ X := le_trans (le_max_left _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  intro z₁ D_B f_A f_B M_X hA_nn hB_nn hA_even hB_even hM_nn
  have hz1_ge_y0 : y₀ ≤ z₁ := Nat.le_floor (by linarith)
  have hz1_ge_5 : 5 ≤ z₁ := by omega
  have hz1_le_sqrt : z₁ ≤ Nat.sqrt X + 1 := by
    have hfl : (z₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hpow : (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hXge1 (by norm_num)
    have hsq : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ ((Nat.sqrt X + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hlt : (X : ℝ) < ((Nat.sqrt X + 1 : ℕ) : ℝ) ^ 2 := by
        have hnat := Nat.lt_succ_sqrt X
        have hnat' : X < (Nat.sqrt X + 1) ^ 2 := by simpa [sq] using hnat
        exact_mod_cast hnat'
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, hlt.le⟩)
    exact_mod_cast hfl.trans (hpow.trans hsq)
  have hDB_ge : (X : ℝ) ^ ((498 : ℝ) / 1000) / 2 ≤ (D_B : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((498 : ℝ) / 1000))
    have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((498 : ℝ) / 1000) := by
      calc (2 : ℝ) ≤ (X : ℝ) ^ ((5 : ℝ) / 100) := by linarith
        _ ≤ (X : ℝ) ^ ((498 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hXge1 (by norm_num)
    dsimp only [D_B]; linarith
  have hP0_le_DB : P₀ ≤ D_B := by
    have h1 : (P₀ : ℝ) ≤ (X : ℝ) ^ ((5 : ℝ) / 100) / 2 := by linarith
    have h2 : (X : ℝ) ^ ((5 : ℝ) / 100) / 2 ≤ (X : ℝ) ^ ((498 : ℝ) / 1000) / 2 := by
      have := Real.rpow_le_rpow_of_exponent_le hXge1 (show ((5 : ℝ) / 100) ≤ (498 : ℝ) / 1000 by norm_num)
      linarith
    exact_mod_cast h1.trans (h2.trans hDB_ge)
  set D' : ℕ := D_B / P₀
  have hD'_pos : 1 ≤ D' := Nat.div_pos hP0_le_DB hP₀_pos
  have hD'_ge : (X : ℝ) ^ ((498 : ℝ) / 1000) / (2 * (P₀ : ℝ)) - 1 ≤ (D' : ℝ) := by
    have h1 : (D_B : ℝ) / (P₀ : ℝ) - 1 ≤ ((D_B / P₀ : ℕ) : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((D_B : ℝ) / (P₀ : ℝ))
      rw [Nat.floor_div_eq_div] at hlt; linarith
    have h2 : (X : ℝ) ^ ((498 : ℝ) / 1000) / (2 * (P₀ : ℝ)) ≤ (D_B : ℝ) / (P₀ : ℝ) := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right hDB_ge (by exact_mod_cast hP₀_pos.le)
    exact (sub_le_sub_right h2 1).trans h1
  have hD'_rpow : (X : ℝ) ^ ((448 : ℝ) / 1000) ≤ (D' : ℝ) := by
    have hP0_r : 2 * (P₀ : ℝ) ≤ (X : ℝ) ^ ((5 : ℝ) / 100) - 10 := by linarith
    have h2P0_pos : (0 : ℝ) < 2 * (P₀ : ℝ) := by exact_mod_cast (by omega : 0 < 2 * P₀)
    have hquot : (X : ℝ) ^ ((448 : ℝ) / 1000) + 1 ≤ (X : ℝ) ^ ((498 : ℝ) / 1000) / (2 * (P₀ : ℝ)) := by
      rw [le_div_iff₀ h2P0_pos]
      have hmul : ((X : ℝ) ^ ((448 : ℝ) / 1000) + 1) * (2 * (P₀ : ℝ)) ≤
          ((X : ℝ) ^ ((448 : ℝ) / 1000) + 1) * ((X : ℝ) ^ ((5 : ℝ) / 100) - 10) :=
        mul_le_mul_of_nonneg_left hP0_r (by positivity)
      have hpow_add : (X : ℝ) ^ ((448 : ℝ) / 1000) * (X : ℝ) ^ ((5 : ℝ) / 100) =
          (X : ℝ) ^ ((498 : ℝ) / 1000) := by
        rw [← Real.rpow_add hXpos]; congr 1; norm_num
      have hbig : (X : ℝ) ^ ((5 : ℝ) / 100) ≤ (X : ℝ) ^ ((448 : ℝ) / 1000) :=
        Real.rpow_le_rpow_of_exponent_le hXge1 (by norm_num)
      have hge10 : (10 : ℝ) ≤ (X : ℝ) ^ ((448 : ℝ) / 1000) := by linarith
      nlinarith
    linarith
  have hz1_sq_lt_D' : z₁ ^ 2 < D' := by
    have hz1_le : (z₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hsq : ((z₁ ^ 2 : ℕ) : ℝ) < (D' : ℝ) := by
      push_cast
      have h1 : (z₁ : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hz1_le 2
      have h2 : ((X : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 = (X : ℝ) ^ ((2 : ℝ) / 100) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
      have h3 : (X : ℝ) ^ ((2 : ℝ) / 100) < (X : ℝ) ^ ((448 : ℝ) / 1000) :=
        Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < X)) (by norm_num)
      linarith
    exact_mod_cast hsq
  have hz1_le_D'1 : z₁ ≤ D' + 1 := by
    have : z₁ ≤ z₁ ^ 2 := by nlinarith
    omega
  have hp_sq_lt : ∀ p ∈ oddPrimesBetween y₀ z₁, p ^ 2 < D' := by
    intro p hp
    simp only [oddPrimesBetween, Finset.mem_filter, Finset.mem_Icc] at hp
    have hle : p ^ 2 ≤ z₁ ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hs_ge40 : (40 : ℝ) ≤ Real.log (D' : ℝ) / Real.log (z₁ : ℝ) := by
    have hlogz1_pos : 0 < Real.log (z₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₁))
    have hlogz1_le : Real.log (z₁ : ℝ) ≤ ((1 : ℝ) / 100) * Real.log (X : ℝ) := by
      have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < z₁)) (Nat.floor_le (by positivity) : (z₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100))
      rwa [Real.log_rpow hXpos] at h
    have hlogD'_ge : ((448 : ℝ) / 1000) * Real.log (X : ℝ) ≤ Real.log (D' : ℝ) := by
      have h := Real.log_le_log (by positivity) hD'_rpow
      rwa [Real.log_rpow hXpos] at h
    rw [le_div_iff₀ hlogz1_pos]
    nlinarith
  have hros := hrosser z₁ hz1_ge_y0 D' hD'_pos
  have hplus_le : rosserErrPlus D' (oddPrimesListBetween y₀ z₁) ≤
      ((1 : ℝ) / 1000000) * sieveProdBetween y₀ z₁ := by
    have h1 := hros.1 hz1_le_D'1
    have hUp : U_plus (Real.log (D' : ℝ) / Real.log (z₁ : ℝ)) =
        U_exp (Real.log (D' : ℝ) / Real.log (z₁ : ℝ)) := by
      unfold U_plus U_exp; split_ifs with h
      · linarith
      · rfl
    rw [hUp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (U_exp_le_inv_million hs_ge40) (sieveProdBetween_pos y₀ z₁).le)
  have hminus_le : rosserErrMinus D' (oddPrimesListBetween y₀ z₁) ≤
      ((1 : ℝ) / 1000000) * sieveProdBetween y₀ z₁ :=
    (hros.2 hp_sq_lt).trans (mul_le_mul_of_nonneg_right (U_exp_le_inv_million hs_ge40) (sieveProdBetween_pos y₀ z₁).le)
  have hratio_le : sieveProd z₁ / sieveProd (Nat.sqrt X + 1) ≤ 65 := by
    have hm := (hmert z₁ (Nat.sqrt X + 1) hz1_ge_5 hz1_le_sqrt).2
    have hexp_le : Real.exp (C_mert * (z₁ : ℝ) ^ (-(7 : ℝ) / 32)) ≤ (11 : ℝ) / 10 := by
      have hz1_lb : (X : ℝ) ^ ((1 : ℝ) / 100) - 1 ≤ (z₁ : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 100))
        dsimp only [z₁]; linarith
      have hpow_le : (z₁ : ℝ) ^ (-(7 : ℝ) / 32) ≤ ((X : ℝ) ^ ((1 : ℝ) / 100) - 1) ^ (-(7 : ℝ) / 32) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hz1_lb (by norm_num)
      have hmul : C_mert * (z₁ : ℝ) ^ (-(7 : ℝ) / 32) ≤ Real.log (11 / 10) :=
        (mul_le_mul_of_nonneg_left hpow_le hCmert_pos.le).trans hmert_small
      exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (by norm_num))
    have hlog_ratio : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (z₁ : ℝ) ≤ 56 := by
      have hlogz1_pos : 0 < Real.log (z₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₁))
      have hlogz1_ge : ((9 : ℝ) / 1000) * Real.log (X : ℝ) ≤ Real.log (z₁ : ℝ) := by
        have hz1_half : (X : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (z₁ : ℝ) := by
          have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 100))
          dsimp only [z₁]; linarith
        have h := Real.log_le_log (by positivity) hz1_half
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXpos] at h
        linarith
      have hlogsq_le : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ ((501 : ℝ) / 1000) * Real.log (X : ℝ) := by
        have hsq_le : ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
          have h1 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le, sq]; exact_mod_cast Nat.sqrt_le X
          rw [Real.sqrt_eq_rpow] at h1
          have h2 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hXge1 (by norm_num)
          push_cast; linarith
        have h := Real.log_le_log (by positivity) hsq_le
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos] at h
        linarith
      rw [div_le_iff₀ hlogz1_pos]
      nlinarith
    have hprod_le : Real.exp (C_mert * (z₁ : ℝ) ^ (-(7 : ℝ) / 32)) *
        (Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (z₁ : ℝ)) ≤ (11 / 10 : ℝ) * 56 :=
      mul_le_mul hexp_le hlog_ratio (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.sqrt X + 1)))
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₁)))) (by norm_num)
    linarith
  have hmain_diff :
      M_X * sieveProd y₀ *
        (rosserSum true D' (oddPrimesListBetween y₀ z₁) -
         rosserSum false D' (oddPrimesListBetween y₀ z₁)) ≤
      ((1 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * M_X := by
    have hdiff_eq : rosserSum true D' (oddPrimesListBetween y₀ z₁) -
        rosserSum false D' (oddPrimesListBetween y₀ z₁) =
        rosserErrPlus D' (oddPrimesListBetween y₀ z₁) +
        rosserErrMinus D' (oddPrimesListBetween y₀ z₁) := by
      unfold rosserErrPlus rosserErrMinus; ring
    rw [hdiff_eq]
    have hsum_err : rosserErrPlus D' (oddPrimesListBetween y₀ z₁) +
        rosserErrMinus D' (oddPrimesListBetween y₀ z₁) ≤
        ((2 : ℝ) / 1000000) * sieveProdBetween y₀ z₁ := by linarith
    have hprod_eq : sieveProd y₀ * sieveProdBetween y₀ z₁ = sieveProd z₁ :=
      (sieveProd_eq_mul_sieveProdBetween (by omega : 3 ≤ y₀) hz1_ge_y0).symm
    have hsieve_le : sieveProd z₁ ≤ 65 * sieveProd (Nat.sqrt X + 1) := by
      rwa [div_le_iff₀ (sieveProd_pos _)] at hratio_le
    calc M_X * sieveProd y₀ * (rosserErrPlus D' (oddPrimesListBetween y₀ z₁) +
            rosserErrMinus D' (oddPrimesListBetween y₀ z₁))
        ≤ M_X * sieveProd y₀ * (((2 : ℝ) / 1000000) * sieveProdBetween y₀ z₁) :=
          mul_le_mul_of_nonneg_left hsum_err (mul_nonneg hM_nn (sieveProd_pos y₀).le)
      _ = ((2 : ℝ) / 1000000) * (sieveProd y₀ * sieveProdBetween y₀ z₁) * M_X := by ring
      _ = ((2 : ℝ) / 1000000) * sieveProd z₁ * M_X := by rw [hprod_eq]
      _ ≤ ((2 : ℝ) / 1000000) * (65 * sieveProd (Nat.sqrt X + 1)) * M_X :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsieve_le (by norm_num)) hM_nn
      _ ≤ ((1 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * M_X := by
          have hW_nn : 0 ≤ sieveProd (Nat.sqrt X + 1) * M_X := mul_nonneg (sieveProd_pos _).le hM_nn
          nlinarith
  have hA_bds := two_stage_rosser_sift_sum_bounds (X := X) (y₀ := y₀) (z := z₁) (D := D_B)
    (by omega) hz1_ge_y0 hP0_le_DB f_A hA_nn hA_even M_X
  have hB_bds := two_stage_rosser_sift_sum_bounds (X := X) (y₀ := y₀) (z := z₁) (D := D_B)
    (by omega) hz1_ge_y0 hP0_le_DB f_B hB_nn hB_even M_X
  rw [abs_le]
  constructor
  · have hsub : (∑ n ∈ siftSet X z₁, f_B n) - (∑ n ∈ siftSet X z₁, f_A n) ≤
        M_X * sieveProd y₀ * (rosserSum true D' (oddPrimesListBetween y₀ z₁) -
          rosserSum false D' (oddPrimesListBetween y₀ z₁)) +
        (∑ d ∈ oddSqfModuli D_B,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_A n) -
            ((rho d : ℝ) / (d : ℝ)) * M_X|) +
        (∑ d ∈ oddSqfModuli D_B,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_B n) -
            ((rho d : ℝ) / (d : ℝ)) * M_X|) := by
      dsimp only [D', P₀] at hA_bds hB_bds ⊢; linarith [hA_bds.1, hB_bds.2]
    linarith
  · have hsub : (∑ n ∈ siftSet X z₁, f_A n) - (∑ n ∈ siftSet X z₁, f_B n) ≤
        M_X * sieveProd y₀ * (rosserSum true D' (oddPrimesListBetween y₀ z₁) -
          rosserSum false D' (oddPrimesListBetween y₀ z₁)) +
        (∑ d ∈ oddSqfModuli D_B,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_A n) -
            ((rho d : ℝ) / (d : ℝ)) * M_X|) +
        (∑ d ∈ oddSqfModuli D_B,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_B n) -
            ((rho d : ℝ) / (d : ℝ)) * M_X|) := by
      dsimp only [D', P₀] at hA_bds hB_bds ⊢; linarith [hA_bds.2, hB_bds.1]
    linarith

end T1Comparison

section AssemblyReduction

set_option maxHeartbeats 600000 in
/-- Reduction of `harman_rough_fi_net_positivity` to the Friedlander-Iwaniec lower bound
    `S(f_B, sqrt X + 1) >= (88/100) * sieveProd (sqrt X + 1) * boxMainTerm X`. -/
theorem harman_rough_fi_net_positivity_of_fB_lower
    (hTI_A_ext :
      ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ D : ℕ, 1 ≤ D →
        D ≤ Nat.floor ((X : ℝ) ^ ((56 : ℝ) / 100)) →
        (∑ d ∈ oddSqfModuli D,
          |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
            ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤ (X : ℝ) ^ ((74 : ℝ) / 100))
    (hM_lower :
      ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        (X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ)) ≤ boxMainTerm X)
    (hfB_lower :
      ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
        ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
          let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
          let H := Nat.floor ((X : ℝ) ^ (δ / 100))
          ((88 : ℝ) / 100) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X ≤
            ∑ n ∈ siftSet X (Nat.sqrt X + 1), boxRoughSeqPiecewise X z₀ H n) :
    ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
      ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
        let H := Nat.floor ((X : ℝ) ^ (δ / 100))
        let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
        let z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
        let f_A := fun n => (boxPrimeCount X n : ℝ)
        let f_B := boxRoughSeqPiecewise X z₀ H
        ((25 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X ≤
          (∑ n ∈ siftSet X (Nat.sqrt X + 1), f_B n) +
          ((∑ n ∈ siftSet X z₁, f_A n) - (∑ n ∈ siftSet X z₁, f_B n)) -
          ((∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
              ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_A (p * m)) -
           (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
              ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_B (p * m))) := by
  intro δ hδ_pos hδ_le
  obtain ⟨X_fB, hX_fB, hfB⟩ := hfB_lower δ hδ_pos hδ_le
  obtain ⟨X_T3, hX_T3, hT3⟩ := harman_T3_sift_diff_bound
  obtain ⟨X_T1, hX_T1, hT1⟩ := t1_sift_diff_bound
  obtain ⟨X_TI, hX_TI, hTI_A⟩ := hTI_A_ext
  obtain ⟨X_M, hX_M, hM_lo⟩ := hM_lower
  obtain ⟨c₁, _, hc₁_pos, _, hW_glob⟩ := sieveProd_global_bounds
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (100000 : ℝ) ≤ x ∧
      (4 : ℝ) ≤ (Real.log x) ^ 30 ∧
      (Real.log x) ^ 30 ≤ x ^ ((1 : ℝ) / 4) / 8 ∧
      (2 : ℝ) ≤ x ^ (δ / 100) ∧
      x ^ ((2505 : ℝ) / 10000) + 1 < (x ^ ((1 : ℝ) / 4) / 8) ^ 4 ∧
      (2 : ℝ) * x ^ ((74 : ℝ) / 100) ≤
        ((1 : ℝ) / 2000) * (c₁ / Real.log x) * (x ^ ((3 : ℝ) / 4) / (128 * Real.log x)) ∧
      (2 : ℝ) * (x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) +
        (4 * x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) +
          132 * x ^ ((3 : ℝ) / 4) * (Real.log x + 1) ^ 2 * (30 * Real.log (Real.log x) + 3)) /
          ((Real.log x) ^ 30 - 1)) ≤
        ((1 : ℝ) / 2000) * (c₁ / Real.log x) * (x ^ ((3 : ℝ) / 4) / (128 * Real.log x)) := by
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, (100000 : ℝ) ≤ x := Filter.eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, (4 : ℝ) ≤ (Real.log x) ^ 30 := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2] with x hx
      calc (4 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
        _ ≤ (Real.log x) ^ 30 := pow_le_pow_left₀ (by norm_num) hx 30
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ 30 ≤ x ^ ((1 : ℝ) / 4) / 8 := by
      have hlim := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 120)
      have hbd := hlim.bound (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [hbd, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
      have hpow_nn : 0 ≤ x ^ ((1 : ℝ) / 120) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hpow_nn] at hx
      have h30 := pow_le_pow_left₀ hlog_nn hx 30
      rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 120)) 30, ← Real.rpow_mul (by linarith)] at h30
      have hexp : ((1 : ℝ) / 120) * (30 : ℕ) = (1 : ℝ) / 4 := by norm_num
      rw [hexp] at h30
      have hc : ((1 : ℝ) / 2) ^ 30 ≤ (1 : ℝ) / 8 := by norm_num
      have hpow4_nn : 0 ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
      nlinarith
    have h4 : ∀ᶠ x : ℝ in Filter.atTop, (2 : ℝ) ≤ x ^ (δ / 100) :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < δ / 100)).eventually_ge_atTop 2
    have h5 : ∀ᶠ x : ℝ in Filter.atTop,
        x ^ ((2505 : ℝ) / 10000) + 1 < (x ^ ((1 : ℝ) / 4) / 8) ^ 4 := by
      filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (7495 : ℝ) / 10000)).eventually_gt_atTop 10000,
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hdiv4 : (x ^ ((1 : ℝ) / 4) / 8) ^ 4 = x / 4096 := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      rw [hdiv4]
      have hmul : x ^ ((2505 : ℝ) / 10000) * x ^ ((7495 : ℝ) / 10000) = x := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have hge1 : (1 : ℝ) ≤ x ^ ((2505 : ℝ) / 10000) := Real.one_le_rpow hx1.le (by norm_num)
      nlinarith
    have h6 : ∀ᶠ x : ℝ in Filter.atTop,
        (2 : ℝ) * x ^ ((74 : ℝ) / 100) ≤
          ((1 : ℝ) / 2000) * (c₁ / Real.log x) * (x ^ ((3 : ℝ) / 4) / (128 * Real.log x)) := by
      have hlim := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 200)
      have hbd := hlim.bound (by positivity : (0 : ℝ) < Real.sqrt (c₁ / 512000))
      filter_upwards [hbd, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog_pos : 0 < Real.log x := Real.log_pos hx1
      have hpow_nn : 0 ≤ x ^ ((1 : ℝ) / 200) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg hpow_nn] at hx
      have hsq := pow_le_pow_left₀ hlog_pos.le hx 2
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (x ^ ((1 : ℝ) / 200)) 2,
        ← Real.rpow_mul (by linarith)] at hsq
      have hexp : ((1 : ℝ) / 200) * (2 : ℕ) = (1 : ℝ) / 100 := by norm_num
      rw [hexp] at hsq
      have hcomb : x ^ ((74 : ℝ) / 100) * x ^ ((1 : ℝ) / 100) = x ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
      have hrew : ((1 : ℝ) / 2000) * (c₁ / Real.log x) * (x ^ ((3 : ℝ) / 4) / (128 * Real.log x)) =
          c₁ * x ^ ((3 : ℝ) / 4) / (256000 * (Real.log x) ^ 2) := by ring
      rw [hrew, le_div_iff₀ (by positivity)]
      calc (2 : ℝ) * x ^ ((74 : ℝ) / 100) * (256000 * (Real.log x) ^ 2)
          = 512000 * x ^ ((74 : ℝ) / 100) * (Real.log x) ^ 2 := by ring
        _ ≤ 512000 * x ^ ((74 : ℝ) / 100) * (c₁ / 512000 * x ^ ((1 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = c₁ * (x ^ ((74 : ℝ) / 100) * x ^ ((1 : ℝ) / 100)) := by ring
        _ = c₁ * x ^ ((3 : ℝ) / 4) := by rw [hcomb]
    have h7 : ∀ᶠ x : ℝ in Filter.atTop,
        (2 : ℝ) * (x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) +
          (4 * x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) +
            132 * x ^ ((3 : ℝ) / 4) * (Real.log x + 1) ^ 2 * (30 * Real.log (Real.log x) + 3)) /
            ((Real.log x) ^ 30 - 1)) ≤
          ((1 : ℝ) / 2000) * (c₁ / Real.log x) * (x ^ ((3 : ℝ) / 4) / (128 * Real.log x)) := by
      have hlim := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 1500)
      have hbd := hlim.bound (by positivity : (0 : ℝ) < (c₁ / 1000000000) ^ ((1 : ℝ) / 3))
      filter_upwards [hbd, Real.tendsto_log_atTop.eventually_ge_atTop (max 100 (1000000000 / c₁)),
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hlog_big hx1
      have hlog_ge100 : (100 : ℝ) ≤ Real.log x := le_trans (le_max_left _ _) hlog_big
      have hlog_gec : 1000000000 / c₁ ≤ Real.log x := le_trans (le_max_right _ _) hlog_big
      have hlog_pos : 0 < Real.log x := by linarith
      have hpow_nn : 0 ≤ x ^ ((1 : ℝ) / 1500) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg hpow_nn] at hx
      have hcb := pow_le_pow_left₀ hlog_pos.le hx 3
      rw [mul_pow, ← Real.rpow_natCast ((c₁ / 1000000000) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (x ^ ((1 : ℝ) / 1500)) 3,
        ← Real.rpow_mul (by linarith)] at hcb
      have he1 : ((1 : ℝ) / 3) * (3 : ℕ) = 1 := by norm_num
      have he2 : ((1 : ℝ) / 1500) * (3 : ℕ) = (2 : ℝ) / 1000 := by norm_num
      rw [he1, Real.rpow_one, he2] at hcb
      have hcomb : x ^ ((748 : ℝ) / 1000) * x ^ ((2 : ℝ) / 1000) = x ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
      have hden_ge : (Real.log x) ^ 30 / 2 ≤ (Real.log x) ^ 30 - 1 := by
        have : (2 : ℝ) ≤ (Real.log x) ^ 30 := by
          calc (2 : ℝ) ≤ (100 : ℝ) ^ 30 := by norm_num
            _ ≤ (Real.log x) ^ 30 := pow_le_pow_left₀ (by norm_num) hlog_ge100 30
        linarith
      have hden_pos : (0 : ℝ) < (Real.log x) ^ 30 - 1 := by linarith [pow_pos hlog_pos 30]
      have hloglog : Real.log (Real.log x) ≤ Real.log x :=
        (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
      have hpart1 : (2 : ℝ) * (x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) +
          4 * x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) / ((Real.log x) ^ 30 - 1)) ≤
          c₁ * x ^ ((3 : ℝ) / 4) / (512000 * (Real.log x) ^ 2) := by
        have hfrac1 : 4 * x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) / ((Real.log x) ^ 30 - 1) ≤
            4 * x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) := by
          rw [div_le_iff₀ hden_pos]
          have h1 : (1 : ℝ) ≤ (Real.log x) ^ 30 - 1 := by
            have : (2 : ℝ) ≤ (Real.log x) ^ 30 := by
              calc (2 : ℝ) ≤ (100 : ℝ) ^ 30 := by norm_num
                _ ≤ (Real.log x) ^ 30 := pow_le_pow_left₀ (by norm_num) hlog_ge100 30
            linarith
          have hnn : 0 ≤ 4 * x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) := by positivity
          nlinarith
        rw [le_div_iff₀ (by positivity)]
        have hlog1 : Real.log x + 1 ≤ 2 * Real.log x := by linarith
        have hstep : (2 : ℝ) * (5 * x ^ ((748 : ℝ) / 1000) * (2 * Real.log x)) *
            (512000 * (Real.log x) ^ 2) ≤ c₁ * x ^ ((3 : ℝ) / 4) := by
          calc (2 : ℝ) * (5 * x ^ ((748 : ℝ) / 1000) * (2 * Real.log x)) * (512000 * (Real.log x) ^ 2)
              = 10240000 * x ^ ((748 : ℝ) / 1000) * (Real.log x) ^ 3 := by ring
            _ ≤ 10240000 * x ^ ((748 : ℝ) / 1000) * (c₁ / 1000000000 * x ^ ((2 : ℝ) / 1000)) :=
                mul_le_mul_of_nonneg_left hcb (by positivity)
            _ = (10240000 / 1000000000 : ℝ) * c₁ * (x ^ ((748 : ℝ) / 1000) * x ^ ((2 : ℝ) / 1000)) := by ring
            _ = (10240000 / 1000000000 : ℝ) * c₁ * x ^ ((3 : ℝ) / 4) := by rw [hcomb]
            _ ≤ c₁ * x ^ ((3 : ℝ) / 4) := by
                have : (0 : ℝ) ≤ c₁ * x ^ ((3 : ℝ) / 4) := by positivity
                nlinarith
        have hle_lhs : (2 : ℝ) * (x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) +
            4 * x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) / ((Real.log x) ^ 30 - 1)) ≤
            (2 : ℝ) * (5 * x ^ ((748 : ℝ) / 1000) * (2 * Real.log x)) := by
          have : 0 ≤ x ^ ((748 : ℝ) / 1000) := by positivity
          nlinarith
        exact (mul_le_mul_of_nonneg_right hle_lhs (by positivity)).trans hstep
      have hpart2 : (2 : ℝ) * (132 * x ^ ((3 : ℝ) / 4) * (Real.log x + 1) ^ 2 *
          (30 * Real.log (Real.log x) + 3) / ((Real.log x) ^ 30 - 1)) ≤
          c₁ * x ^ ((3 : ℝ) / 4) / (512000 * (Real.log x) ^ 2) := by
        have hnum_le : (2 : ℝ) * (132 * x ^ ((3 : ℝ) / 4) * (Real.log x + 1) ^ 2 *
            (30 * Real.log (Real.log x) + 3)) ≤
            50000 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 3 := by
          have h1 : (Real.log x + 1) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by nlinarith
          have h2 : 30 * Real.log (Real.log x) + 3 ≤ 33 * Real.log x := by linarith
          have h3 : (Real.log x + 1) ^ 2 * (30 * Real.log (Real.log x) + 3) ≤
              (4 * (Real.log x) ^ 2) * (33 * Real.log x) :=
            mul_le_mul h1 h2 (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log x)]) (by positivity)
          have hx34 : 0 ≤ x ^ ((3 : ℝ) / 4) := by positivity
          have h4 := mul_le_mul_of_nonneg_left h3 hx34
          calc (2 : ℝ) * (132 * x ^ ((3 : ℝ) / 4) * (Real.log x + 1) ^ 2 *
                (30 * Real.log (Real.log x) + 3))
              = 264 * (x ^ ((3 : ℝ) / 4) *
                ((Real.log x + 1) ^ 2 * (30 * Real.log (Real.log x) + 3))) := by ring
            _ ≤ 264 * (x ^ ((3 : ℝ) / 4) * (4 * (Real.log x) ^ 2 * (33 * Real.log x))) :=
                mul_le_mul_of_nonneg_left h4 (by norm_num)
            _ = 34848 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 3 := by ring
            _ ≤ 50000 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 3 := by
                have : 0 ≤ x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 3 := by positivity
                nlinarith
        have hdiv_le : (2 : ℝ) * (132 * x ^ ((3 : ℝ) / 4) * (Real.log x + 1) ^ 2 *
            (30 * Real.log (Real.log x) + 3) / ((Real.log x) ^ 30 - 1)) ≤
            (50000 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 3) / ((Real.log x) ^ 30 / 2) := by
          rw [← mul_div_assoc]
          calc _ ≤ (50000 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 3) / ((Real.log x) ^ 30 - 1) :=
                div_le_div_of_nonneg_right hnum_le hden_pos.le
            _ ≤ (50000 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 3) / ((Real.log x) ^ 30 / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        refine hdiv_le.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow_ge : (Real.log x) ^ 6 ≤ (Real.log x) ^ 30 := by
          exact pow_le_pow_right₀ (by linarith) (by norm_num)
        have hpow5_ge : 1000000000 * (100000000 : ℝ) / c₁ ≤ (Real.log x) ^ 5 := by
          have hc1 : 1000000000 / c₁ ≤ Real.log x := hlog_gec
          have hc4 : (100000000 : ℝ) ≤ (Real.log x) ^ 4 := by
            calc (100000000 : ℝ) = (100 : ℝ) ^ 4 := by norm_num
              _ ≤ (Real.log x) ^ 4 := pow_le_pow_left₀ (by norm_num) hlog_ge100 4
          have hmul := mul_le_mul hc1 hc4 (by norm_num) hlog_pos.le
          have heq : (Real.log x) * (Real.log x) ^ 4 = (Real.log x) ^ 5 := by ring
          have heq2 : (1000000000 / c₁) * (100000000 : ℝ) = 1000000000 * 100000000 / c₁ := by ring
          linarith
        have hstep : 50000 * 512000 * 2 * (Real.log x) ^ 5 ≤ c₁ * (Real.log x) ^ 30 := by
          have h1 : (Real.log x) ^ 30 = (Real.log x) ^ 5 * (Real.log x) ^ 25 := by ring
          have h2 : (1000000000 : ℝ) * (100000000 : ℝ) ≤ c₁ * (Real.log x) ^ 5 := by
            have h2' := (div_le_iff₀ hc₁_pos).mp hpow5_ge
            linarith
          have h3 : (Real.log x) ^ 5 ≤ (Real.log x) ^ 25 :=
            pow_le_pow_right₀ (by linarith) (by norm_num)
          have h4 : (50000 * 512000 * 2 : ℝ) ≤ 1000000000 * 100000000 := by norm_num
          nlinarith [pow_pos hlog_pos 5]
        have hx34 : 0 ≤ x ^ ((3 : ℝ) / 4) := by positivity
        have hrew1 : 50000 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 3 * (512000 * (Real.log x) ^ 2) =
            x ^ ((3 : ℝ) / 4) * (50000 * 512000 * (Real.log x) ^ 5) := by ring
        have hrew2 : c₁ * x ^ ((3 : ℝ) / 4) * ((Real.log x) ^ 30 / 2) =
            x ^ ((3 : ℝ) / 4) * (c₁ * (Real.log x) ^ 30 / 2) := by ring
        rw [hrew1, hrew2]
        apply mul_le_mul_of_nonneg_left _ hx34
        linarith
      have hrew_rhs : ((1 : ℝ) / 2000) * (c₁ / Real.log x) * (x ^ ((3 : ℝ) / 4) / (128 * Real.log x)) =
          c₁ * x ^ ((3 : ℝ) / 4) / (512000 * (Real.log x) ^ 2) +
          c₁ * x ^ ((3 : ℝ) / 4) / (512000 * (Real.log x) ^ 2) := by ring
      have hrew_lhs : (2 : ℝ) * (x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) +
          (4 * x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) +
            132 * x ^ ((3 : ℝ) / 4) * (Real.log x + 1) ^ 2 * (30 * Real.log (Real.log x) + 3)) /
            ((Real.log x) ^ 30 - 1)) =
          (2 : ℝ) * (x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) +
            4 * x ^ ((748 : ℝ) / 1000) * (Real.log x + 1) / ((Real.log x) ^ 30 - 1)) +
          (2 : ℝ) * (132 * x ^ ((3 : ℝ) / 4) * (Real.log x + 1) ^ 2 *
            (30 * Real.log (Real.log x) + 3) / ((Real.log x) ^ 30 - 1)) := by ring
      rw [hrew_lhs, hrew_rhs]
      exact add_le_add hpart1 hpart2
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with x a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X_r, hX_r⟩ := hev
  set X₀ : ℕ := max (max (max X_fB X_T3) (max X_T1 X_TI)) (max X_M (Nat.ceil X_r))
  refine ⟨X₀, le_trans hX_fB (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun X hX => ?_⟩
  have hX_ge_fB : X_fB ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
  have hX_ge_T3 : X_T3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
  have hX_ge_T1 : X_T1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
  have hX_ge_TI : X_TI ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
  have hX_ge_M : X_M ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXr_le : X_r ≤ (X : ℝ) := (Nat.le_ceil X_r).trans
    (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX)
  obtain ⟨hX100k_r, hz0_ge4, hz0_le_P1, hH_ge2, hz2_lt_P14, herrA_sm, herrB_sm⟩ := hX_r (X : ℝ) hXr_le
  have hX100k : 100000 ≤ X := le_trans hX_fB hX_ge_fB
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  intro z₀ H z₁ z₂ f_A f_B
  set D_A := Nat.floor ((X : ℝ) ^ ((56 : ℝ) / 100))
  set D_B := Nat.floor ((X : ℝ) ^ ((498 : ℝ) / 1000))
  have hz0_ge3 : 3 ≤ z₀ := Nat.le_floor (by norm_num; linarith)
  have hH_ge1 : 1 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hboxP1_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (boxP1 X : ℝ) := by
    unfold boxP1
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 4))
    have h16 : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by linarith
    have hdiv : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) / 4) - 1 ≤
        ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) := by
      have hnat : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) ≤
          4 * (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4) + 3 := by omega
      have hcast : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤
          4 * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hnat
      linarith
    linarith
  have hz0_le_boxP1 : z₀ ≤ boxP1 X := by
    have h1 : (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := Nat.floor_le (by positivity)
    exact_mod_cast h1.trans (hz0_le_P1.trans hboxP1_ge)
  have hz2_lt_boxP1_4 : z₂ < (boxP1 X) ^ 4 := by
    have h1 : (z₂ : ℝ) ≤ (X : ℝ) ^ ((2505 : ℝ) / 10000) := Nat.floor_le (by positivity)
    have h2 : ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) ^ 4 ≤ ((boxP1 X : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hboxP1_ge 4
    have hlt : (z₂ : ℝ) < ((boxP1 X ^ 4 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hlt
  have hdiag_zero : ∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime, (f_A p + f_B p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_lt : p < (boxP1 X) ^ 4 := by omega
    have hA0 : f_A p = 0 := by
      dsimp only [f_A]; rw [boxPrimeCount_eq_zero_of_lt_boxP1_pow4 hp_lt]; norm_num
    have hB0 : f_B p = 0 := boxRoughSeqPiecewise_eq_zero_of_lt_boxP1_pow4 hX100k hp_lt
    linarith
  have hfA_nn : ∀ n, 0 ≤ f_A n := fun n => Nat.cast_nonneg _
  have hfB_nn : ∀ n, 0 ≤ f_B n := fun n => boxRoughSeqPiecewise_nonneg X z₀ H n
  have hfA_even : ∀ n, 2 ∣ n → f_A n = 0 := fun n hn => by
    dsimp only [f_A]; rw [boxPrimeCount_eq_zero_of_even hX100k hn]; norm_num
  have hfB_even : ∀ n, 2 ∣ n → f_B n = 0 := fun n hn =>
    boxRoughSeqPiecewise_eq_zero_of_even hz0_ge3 hn
  have hM_nn : 0 ≤ boxMainTerm X := by unfold boxMainTerm; positivity
  have hT3_bd := hT3 X hX_ge_T3 f_A f_B (boxMainTerm X) hfA_nn hfB_nn hfA_even hfB_even hM_nn
  rw [hdiag_zero, add_zero] at hT3_bd
  have hT1_bd := hT1 X hX_ge_T1 f_A f_B (boxMainTerm X) hfA_nn hfB_nn hfA_even hfB_even hM_nn
  have hS_fB := hfB X hX_ge_fB
  -- Bound Type I error sums for f_A (at D_A and D_B) and f_B (at D_B)
  have hDB_ge1 : 1 ≤ D_B := Nat.le_floor (Real.one_le_rpow hXge1 (by norm_num))
  have hDA_ge1 : 1 ≤ D_A := Nat.le_floor (Real.one_le_rpow hXge1 (by norm_num))
  have hDB_le_DA : D_B ≤ D_A :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hXge1 (by norm_num))
  have herrA_DA : (∑ d ∈ oddSqfModuli D_A,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_A n) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤ (X : ℝ) ^ ((74 : ℝ) / 100) := by
    have h := hTI_A X hX_ge_TI D_A hDA_ge1 le_rfl
    simpa [f_A] using h
  have herrA_DB : (∑ d ∈ oddSqfModuli D_B,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_A n) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤ (X : ℝ) ^ ((74 : ℝ) / 100) := by
    have h := hTI_A X hX_ge_TI D_B hDB_ge1 hDB_le_DA
    simpa [f_A] using h
  have herrB_DB : (∑ d ∈ oddSqfModuli D_B,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_B n) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤
      (X : ℝ) ^ ((748 : ℝ) / 1000) * (Real.log (X : ℝ) + 1) +
        (4 * (X : ℝ) ^ ((748 : ℝ) / 1000) * (Real.log (X : ℝ) + 1) +
          132 * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ) + 1) ^ 2 *
            (30 * Real.log (Real.log (X : ℝ)) + 3)) /
          ((Real.log (X : ℝ)) ^ 30 - 1) := by
    have hraw := boxRoughSeqPiecewise_typeI_error_sum_bound hX100k hz0_ge3 hz0_le_boxP1 hH_ge1 hDB_ge1
    have hDB_le : (D_B : ℝ) ≤ (X : ℝ) ^ ((498 : ℝ) / 1000) := Nat.floor_le (by positivity)
    have hlogDB_le : Real.log (D_B : ℝ) ≤ Real.log (X : ℝ) := by
      have h1 : (D_B : ℝ) ≤ (X : ℝ) := hDB_le.trans (by
        calc (X : ℝ) ^ ((498 : ℝ) / 1000) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hXge1 (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _)
      exact Real.log_le_log (by exact_mod_cast hDB_ge1) h1
    have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      unfold boxP2
      have h1 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) :=
        Nat.div_le_self _ _
      exact (by exact_mod_cast h1 : (boxP2 X : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hK_le : (boxK X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      unfold boxK
      have h1 : (Nat.sqrt X / 4 : ℕ) ≤ Nat.sqrt X := Nat.div_le_self _ _
      have h2 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le, sq]; exact_mod_cast Nat.sqrt_le X
      rw [Real.sqrt_eq_rpow] at h2
      exact (by exact_mod_cast h1 : (boxK X : ℝ) ≤ (Nat.sqrt X : ℝ)).trans h2
    have hR_le : ((boxRoughs X z₀).card : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have hsub : boxRoughs X z₀ ⊆ Finset.Icc 1 (boxP2 X) := by
        intro b hb
        have hm := (mem_boxRoughs_iff.mp hb).1
        simp only [Finset.mem_Icc] at hm ⊢
        have hP1 : 4 ≤ boxP1 X := (box_params_ge hX100k).1
        exact ⟨by omega, hm.2⟩
      have hc : (boxRoughs X z₀).card ≤ boxP2 X := by
        have := Finset.card_le_card hsub; rwa [Nat.card_Icc] at this
      exact (by exact_mod_cast hc : ((boxRoughs X z₀).card : ℝ) ≤ (boxP2 X : ℝ)).trans hP2_le
    have hpow748 : (X : ℝ) ^ ((498 : ℝ) / 1000) * (X : ℝ) ^ ((1 : ℝ) / 4) =
        (X : ℝ) ^ ((748 : ℝ) / 1000) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    have hpow34 : (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) =
        (X : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    have hz0_ge : (Real.log (X : ℝ)) ^ 30 - 1 ≤ (z₀ : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((Real.log (X : ℝ)) ^ 30)
      dsimp only [z₀]; linarith
    have hlogz0_le : Real.log (z₀ : ℝ) ≤ 30 * Real.log (Real.log (X : ℝ)) := by
      have h1 : (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := Nat.floor_le (by positivity)
      have h2 := Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) h1
      rwa [Real.log_pow] at h2
    have hlogDB_nn : 0 ≤ Real.log (D_B : ℝ) + 1 := by
      have : 0 ≤ Real.log (D_B : ℝ) := Real.log_nonneg (by exact_mod_cast hDB_ge1); linarith
    have ht1 : (D_B : ℝ) * (Real.log (D_B : ℝ) + 1) * ((boxRoughs X z₀).card : ℝ) ≤
        (X : ℝ) ^ ((748 : ℝ) / 1000) * (Real.log (X : ℝ) + 1) := by
      have hm1 : (D_B : ℝ) * ((boxRoughs X z₀).card : ℝ) ≤ (X : ℝ) ^ ((748 : ℝ) / 1000) := by
        rw [← hpow748]; exact mul_le_mul hDB_le hR_le (Nat.cast_nonneg _) (by positivity)
      calc (D_B : ℝ) * (Real.log (D_B : ℝ) + 1) * ((boxRoughs X z₀).card : ℝ)
          = ((D_B : ℝ) * ((boxRoughs X z₀).card : ℝ)) * (Real.log (D_B : ℝ) + 1) := by ring
        _ ≤ (X : ℝ) ^ ((748 : ℝ) / 1000) * (Real.log (X : ℝ) + 1) :=
            mul_le_mul hm1 (by linarith) hlogDB_nn (by positivity)
    have ht2_num : 4 * (boxP2 X : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 1) +
        132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D_B : ℝ) + 1) ^ 2 *
          (Real.log (z₀ : ℝ) + 3) ≤
        4 * (X : ℝ) ^ ((748 : ℝ) / 1000) * (Real.log (X : ℝ) + 1) +
        132 * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ) + 1) ^ 2 *
          (30 * Real.log (Real.log (X : ℝ)) + 3) := by
      have ha : 4 * (boxP2 X : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 1) ≤
          4 * (X : ℝ) ^ ((748 : ℝ) / 1000) * (Real.log (X : ℝ) + 1) := by
        have hm : (boxP2 X : ℝ) * (D_B : ℝ) ≤ (X : ℝ) ^ ((748 : ℝ) / 1000) := by
          rw [← hpow748, mul_comm ((X : ℝ) ^ ((498 : ℝ) / 1000))]
          exact mul_le_mul hP2_le hDB_le (Nat.cast_nonneg _) (by positivity)
        calc 4 * (boxP2 X : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 1)
            = 4 * ((boxP2 X : ℝ) * (D_B : ℝ)) * (Real.log (D_B : ℝ) + 1) := by ring
          _ ≤ 4 * (X : ℝ) ^ ((748 : ℝ) / 1000) * (Real.log (X : ℝ) + 1) :=
              mul_le_mul (by linarith) (by linarith) hlogDB_nn (by positivity)
      have hb : 132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D_B : ℝ) + 1) ^ 2 *
          (Real.log (z₀ : ℝ) + 3) ≤
          132 * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ) + 1) ^ 2 *
            (30 * Real.log (Real.log (X : ℝ)) + 3) := by
        have hm1 : (boxP2 X : ℝ) * (boxK X : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← hpow34]; exact mul_le_mul hP2_le hK_le (Nat.cast_nonneg _) (by positivity)
        have hm2 : (Real.log (D_B : ℝ) + 1) ^ 2 ≤ (Real.log (X : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ hlogDB_nn (by linarith) 2
        have hlogz0_nn : 0 ≤ Real.log (z₀ : ℝ) + 3 := by
          have : 0 ≤ Real.log (z₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀)); linarith
        have hm3 : (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D_B : ℝ) + 1) ^ 2 ≤
            (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ) + 1) ^ 2 :=
          mul_le_mul hm1 hm2 (sq_nonneg _) (by positivity)
        calc 132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D_B : ℝ) + 1) ^ 2 *
              (Real.log (z₀ : ℝ) + 3)
            = 132 * ((boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D_B : ℝ) + 1) ^ 2) *
              (Real.log (z₀ : ℝ) + 3) := by ring
          _ ≤ 132 * ((X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ) + 1) ^ 2) *
              (30 * Real.log (Real.log (X : ℝ)) + 3) :=
              mul_le_mul (by linarith) (by linarith) hlogz0_nn (by positivity)
          _ = 132 * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ) + 1) ^ 2 *
              (30 * Real.log (Real.log (X : ℝ)) + 3) := by ring
      linarith
    have ht2 : (4 * (boxP2 X : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 1) +
        132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D_B : ℝ) + 1) ^ 2 *
          (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ) ≤
        (4 * (X : ℝ) ^ ((748 : ℝ) / 1000) * (Real.log (X : ℝ) + 1) +
          132 * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ) + 1) ^ 2 *
            (30 * Real.log (Real.log (X : ℝ)) + 3)) / ((Real.log (X : ℝ)) ^ 30 - 1) := by
      have hden_pos : (0 : ℝ) < (Real.log (X : ℝ)) ^ 30 - 1 := by linarith
      calc _ ≤ (4 * (X : ℝ) ^ ((748 : ℝ) / 1000) * (Real.log (X : ℝ) + 1) +
            132 * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ) + 1) ^ 2 *
              (30 * Real.log (Real.log (X : ℝ)) + 3)) / (z₀ : ℝ) :=
            div_le_div_of_nonneg_right ht2_num (by exact_mod_cast (by omega : 0 ≤ z₀))
        _ ≤ _ := div_le_div_of_nonneg_left (by
              have hll : 0 ≤ Real.log (Real.log (X : ℝ)) := by
                have hgt1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
                  by_contra hlt; push Not at hlt
                  have : (Real.log (X : ℝ)) ^ 30 ≤ 1 := by
                    exact pow_le_one₀ hlogX_pos.le hlt.le
                  linarith
                exact Real.log_nonneg hgt1
              positivity) hden_pos hz0_ge
    exact hraw.trans (add_le_add ht1 ht2)
  have hW_lo : c₁ / Real.log (X : ℝ) ≤ sieveProd (Nat.sqrt X + 1) := by
    have hsq5 : 5 ≤ Nat.sqrt X + 1 := by
      have : 300 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
      omega
    have h1 := (hW_glob (Nat.sqrt X + 1) hsq5).1
    have hlog_le : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
      have hsq_le : Nat.sqrt X + 1 ≤ X := by
        have h := Nat.sqrt_le_self X
        have : Nat.sqrt X < X := by
          by_contra hge; push Not at hge
          have hsq : X * X ≤ X := by
            have := Nat.sqrt_le X; nlinarith
          nlinarith
        omega
      exact Real.log_le_log (by positivity) (by exact_mod_cast hsq_le)
    have hlogsq_pos : 0 < Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt X + 1))
    exact (div_le_div_of_nonneg_left hc₁_pos.le hlogsq_pos hlog_le).trans h1
  have hWM_lo : (c₁ / Real.log (X : ℝ)) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ))) ≤
      sieveProd (Nat.sqrt X + 1) * boxMainTerm X :=
    mul_le_mul hW_lo (hM_lo X hX_ge_M) (by positivity) (sieveProd_pos _).le
  have herr_tot :
      (∑ d ∈ oddSqfModuli D_A,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_A n) -
          ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) +
      (∑ d ∈ oddSqfModuli D_B,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_B n) -
          ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) +
      (∑ d ∈ oddSqfModuli D_B,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_A n) -
          ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) +
      (∑ d ∈ oddSqfModuli D_B,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_B n) -
          ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤
      ((1 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by
    have hsum_le :
        (∑ d ∈ oddSqfModuli D_A,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_A n) -
            ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) +
        (∑ d ∈ oddSqfModuli D_B,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_B n) -
            ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) +
        (∑ d ∈ oddSqfModuli D_B,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_A n) -
            ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) +
        (∑ d ∈ oddSqfModuli D_B,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f_B n) -
            ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤
        ((1 : ℝ) / 1000) * ((c₁ / Real.log (X : ℝ)) *
          ((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ)))) := by
      linarith
    have hmul : ((1 : ℝ) / 1000) * ((c₁ / Real.log (X : ℝ)) *
        ((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ)))) ≤
        ((1 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by
      have := mul_le_mul_of_nonneg_left hWM_lo (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 1000)
      linarith
    exact hsum_le.trans hmul
  have hT1_lo := (abs_le.mp hT1_bd).1
  have hWM_nn : 0 ≤ sieveProd (Nat.sqrt X + 1) * boxMainTerm X :=
    mul_nonneg (sieveProd_pos _).le hM_nn
  dsimp only [z₀, H, z₁, z₂, f_A, f_B, D_A, D_B] at hS_fB hT3_bd hT1_lo herr_tot ⊢
  linarith

end AssemblyReduction

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
