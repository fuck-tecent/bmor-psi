import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.Goldbach.MertensSmallRangeCert
import Conjectures.Goldbach.Dusart1999ExplicitNthPrimeBounds.SieveCert

/-!
# Analytic Tail Proofs for Dusart (1999) via Schoenfeld's RH Prime-Counting Bound

Reuses the verified modules:
- `Conjectures.Goldbach.RhSchoenfeldPiAssembly` (together with `Main`'s `LFunction_ne_zero_of_half_lt_re`)
- `Conjectures.Goldbach.MertensSmallRangeCert` (`MertensGamma.gamma_bounds`)

Proves:
1. `dusart_upper_ge_450`: `Nat.nth Nat.Prime (n - 1) < n * (log n + log (log n))` for all `n ≥ 450`.
2. `dusart_lower_ge_2600000`: `n * (log n + log (log n) - 1) < Nat.nth Nat.Prime (n - 1)` for all `n ≥ 2600000`.
-/

namespace Dusart1999

open Real Finset Filter

noncomputable def li2 : ℝ :=
  Real.eulerMascheroniConstant + Real.log (Real.log 2) +
    ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))

/-! ### Part 1: Schoenfeld's RH bound on Nat.primeCounting and bounds on li(2) -/

private lemma schoenfeld_pi_bound {x : ℝ} (hx : 2657 ≤ x) :
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2)| ≤
      Real.sqrt x * Real.log x / (8 * Real.pi) := by
  have h := Conjectures.Goldbach.RhSchoenfeldPiAssembly LFunction_ne_zero_of_half_lt_re x hx
  have hcard : (((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have hnat : ((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card = Nat.primeCounting ⌊x⌋₊ := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    exact_mod_cast hnat
  rw [hcard] at h
  exact h

private lemma li2_bounds : (1 : ℝ) ≤ li2 ∧ li2 ≤ (105 : ℝ) / 100 := by
  have hγ := SmallRangeInputs.MertensGamma.gamma_bounds
  have hl2_lo : (693147 : ℝ) / 1000000 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (693148 : ℝ) / 1000000 := by linarith only [Real.log_two_lt_d9]
  have hll2_lo : -(3666 : ℝ) / 10000 ≤ Real.log (Real.log 2) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hl2_lo]), neg_div, Real.exp_neg]
    have hsum := Real.sum_le_exp_of_nonneg (x := (3666 : ℝ) / 10000) (by norm_num) 5
    have hexp_ge : (144270 : ℝ) / 100000 ≤ Real.exp ((3666 : ℝ) / 10000) := by
      have hnum : (144270 : ℝ) / 100000 ≤
          ∑ k ∈ Finset.range 5, ((3666 : ℝ) / 10000) ^ k / (k.factorial : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
        norm_num
      exact hnum.trans hsum
    have hinv : (Real.exp ((3666 : ℝ) / 10000))⁻¹ ≤ ((144270 : ℝ) / 100000)⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_ge
    have hnum2 : ((144270 : ℝ) / 100000)⁻¹ ≤ (693147 : ℝ) / 1000000 := by norm_num
    linarith only [hinv, hnum2, hl2_lo]
  have hll2_hi : Real.log (Real.log 2) ≤ -(3665 : ℝ) / 10000 := by
    rw [Real.log_le_iff_le_exp (by linarith only [hl2_lo]), neg_div, Real.exp_neg]
    have habs : |(3665 : ℝ) / 10000| ≤ 1 := by norm_num
    have hb := Real.exp_bound habs (n := 5) (by norm_num)
    have hinner : |(3665 : ℝ) / 10000| = (3665 : ℝ) / 10000 := by norm_num
    rw [hinner] at hb
    have hexp_le : Real.exp ((3665 : ℝ) / 10000) ≤ (144269 : ℝ) / 100000 := by
      have h1 : Real.exp ((3665 : ℝ) / 10000) ≤
          (∑ k ∈ Finset.range 5, ((3665 : ℝ) / 10000) ^ k / (k.factorial : ℝ)) +
            ((3665 : ℝ) / 10000) ^ 5 * ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * 5)) := by
        linarith only [(abs_le.mp hb).2]
      have hnum : (∑ k ∈ Finset.range 5, ((3665 : ℝ) / 10000) ^ k / (k.factorial : ℝ)) +
          ((3665 : ℝ) / 10000) ^ 5 * ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * 5)) ≤
          (144269 : ℝ) / 100000 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
        norm_num
      exact h1.trans hnum
    have hinv : ((144269 : ℝ) / 100000)⁻¹ ≤ (Real.exp ((3665 : ℝ) / 10000))⁻¹ :=
      (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp_le
    have hnum2 : (693148 : ℝ) / 1000000 ≤ ((144269 : ℝ) / 100000)⁻¹ := by norm_num
    linarith only [hinv, hnum2, hl2_hi]
  -- Bound the tsum ∑' k, (log 2)^(k+1) / ((k+1)*(k+1)!)
  let term : ℕ → ℝ := fun k => (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
  have hterm_nn : ∀ k, 0 ≤ term k := fun k => by
    dsimp [term]; exact div_nonneg (pow_nonneg (by linarith only [hl2_lo]) _) (by positivity)
  have hterm_le_geom : ∀ k, term k ≤ (Real.log 2) ^ (k + 1) := fun k => by
    dsimp [term]
    have hden : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have h2 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      nlinarith only [h1, h2]
    exact div_le_self (pow_nonneg (by linarith only [hl2_lo]) _) hden
  have hsumm : Summable term := by
    have hg : Summable (fun k : ℕ => (Real.log 2) ^ (k + 1)) :=
      (summable_geometric_of_lt_one (by linarith only [hl2_lo]) (by linarith only [hl2_hi])).mul_left (Real.log 2) |>.congr
        (fun k => by rw [pow_succ'])
    exact Summable.of_nonneg_of_le hterm_nn hterm_le_geom hg
  have htsum_lo : (831 : ℝ) / 1000 ≤ ∑' k, term k := by
    have h1 := hsumm.sum_le_tsum (Finset.range 3) (fun k _ => hterm_nn k)
    have h2 : (831 : ℝ) / 1000 ≤ ∑ k ∈ Finset.range 3, term k := by
      simp only [term, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_one, Nat.cast_one, zero_add]
      have ha : (693147 : ℝ) / 1000000 ≤ Real.log 2 := hl2_lo
      have hb : ((693147 : ℝ) / 1000000) ^ 2 ≤ (Real.log 2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) ha 2
      have hc : ((693147 : ℝ) / 1000000) ^ 3 ≤ (Real.log 2) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) ha 3
      norm_num at hb hc ⊢
      linarith only [ha, hb, hc]
    exact h2.trans h1
  have htsum_hi : (∑' k, term k) ≤ (837 : ℝ) / 1000 := by
    have hsplit := (hsumm.sum_add_tsum_nat_add 4).symm
    have htail_le : (∑' k, term (k + 4)) ≤ (Real.log 2) ^ 5 / (600 * (1 - Real.log 2)) := by
      have hdom : ∀ k, term (k + 4) ≤ ((Real.log 2) ^ 5 / 600) * (Real.log 2) ^ k := by
        intro k
        dsimp [term]
        have hpow : (Real.log 2) ^ (k + 4 + 1) = (Real.log 2) ^ 5 * (Real.log 2) ^ k := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, mul_div_right_comm]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith only [hl2_lo]) k)
        have hden : (600 : ℝ) ≤ ((k + 4 + 1 : ℕ) : ℝ) * ((k + 4 + 1).factorial : ℝ) := by
          have h1 : (5 : ℝ) ≤ ((k + 4 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ k + 4 + 1)
          have h2 : (120 : ℝ) ≤ ((k + 4 + 1).factorial : ℝ) := by
            have : Nat.factorial 5 ≤ Nat.factorial (k + 4 + 1) := Nat.factorial_le (by omega)
            have h5 : Nat.factorial 5 = 120 := by decide
            rw [h5] at this; exact_mod_cast this
          nlinarith only [h1, h2]
        exact div_le_div_of_nonneg_left (pow_nonneg (by linarith only [hl2_lo]) 5) (by norm_num) hden
      have hg : Summable (fun k : ℕ => ((Real.log 2) ^ 5 / 600) * (Real.log 2) ^ k) :=
        (summable_geometric_of_lt_one (by linarith only [hl2_lo]) (by linarith only [hl2_hi])).mul_left _
      have h1 := Summable.tsum_le_tsum hdom (hsumm.comp_injective (add_left_injective 4)) hg
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by linarith only [hl2_lo]) (by linarith only [hl2_hi])] at h1
      have heq : (Real.log 2) ^ 5 / 600 * (1 - Real.log 2)⁻¹ = (Real.log 2) ^ 5 / (600 * (1 - Real.log 2)) := by
        rw [← div_eq_mul_inv, div_div]
      linarith only [h1, heq]
    have hhead : (∑ k ∈ Finset.range 4, term k) ≤ (835 : ℝ) / 1000 := by
      simp only [term, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_one, Nat.cast_one, zero_add]
      have h1 : Real.log 2 ≤ (693148 : ℝ) / 1000000 := hl2_hi
      have h2 : (Real.log 2) ^ 2 ≤ ((693148 : ℝ) / 1000000) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hl2_lo]) h1 2
      have h3 : (Real.log 2) ^ 3 ≤ ((693148 : ℝ) / 1000000) ^ 3 :=
        pow_le_pow_left₀ (by linarith only [hl2_lo]) h1 3
      have h4 : (Real.log 2) ^ 4 ≤ ((693148 : ℝ) / 1000000) ^ 4 :=
        pow_le_pow_left₀ (by linarith only [hl2_lo]) h1 4
      norm_num at h2 h3 h4 ⊢
      linarith only [h1, h2, h3, h4]
    have htail_num : (Real.log 2) ^ 5 / (600 * (1 - Real.log 2)) ≤ (2 : ℝ) / 1000 := by
      have h5 : (Real.log 2) ^ 5 ≤ ((7 : ℝ) / 10) ^ 5 :=
        pow_le_pow_left₀ (by linarith only [hl2_lo]) (by linarith only [hl2_hi]) 5
      have hden : (180 : ℝ) ≤ 600 * (1 - Real.log 2) := by linarith only [hl2_hi]
      rw [div_le_iff₀ (by linarith only [hden])]
      norm_num at h5 ⊢
      linarith only [h5, hden]
    linarith only [hsplit, hhead, htail_le, htail_num]
  unfold li2
  constructor <;> linarith only [hγ.1, hγ.2, hll2_lo, hll2_hi, htsum_lo, htsum_hi]

/-! ### Part 2: Elementary bounds on Li(x) = ∫_2^x dt / log t + li2 -/

private lemma inv_log_continuousOn {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc a b) := by
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith only [ht1])) hlog).continuousWithinAt

private lemma hasDerivAt_div_log_pow {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => x / (Real.log x) ^ k)
      (1 / (Real.log t) ^ k - (k : ℝ) / (Real.log t) ^ (k + 1)) t := by
  have ht0 : 0 < t := by linarith only [ht]
  have hlog : 0 < Real.log t := Real.log_pos ht
  have hd_pow : HasDerivAt (fun x : ℝ => (Real.log x) ^ k) ((k : ℝ) * (Real.log t) ^ (k - 1) * t⁻¹) t :=
    (Real.hasDerivAt_log ht0.ne').pow k
  have hd : HasDerivAt (fun x : ℝ => x / (Real.log x) ^ k)
      ((1 * (Real.log t) ^ k - t * ((k : ℝ) * (Real.log t) ^ (k - 1) * t⁻¹)) / ((Real.log t) ^ k) ^ 2) t :=
    (hasDerivAt_id t).div hd_pow (pow_ne_zero k hlog.ne')
  convert hd using 1
  have hpow : (Real.log t) ^ k = (Real.log t) ^ (k - 1) * Real.log t := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hpow2 : (Real.log t) ^ (k + 1) = (Real.log t) ^ k * Real.log t := pow_succ _ _
  field_simp [ht0.ne', hlog.ne']
  rw [hpow2, hpow]
  ring

private lemma li_lower_bound {x : ℝ} (hx : 2 ≤ x) :
    x / Real.log x + x / (Real.log x) ^ 2 - (71 : ℝ) / 10 ≤
      (∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2 := by
  let G : ℝ → ℝ := fun t => t / Real.log t + t / (Real.log t) ^ 2
  let G' : ℝ → ℝ := fun t => 1 / Real.log t - 2 / (Real.log t) ^ 3
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt G (G' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith only [ht.1]
    have h1 : HasDerivAt (fun x : ℝ => x / Real.log x) (1 / Real.log t - 1 / (Real.log t) ^ 2) t := by
      simpa only [pow_one, Nat.cast_one] using hasDerivAt_div_log_pow (k := 1) le_rfl ht1
    have h2 : HasDerivAt (fun x : ℝ => x / (Real.log x) ^ 2) (1 / (Real.log t) ^ 2 - 2 / (Real.log t) ^ 3) t := by
      simpa only [Nat.cast_ofNat] using hasDerivAt_div_log_pow (k := 2) (by decide) ht1
    have hadd : HasDerivAt G ((1 / Real.log t - 1 / (Real.log t) ^ 2) + (1 / (Real.log t) ^ 2 - 2 / (Real.log t) ^ 3)) t :=
      h1.add h2
    convert hadd using 1
    dsimp [G']; ring
  have hcontG' : ContinuousOn G' (Set.uIcc (2 : ℝ) x) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith only [ht.1]
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    exact ((continuousAt_const.div (Real.continuousAt_log (by linarith only [ht1])) hlog).sub
      (continuousAt_const.div ((Real.continuousAt_log (by linarith only [ht1])).pow 3)
        (pow_ne_zero 3 hlog))).continuousWithinAt
  have hftc : (∫ t in (2 : ℝ)..x, G' t) = G x - G 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcontG'.intervalIntegrable)
  have hmono : (∫ t in (2 : ℝ)..x, G' t) ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t := by
    refine intervalIntegral.integral_mono_on hx hcontG'.intervalIntegrable
      (inv_log_continuousOn (by norm_num) hx).intervalIntegrable fun t ht => ?_
    have hlog : 0 < Real.log t := Real.log_pos (by linarith only [ht.1])
    dsimp [G']
    have hpos : 0 ≤ 2 / (Real.log t) ^ 3 := by positivity
    linarith only [hpos]
  have hG2 : G 2 ≤ (71 : ℝ) / 10 := by
    dsimp [G]
    have hl2 : (693 : ℝ) / 1000 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have h1 : 2 / Real.log 2 ≤ 2 / ((693 : ℝ) / 1000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl2
    have h2 : 2 / (Real.log 2) ^ 2 ≤ 2 / ((693 : ℝ) / 1000) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by norm_num) hl2 2)
    norm_num at h1 h2 ⊢
    linarith only [h1, h2]
  have hli2 := li2_bounds.1
  dsimp [G] at hftc
  linarith only [hftc, hmono, hG2, hli2]

private lemma integral_inv_log_head_le :
    (∫ t in (2 : ℝ)..(Real.exp 9), 1 / Real.log t) ≤ 1077 := by
  -- Split [2, exp 9] into [2, exp 1] and [exp(k/2), exp((k+1)/2)] for k = 2..17
  have hint_step : ∀ a b : ℝ, 1 < a → a ≤ b →
      (∫ t in a..b, 1 / Real.log t) ≤ (b - a) / Real.log a := by
    intro a b ha hab
    have h1 : (∫ t in a..b, 1 / Real.log t) ≤ ∫ _t in a..b, 1 / Real.log a := by
      refine intervalIntegral.integral_mono_on hab (inv_log_continuousOn ha hab).intervalIntegrable
        intervalIntegrable_const fun t ht => ?_
      exact div_le_div_of_nonneg_left zero_le_one (Real.log_pos ha)
        (Real.log_le_log (by linarith only [ha]) ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith only [h1, show (b - a) * (1 / Real.log a) = (b - a) / Real.log a by ring]
  have hsplit : ∀ m : ℕ, 2 ≤ m →
      (∫ t in (2 : ℝ)..(Real.exp ((m : ℝ) / 2)), 1 / Real.log t) ≤
        (Real.exp 1 - 2) / Real.log 2 +
        ∑ k ∈ Finset.Ico 2 m, (Real.exp (((k + 1 : ℕ) : ℝ) / 2) - Real.exp ((k : ℝ) / 2)) / ((k : ℝ) / 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Nat.cast_ofNat, Finset.Ico_self, Finset.sum_empty, add_zero]
      rw [show (2 : ℝ) / 2 = 1 by norm_num]
      exact hint_step 2 (Real.exp 1) (by norm_num) (by linarith only [Real.exp_one_gt_d9])
    | succ m hm ih =>
      have h1 : Real.exp ((m : ℝ) / 2) ≤ Real.exp (((m + 1 : ℕ) : ℝ) / 2) :=
        Real.exp_le_exp.mpr (by push_cast; linarith)
      have hm_ge2 : (2 : ℝ) ≤ Real.exp ((m : ℝ) / 2) := by
        have h1m : (1 : ℝ) ≤ (m : ℝ) / 2 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith only [this]
        have := Real.exp_le_exp.mpr h1m
        linarith only [this, Real.exp_one_gt_d9]
      have hm1 : (1 : ℝ) < Real.exp ((m : ℝ) / 2) := by linarith only [hm_ge2]
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (inv_log_continuousOn (a := 2) (b := Real.exp ((m : ℝ) / 2)) (by norm_num) hm_ge2).intervalIntegrable
        (inv_log_continuousOn (a := Real.exp ((m : ℝ) / 2)) (b := Real.exp (((m + 1 : ℕ) : ℝ) / 2)) hm1 h1).intervalIntegrable
      have hstep := hint_step (Real.exp ((m : ℝ) / 2)) (Real.exp (((m + 1 : ℕ) : ℝ) / 2)) hm1 h1
      rw [Real.log_exp] at hstep
      have hIco : Finset.Ico 2 (m + 1) = insert m (Finset.Ico 2 m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : m ∉ Finset.Ico 2 m := by simp only [Finset.mem_Ico]; omega
      rw [← hadd, hIco, Finset.sum_insert hnot]
      linarith only [ih, hstep]
  have h18 := hsplit 18 (by decide)
  rw [show ((18 : ℕ) : ℝ) / 2 = 9 by norm_num] at h18
  -- Evaluate the finite sum using e^(1/2) ∈ [1.64871, 1.64873]
  have he_half_lo : (164871 : ℝ) / 100000 ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 7
    have hnum : (164871 : ℝ) / 100000 ≤ ∑ k ∈ Finset.range 7, ((1 / 2 : ℝ)) ^ k / (k.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
      norm_num
    exact hnum.trans h
  have he_half_hi : Real.exp (1 / 2 : ℝ) ≤ (164873 : ℝ) / 100000 := by
    have habs : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
    have hb := Real.exp_bound habs (n := 7) (by norm_num)
    have hinner : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hinner] at hb
    have h1 : Real.exp (1 / 2 : ℝ) ≤ (∑ k ∈ Finset.range 7, (1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) +
        (1 / 2 : ℝ) ^ 7 * ((Nat.succ 7 : ℝ) / ((Nat.factorial 7 : ℝ) * 7)) := by
      linarith only [(abs_le.mp hb).2]
    have hnum : (∑ k ∈ Finset.range 7, (1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) +
        (1 / 2 : ℝ) ^ 7 * ((Nat.succ 7 : ℝ) / ((Nat.factorial 7 : ℝ) * 7)) ≤ (164873 : ℝ) / 100000 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
      norm_num
    exact h1.trans hnum
  have hterm_le : ∀ k ∈ Finset.Ico 2 18,
      (Real.exp (((k + 1 : ℕ) : ℝ) / 2) - Real.exp ((k : ℝ) / 2)) / ((k : ℝ) / 2) ≤
        ((164873 : ℝ) / 100000) ^ k * ((64873 : ℝ) / 100000) / ((k : ℝ) / 2) := by
    intro k hk
    have hfactor : Real.exp (((k + 1 : ℕ) : ℝ) / 2) - Real.exp ((k : ℝ) / 2) =
        (Real.exp (1 / 2 : ℝ)) ^ k * (Real.exp (1 / 2 : ℝ) - 1) := by
      have hk1 : Real.exp (((k + 1 : ℕ) : ℝ) / 2) = (Real.exp (1 / 2 : ℝ)) ^ k * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      have hk0 : Real.exp ((k : ℝ) / 2) = (Real.exp (1 / 2 : ℝ)) ^ k := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hk1, hk0]; ring
    rw [hfactor]
    have hkpos : (0 : ℝ) < (k : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      linarith only [this]
    apply div_le_div_of_nonneg_right _ hkpos.le
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le he_half_hi k)
      (by linarith only [he_half_hi]) (by linarith only [he_half_lo]) (by positivity)
  have hsum_le : (∑ k ∈ Finset.Ico (2 : ℕ) 18,
        (Real.exp (((k + 1 : ℕ) : ℝ) / 2) - Real.exp ((k : ℝ) / 2)) / ((k : ℝ) / 2)) ≤ 1075 := by
    have h1 := Finset.sum_le_sum hterm_le
    have h2 : (∑ k ∈ Finset.Ico (2 : ℕ) 18,
        ((164873 : ℝ) / 100000) ^ k * ((64873 : ℝ) / 100000) / ((k : ℝ) / 2)) ≤ 1075 := by
      have hIco : Finset.Ico (2 : ℕ) 18 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} := by decide
      rw [hIco]
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    exact h1.trans h2
  have hhead : (Real.exp 1 - 2) / Real.log 2 ≤ 2 := by
    have h1 : Real.exp 1 - 2 ≤ 72 / 100 := by linarith only [Real.exp_one_lt_d9]
    have h2 : (69 : ℝ) / 100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    rw [div_le_iff₀ (by linarith only [h2])]
    linarith only [h1, h2]
  linarith only [h18, hsum_le, hhead]

private lemma li_upper_bound {x : ℝ} (hx : Real.exp 9 ≤ x) :
    (∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2 ≤
      x / Real.log x + x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3 +
        6 * x / (Real.log x) ^ 4 + 60 * x / (Real.log x) ^ 5 + 100 := by
  let F : ℝ → ℝ := fun t =>
    t / Real.log t + t / (Real.log t) ^ 2 + 2 * (t / (Real.log t) ^ 3) +
      6 * (t / (Real.log t) ^ 4) + 60 * (t / (Real.log t) ^ 5)
  let F' : ℝ → ℝ := fun t => 1 / Real.log t + (36 * Real.log t - 300) / (Real.log t) ^ 6
  have he9_gt1 : (1 : ℝ) < Real.exp 9 := by rw [Real.one_lt_exp_iff]; norm_num
  have hderiv : ∀ t ∈ Set.uIcc (Real.exp 9) x, HasDerivAt F (F' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := lt_of_lt_of_le he9_gt1 ht.1
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 : HasDerivAt (fun x : ℝ => x / Real.log x) (1 / Real.log t - 1 / (Real.log t) ^ 2) t := by
      simpa only [pow_one, Nat.cast_one] using hasDerivAt_div_log_pow (k := 1) le_rfl ht1
    have h2 : HasDerivAt (fun x : ℝ => x / (Real.log x) ^ 2) (1 / (Real.log t) ^ 2 - 2 / (Real.log t) ^ 3) t := by
      simpa only [Nat.cast_ofNat] using hasDerivAt_div_log_pow (k := 2) (by decide) ht1
    have h3 : HasDerivAt (fun x : ℝ => 2 * (x / (Real.log x) ^ 3)) (2 * (1 / (Real.log t) ^ 3 - 3 / (Real.log t) ^ 4)) t := by
      simpa only [Nat.cast_ofNat] using (hasDerivAt_div_log_pow (k := 3) (by decide) ht1).const_mul 2
    have h4 : HasDerivAt (fun x : ℝ => 6 * (x / (Real.log x) ^ 4)) (6 * (1 / (Real.log t) ^ 4 - 4 / (Real.log t) ^ 5)) t := by
      simpa only [Nat.cast_ofNat] using (hasDerivAt_div_log_pow (k := 4) (by decide) ht1).const_mul 6
    have h5 : HasDerivAt (fun x : ℝ => 60 * (x / (Real.log x) ^ 5)) (60 * (1 / (Real.log t) ^ 5 - 5 / (Real.log t) ^ 6)) t := by
      simpa only [Nat.cast_ofNat] using (hasDerivAt_div_log_pow (k := 5) (by decide) ht1).const_mul 60
    have hall : HasDerivAt F
        ((1 / Real.log t - 1 / (Real.log t) ^ 2) + (1 / (Real.log t) ^ 2 - 2 / (Real.log t) ^ 3) +
          2 * (1 / (Real.log t) ^ 3 - 3 / (Real.log t) ^ 4) +
          6 * (1 / (Real.log t) ^ 4 - 4 / (Real.log t) ^ 5) +
          60 * (1 / (Real.log t) ^ 5 - 5 / (Real.log t) ^ 6)) t :=
      (((h1.add h2).add h3).add h4).add h5
    convert hall using 1
    dsimp [F']
    field_simp [hlog]
    ring
  have hcontF' : ContinuousOn F' (Set.uIcc (Real.exp 9) x) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := lt_of_lt_of_le he9_gt1 ht.1
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hc := Real.continuousAt_log (by linarith only [ht1])
    exact ((continuousAt_const.div hc hlog).add
      (((continuousAt_const.mul hc).sub continuousAt_const).div (hc.pow 6) (pow_ne_zero 6 hlog))).continuousWithinAt
  have hftc : (∫ t in (Real.exp 9)..x, F' t) = F x - F (Real.exp 9) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcontF'.intervalIntegrable
  have hmono : (∫ t in (Real.exp 9)..x, 1 / Real.log t) ≤ ∫ t in (Real.exp 9)..x, F' t := by
    refine intervalIntegral.integral_mono_on hx (inv_log_continuousOn he9_gt1 hx).intervalIntegrable
      hcontF'.intervalIntegrable fun t ht => ?_
    have hlog9 : (9 : ℝ) ≤ Real.log t := by
      have h := Real.log_le_log (Real.exp_pos 9) ht.1
      rwa [Real.log_exp] at h
    dsimp [F']
    have hnn : 0 ≤ (36 * Real.log t - 300) / (Real.log t) ^ 6 :=
      div_nonneg (by linarith only [hlog9]) (by positivity)
    linarith only [hnn]
  have he9_ge2 : (2 : ℝ) ≤ Real.exp 9 := by
    have h := Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 9)
    linarith only [h, Real.exp_one_gt_d9]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (inv_log_continuousOn (a := 2) (b := Real.exp 9) (by norm_num) he9_ge2).intervalIntegrable
    (inv_log_continuousOn (a := Real.exp 9) (b := x) he9_gt1 hx).intervalIntegrable
  have hFe9 : (1035 : ℝ) ≤ F (Real.exp 9) := by
    dsimp [F]
    rw [Real.log_exp]
    have he9_lo : (8100 : ℝ) ≤ Real.exp 9 := by
      have h9 : Real.exp (9 : ℝ) = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h9]
      have h1 : (271828 : ℝ) / 100000 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h2 := pow_le_pow_left₀ (by norm_num) h1 9
      norm_num at h2
      linarith only [h2, h9]
    linarith only [he9_lo]
  have hhead := integral_inv_log_head_le
  have hli2 := li2_bounds.2
  have hF_eq : F x = x / Real.log x + x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3 +
      6 * x / (Real.log x) ^ 4 + 60 * x / (Real.log x) ^ 5 := by
    dsimp [F]; ring
  linarith only [hadd, hhead, hmono, hftc, hFe9, hli2, hF_eq]

/-! ### Part 3: Analytic UPPER bound `p_n < n * (log n + log log n)` for all `n ≥ 450` -/

private lemma exp_div_pow_mono {k : ℕ} {a b : ℝ} (ha : (k : ℝ) ≤ a) (hab : a ≤ b) :
    Real.exp a / a ^ k ≤ Real.exp b / b ^ k := by
  by_cases hk0 : k = 0
  · subst hk0; simp [Real.exp_le_exp.mpr hab]
  · have ha_pos : 0 < a := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < k)) ha
    let f : ℝ → ℝ := fun t => Real.exp t / t ^ k
    have hderiv : ∀ t ∈ Set.Icc a b,
        HasDerivAt f (Real.exp t * (t - (k : ℝ)) / t ^ (k + 1)) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have hd : HasDerivAt (fun x : ℝ => Real.exp x / x ^ k)
          ((Real.exp t * t ^ k - Real.exp t * ((k : ℝ) * t ^ (k - 1) * 1)) / (t ^ k) ^ 2) t :=
        (Real.hasDerivAt_exp t).div ((hasDerivAt_id t).pow k) (pow_ne_zero k ht0.ne')
      convert hd using 1
      have hpow : t ^ k = t ^ (k - 1) * t := by rw [← pow_succ, show k - 1 + 1 = k by omega]
      have hpow1 : t ^ (k + 1) = t ^ k * t := pow_succ t k
      field_simp [ht0.ne']
      rw [hpow1, hpow]; ring
    have hmono : MonotoneOn f (Set.Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hderiv t ht').deriv]
          have ht0 : 0 < t := lt_of_lt_of_le ha_pos ht'.1
          exact div_nonneg (mul_nonneg (Real.exp_pos t).le (by linarith only [ha, ht'.1])) (by positivity))
    exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private lemma log_le_three_tenths_mul {L : ℝ} (hL : (61 : ℝ) / 10 ≤ L) :
    Real.log L ≤ (3 / 10 : ℝ) * L := by
  let f : ℝ → ℝ := fun t => (3 / 10 : ℝ) * t - Real.log t
  have hderiv : ∀ t ∈ Set.Icc ((61 : ℝ) / 10) L, HasDerivAt f ((3 / 10 : ℝ) - 1 / t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith only [ht.1]
    have h1 : HasDerivAt (fun x : ℝ => (3 / 10 : ℝ) * x) (3 / 10 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (3 / 10 : ℝ)
    have h2 := Real.hasDerivAt_log ht0.ne'
    convert h1.sub h2 using 1
    rw [one_div]
  have hmono : MonotoneOn f (Set.Icc ((61 : ℝ) / 10) L) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        have h1 : 1 / t ≤ 1 / ((61 : ℝ) / 10) := div_le_div_of_nonneg_left zero_le_one (by norm_num) ht'.1
        norm_num at h1 ⊢
        linarith only [h1])
  have hf0 : 0 ≤ f ((61 : ℝ) / 10) := by
    dsimp [f]
    have hlog : Real.log ((61 : ℝ) / 10) ≤ (183 : ℝ) / 100 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hpow : Real.exp ((183 : ℝ) / 100) = (Real.exp ((183 : ℝ) / 400)) ^ 4 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow]
      have hs := Real.sum_le_exp_of_nonneg (x := (183 : ℝ) / 400) (by norm_num) 5
      have hnum : (61 : ℝ) / 10 ≤ (∑ k ∈ Finset.range 5, ((183 : ℝ) / 400) ^ k / (k.factorial : ℝ)) ^ 4 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
        norm_num
      exact hnum.trans (pow_le_pow_left₀ (by positivity) hs 4)
    linarith only [hlog]
  have hle := hmono ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ hL
  dsimp [f] at hf0 hle
  linarith only [hf0, hle]

theorem dusart_upper_ge_450 :
    ∀ n : ℕ, 450 ≤ n →
      (Nat.nth Nat.Prime (n - 1) : ℝ) <
        (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) := by
  intro n hn
  have hnR : (450 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  set L : ℝ := Real.log (n : ℝ)
  set L2 : ℝ := Real.log L
  have hL_ge : (61 : ℝ) / 10 ≤ L := by
    rw [show L = Real.log (n : ℝ) from rfl, Real.le_log_iff_exp_le hn_pos]
    have hpow : Real.exp ((61 : ℝ) / 10) = (Real.exp ((61 : ℝ) / 160)) ^ 16 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    have habs : |(61 : ℝ) / 160| ≤ 1 := by norm_num
    have hb := Real.exp_bound habs (n := 6) (by norm_num)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 61 / 160)] at hb
    have hu : Real.exp ((61 : ℝ) / 160) ≤ (14642 : ℝ) / 10000 := by
      have h1 : Real.exp ((61 : ℝ) / 160) ≤
          (∑ k ∈ Finset.range 6, ((61 : ℝ) / 160) ^ k / (k.factorial : ℝ)) +
            ((61 : ℝ) / 160) ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) := by
        linarith only [(abs_le.mp hb).2]
      have hnum : (∑ k ∈ Finset.range 6, ((61 : ℝ) / 160) ^ k / (k.factorial : ℝ)) +
          ((61 : ℝ) / 160) ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) ≤
          (14642 : ℝ) / 10000 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
        norm_num
      exact h1.trans hnum
    have h16 : ((14642 : ℝ) / 10000) ^ 16 ≤ 450 := by norm_num
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 16).trans (h16.trans hnR)
  have hL_pos : 0 < L := by linarith only [hL_ge]
  have hL2_ge : (18 : ℝ) / 10 ≤ L2 := by
    have h1 := Real.log_le_log (by norm_num) hL_ge
    have h2 : (18 : ℝ) / 10 ≤ Real.log ((61 : ℝ) / 10) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hpow : Real.exp ((18 : ℝ) / 10) = (Real.exp ((9 : ℝ) / 20)) ^ 4 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow]
      have habs : |(9 : ℝ) / 20| ≤ 1 := by norm_num
      have hb := Real.exp_bound habs (n := 6) (by norm_num)
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20)] at hb
      have hu : Real.exp ((9 : ℝ) / 20) ≤ (15684 : ℝ) / 10000 := by
        have h1' : Real.exp ((9 : ℝ) / 20) ≤
            (∑ k ∈ Finset.range 6, ((9 : ℝ) / 20) ^ k / (k.factorial : ℝ)) +
              ((9 : ℝ) / 20) ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) := by
          linarith only [(abs_le.mp hb).2]
        have hnum : (∑ k ∈ Finset.range 6, ((9 : ℝ) / 20) ^ k / (k.factorial : ℝ)) +
            ((9 : ℝ) / 20) ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) ≤
            (15684 : ℝ) / 10000 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
            pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
          norm_num
        exact h1'.trans hnum
      have h4 : ((15684 : ℝ) / 10000) ^ 4 ≤ (61 : ℝ) / 10 := by norm_num
      exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 4).trans h4
    exact h2.trans h1
  have hL2_le : L2 ≤ (3 / 10 : ℝ) * L := log_le_three_tenths_mul hL_ge
  set x : ℝ := (n : ℝ) * (L + L2)
  have hx_ge : 2657 ≤ x := by dsimp [x]; nlinarith only [hnR, hL_ge, hL2_ge]
  have hx_pos : 0 < x := by linarith only [hx_ge]
  set ℓ : ℝ := Real.log x
  set ℓ_hi : ℝ := L + L2 + L2 / L
  have hℓ_le : ℓ ≤ ℓ_hi := by
    have h1 : ℓ = L + Real.log (L + L2) := by
      dsimp [ℓ, x]; rw [Real.log_mul hn_pos.ne' (by linarith only [hL_ge, hL2_ge])]
    have h2 : Real.log (L + L2) = L2 + Real.log (1 + L2 / L) := by
      have hfac : L + L2 = L * (1 + L2 / L) := by field_simp [hL_pos.ne']
      rw [hfac, Real.log_mul hL_pos.ne' (by positivity)]
    have h3 : Real.log (1 + L2 / L) ≤ L2 / L :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
    dsimp [ℓ_hi]; linarith only [h1, h2, h3]
  have hℓ_pos : 0 < ℓ := Real.log_pos (by linarith only [hx_ge])
  have hℓhi_pos : 0 < ℓ_hi := by linarith only [hℓ_pos, hℓ_le]
  have hℓhi_le : ℓ_hi ≤ (135 : ℝ) / 100 * L := by
    have hdiv : L2 / L ≤ (3 : ℝ) / 10 := (div_le_iff₀ hL_pos).mpr hL2_le
    dsimp [ℓ_hi]; linarith only [hL2_le, hdiv, hL_ge]
  -- Lower bound x / ℓ + x / ℓ^2 - n ≥ 0.48 * n / L
  have hmain_ge : (48 : ℝ) / 100 * ((n : ℝ) / L) ≤ x / ℓ + x / ℓ ^ 2 - (n : ℝ) := by
    have hmono1 : x / ℓ_hi ≤ x / ℓ := div_le_div_of_nonneg_left hx_pos.le hℓ_pos hℓ_le
    have hmono2 : x / ℓ_hi ^ 2 ≤ x / ℓ ^ 2 :=
      div_le_div_of_nonneg_left hx_pos.le (sq_pos_of_pos hℓ_pos) (pow_le_pow_left₀ hℓ_pos.le hℓ_le 2)
    have hident : x / ℓ_hi + x / ℓ_hi ^ 2 - (n : ℝ) =
        (n : ℝ) * (L - L2 ^ 2 / L - L2 ^ 2 / L ^ 2) / ℓ_hi ^ 2 := by
      dsimp [x, ℓ_hi]; field_simp [hℓhi_pos.ne', hL_pos.ne']; ring
    have hnum_ge : (89 : ℝ) / 100 * L ≤ L - L2 ^ 2 / L - L2 ^ 2 / L ^ 2 := by
      have h1 : L2 ^ 2 / L ≤ (9 : ℝ) / 100 * L := by
        rw [div_le_iff₀ hL_pos]; nlinarith only [hL2_ge, hL2_le]
      have h2 : L2 ^ 2 / L ^ 2 ≤ (9 : ℝ) / 100 := by
        rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]; nlinarith only [hL2_ge, hL2_le]
      linarith only [h1, h2, hL_ge]
    have hden_le : ℓ_hi ^ 2 ≤ ((135 : ℝ) / 100) ^ 2 * L ^ 2 := by
      have := pow_le_pow_left₀ hℓhi_pos.le hℓhi_le 2
      linarith only [this, show ((135 : ℝ) / 100 * L) ^ 2 = ((135 : ℝ) / 100) ^ 2 * L ^ 2 by ring]
    have hfrac : (48 : ℝ) / 100 * ((n : ℝ) / L) ≤ (n : ℝ) * (L - L2 ^ 2 / L - L2 ^ 2 / L ^ 2) / ℓ_hi ^ 2 := by
      have h1 : (n : ℝ) * ((89 : ℝ) / 100 * L) / (((135 : ℝ) / 100) ^ 2 * L ^ 2) ≤
          (n : ℝ) * (L - L2 ^ 2 / L - L2 ^ 2 / L ^ 2) / ℓ_hi ^ 2 :=
        div_le_div₀ (mul_nonneg hn_pos.le (by linarith only [hnum_ge, hL_pos]))
          (mul_le_mul_of_nonneg_left hnum_ge hn_pos.le)
          (sq_pos_of_pos hℓhi_pos) hden_le
      have h2 : (48 : ℝ) / 100 * ((n : ℝ) / L) ≤ (n : ℝ) * ((89 : ℝ) / 100 * L) / (((135 : ℝ) / 100) ^ 2 * L ^ 2) := by
        have heq : (n : ℝ) * ((89 : ℝ) / 100 * L) / (((135 : ℝ) / 100) ^ 2 * L ^ 2) =
            ((89 : ℝ) / 100 / ((135 : ℝ) / 100) ^ 2) * ((n : ℝ) / L) := by
          field_simp [hL_pos.ne']
        rw [heq]
        have hc : (48 : ℝ) / 100 ≤ (89 : ℝ) / 100 / ((135 : ℝ) / 100) ^ 2 := by norm_num
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      exact h2.trans h1
    linarith only [hmono1, hmono2, hident, hfrac]
  -- Upper bound 7.1 + √x * ℓ / (8 π) < 0.48 * n / L
  have herr_lt : (71 : ℝ) / 10 + Real.sqrt x * ℓ / (8 * Real.pi) < (48 : ℝ) / 100 * ((n : ℝ) / L) := by
    have hsqrt_x : Real.sqrt x ≤ (115 : ℝ) / 100 * Real.sqrt (n : ℝ) * Real.sqrt L := by
      have hx_le : x ≤ (130 : ℝ) / 100 * ((n : ℝ) * L) := by
        dsimp [x]; nlinarith only [hn_pos, hL2_le]
      have h1 : Real.sqrt x ≤ Real.sqrt ((130 : ℝ) / 100) * Real.sqrt (n : ℝ) * Real.sqrt L := by
        rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith only [hx_le])
      have h130 : Real.sqrt ((130 : ℝ) / 100) ≤ (115 : ℝ) / 100 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h130 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have hpi : (314 : ℝ) / 100 ≤ Real.pi := by linarith only [Real.pi_gt_d2]
    have herr1 : Real.sqrt x * ℓ / (8 * Real.pi) ≤ (62 : ℝ) / 1000 * Real.sqrt (n : ℝ) * (L * Real.sqrt L) := by
      have hnum : Real.sqrt x * ℓ ≤ ((115 : ℝ) / 100 * Real.sqrt (n : ℝ) * Real.sqrt L) * ((135 : ℝ) / 100 * L) :=
        mul_le_mul hsqrt_x (hℓ_le.trans hℓhi_le) hℓ_pos.le (by positivity)
      have hden : (8 * (314 : ℝ) / 100) ≤ 8 * Real.pi := by linarith only [hpi]
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity : (0 : ℝ) < 8 * (314 : ℝ) / 100) hden
      have hcoeff : ((115 : ℝ) / 100 * (135 : ℝ) / 100) / (8 * (314 : ℝ) / 100) ≤ (62 : ℝ) / 1000 := by norm_num
      have heq : ((115 : ℝ) / 100 * Real.sqrt (n : ℝ) * Real.sqrt L) * ((135 : ℝ) / 100 * L) /
          (8 * (314 : ℝ) / 100) =
          (((115 : ℝ) / 100 * (135 : ℝ) / 100) / (8 * (314 : ℝ) / 100)) *
            (Real.sqrt (n : ℝ) * (L * Real.sqrt L)) := by ring
      rw [heq] at hdiv
      have hmul := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ Real.sqrt (n : ℝ) * (L * Real.sqrt L))
      linarith only [hdiv, hmul]
    -- Show L^(5/2) / √n ≤ 4.4 via exp(L) / L^5 monotone for L ≥ 5
    have hratio : L ^ 5 / (n : ℝ) ≤ (1936 : ℝ) / 100 := by
      have hmono := exp_div_pow_mono (k := 5) (a := (61 : ℝ) / 10) (b := L) (by norm_num) hL_ge
      rw [show Real.exp L = (n : ℝ) from Real.exp_log hn_pos] at hmono
      have he61 : (445 : ℝ) ≤ Real.exp ((61 : ℝ) / 10) := by
        have hpow : Real.exp ((61 : ℝ) / 10) = (Real.exp ((61 : ℝ) / 80)) ^ 8 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hpow]
        have hs := Real.sum_le_exp_of_nonneg (x := (61 : ℝ) / 80) (by norm_num) 6
        have hnum : (445 : ℝ) ≤ (∑ k ∈ Finset.range 6, ((61 : ℝ) / 80) ^ k / (k.factorial : ℝ)) ^ 8 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
            pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
          norm_num
        exact hnum.trans (pow_le_pow_left₀ (by positivity) hs 8)
      have hlo : (100 : ℝ) / 1936 ≤ Real.exp ((61 : ℝ) / 10) / ((61 : ℝ) / 10) ^ 5 := by
        have h1 := div_le_div_of_nonneg_right he61 (by positivity : (0 : ℝ) ≤ ((61 : ℝ) / 10) ^ 5)
        have h2 : (100 : ℝ) / 1936 ≤ 445 / ((61 : ℝ) / 10) ^ 5 := by norm_num
        exact h2.trans h1
      have hinv := (inv_le_inv₀ (by positivity) (by positivity)).mpr (hlo.trans hmono)
      rw [inv_div, inv_div] at hinv
      exact hinv
    have hratio_sqrt : L ^ 2 * Real.sqrt L / Real.sqrt (n : ℝ) ≤ (44 : ℝ) / 10 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      have hsq : (L ^ 2 * Real.sqrt L) ^ 2 ≤ ((44 : ℝ) / 10 * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hL_pos.le, Real.sq_sqrt hn_pos.le]
        have h1 : L ^ 5 ≤ (1936 : ℝ) / 100 * (n : ℝ) := (div_le_iff₀ hn_pos).mp hratio
        have heq1 : (L ^ 2) ^ 2 * L = L ^ 5 := by ring
        have heq2 : ((44 : ℝ) / 10) ^ 2 = (1936 : ℝ) / 100 := by norm_num
        rw [heq1, heq2]; exact h1
      nlinarith only [hsq, Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg L, hL_pos]
    have herr1' : (62 : ℝ) / 1000 * Real.sqrt (n : ℝ) * (L * Real.sqrt L) ≤ (28 : ℝ) / 100 * ((n : ℝ) / L) := by
      have h1 : L ^ 2 * Real.sqrt L ≤ (44 : ℝ) / 10 * Real.sqrt (n : ℝ) :=
        (div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp hratio_sqrt
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (n : ℝ))
      rw [show Real.sqrt (n : ℝ) * ((44 : ℝ) / 10 * Real.sqrt (n : ℝ)) =
          (44 : ℝ) / 10 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) by ring,
        Real.mul_self_sqrt hn_pos.le] at hmul
      rw [mul_div_assoc', le_div_iff₀ hL_pos]
      have hlhs : (62 : ℝ) / 1000 * Real.sqrt (n : ℝ) * (L * Real.sqrt L) * L =
          (62 : ℝ) / 1000 * (Real.sqrt (n : ℝ) * (L ^ 2 * Real.sqrt L)) := by ring
      rw [hlhs]
      nlinarith only [hmul, hn_pos]
    have hconst : (71 : ℝ) / 10 < (20 : ℝ) / 100 * ((n : ℝ) / L) := by
      have hmono := exp_div_pow_mono (k := 1) (a := (61 : ℝ) / 10) (b := L) (by norm_num) hL_ge
      rw [pow_one, pow_one, show Real.exp L = (n : ℝ) from Real.exp_log hn_pos] at hmono
      have he61 : (445 : ℝ) ≤ Real.exp ((61 : ℝ) / 10) := by
        have hpow : Real.exp ((61 : ℝ) / 10) = (Real.exp ((61 : ℝ) / 80)) ^ 8 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hpow]
        have hs := Real.sum_le_exp_of_nonneg (x := (61 : ℝ) / 80) (by norm_num) 6
        have hnum : (445 : ℝ) ≤ (∑ k ∈ Finset.range 6, ((61 : ℝ) / 80) ^ k / (k.factorial : ℝ)) ^ 8 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
            pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
          norm_num
        exact hnum.trans (pow_le_pow_left₀ (by positivity) hs 8)
      have hlo : (72 : ℝ) ≤ (n : ℝ) / L := by
        have h1 : (72 : ℝ) ≤ 445 / ((61 : ℝ) / 10) := by norm_num
        have h2 := div_le_div_of_nonneg_right he61 (by norm_num : (0 : ℝ) ≤ (61 : ℝ) / 10)
        linarith only [h1, h2, hmono]
      linarith only [hlo]
    linarith only [herr1, herr1', hconst]
  -- Combine with Schoenfeld and li_lower_bound
  have hs := schoenfeld_pi_bound hx_ge
  have hli := li_lower_bound (x := x) (by linarith only [hx_ge])
  have hpi_gt : (n : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have habs := (abs_sub_le_iff.mp hs).2
    linarith only [habs, hli, hmain_ge, herr_lt]
  exact nth_prime_lt_of_lt_primeCounting (by omega) hx_pos.le (by exact_mod_cast hpi_gt)

/-! ### Part 4: Analytic LOWER bound `n * (log n + log log n - 1) < p_n` for all `n ≥ 2600000` -/

private lemma log_one_add_ge {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (2 + u) ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      have hl := Real.hasDerivAt_log (by linarith only [ht0] : 1 + t ≠ 0)
      have hc : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹ * 1) t := by
        simpa [Function.comp_def] using hl.comp t hd
      convert hc using 1
      rw [mul_one, one_div]
    have h2 : HasDerivAt (fun x : ℝ => 2 - 4 * (2 + x)⁻¹) (4 / (2 + t) ^ 2) t := by
      have hd : HasDerivAt (fun x : ℝ => 2 + x) 1 t := (hasDerivAt_id t).const_add 2
      have hi := hd.inv (by linarith only [ht0])
      have hm := (hi.const_mul 4).const_sub 2
      convert hm using 1
      ring
    have hfeq : f =ᶠ[nhds t] (fun x : ℝ => Real.log (1 + x) - (2 - 4 * (2 + x)⁻¹)) := by
      filter_upwards [Ioi_mem_nhds (by linarith only [ht0] : (-1 : ℝ) < t)] with x hx
      have hx1 : (-1 : ℝ) < x := Set.mem_Ioi.mp hx
      dsimp [f]
      field_simp [(show 2 + x ≠ 0 by linarith only [hx1])]; ring
    have hd := (h1.sub h2).congr_of_eventuallyEq hfeq
    convert hd using 1
    field_simp [(show 1 + t ≠ 0 by linarith only [ht0]), (show 2 + t ≠ 0 by linarith only [ht0])]; ring
  have hmono : MonotoneOn f (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        have ht0 : 0 ≤ t := ht'.1
        positivity)
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  have hle := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  rw [hf0] at hle
  dsimp [f] at hle
  linarith only [hle]

/-- Core algebraic lower bound on `n - F(x_L)` for `n ≥ 2600000`. -/
private lemma lower_tail_algebra {n : ℕ} (hn : 2600000 ≤ n) :
    let L := Real.log (n : ℝ)
    let L2 := Real.log L
    let x := (n : ℝ) * (L + L2 - 1)
    let u := (L2 - 1) / L
    let v := 2 * u / (2 + u)
    let l_lo := L + L2 + v
    let l_hi := L + L2 + u
    Real.exp 9 ≤ x ∧ 2657 ≤ x ∧
    (n : ℝ) * (v * (l_lo + 1) - 1 - 4 / l_lo - 54 / l_lo ^ 2) / l_lo ^ 2 ≤
      (n : ℝ) - (x / Real.log x + x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3 +
        6 * x / (Real.log x) ^ 4 + 60 * x / (Real.log x) ^ 5) ∧
    Real.log x ≤ l_hi := by
  intro L L2 x u v l_lo l_hi
  have hnR : (2600000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  have hL_ge : (14 : ℝ) ≤ L := by
    rw [show L = Real.log (n : ℝ) from rfl, Real.le_log_iff_exp_le hn_pos]
    have h14 : Real.exp (14 : ℝ) = (Real.exp 1) ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h14]
    have h1 : Real.exp 1 ≤ (272 : ℝ) / 100 := by linarith only [Real.exp_one_lt_d9]
    have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 14
    have h3 : ((272 : ℝ) / 100) ^ 14 ≤ 2600000 := by norm_num
    exact h2.trans (h3.trans hnR)
  have hL2_ge : (26 : ℝ) / 10 ≤ L2 := by
    have h1 := Real.log_le_log (by norm_num) hL_ge
    have h2 : (26 : ℝ) / 10 ≤ Real.log 14 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hpow : Real.exp ((26 : ℝ) / 10) = (Real.exp ((13 : ℝ) / 20)) ^ 4 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow]
      have habs : |(13 : ℝ) / 20| ≤ 1 := by norm_num
      have hb := Real.exp_bound habs (n := 6) (by norm_num)
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 20)] at hb
      have hu : Real.exp ((13 : ℝ) / 20) ≤ (1916 : ℝ) / 1000 := by
        have h1' : Real.exp ((13 : ℝ) / 20) ≤
            (∑ k ∈ Finset.range 6, ((13 : ℝ) / 20) ^ k / (k.factorial : ℝ)) +
              ((13 : ℝ) / 20) ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) := by
          linarith only [(abs_le.mp hb).2]
        have hnum : (∑ k ∈ Finset.range 6, ((13 : ℝ) / 20) ^ k / (k.factorial : ℝ)) +
            ((13 : ℝ) / 20) ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) ≤
            (1916 : ℝ) / 1000 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
            pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
          norm_num
        exact h1'.trans hnum
      have h4 : ((1916 : ℝ) / 1000) ^ 4 ≤ 14 := by norm_num
      exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 4).trans h4
    exact h2.trans h1
  have hu_pos : 0 < u := div_pos (by linarith only [hL2_ge]) (by linarith only [hL_ge])
  have hv_pos : 0 < v := div_pos (by linarith only [hu_pos]) (by linarith only [hu_pos])
  have hx_ge_10M : (10000000 : ℝ) ≤ x := by dsimp [x]; nlinarith only [hnR, hL_ge, hL2_ge]
  have he9_le : Real.exp 9 ≤ (10000000 : ℝ) := by
    have h9 : Real.exp (9 : ℝ) = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h9]
    have h1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 9
    norm_num at h2
    linarith only [h2, h9]
  have hx_pos : 0 < x := by linarith only [hx_ge_10M]
  have hlogx_eq : Real.log x = L + L2 + Real.log (1 + u) := by
    have hfac : x = (n : ℝ) * L * (1 + u) := by
      dsimp [x, u]; field_simp [(show L ≠ 0 by linarith only [hL_ge])]; ring
    rw [hfac, Real.log_mul (by positivity) (by linarith only [hu_pos]),
      Real.log_mul hn_pos.ne' (by linarith only [hL_ge])]
  have hl_lo_le : l_lo ≤ Real.log x := by
    rw [hlogx_eq]; dsimp [l_lo, v]; linarith only [log_one_add_ge hu_pos.le]
  have hl_hi_ge : Real.log x ≤ l_hi := by
    rw [hlogx_eq]; dsimp [l_hi]
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hu_pos] : 0 < 1 + u)]
  have hl_lo_pos : 0 < l_lo := by dsimp [l_lo]; linarith only [hL_ge, hL2_ge, hv_pos]
  have hmonoF : x / Real.log x + x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3 +
      6 * x / (Real.log x) ^ 4 + 60 * x / (Real.log x) ^ 5 ≤
      x / l_lo + x / l_lo ^ 2 + 2 * x / l_lo ^ 3 + 6 * x / l_lo ^ 4 + 60 * x / l_lo ^ 5 := by
    have h1 := div_le_div_of_nonneg_left hx_pos.le hl_lo_pos hl_lo_le
    have h2 := div_le_div_of_nonneg_left hx_pos.le (pow_pos hl_lo_pos 2) (pow_le_pow_left₀ hl_lo_pos.le hl_lo_le 2)
    have h3 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * x) (pow_pos hl_lo_pos 3) (pow_le_pow_left₀ hl_lo_pos.le hl_lo_le 3)
    have h4 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 6 * x) (pow_pos hl_lo_pos 4) (pow_le_pow_left₀ hl_lo_pos.le hl_lo_le 4)
    have h5 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 60 * x) (pow_pos hl_lo_pos 5) (pow_le_pow_left₀ hl_lo_pos.le hl_lo_le 5)
    linarith only [h1, h2, h3, h4, h5]
  have hpoly : (n : ℝ) - (x / l_lo + x / l_lo ^ 2 + 2 * x / l_lo ^ 3 +
      6 * x / l_lo ^ 4 + 60 * x / l_lo ^ 5) =
      (n : ℝ) * (v * (l_lo + 1) - 1 + (2 * v - 4) / l_lo + (6 * v - 54) / l_lo ^ 2 +
        60 * (1 + v) / l_lo ^ 3) / l_lo ^ 2 := by
    have hy : L + L2 - 1 = l_lo - 1 - v := by dsimp [l_lo]; ring
    dsimp [x]
    rw [hy]
    field_simp [hl_lo_pos.ne']
    ring
  have hdrop : (n : ℝ) * (v * (l_lo + 1) - 1 - 4 / l_lo - 54 / l_lo ^ 2) / l_lo ^ 2 ≤
      (n : ℝ) * (v * (l_lo + 1) - 1 + (2 * v - 4) / l_lo + (6 * v - 54) / l_lo ^ 2 +
        60 * (1 + v) / l_lo ^ 3) / l_lo ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg l_lo)
    apply mul_le_mul_of_nonneg_left _ hn_pos.le
    have h1 : 0 ≤ 2 * v / l_lo := by positivity
    have h2 : 0 ≤ 6 * v / l_lo ^ 2 := by positivity
    have h3 : 0 ≤ 60 * (1 + v) / l_lo ^ 3 := by positivity
    have he1 : (2 * v - 4) / l_lo = 2 * v / l_lo - 4 / l_lo := sub_div _ _ _
    have he2 : (6 * v - 54) / l_lo ^ 2 = 6 * v / l_lo ^ 2 - 54 / l_lo ^ 2 := sub_div _ _ _
    linarith only [h1, h2, h3, he1, he2]
  exact ⟨he9_le.trans hx_ge_10M, by linarith only [hx_ge_10M],
    hdrop.trans (by rw [← hpoly]; linarith only [hmonoF]), hl_hi_ge⟩

private lemma lower_bound_on_interval {nLo nHi : ℕ} (hnLo : 2600000 ≤ nLo)
    {L_lo L_hi L2_lo L2_hi : ℝ}
    (hL_lo : L_lo ≤ Real.log (nLo : ℝ)) (hL_hi : Real.log (nHi : ℝ) ≤ L_hi)
    (hL2_lo : L2_lo ≤ Real.log L_lo) (hL2_hi : Real.log L_hi ≤ L2_hi)
    (hL_lo_pos : 14 ≤ L_lo) (hL2_lo_ge : 2 ≤ L2_lo)
    (hnum_check :
      let u_lo := (L2_lo - 1) / L_hi
      let u_hi := (L2_hi - 1) / L_lo
      let l_lo_min := L_lo + L2_lo + 2 * u_lo / (2 + u_lo)
      let l_lo_max := L_hi + L2_hi + 2 * u_hi / (2 + u_hi)
      let l_hi_max := L_hi + L2_hi + u_hi
      let vl1_min := (L2_lo - 1) * (1 + (L2_lo + 3) / (2 * L_hi + L2_hi - 1))
      let coeff_min := vl1_min - 1 - 4 / l_lo_min - 54 / l_lo_min ^ 2
      100 + Real.sqrt ((nHi : ℝ) * (L_hi + L2_hi - 1)) * l_hi_max / (8 * ((314 : ℝ) / 100)) <
        coeff_min * (nLo : ℝ) / l_lo_max ^ 2) :
    ∀ n : ℕ, nLo ≤ n → n ≤ nHi →
      (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) <
        (Nat.nth Nat.Prime (n - 1) : ℝ) := by
  intro n hlo hhi
  have hn26 : 2600000 ≤ n := le_trans hnLo hlo
  obtain ⟨hx_e9, hx_2657, hmain, hl_hi⟩ := lower_tail_algebra hn26
  set L := Real.log (n : ℝ)
  set L2 := Real.log L
  set x := (n : ℝ) * (L + L2 - 1)
  set u := (L2 - 1) / L
  set v := 2 * u / (2 + u)
  set l_lo := L + L2 + v
  set l_hi := L + L2 + u
  have hL1 : L_lo ≤ L := hL_lo.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < nLo)) (by exact_mod_cast hlo))
  have hL2 : L ≤ L_hi := (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hhi)).trans hL_hi
  have hLL1 : L2_lo ≤ L2 := hL2_lo.trans (Real.log_le_log (by linarith only [hL_lo_pos]) hL1)
  have hLL2 : L2 ≤ L2_hi := (Real.log_le_log (by linarith only [hL_lo_pos, hL1]) hL2).trans hL2_hi
  have hu_lo_le : (L2_lo - 1) / L_hi ≤ u :=
    div_le_div₀ (by linarith only [hLL1, hL2_lo_ge]) (by linarith only [hLL1]) (by linarith only [hL_lo_pos, hL1]) hL2
  have hu_le_hi : u ≤ (L2_hi - 1) / L_lo :=
    div_le_div₀ (by linarith only [hLL1, hLL2, hL2_lo_ge]) (by linarith only [hLL2]) (by linarith only [hL_lo_pos]) hL1
  have hu_lo_pos : 0 < (L2_lo - 1) / L_hi := div_pos (by linarith only [hL2_lo_ge]) (by linarith only [hL_lo_pos, hL1, hL2])
  have hv_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → 2 * a / (2 + a) ≤ 2 * b / (2 + b) := by
    intro a b ha hab
    rw [div_le_div_iff₀ (by linarith only [ha]) (by linarith only [ha, hab])]
    nlinarith only [hab]
  have hv_lo : 2 * ((L2_lo - 1) / L_hi) / (2 + (L2_lo - 1) / L_hi) ≤ v := hv_mono _ _ hu_lo_pos.le hu_lo_le
  have hv_hi : v ≤ 2 * ((L2_hi - 1) / L_lo) / (2 + (L2_hi - 1) / L_lo) := hv_mono _ _ (le_trans hu_lo_pos.le hu_lo_le) hu_le_hi
  set l_lo_min := L_lo + L2_lo + 2 * ((L2_lo - 1) / L_hi) / (2 + (L2_lo - 1) / L_hi)
  set l_lo_max := L_hi + L2_hi + 2 * ((L2_hi - 1) / L_lo) / (2 + (L2_hi - 1) / L_lo)
  set l_hi_max := L_hi + L2_hi + (L2_hi - 1) / L_lo
  have hll_ge : l_lo_min ≤ l_lo := by dsimp [l_lo_min, l_lo]; linarith only [hL1, hLL1, hv_lo]
  have hll_le : l_lo ≤ l_lo_max := by dsimp [l_lo_max, l_lo]; linarith only [hL2, hLL2, hv_hi]
  have hlh_le : l_hi ≤ l_hi_max := by dsimp [l_hi_max, l_hi]; linarith only [hL2, hLL2, hu_le_hi]
  have hll_min_pos : 0 < l_lo_min := by
    have : 0 ≤ 2 * ((L2_lo - 1) / L_hi) / (2 + (L2_lo - 1) / L_hi) := by positivity
    dsimp [l_lo_min]; linarith only [hL_lo_pos, hL2_lo_ge, this]
  -- Lower bound v * (l_lo + 1) ≥ (L2_lo - 1) * (1 + (L2_lo + 3) / (2 * L_hi + L2_hi - 1))
  have hvl1 : (L2_lo - 1) * (1 + (L2_lo + 3) / (2 * L_hi + L2_hi - 1)) ≤ v * (l_lo + 1) := by
    have hv_eq : v = 2 * (L2 - 1) / (2 * L + L2 - 1) := by
      dsimp [v, u]; field_simp [(show L ≠ 0 by linarith only [hL_lo_pos, hL1])]; ring
    have hv_nn : 0 ≤ v := by
      rw [hv_eq]; exact div_nonneg (by linarith only [hLL1, hL2_lo_ge]) (by linarith only [hL_lo_pos, hL1, hLL1, hL2_lo_ge])
    have h1 : 2 * (L2 - 1) * (L + L2 + 1) / (2 * L + L2 - 1) ≤ v * (l_lo + 1) := by
      rw [hv_eq, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by linarith only [hL_lo_pos, hL1, hLL1, hL2_lo_ge])
      dsimp [l_lo]; nlinarith only [hv_nn, hLL1, hL2_lo_ge]
    have h2 : 2 * (L2 - 1) * (L + L2 + 1) / (2 * L + L2 - 1) =
        (L2 - 1) * (1 + (L2 + 3) / (2 * L + L2 - 1)) := by
      field_simp [(show 2 * L + L2 - 1 ≠ 0 by linarith only [hL_lo_pos, hL1, hLL1, hL2_lo_ge])]; ring
    have h3 : (L2_lo + 3) / (2 * L_hi + L2_hi - 1) ≤ (L2 + 3) / (2 * L + L2 - 1) :=
      div_le_div₀ (by linarith only [hLL1, hL2_lo_ge]) (by linarith only [hLL1])
        (by linarith only [hL_lo_pos, hL1, hLL1, hL2_lo_ge]) (by linarith only [hL2, hLL2])
    have h4 : (L2_lo - 1) * (1 + (L2_lo + 3) / (2 * L_hi + L2_hi - 1)) ≤
        (L2 - 1) * (1 + (L2 + 3) / (2 * L + L2 - 1)) :=
      mul_le_mul (by linarith only [hLL1]) (by linarith only [h3])
        (by
          have : 0 ≤ (L2_lo + 3) / (2 * L_hi + L2_hi - 1) :=
            div_nonneg (by linarith only [hL2_lo_ge]) (by linarith only [hL_lo_pos, hL1, hL2, hLL1, hLL2, hL2_lo_ge])
          linarith only [this])
        (by linarith only [hLL1, hL2_lo_ge])
    linarith only [h1, h2, h4]
  have hcoeff_le : (L2_lo - 1) * (1 + (L2_lo + 3) / (2 * L_hi + L2_hi - 1)) - 1 - 4 / l_lo_min - 54 / l_lo_min ^ 2 ≤
      v * (l_lo + 1) - 1 - 4 / l_lo - 54 / l_lo ^ 2 := by
    have h4 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hll_min_pos hll_ge
    have h54 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 54) (sq_pos_of_pos hll_min_pos)
      (pow_le_pow_left₀ hll_min_pos.le hll_ge 2)
    linarith only [hvl1, h4, h54]
  have hcoeff_nn : 0 ≤ (L2_lo - 1) * (1 + (L2_lo + 3) / (2 * L_hi + L2_hi - 1)) - 1 - 4 / l_lo_min - 54 / l_lo_min ^ 2 := by
    by_contra hneg
    push Not at hneg
    have h1 : ((L2_lo - 1) * (1 + (L2_lo + 3) / (2 * L_hi + L2_hi - 1)) - 1 - 4 / l_lo_min - 54 / l_lo_min ^ 2) *
        (nLo : ℝ) / l_lo_max ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)) (sq_nonneg _)
    have hlh_nn : 0 ≤ l_hi_max := by
      have hu_hi_nn : 0 ≤ (L2_hi - 1) / L_lo := div_nonneg (by linarith only [hLL1, hLL2, hL2_lo_ge]) (by linarith only [hL_lo_pos])
      dsimp [l_hi_max]; linarith only [hL_lo_pos, hL1, hL2, hL2_lo_ge, hLL1, hLL2, hu_hi_nn]
    have h2 : 0 ≤ Real.sqrt ((nHi : ℝ) * (L_hi + L2_hi - 1)) * l_hi_max / (8 * ((314 : ℝ) / 100)) :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlh_nn) (by norm_num)
    linarith only [hnum_check, h1, h2]
  have hlhs_le : ((L2_lo - 1) * (1 + (L2_lo + 3) / (2 * L_hi + L2_hi - 1)) - 1 - 4 / l_lo_min - 54 / l_lo_min ^ 2) *
      (nLo : ℝ) / l_lo_max ^ 2 ≤
      (n : ℝ) * (v * (l_lo + 1) - 1 - 4 / l_lo - 54 / l_lo ^ 2) / l_lo ^ 2 := by
    have hnum_le : ((L2_lo - 1) * (1 + (L2_lo + 3) / (2 * L_hi + L2_hi - 1)) - 1 - 4 / l_lo_min - 54 / l_lo_min ^ 2) *
        (nLo : ℝ) ≤ (n : ℝ) * (v * (l_lo + 1) - 1 - 4 / l_lo - 54 / l_lo ^ 2) := by
      rw [mul_comm (n : ℝ)]
      exact mul_le_mul hcoeff_le (by exact_mod_cast hlo) (Nat.cast_nonneg _) (by linarith only [hcoeff_nn, hcoeff_le])
    have hnum_nn : 0 ≤ ((L2_lo - 1) * (1 + (L2_lo + 3) / (2 * L_hi + L2_hi - 1)) - 1 - 4 / l_lo_min - 54 / l_lo_min ^ 2) *
        (nLo : ℝ) := mul_nonneg hcoeff_nn (Nat.cast_nonneg _)
    exact div_le_div₀ (hnum_nn.trans hnum_le) hnum_le (sq_pos_of_pos (lt_of_lt_of_le hll_min_pos hll_ge))
      (pow_le_pow_left₀ (lt_of_lt_of_le hll_min_pos hll_ge).le hll_le 2)
  have herr_le : 100 + Real.sqrt x * Real.log x / (8 * Real.pi) ≤
      100 + Real.sqrt ((nHi : ℝ) * (L_hi + L2_hi - 1)) * l_hi_max / (8 * ((314 : ℝ) / 100)) := by
    have hx_le : x ≤ (nHi : ℝ) * (L_hi + L2_hi - 1) := by
      dsimp [x]
      exact mul_le_mul (by exact_mod_cast hhi) (by linarith only [hL2, hLL2])
        (by linarith only [hL_lo_pos, hL1, hLL1, hL2_lo_ge]) (Nat.cast_nonneg _)
    have hpi : (314 : ℝ) / 100 ≤ Real.pi := by linarith only [Real.pi_gt_d2]
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx_2657])
    have hlh_nn : 0 ≤ l_hi_max := by
      have hu_hi_nn : 0 ≤ (L2_hi - 1) / L_lo := div_nonneg (by linarith only [hLL1, hLL2, hL2_lo_ge]) (by linarith only [hL_lo_pos])
      dsimp [l_hi_max]; linarith only [hL_lo_pos, hL1, hL2, hL2_lo_ge, hLL1, hLL2, hu_hi_nn]
    have hdiv := div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) hlh_nn)
      (mul_le_mul (Real.sqrt_le_sqrt hx_le) (hl_hi.trans hlh_le) hlogx_nn (Real.sqrt_nonneg _))
      (by norm_num : (0 : ℝ) < 8 * ((314 : ℝ) / 100))
      (by linarith only [hpi] : 8 * ((314 : ℝ) / 100) ≤ 8 * Real.pi)
    linarith only [hdiv]
  have hs := schoenfeld_pi_bound hx_2657
  have hli := li_upper_bound hx_e9
  have hpi_lt : (Nat.primeCounting ⌊x⌋₊ : ℝ) < (n : ℝ) := by
    have habs := (abs_sub_le_iff.mp hs).1
    linarith only [habs, hli, hmain, hlhs_le, herr_le, hnum_check]
  exact nth_prime_gt_of_primeCounting_lt (by omega) (by exact_mod_cast hpi_lt)

private lemma log_bound_helper {m : ℕ} {a b : ℝ} (hm : 0 < m)
    (ha : Real.exp a ≤ (m : ℝ)) (hb : (m : ℝ) ≤ Real.exp b) :
    a ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ b := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact ⟨(Real.le_log_iff_exp_le hm_pos).mpr ha, (Real.log_le_iff_le_exp hm_pos).mpr hb⟩

private lemma exp_le_pow32 {a r : ℝ} (c : ℝ) (ha0 : 0 ≤ a) (ha1 : a / 32 ≤ 1)
    (hc1 : 1 + (a / 32) + (a / 32) ^ 2 / 2 + (a / 32) ^ 3 / 6 + (a / 32) ^ 4 / 24 +
      (a / 32) ^ 5 / 120 + (a / 32) ^ 6 / 600 ≤ c)
    (hc2 : c ^ 32 ≤ r) : Real.exp a ≤ r := by
  have hpow : Real.exp a = (Real.exp (a / 32)) ^ 32 := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hpow]
  have habs : |a / 32| ≤ 1 := by rw [abs_of_nonneg (by linarith only [ha0])]; exact ha1
  have hb := Real.exp_bound habs (n := 6) (by norm_num)
  have hinner : |a / 32| = a / 32 := abs_of_nonneg (by linarith only [ha0])
  rw [hinner] at hb
  have hu : Real.exp (a / 32) ≤ c := by
    have h1 : Real.exp (a / 32) ≤ (∑ k ∈ Finset.range 6, (a / 32) ^ k / (k.factorial : ℝ)) +
        (a / 32) ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) := by
      linarith only [(abs_le.mp hb).2]
    have hsum : (∑ k ∈ Finset.range 6, (a / 32) ^ k / (k.factorial : ℝ)) =
        1 + (a / 32) + (a / 32) ^ 2 / 2 + (a / 32) ^ 3 / 6 + (a / 32) ^ 4 / 24 + (a / 32) ^ 5 / 120 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
      norm_num
    have hc : (Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6) ≤ 1 / 600 := by norm_num [Nat.factorial]
    have hp6 : 0 ≤ (a / 32) ^ 6 := pow_nonneg (by linarith only [ha0]) 6
    rw [hsum] at h1
    nlinarith only [h1, hc, hp6, hc1]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 32).trans hc2

private lemma exp_ge_pow32 {a r : ℝ} (c : ℝ) (ha0 : 0 ≤ a) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1 + (a / 32) + (a / 32) ^ 2 / 2 + (a / 32) ^ 3 / 6 + (a / 32) ^ 4 / 24 +
      (a / 32) ^ 5 / 120)
    (hc2 : r ≤ c ^ 32) : r ≤ Real.exp a := by
  have hpow : Real.exp a = (Real.exp (a / 32)) ^ 32 := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hpow]
  have hs := Real.sum_le_exp_of_nonneg (x := a / 32) (by linarith only [ha0]) 6
  have hsum : (∑ k ∈ Finset.range 6, (a / 32) ^ k / (k.factorial : ℝ)) =
      1 + (a / 32) + (a / 32) ^ 2 / 2 + (a / 32) ^ 3 / 6 + (a / 32) ^ 4 / 24 + (a / 32) ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
    norm_num
  rw [hsum] at hs
  exact hc2.trans (pow_le_pow_left₀ hc0 (hc1.trans hs) 32)

private lemma log_le_two_tenths_mul {L : ℝ} (hL : (16 : ℝ) ≤ L) :
    Real.log L ≤ (18 : ℝ) / 100 * L := by
  let f : ℝ → ℝ := fun t => (18 : ℝ) / 100 * t - Real.log t
  have hderiv : ∀ t ∈ Set.Icc (16 : ℝ) L, HasDerivAt f ((18 : ℝ) / 100 - 1 / t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith only [ht.1]
    have h1 : HasDerivAt (fun x : ℝ => (18 : ℝ) / 100 * x) ((18 : ℝ) / 100) t := by
      simpa using (hasDerivAt_id t).const_mul ((18 : ℝ) / 100)
    have h2 := Real.hasDerivAt_log ht0.ne'
    convert h1.sub h2 using 1
    rw [one_div]
  have hmono : MonotoneOn f (Set.Icc (16 : ℝ) L) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        have h1 : 1 / t ≤ 1 / (16 : ℝ) := div_le_div_of_nonneg_left zero_le_one (by norm_num) ht'.1
        norm_num at h1 ⊢
        linarith only [h1])
  have hf0 : 0 ≤ f 16 := by
    dsimp [f]
    have hlog : Real.log 16 ≤ (288 : ℝ) / 100 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact exp_ge_pow32 (109417 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [hlog]
  have hle := hmono ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ hL
  dsimp [f] at hf0 hle
  linarith only [hf0, hle]

private lemma dusart_lower_ge_10M :
    ∀ n : ℕ, 10000000 ≤ n →
      (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) <
        (Nat.nth Nat.Prime (n - 1) : ℝ) := by
  intro n hn
  have hnR : (10000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  obtain ⟨hx_e9, hx_2657, hmain, hl_hi⟩ := lower_tail_algebra (n := n) (by omega)
  set L := Real.log (n : ℝ)
  set L2 := Real.log L
  set x := (n : ℝ) * (L + L2 - 1)
  set u := (L2 - 1) / L
  set v := 2 * u / (2 + u)
  set l_lo := L + L2 + v
  set l_hi := L + L2 + u
  have hL_ge : (1611 : ℝ) / 100 ≤ L := by
    rw [show L = Real.log (n : ℝ) from rfl, Real.le_log_iff_exp_le hn_pos]
    exact (exp_le_pow32 (165441 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans hnR
  have hL_pos : 0 < L := by linarith only [hL_ge]
  have hL2_ge : (2779 : ℝ) / 1000 ≤ L2 := by
    have h1 := Real.log_le_log (by norm_num) hL_ge
    have h2 : (2779 : ℝ) / 1000 ≤ Real.log ((1611 : ℝ) / 100) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact exp_le_pow32 (109073 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact h2.trans h1
  have hL2_le : L2 ≤ (18 : ℝ) / 100 * L := log_le_two_tenths_mul (by linarith only [hL_ge])
  have hu_pos : 0 < u := div_pos (by linarith only [hL2_ge]) hL_pos
  have hu_le : u ≤ (18 : ℝ) / 100 := by
    dsimp [u]; rw [div_le_iff₀ hL_pos]; linarith only [hL2_le]
  have hv_le_u : v ≤ u := by
    dsimp [v]; rw [div_le_iff₀ (by linarith only [hu_pos])]; nlinarith only [hu_pos]
  have hv_pos : 0 < v := div_pos (by linarith only [hu_pos]) (by linarith only [hu_pos])
  have hl_lo_ge : (1888 : ℝ) / 100 ≤ l_lo := by dsimp [l_lo]; linarith only [hL_ge, hL2_ge, hv_pos]
  have hl_hi_le : l_hi ≤ (120 : ℝ) / 100 * L := by
    dsimp [l_hi]; linarith only [hL2_le, hu_le, hL_ge]
  have hl_lo_le : l_lo ≤ (120 : ℝ) / 100 * L := by
    dsimp [l_lo, l_hi] at hl_hi_le ⊢; linarith only [hv_le_u, hl_hi_le]
  -- Lower bound v * (l_lo + 1) ≥ L2 - 1
  have hvl_ge : L2 - 1 ≤ v * (l_lo + 1) := by
    have hv_eq : v = 2 * (L2 - 1) / (2 * L + L2 - 1) := by
      dsimp [v, u]; field_simp [hL_pos.ne']; ring
    rw [hv_eq, div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hL_ge, hL2_ge])]
    dsimp [l_lo]
    nlinarith only [hL2_ge, hv_pos]
  have hcoeff : (415 : ℝ) / 1000 ≤ v * (l_lo + 1) - 1 - 4 / l_lo - 54 / l_lo ^ 2 := by
    have h4 : 4 / l_lo ≤ 4 / ((1888 : ℝ) / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl_lo_ge
    have h54 : 54 / l_lo ^ 2 ≤ 54 / ((1888 : ℝ) / 100) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hl_lo_ge 2)
    norm_num at h4 h54 ⊢
    linarith only [hvl_ge, hL2_ge, h4, h54]
  have hlhs_ge : (288 : ℝ) / 1000 * ((n : ℝ) / L ^ 2) ≤
      (n : ℝ) * (v * (l_lo + 1) - 1 - 4 / l_lo - 54 / l_lo ^ 2) / l_lo ^ 2 := by
    have h1 : (n : ℝ) * ((415 : ℝ) / 1000) / (((120 : ℝ) / 100 * L) ^ 2) ≤
        (n : ℝ) * (v * (l_lo + 1) - 1 - 4 / l_lo - 54 / l_lo ^ 2) / l_lo ^ 2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcoeff hn_pos.le)
        (sq_pos_of_pos (by linarith only [hl_lo_ge])) (pow_le_pow_left₀ (by linarith only [hl_lo_ge]) hl_lo_le 2)
    have h2 : (288 : ℝ) / 1000 * ((n : ℝ) / L ^ 2) ≤
        (n : ℝ) * ((415 : ℝ) / 1000) / (((120 : ℝ) / 100 * L) ^ 2) := by
      have heq : (n : ℝ) * ((415 : ℝ) / 1000) / (((120 : ℝ) / 100 * L) ^ 2) =
          ((415 : ℝ) / 1000 / ((120 : ℝ) / 100) ^ 2) * ((n : ℝ) / L ^ 2) := by
        field_simp [hL_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact h2.trans h1
  -- Upper bound 100 + √x * log x / (8 π) < 0.288 * n / L^2
  have herr_lt : 100 + Real.sqrt x * Real.log x / (8 * Real.pi) < (288 : ℝ) / 1000 * ((n : ℝ) / L ^ 2) := by
    have hx_le : x ≤ (118 : ℝ) / 100 * ((n : ℝ) * L) := by
      dsimp [x]; nlinarith only [hn_pos, hL2_le]
    have hsqrt_x : Real.sqrt x ≤ (109 : ℝ) / 100 * Real.sqrt (n : ℝ) * Real.sqrt L := by
      have h1 : Real.sqrt x ≤ Real.sqrt ((118 : ℝ) / 100) * Real.sqrt (n : ℝ) * Real.sqrt L := by
        rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith only [hx_le])
      have h118 : Real.sqrt ((118 : ℝ) / 100) ≤ (109 : ℝ) / 100 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h118 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have hpi : (314 : ℝ) / 100 ≤ Real.pi := by linarith only [Real.pi_gt_d2]
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx_2657])
    have herr1 : Real.sqrt x * Real.log x / (8 * Real.pi) ≤
        (522 : ℝ) / 10000 * Real.sqrt (n : ℝ) * (L * Real.sqrt L) := by
      have hnum := mul_le_mul hsqrt_x (hl_hi.trans hl_hi_le) hlogx_nn (by positivity)
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 8 * (314 : ℝ) / 100)
        (by linarith only [hpi] : 8 * (314 : ℝ) / 100 ≤ 8 * Real.pi)
      have hc : ((109 : ℝ) / 100 * (120 : ℝ) / 100) / (8 * (314 : ℝ) / 100) ≤ (522 : ℝ) / 10000 := by norm_num
      have heq : ((109 : ℝ) / 100 * Real.sqrt (n : ℝ) * Real.sqrt L) * ((120 : ℝ) / 100 * L) /
          (8 * (314 : ℝ) / 100) =
          (((109 : ℝ) / 100 * (120 : ℝ) / 100) / (8 * (314 : ℝ) / 100)) *
            (Real.sqrt (n : ℝ) * (L * Real.sqrt L)) := by ring
      rw [heq] at hdiv
      have hmul := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ Real.sqrt (n : ℝ) * (L * Real.sqrt L))
      linarith only [hdiv, hmul]
    -- Show L^7 / n ≤ 28.5 via exp(L) / L^7 monotone for L ≥ 7
    have hratio : L ^ 7 / (n : ℝ) ≤ (285 : ℝ) / 10 := by
      have hmono := exp_div_pow_mono (k := 7) (a := (1611 : ℝ) / 100) (b := L) (by norm_num) hL_ge
      rw [show Real.exp L = (n : ℝ) from Real.exp_log hn_pos] at hmono
      have he1611 : (9900000 : ℝ) ≤ Real.exp ((1611 : ℝ) / 100) :=
        exp_ge_pow32 (165437 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hlo : (10 : ℝ) / 285 ≤ Real.exp ((1611 : ℝ) / 100) / ((1611 : ℝ) / 100) ^ 7 := by
        have h1 := div_le_div_of_nonneg_right he1611 (by positivity : (0 : ℝ) ≤ ((1611 : ℝ) / 100) ^ 7)
        have h2 : (10 : ℝ) / 285 ≤ 9900000 / ((1611 : ℝ) / 100) ^ 7 := by norm_num
        exact h2.trans h1
      have hinv := (inv_le_inv₀ (by positivity) (by positivity)).mpr (hlo.trans hmono)
      rw [inv_div, inv_div] at hinv
      exact hinv
    have hratio_sqrt : L ^ 3 * Real.sqrt L / Real.sqrt (n : ℝ) ≤ (535 : ℝ) / 100 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      have hsq : (L ^ 3 * Real.sqrt L) ^ 2 ≤ ((535 : ℝ) / 100 * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hL_pos.le, Real.sq_sqrt hn_pos.le]
        have h1 : L ^ 7 ≤ (285 : ℝ) / 10 * (n : ℝ) := (div_le_iff₀ hn_pos).mp hratio
        have heq1 : (L ^ 3) ^ 2 * L = L ^ 7 := by ring
        have hc : (285 : ℝ) / 10 ≤ ((535 : ℝ) / 100) ^ 2 := by norm_num
        rw [heq1]; nlinarith only [h1, hc, hn_pos]
      nlinarith only [hsq, Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg L, hL_pos]
    have herr1' : (522 : ℝ) / 10000 * Real.sqrt (n : ℝ) * (L * Real.sqrt L) ≤ (280 : ℝ) / 1000 * ((n : ℝ) / L ^ 2) := by
      have h1 : L ^ 3 * Real.sqrt L ≤ (535 : ℝ) / 100 * Real.sqrt (n : ℝ) :=
        (div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp hratio_sqrt
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (n : ℝ))
      rw [show Real.sqrt (n : ℝ) * ((535 : ℝ) / 100 * Real.sqrt (n : ℝ)) =
          (535 : ℝ) / 100 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) by ring,
        Real.mul_self_sqrt hn_pos.le] at hmul
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hL_pos)]
      have hlhs : (522 : ℝ) / 10000 * Real.sqrt (n : ℝ) * (L * Real.sqrt L) * L ^ 2 =
          (522 : ℝ) / 10000 * (Real.sqrt (n : ℝ) * (L ^ 3 * Real.sqrt L)) := by ring
      rw [hlhs]
      nlinarith only [hmul, hn_pos]
    have hconst : (100 : ℝ) < (8 : ℝ) / 1000 * ((n : ℝ) / L ^ 2) := by
      have hmono := exp_div_pow_mono (k := 2) (a := (1611 : ℝ) / 100) (b := L) (by norm_num) hL_ge
      rw [show Real.exp L = (n : ℝ) from Real.exp_log hn_pos] at hmono
      have he1611 : (9900000 : ℝ) ≤ Real.exp ((1611 : ℝ) / 100) :=
        exp_ge_pow32 (165437 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hlo : (38000 : ℝ) ≤ (n : ℝ) / L ^ 2 := by
        have h1 : (38000 : ℝ) ≤ 9900000 / ((1611 : ℝ) / 100) ^ 2 := by norm_num
        have h2 := div_le_div_of_nonneg_right he1611 (by positivity : (0 : ℝ) ≤ ((1611 : ℝ) / 100) ^ 2)
        linarith only [h1, h2, hmono]
      linarith only [hlo]
    linarith only [herr1, herr1', hconst]
  have hs := schoenfeld_pi_bound hx_2657
  have hli := li_upper_bound hx_e9
  have hpi_lt : (Nat.primeCounting ⌊x⌋₊ : ℝ) < (n : ℝ) := by
    have habs := (abs_sub_le_iff.mp hs).1
    linarith only [habs, hli, hmain, hlhs_ge, herr_lt]
  exact nth_prime_gt_of_primeCounting_lt (by omega) (by exact_mod_cast hpi_lt)

/-! ### Assemble the 7 intervals on `[2600000, 10000000]` + `[10000000, ∞)` -/

private lemma check_sqrt_lt {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hsq : A < B ^ 2) :
    Real.sqrt A < B := by
  rw [Real.sqrt_lt' (by
    by_contra h0; push Not at h0
    have : B = 0 := by linarith only [hB, h0]
    subst this; norm_num at hsq; linarith only [hA, hsq])]
  exact hsq

theorem dusart_lower_ge_2600000 :
    ∀ n : ℕ, 2600000 ≤ n →
      (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) <
        (Nat.nth Nat.Prime (n - 1) : ℝ) := by
  -- Pre-certified rational enclosures for log and log log at the 8 endpoints:
  -- 2600000, 2750000, 2950000, 3200000, 4000000, 5500000, 7500000, 10000000
  have hL_260 : (1477 : ℝ) / 100 ≤ Real.log (2600000 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (158656 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_275_lo : (1482 : ℝ) / 100 ≤ Real.log (2750000 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (158904 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_275_hi : Real.log (2750000 : ℝ) ≤ (1483 : ℝ) / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (158951 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_295_lo : (1489 : ℝ) / 100 ≤ Real.log (2950000 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (159252 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_295_hi : Real.log (2950000 : ℝ) ≤ (1490 : ℝ) / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (159299 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_320_lo : (1497 : ℝ) / 100 ≤ Real.log (3200000 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (159650 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_320_hi : Real.log (3200000 : ℝ) ≤ (1498 : ℝ) / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (159698 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_400_lo : (1520 : ℝ) / 100 ≤ Real.log (4000000 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (160802 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_400_hi : Real.log (4000000 : ℝ) ≤ (1521 : ℝ) / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (160849 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_550_lo : (1552 : ℝ) / 100 ≤ Real.log (5500000 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (162418 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_550_hi : Real.log (5500000 : ℝ) ≤ (1553 : ℝ) / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (162466 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_750_lo : (1583 : ℝ) / 100 ≤ Real.log (7500000 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (163999 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_750_hi : Real.log (7500000 : ℝ) ≤ (1584 : ℝ) / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (164047 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_1000_hi : Real.log (10000000 : ℝ) ≤ (1612 : ℝ) / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (165489 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Helper to close hnum_check via check_sqrt_lt
  have hstep : ∀ (nLo nHi : ℕ), 2600000 ≤ nLo → nLo ≤ nHi →
      ∀ (L_lo L_hi L2_lo L2_hi : ℝ),
      L_lo ≤ Real.log (nLo : ℝ) → Real.log (nHi : ℝ) ≤ L_hi →
      L2_lo ≤ Real.log L_lo → Real.log L_hi ≤ L2_hi →
      14 ≤ L_lo → 2 ≤ L2_lo →
      (let u_lo := (L2_lo - 1) / L_hi
       let u_hi := (L2_hi - 1) / L_lo
       let l_lo_min := L_lo + L2_lo + 2 * u_lo / (2 + u_lo)
       let l_lo_max := L_hi + L2_hi + 2 * u_hi / (2 + u_hi)
       let l_hi_max := L_hi + L2_hi + u_hi
       let vl1_min := (L2_lo - 1) * (1 + (L2_lo + 3) / (2 * L_hi + L2_hi - 1))
       let coeff_min := vl1_min - 1 - 4 / l_lo_min - 54 / l_lo_min ^ 2
       0 ≤ coeff_min * (nLo : ℝ) / l_lo_max ^ 2 - 100 ∧
       ((nHi : ℝ) * (L_hi + L2_hi - 1)) * (l_hi_max / (8 * ((314 : ℝ) / 100))) ^ 2 <
         (coeff_min * (nLo : ℝ) / l_lo_max ^ 2 - 100) ^ 2) →
      ∀ n : ℕ, nLo ≤ n → n ≤ nHi →
        (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) <
          (Nat.nth Nat.Prime (n - 1) : ℝ) := by
    intro nLo nHi hnLo hnLe L_lo L_hi L2_lo L2_hi h1 h2 h3 h4 h5 h6 ⟨hpos, hsq⟩
    refine lower_bound_on_interval hnLo h1 h2 h3 h4 h5 h6 ?_
    dsimp only at hpos hsq ⊢
    set lhs_diff := ((L2_lo - 1) * (1 + (L2_lo + 3) / (2 * L_hi + L2_hi - 1)) - 1 -
        4 / (L_lo + L2_lo + 2 * ((L2_lo - 1) / L_hi) / (2 + (L2_lo - 1) / L_hi)) -
        54 / (L_lo + L2_lo + 2 * ((L2_lo - 1) / L_hi) / (2 + (L2_lo - 1) / L_hi)) ^ 2) *
        (nLo : ℝ) / (L_hi + L2_hi + 2 * ((L2_hi - 1) / L_lo) / (2 + (L2_hi - 1) / L_lo)) ^ 2 - 100
    have hL_le : L_lo ≤ L_hi :=
      (h1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < nLo)) (by exact_mod_cast hnLe))).trans h2
    have hL2_le : L2_lo ≤ L2_hi :=
      (h3.trans (Real.log_le_log (by linarith only [h5]) hL_le)).trans h4
    have hB : Real.sqrt ((nHi : ℝ) * (L_hi + L2_hi - 1)) *
        ((L_hi + L2_hi + (L2_hi - 1) / L_lo) / (8 * ((314 : ℝ) / 100))) < lhs_diff := by
      have hfactor : Real.sqrt ((nHi : ℝ) * (L_hi + L2_hi - 1)) *
          ((L_hi + L2_hi + (L2_hi - 1) / L_lo) / (8 * ((314 : ℝ) / 100))) =
          Real.sqrt (((nHi : ℝ) * (L_hi + L2_hi - 1)) *
            ((L_hi + L2_hi + (L2_hi - 1) / L_lo) / (8 * ((314 : ℝ) / 100))) ^ 2) := by
        have hc : 0 ≤ (L_hi + L2_hi + (L2_hi - 1) / L_lo) / (8 * ((314 : ℝ) / 100)) := by
          have h1' : 0 ≤ (L2_hi - 1) / L_lo := div_nonneg (by linarith only [h6, hL2_le]) (by linarith only [h5])
          have h2' : 0 ≤ L_hi + L2_hi + (L2_hi - 1) / L_lo := by linarith only [h5, h6, hL_le, hL2_le, h1']
          positivity
        symm
        rw [Real.sqrt_mul (by
          have : 0 ≤ L_hi + L2_hi - 1 := by linarith only [h5, h6, hL_le, hL2_le]
          positivity), Real.sqrt_sq hc]
      rw [hfactor]
      have harg_nn : 0 ≤ (nHi : ℝ) * (L_hi + L2_hi - 1) *
          ((L_hi + L2_hi + (L2_hi - 1) / L_lo) / (8 * ((314 : ℝ) / 100))) ^ 2 := by
        have : 0 ≤ L_hi + L2_hi - 1 := by linarith only [h5, h6, hL_le, hL2_le]
        positivity
      exact check_sqrt_lt harg_nn hpos hsq
    linarith only [hB, show Real.sqrt ((nHi : ℝ) * (L_hi + L2_hi - 1)) *
        (L_hi + L2_hi + (L2_hi - 1) / L_lo) / (8 * ((314 : ℝ) / 100)) =
        Real.sqrt ((nHi : ℝ) * (L_hi + L2_hi - 1)) *
          ((L_hi + L2_hi + (L2_hi - 1) / L_lo) / (8 * ((314 : ℝ) / 100))) by ring]
  intro n hn
  by_cases h1 : n ≤ 2750000
  · exact hstep 2600000 2750000 le_rfl (by decide) (1477 / 100) (1483 / 100) (2692 / 1000) (2697 / 1000)
      hL_260 hL_275_hi
      (by rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (108777 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (108793 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) n hn h1
  · by_cases h2 : n ≤ 2950000
    · exact hstep 2750000 2950000 (by decide) (by decide) (1482 / 100) (1490 / 100) (2695 / 1000) (2702 / 1000)
        hL_275_lo hL_295_hi
        (by rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (108787 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (108810 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) n (by omega) h2
    · by_cases h3 : n ≤ 3200000
      · exact hstep 2950000 3200000 (by decide) (by decide) (1489 / 100) (1498 / 100) (2700 / 1000) (2707 / 1000)
          hL_295_lo hL_320_hi
          (by rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (108804 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          (by rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (108827 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          (by norm_num) (by norm_num) (by norm_num) n (by omega) h3
      · by_cases h4 : n ≤ 4000000
        · exact hstep 3200000 4000000 (by decide) (by decide) (1497 / 100) (1521 / 100) (2705 / 1000) (2723 / 1000)
            hL_320_lo hL_400_hi
            (by rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (108821 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
            (by rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (108881 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
            (by norm_num) (by norm_num) (by norm_num) n (by omega) h4
        · by_cases h5 : n ≤ 5500000
          · exact hstep 4000000 5500000 (by decide) (by decide) (1520 / 100) (1553 / 100) (2721 / 1000) (2744 / 1000)
              hL_400_lo hL_550_hi
              (by rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (108876 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
              (by rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (108953 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
              (by norm_num) (by norm_num) (by norm_num) n (by omega) h5
          · by_cases h6 : n ≤ 7500000
            · exact hstep 5500000 7500000 (by decide) (by decide) (1552 / 100) (1584 / 100) (2742 / 1000) (2764 / 1000)
                hL_550_lo hL_750_hi
                (by rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (108947 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
                (by rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (109021 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
                (by norm_num) (by norm_num) (by norm_num) n (by omega) h6
            · by_cases h7 : n ≤ 10000000
              · exact hstep 7500000 10000000 (by decide) (by decide) (1583 / 100) (1612 / 100) (2761 / 1000) (2782 / 1000)
                  hL_750_lo hL_1000_hi
                  (by rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_le_pow32 (109012 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
                  (by rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_ge_pow32 (109082 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
                  (by norm_num) (by norm_num) (by norm_num) n (by omega) h7
              · exact dusart_lower_ge_10M n (by omega)

end Dusart1999
