import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeGrh.SieveBounds
import Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeGrh.ArithmeticSums
import Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeGrh.Moments

-- Short-interval prime bounds (from Schoenfeld RH pi(x)), twin-prime constant
-- lower bound, dyadic Goldbach exception count (from Theorem 3A(i)), and
-- Lemma 81 (lower bound on sum of rho_a^-(n;h) * rho_a^+(n;h)).
-- Adapted from Karalis and Cleveland, Zenodo record 24943007 (CC BY 4.0),
-- Appendix S Part 2 (Lemma 81 and Proof of Proposition 3AH Part (i)).

namespace KcMultSmallPrime

open Finset MeasureTheory OAI.Problem337
open scoped BigOperators

noncomputable section

-- Hypothesis signature matching Conjectures.Goldbach.RhSchoenfeldPiAssembly applied to GRH.
def SchoenfeldPiHyp : Prop :=
  let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) +
    ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
  ∀ x : ℝ, 2657 ≤ x →
    |(((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) -
      ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2)| ≤
    Real.sqrt x * Real.log x / (8 * Real.pi)

-- Hypothesis signature matching Conjectures.Goldbach.KcDeviationProgressionThreshold.
def ProgThresholdHyp : Prop := by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let C2 := ∏' p : ℕ, twin p
    let R := fun n : ℤ => ∑ p ∈ Finset.range (n.toNat + 1), w p * w (n.toNat - p)
    let S := fun n : ℤ => 2 * C2 * ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)
    ∃ C : ℝ, 0 < C ∧ ∀ (N ϑ : ℝ), 3 ≤ N → 0 < ϑ → ϑ ≤ 1 →
      ∀ (a d : ℤ) (m : ℕ), d ≠ 0 →
      ((Finset.range m).filter (fun k : ℕ =>
        let n := a + d * (k : ℤ)
        N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧ |R n - (n : ℝ) * S n| > ϑ * (n : ℝ))).card ≤
      C * (1 / ϑ ^ 2) * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3

-- 1. Short-interval prime bounds from SchoenfeldPiHyp.
theorem short_interval_primes_bounds (hPi : SchoenfeldPiHyp)
    (x1 x2 L : ℝ) (hx1 : 2657 ≤ x1) (hx12 : x1 ≤ x2) (hL : 0 < L)
    (hlog_hi : Real.log x2 ≤ 2 * L)
    (hlog_lo : L / 2 ≤ Real.log x1)
    (herr : Real.sqrt x2 * Real.log x2 ≤ (x2 - x1) / (4 * L)) :
    let Q := (Finset.Icc (Nat.ceil x1) (Nat.floor x2)).filter Nat.Prime
    (x2 - x1) / (4 * L) ≤ (Q.card : ℝ) ∧ (Q.card : ℝ) ≤ 3 * (x2 - x1) / L := by
  classical
  intro Q
  have hx2 : 2657 ≤ x2 := hx1.trans hx12
  let pi1 : ℕ := ((Finset.range (Nat.floor x1 + 1)).filter Nat.Prime).card
  let pi2 : ℕ := ((Finset.range (Nat.floor x2 + 1)).filter Nat.Prime).card
  have hfl_le : Nat.floor x1 ≤ Nat.floor x2 := Nat.floor_mono hx12
  -- pi2 - pi1 = ((Ioc (floor x1) (floor x2)).filter Prime).card.
  have hdiff_eq : pi2 - pi1 = ((Finset.Ioc (Nat.floor x1) (Nat.floor x2)).filter Nat.Prime).card := by
    have hunion : Finset.range (Nat.floor x2 + 1) =
        Finset.range (Nat.floor x1 + 1) ∪ Finset.Ioc (Nat.floor x1) (Nat.floor x2) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.range (Nat.floor x1 + 1)) (Finset.Ioc (Nat.floor x1) (Nat.floor x2)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := Finset.mem_range.mp hk1
      have h2 := (Finset.mem_Ioc.mp hk2).1
      omega
    have hcard : pi2 = pi1 + ((Finset.Ioc (Nat.floor x1) (Nat.floor x2)).filter Nat.Prime).card := by
      dsimp [pi1, pi2]
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    omega
  have hpi_le : pi1 ≤ pi2 := by
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  -- Compare Ioc (floor x1) (floor x2) with Icc (ceil x1) (floor x2): differ by at most 1 element.
  have hIoc_sub : Finset.Ioc (Nat.floor x1) (Nat.floor x2) ⊆ Finset.Icc (Nat.ceil x1) (Nat.floor x2) := by
    intro k hk
    rcases Finset.mem_Ioc.mp hk with ⟨h1, h2⟩
    refine Finset.mem_Icc.mpr ⟨?_, h2⟩
    have hx1_lt : x1 < (Nat.floor x1 : ℝ) + 1 := Nat.lt_floor_add_one x1
    have hk_ge : (Nat.floor x1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show Nat.floor x1 + 1 ≤ k by omega)
    exact Nat.ceil_le.mpr (by linarith)
  have hIcc_sub : Finset.Icc (Nat.ceil x1) (Nat.floor x2) ⊆
      insert (Nat.floor x1) (Finset.Ioc (Nat.floor x1) (Nat.floor x2)) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
    have hx1_ge : (Nat.floor x1 : ℝ) ≤ x1 := Nat.floor_le (by linarith)
    have hk_ge_x1 : x1 ≤ (k : ℝ) := Nat.ceil_le.mp h1
    have hfk : Nat.floor x1 ≤ k := by exact_mod_cast (hx1_ge.trans hk_ge_x1)
    by_cases heq : k = Nat.floor x1
    · rw [heq]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_Ioc.mpr ⟨by omega, h2⟩)
  have hQ_ge_diff : (pi2 : ℝ) - (pi1 : ℝ) ≤ (Q.card : ℝ) := by
    have h1 : pi2 - pi1 ≤ Q.card := by
      rw [hdiff_eq]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hIoc_sub)
    have h2 : ((pi2 - pi1 : ℕ) : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_sub hpi_le] at h2
  have hQ_le_diff : (Q.card : ℝ) ≤ (pi2 : ℝ) - (pi1 : ℝ) + 1 := by
    have h1 : Q.card ≤ ((Finset.Ioc (Nat.floor x1) (Nat.floor x2)).filter Nat.Prime).card + 1 := by
      have hs := Finset.card_le_card (Finset.filter_subset_filter Nat.Prime hIcc_sub)
      have hi : ((insert (Nat.floor x1) (Finset.Ioc (Nat.floor x1) (Nat.floor x2))).filter Nat.Prime).card ≤
          ((Finset.Ioc (Nat.floor x1) (Nat.floor x2)).filter Nat.Prime).card + 1 := by
        rw [Finset.filter_insert]
        split_ifs
        · exact (Finset.card_insert_le _ _).trans (by omega)
        · omega
      exact hs.trans hi
    rw [← hdiff_eq] at h1
    have h2 : (Q.card : ℝ) ≤ ((pi2 - pi1 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    rwa [Nat.cast_sub hpi_le] at h2
  -- Apply SchoenfeldPiHyp at x1 and x2.
  have h1 := hPi x1 hx1
  have h2 := hPi x2 hx2
  -- Interval integrability of 1 / log t on [2, x1] and [x1, x2].
  have hint : ∀ a b : ℝ, 2 ≤ a → a ≤ b → IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos ht1).ne').continuousWithinAt
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint 2 x1 (by norm_num) (by linarith)) (hint x1 x2 (by linarith) hx12)
  have hsub_int : (∫ t in (2 : ℝ)..x2, 1 / Real.log t) - (∫ t in (2 : ℝ)..x1, 1 / Real.log t) =
      ∫ t in x1..x2, 1 / Real.log t := by linarith
  -- Triangle inequality on |(pi2 - pi1) - integral_{x1}^{x2} dt / log t|.
  have hdiff_err : |((pi2 : ℝ) - (pi1 : ℝ)) - ∫ t in x1..x2, 1 / Real.log t| ≤
      (Real.sqrt x2 * Real.log x2 + Real.sqrt x1 * Real.log x1) / (8 * Real.pi) := by
    set li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) +
      ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
    have hrew : ((pi2 : ℝ) - (pi1 : ℝ)) - ∫ t in x1..x2, 1 / Real.log t =
        ((pi2 : ℝ) - ((∫ t in (2 : ℝ)..x2, 1 / Real.log t) + li2)) -
        ((pi1 : ℝ) - ((∫ t in (2 : ℝ)..x1, 1 / Real.log t) + li2)) := by
      rw [← hsub_int]; ring
    rw [hrew]
    have htri := abs_sub ((pi2 : ℝ) - ((∫ t in (2 : ℝ)..x2, 1 / Real.log t) + li2))
      ((pi1 : ℝ) - ((∫ t in (2 : ℝ)..x1, 1 / Real.log t) + li2))
    have hsum : Real.sqrt x2 * Real.log x2 / (8 * Real.pi) + Real.sqrt x1 * Real.log x1 / (8 * Real.pi) =
        (Real.sqrt x2 * Real.log x2 + Real.sqrt x1 * Real.log x1) / (8 * Real.pi) := by ring
    linarith [h1, h2]
  -- Integral bounds: (x2 - x1) / (2 * L) <= integral <= 2 * (x2 - x1) / L.
  have hint_lo : (x2 - x1) / (2 * L) ≤ ∫ t in x1..x2, 1 / Real.log t := by
    have hconst : ∫ _t in x1..x2, (1 / (2 * L) : ℝ) = (x2 - x1) / (2 * L) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    apply intervalIntegral.integral_mono_on hx12 intervalIntegrable_const (hint x1 x2 (by linarith) hx12)
    intro t ht
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hlogt_le : Real.log t ≤ 2 * L := (Real.log_le_log (by linarith [ht.1]) ht.2).trans hlog_hi
    exact one_div_le_one_div_of_le hlogt_pos hlogt_le
  have hint_hi : ∫ t in x1..x2, 1 / Real.log t ≤ 2 * (x2 - x1) / L := by
    have hconst : ∫ _t in x1..x2, (2 / L : ℝ) = 2 * (x2 - x1) / L := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    apply intervalIntegral.integral_mono_on hx12 (hint x1 x2 (by linarith) hx12) intervalIntegrable_const
    intro t ht
    have hlogt_ge : L / 2 ≤ Real.log t := hlog_lo.trans (Real.log_le_log (by linarith) ht.1)
    have h1 := one_div_le_one_div_of_le (show 0 < L / 2 by linarith) hlogt_ge
    linarith [show 1 / (L / 2) = 2 / L by ring]
  -- Bound error term <= (x2 - x1) / (48 * L).
  have hmono_err : Real.sqrt x1 * Real.log x1 ≤ Real.sqrt x2 * Real.log x2 :=
    mul_le_mul (Real.sqrt_le_sqrt hx12) (Real.log_le_log (by linarith) hx12)
      (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg x2)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have herr_small : (Real.sqrt x2 * Real.log x2 + Real.sqrt x1 * Real.log x1) / (8 * Real.pi) ≤
      (x2 - x1) / (48 * L) := by
    have h1 : (Real.sqrt x2 * Real.log x2 + Real.sqrt x1 * Real.log x1) / (8 * Real.pi) ≤
        (2 * (Real.sqrt x2 * Real.log x2)) / (8 * 3) := by
      have hnum_nn : 0 ≤ 2 * (Real.sqrt x2 * Real.log x2) :=
        mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith)))
      apply div_le_div₀ hnum_nn (by linarith) (by norm_num) (by linarith)
    have h2 : (2 * (Real.sqrt x2 * Real.log x2)) / (8 * 3) = (Real.sqrt x2 * Real.log x2) / 12 := by ring
    have h3 : (Real.sqrt x2 * Real.log x2) / 12 ≤ ((x2 - x1) / (4 * L)) / 12 :=
      div_le_div_of_nonneg_right herr (by norm_num)
    have h4 : ((x2 - x1) / (4 * L)) / 12 = (x2 - x1) / (48 * L) := by ring
    linarith
  have hone_le : 1 ≤ (x2 - x1) / (4 * L) := by
    have hsq : (1 : ℝ) ≤ Real.sqrt x2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlg : (1 : ℝ) ≤ Real.log x2 := by
      have hexp : Real.exp 1 ≤ x2 := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx2
      have := Real.log_le_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at this
    have hprod : 1 ≤ Real.sqrt x2 * Real.log x2 := by nlinarith
    linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff_err
  have hdiff_nn : 0 ≤ (x2 - x1) / L := div_nonneg (by linarith) hL.le
  constructor
  · linarith [show (x2 - x1) / (2 * L) - (x2 - x1) / (48 * L) = (23 / 48) * ((x2 - x1) / L) by ring,
      show (x2 - x1) / (4 * L) = (1 / 4) * ((x2 - x1) / L) by ring]
  · linarith [show 2 * (x2 - x1) / L + (x2 - x1) / (48 * L) + (x2 - x1) / (4 * L) =
      (109 / 48) * ((x2 - x1) / L) by ring,
      show 3 * (x2 - x1) / L = 3 * ((x2 - x1) / L) by ring]

-- 2. Elementary lower bound on the twin-prime constant: 75/64 <= 2 * C2.
def twinFactor (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

lemma twinFactor_pos (p : ℕ) : 0 < twinFactor p := by
  unfold twinFactor
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · norm_num

lemma twinFactor_le_one (p : ℕ) : twinFactor p ≤ 1 := by
  unfold twinFactor
  split_ifs with h
  · have hnn : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

lemma telescoping_one_sub_inv_sq (M : ℕ) (hM : 6 ≤ M) :
    ∏ k ∈ Finset.Ico 6 M, (1 - 1 / (k : ℝ) ^ 2) ≥ 5 / 6 := by
  have hexact : ∀ n : ℕ, 7 ≤ n →
      ∏ k ∈ Finset.Ico 6 n, (1 - 1 / (k : ℝ) ^ 2) = (5 / 6 : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ r ihr =>
      by_cases hr : r = 6
      · subst hr
        have hI : Finset.Ico 6 7 = {6} := by decide
        rw [hI, Finset.prod_singleton]
        norm_num
      · have hr7 : 7 ≤ r := by omega
        have hsplit : Finset.Ico 6 (r + 1) = insert r (Finset.Ico 6 r) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : r ∉ Finset.Ico 6 r := by simp
        rw [hsplit, Finset.prod_insert hnot, ihr hr7]
        have hrR : (7 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr7
        push_cast
        field_simp [(show (r : ℝ) ≠ 0 by linarith), (show (r : ℝ) - 1 ≠ 0 by linarith)]
        ring
  by_cases hM6 : M = 6
  · subst hM6; simp; norm_num
  · rw [hexact M (by omega)]
    have hMR : (7 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 7 ≤ M by omega)
    have hge1 : (1 : ℝ) ≤ (M : ℝ) / ((M : ℝ) - 1) := by
      rw [one_le_div (by linarith : 0 < (M : ℝ) - 1)]
      linarith
    linarith

lemma prod_range_twinFactor_ge (N : ℕ) : (75 / 128 : ℝ) ≤ ∏ p ∈ Finset.range N, twinFactor p := by
  by_cases hN : N < 7
  · interval_cases N <;>
      simp [Finset.prod_range_succ, twinFactor] <;> norm_num
  · have hN7 : 7 ≤ N := by omega
    have hsplit : Finset.range N = Finset.range 7 ∪ Finset.Ico 7 N := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 7) (Finset.Ico 7 N) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    rw [hsplit, Finset.prod_union hdisj]
    have h7 : ∏ p ∈ Finset.range 7, twinFactor p = 45 / 64 := by
      simp [Finset.prod_range_succ, twinFactor]
      norm_num
    have htail : (5 / 6 : ℝ) ≤ ∏ p ∈ Finset.Ico 7 N, twinFactor p := by
      have h1 : ∏ p ∈ Finset.Ico 7 N, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
          ∏ p ∈ Finset.Ico 7 N, twinFactor p := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hp).1
          have hsq : (36 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
          have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 36 := one_div_le_one_div_of_le (by norm_num) hsq
          linarith
        · intro p hp
          unfold twinFactor
          split_ifs
          · exact le_rfl
          · have hnn : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
            linarith
      have hshift : ∏ p ∈ Finset.Ico 7 N, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
          ∏ k ∈ Finset.Ico 6 (N - 1), (1 - 1 / (k : ℝ) ^ 2) := by
        refine Finset.prod_bij (fun p _ => p - 1) ?_ ?_ ?_ ?_
        · intro p hp; rcases Finset.mem_Ico.mp hp with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_Ico.mp hp1).1; have h2 := (Finset.mem_Ico.mp hp2).1; omega
        · intro k hk; rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro p hp
          have hp1 : 1 ≤ p := by have := (Finset.mem_Ico.mp hp).1; omega
          rw [Nat.cast_sub hp1, Nat.cast_one]
      rw [hshift] at h1
      exact (telescoping_one_sub_inv_sq (N - 1) (by omega)).trans h1
    rw [h7]
    linarith

theorem two_mul_C2_ge :
    (75 / 64 : ℝ) ≤ 2 * ∏' p : ℕ, twinFactor p := by
  let P : ℕ → ℝ := fun N => ∏ p ∈ Finset.range N, twinFactor p
  have hP_anti : Antitone P := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp [P]
    rw [Finset.prod_range_succ]
    have hnn : 0 ≤ ∏ p ∈ Finset.range n, twinFactor p :=
      Finset.prod_nonneg fun p _ => (twinFactor_pos p).le
    have hle := twinFactor_le_one n
    nlinarith
  have hP_bdd : BddBelow (Set.range P) := ⟨75 / 128, by rintro _ ⟨n, rfl⟩; exact prod_range_twinFactor_ge n⟩
  let L : ℝ := ⨅ n : ℕ, P n
  have hL_ge : 75 / 128 ≤ L := le_ciInf prod_range_twinFactor_ge
  have hL_le : ∀ n : ℕ, L ≤ P n := fun n => ciInf_le hP_bdd n
  have hP_tendsto : Filter.Tendsto P Filter.atTop (nhds L) := tendsto_atTop_ciInf hP_anti hP_bdd
  -- Show HasProd twinFactor L directly from convergence of finite range products.
  have hhas : HasProd twinFactor L := by
    rw [HasProd]
    change Filter.Tendsto (fun s : Finset ℕ => ∏ p ∈ s, twinFactor p) Filter.atTop (nhds L)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hP_tendsto ε hε
    refine ⟨Finset.range M, fun s hs => ?_⟩
    let N := s.sup id + M + 1
    have hs_sub : s ⊆ Finset.range N := by
      intro p hp
      rw [Finset.mem_range]
      have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
      omega
    have hprod_le_M : ∏ p ∈ s, twinFactor p ≤ P M := by
      have h1 : ∏ p ∈ s, twinFactor p = (∏ p ∈ Finset.range M, twinFactor p) *
          (∏ p ∈ s \ Finset.range M, twinFactor p) := by
        rw [← Finset.prod_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hs]
      rw [h1]
      have h2 : ∏ p ∈ s \ Finset.range M, twinFactor p ≤ 1 :=
        real_prod_le_one _ _ (fun p _ => (twinFactor_pos p).le) (fun p _ => twinFactor_le_one p)
      have h3 : 0 ≤ P M := Finset.prod_nonneg fun p _ => (twinFactor_pos p).le
      dsimp [P] at h3 ⊢
      nlinarith
    have hN_le_prod : P N ≤ ∏ p ∈ s, twinFactor p := by
      have h1 : P N = (∏ p ∈ s, twinFactor p) * (∏ p ∈ Finset.range N \ s, twinFactor p) := by
        dsimp [P]
        rw [← Finset.prod_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hs_sub]
      rw [h1]
      have h2 : ∏ p ∈ Finset.range N \ s, twinFactor p ≤ 1 :=
        real_prod_le_one _ _ (fun p _ => (twinFactor_pos p).le) (fun p _ => twinFactor_le_one p)
      have h3 : 0 ≤ ∏ p ∈ s, twinFactor p := Finset.prod_nonneg fun p _ => (twinFactor_pos p).le
      nlinarith
    have hM_dist := hM M le_rfl
    rw [Real.dist_eq] at hM_dist ⊢
    have hLM : L ≤ P M := hL_le M
    have hLN : L ≤ P N := hL_le N
    rw [abs_of_nonneg (by linarith)] at hM_dist
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [hhas.tprod_eq]
  linarith

-- 3. Odd Goldbach count rOdd(m) and dyadic exception bound from ProgThresholdHyp.
def rOdd (m : ℕ) : ℕ :=
  ((Finset.Icc 3 m).filter (fun p : ℕ => Nat.Prime p ∧ 3 ≤ m - p ∧ Nat.Prime (m - p))).card

lemma rOdd_ge_of_R_ge (m : ℕ) (h : ℝ) (hh : 3 ≤ h) (hm : (m : ℝ) ≤ h)
    (hR : (m : ℝ) / 2 ≤
      ∑ p ∈ Finset.range (m + 1),
        (if Nat.Prime p then Real.log (p : ℝ) else 0) *
        (if Nat.Prime (m - p) then Real.log ((m - p : ℕ) : ℝ) else 0)) :
    (m : ℝ) / (2 * (Real.log h) ^ 2) - 2 ≤ (rOdd m : ℝ) := by
  classical
  let w : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  have hw_le : ∀ p ≤ m, w p ≤ Real.log h := by
    intro p hpm
    dsimp [w]
    split_ifs with hp
    · exact Real.log_le_log (by exact_mod_cast hp.pos) ((by exact_mod_cast hpm : (p : ℝ) ≤ (m : ℝ)).trans hm)
    · exact hlogh_pos.le
  have hw_nn : ∀ p, 0 ≤ w p := by
    intro p; dsimp [w]; split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  let OddSet := (Finset.Icc 3 m).filter (fun p => Nat.Prime p ∧ 3 ≤ m - p ∧ Nat.Prime (m - p))
  let TwoSet : Finset ℕ := {2, m - 2}
  have hterm_le : ∀ p ∈ Finset.range (m + 1),
      w p * w (m - p) ≤ (if p ∈ OddSet ∪ TwoSet then (Real.log h) ^ 2 else 0) := by
    intro p hp
    have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    by_cases hmem : p ∈ OddSet ∪ TwoSet
    · rw [if_pos hmem]
      have h1 := hw_le p hpm
      have h2 := hw_le (m - p) (Nat.sub_le m p)
      rw [sq]
      exact mul_le_mul h1 h2 (hw_nn _) hlogh_pos.le
    · rw [if_neg hmem]
      by_cases hpp : Nat.Prime p
      · by_cases hmp : Nat.Prime (m - p)
        · exfalso
          apply hmem
          by_cases hp2 : p = 2
          · exact Finset.mem_union_right _ (by rw [hp2]; simp [TwoSet])
          · by_cases hmp2 : m - p = 2
            · have heq : p = m - 2 := by omega
              exact Finset.mem_union_right _ (by rw [heq]; simp [TwoSet])
            · have hp3 : 3 ≤ p := by have := hpp.two_le; omega
              have hmp3 : 3 ≤ m - p := by have := hmp.two_le; omega
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨hp3, hpm⟩, hpp, hmp3, hmp⟩)
        · simp [w, hmp]
      · simp [w, hpp]
  have hsum_le : ∑ p ∈ Finset.range (m + 1), w p * w (m - p) ≤
      (((OddSet ∪ TwoSet).card : ℝ)) * (Real.log h) ^ 2 := by
    calc ∑ p ∈ Finset.range (m + 1), w p * w (m - p)
        ≤ ∑ p ∈ Finset.range (m + 1), if p ∈ OddSet ∪ TwoSet then (Real.log h) ^ 2 else 0 :=
          Finset.sum_le_sum hterm_le
      _ = (((Finset.range (m + 1)).filter (fun p => p ∈ OddSet ∪ TwoSet)).card : ℝ) * (Real.log h) ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((OddSet ∪ TwoSet).card : ℝ) * (Real.log h) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact_mod_cast Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
  have hcard_le : ((OddSet ∪ TwoSet).card : ℝ) ≤ (rOdd m : ℝ) + 2 := by
    have h1 := Finset.card_union_le OddSet TwoSet
    have h2 : TwoSet.card ≤ 2 := Finset.card_le_two
    have h3 : (OddSet ∪ TwoSet).card ≤ OddSet.card + 2 := by omega
    exact_mod_cast h3
  have hcomb : (m : ℝ) / 2 ≤ ((rOdd m : ℝ) + 2) * (Real.log h) ^ 2 := by
    have h1 : (m : ℝ) / 2 ≤ ((OddSet ∪ TwoSet).card : ℝ) * (Real.log h) ^ 2 := hR.trans hsum_le
    have h2 := mul_le_mul_of_nonneg_right hcard_le (sq_nonneg (Real.log h))
    linarith
  have hdiv : (m : ℝ) / (2 * (Real.log h) ^ 2) ≤ (rOdd m : ℝ) + 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem goldbach_exception_count_le (hProg : ProgThresholdHyp) :
    ∃ Cprog : ℝ, 0 < Cprog ∧ ∀ (ε0 : ℝ), 0 < ε0 → ε0 < 1 →
      let Kdyad : ℕ := Nat.ceil (1 / ε0)
      ∀ (a : ℕ) (h : ℝ), 1 ≤ a → 3 ≤ h →
        3 * (2 : ℝ) ^ Kdyad ≤ h →
        8 * (Real.log h) ^ 2 ≤ ε0 * h →
        (((Finset.Icc 1 (Nat.floor (h / (a : ℝ)))).filter (fun d : ℕ =>
          Even d ∧ ε0 * h / (a : ℝ) ≤ (d : ℝ) ∧
          (rOdd (a * d) : ℝ) < ε0 * h / (4 * (Real.log h) ^ 2))).card : ℝ) ≤
        4 * (Kdyad : ℝ) * Cprog *
          Real.sqrt ((Nat.floor (h / (a : ℝ)) + 1 : ℕ) : ℝ) * (Real.log (3 * h)) ^ 3 := by
  classical
  obtain ⟨Cprog, hCpos, hP⟩ := hProg
  refine ⟨Cprog, hCpos, ?_⟩
  intro ε0 hε0 hε1 Kdyad a h ha hh h3pow hlog2
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  have h2pow_ge : 1 / ε0 ≤ (2 : ℝ) ^ Kdyad := by
    have h1 : 1 / ε0 ≤ (Kdyad : ℝ) := Nat.le_ceil (1 / ε0)
    have h2 : (Kdyad : ℝ) ≤ (2 : ℝ) ^ Kdyad := by
      have hn : Kdyad ≤ 2 ^ Kdyad := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast hn
    linarith
  have hlow_cover : h / (2 : ℝ) ^ Kdyad ≤ ε0 * h := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h2pow_ge (by positivity : 0 ≤ ε0 * h)
    have hsimp : ε0 * h * (1 / ε0) = h := by field_simp [hε0.ne']
    linarith
  let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
  let R := fun n : ℤ => ∑ p ∈ Finset.range (n.toNat + 1), w p * w (n.toNat - p)
  let S := fun n : ℤ => 2 * (∏' p : ℕ, twinFactor p) *
    ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let mLim : ℕ := Nat.floor (h / (a : ℝ)) + 1
  let Ebad := (Finset.Icc 1 (Nat.floor (h / (a : ℝ)))).filter (fun d : ℕ =>
    Even d ∧ ε0 * h / (a : ℝ) ≤ (d : ℝ) ∧
    (rOdd (a * d) : ℝ) < ε0 * h / (4 * (Real.log h) ^ 2))
  let badAt : ℕ → Finset ℕ := fun i =>
    let Ni := h / (2 : ℝ) ^ (i + 1)
    (Finset.range mLim).filter (fun k : ℕ =>
      let n := (0 : ℤ) + (a : ℤ) * (k : ℤ)
      Ni ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Ni ∧ Even n ∧ |R n - (n : ℝ) * S n| > (1 / 2 : ℝ) * (n : ℝ))
  -- Cover Ebad by union of badAt i over i < Kdyad.
  have hcov : Ebad ⊆ (Finset.range Kdyad).biUnion badAt := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdEven, hdLo, hdrBad⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdHi⟩
    have hd_lt_m : d < mLim := by dsimp [mLim]; omega
    have had_hi : ((a * d : ℕ) : ℝ) ≤ h := by
      have h1 : (d : ℝ) ≤ h / (a : ℝ) := (Nat.cast_le.mpr hdHi).trans (Nat.floor_le (by positivity))
      rw [le_div_iff₀ haR] at h1
      push_cast; linarith
    have had_lo : ε0 * h ≤ ((a * d : ℕ) : ℝ) := by
      have h1 := hdLo
      rw [div_le_iff₀ haR] at h1
      push_cast; linarith
    -- Find i < Kdyad with h / 2^(i + 1) <= a*d <= h / 2^i.
    have hex_i : ∃ i < Kdyad, h / (2 : ℝ) ^ (i + 1) ≤ ((a * d : ℕ) : ℝ) ∧
        ((a * d : ℕ) : ℝ) ≤ 2 * (h / (2 : ℝ) ^ (i + 1)) := by
      have hK_pos : 1 ≤ Kdyad := by
        dsimp [Kdyad]
        have : (1 : ℝ) < 1 / ε0 := (one_lt_div hε0).mpr hε1
        have := Nat.lt_ceil.mpr this
        omega
      -- Use induction starting at Kdyad >= 1.
      have hstep1 : ∀ k : ℕ, 1 ≤ k → h / (2 : ℝ) ^ k ≤ ((a * d : ℕ) : ℝ) → ((a * d : ℕ) : ℝ) ≤ h →
          ∃ i < k, h / (2 : ℝ) ^ (i + 1) ≤ ((a * d : ℕ) : ℝ) ∧ ((a * d : ℕ) : ℝ) ≤ h / (2 : ℝ) ^ i := by
        intro k hk
        induction k with
        | zero => omega
        | succ r ih =>
          intro hlo hhi
          by_cases hr0 : r = 0
          · subst hr0
            exact ⟨0, Nat.zero_lt_one, by simpa using hlo, by simpa using hhi⟩
          · by_cases hmid : h / (2 : ℝ) ^ r ≤ ((a * d : ℕ) : ℝ)
            · obtain ⟨i, hir, hi1, hi2⟩ := ih (by omega) hmid hhi
              exact ⟨i, by omega, hi1, hi2⟩
            · push_neg at hmid
              exact ⟨r, Nat.lt_succ_self r, hlo, hmid.le⟩
      obtain ⟨i, hiK, hi1, hi2⟩ := hstep1 Kdyad hK_pos (hlow_cover.trans had_lo) had_hi
      refine ⟨i, hiK, hi1, ?_⟩
      have heq : 2 * (h / (2 : ℝ) ^ (i + 1)) = h / (2 : ℝ) ^ i := by
        rw [pow_succ]; ring
      linarith
    obtain ⟨i, hiK, hi1, hi2⟩ := hex_i
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hiK, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_lt_m, ?_, ?_, ?_, ?_⟩
    · simpa using hi1
    · simpa using hi2
    · obtain ⟨t, ht⟩ := hdEven
      exact ⟨(a : ℤ) * (t : ℤ), by push_cast [ht]; ring⟩
    · -- Prove |R(a*d) - (a*d)*S(a*d)| > (1/2)*(a*d).
      by_contra hnot
      push_neg at hnot
      let n : ℤ := (0 : ℤ) + (a : ℤ) * (d : ℤ)
      have hn_eq : n = ((a * d : ℕ) : ℤ) := by dsimp [n]; push_cast; ring
      have hSn_ge1 : 1 ≤ S n := by
        dsimp [S]
        have hC2 := two_mul_C2_ge
        have hprod_ge1 : 1 ≤ ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p),
            ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
          apply real_one_le_prod
          intro p hp
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
          rw [one_le_div (by linarith : 0 < (p : ℝ) - 2)]
          linarith
        nlinarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [hn_eq]; exact_mod_cast Nat.mul_pos ha hd1
      have hR_ge : (n : ℝ) / 2 ≤ R n := by
        have habs := (abs_le.mp hnot).1
        have hSn_mul : (n : ℝ) ≤ (n : ℝ) * S n := le_mul_of_one_le_right hn_pos.le hSn_ge1
        linarith
      have htoNat : n.toNat = a * d := by rw [hn_eq, Int.toNat_natCast]
      have hR_ge' : ((a * d : ℕ) : ℝ) / 2 ≤
          ∑ p ∈ Finset.range (a * d + 1), w p * w (a * d - p) := by
        have heq1 : (n : ℝ) = ((a * d : ℕ) : ℝ) := by rw [hn_eq]; push_cast; rfl
        rw [← heq1]
        simpa [R, htoNat] using hR_ge
      have hr_ge := rOdd_ge_of_R_ge (a * d) h hh had_hi hR_ge'
      have hdiv_ge : ε0 * h / (2 * (Real.log h) ^ 2) ≤ ((a * d : ℕ) : ℝ) / (2 * (Real.log h) ^ 2) :=
        div_le_div_of_nonneg_right had_lo (by positivity)
      have htwo_le : 2 ≤ ε0 * h / (4 * (Real.log h) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith [show ε0 * h / (2 * (Real.log h) ^ 2) = 2 * (ε0 * h / (4 * (Real.log h) ^ 2)) by ring]
  -- Bound each badAt i using hP.
  have hbad_le : ∀ i ∈ Finset.range Kdyad,
      ((badAt i).card : ℝ) ≤
        4 * Cprog * Real.sqrt (mLim : ℝ) * (Real.log (3 * h)) ^ 3 := by
    intro i hi
    have hiK : i < Kdyad := Finset.mem_range.mp hi
    let Ni := h / (2 : ℝ) ^ (i + 1)
    have hNi_ge3 : 3 ≤ Ni := by
      dsimp [Ni]
      rw [le_div_iff₀ (by positivity)]
      have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ Kdyad :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hNi_le_h : Ni ≤ h := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
    have hPi := hP Ni (1 / 2) hNi_ge3 (by norm_num) (by norm_num) 0 (a : ℤ) mLim
      (by exact_mod_cast (show a ≠ 0 by omega))
    have hlog_le : Real.log (3 * Ni) ≤ Real.log (3 * h) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_nn : 0 ≤ Real.log (3 * Ni) := Real.log_nonneg (by linarith)
    have hlog3_le : (Real.log (3 * Ni)) ^ 3 ≤ (Real.log (3 * h)) ^ 3 :=
      pow_le_pow_left₀ hlog_nn hlog_le 3
    have hinv_sq : (1 : ℝ) / (1 / 2 : ℝ) ^ 2 = 4 := by norm_num
    rw [hinv_sq] at hPi
    have hmul : Cprog * 4 * Real.sqrt (mLim : ℝ) * (Real.log (3 * Ni)) ^ 3 ≤
        4 * Cprog * Real.sqrt (mLim : ℝ) * (Real.log (3 * h)) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hlog3_le (show 0 ≤ 4 * Cprog * Real.sqrt (mLim : ℝ) by positivity)
      linarith
    exact hPi.trans hmul
  -- Union bound over i < Kdyad.
  have hcard_union : (Ebad.card : ℝ) ≤ ∑ i ∈ Finset.range Kdyad, ((badAt i).card : ℝ) := by
    have h1 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    exact_mod_cast h1
  calc (Ebad.card : ℝ)
      ≤ ∑ i ∈ Finset.range Kdyad, ((badAt i).card : ℝ) := hcard_union
    _ ≤ ∑ _i ∈ Finset.range Kdyad, (4 * Cprog * Real.sqrt (mLim : ℝ) * (Real.log (3 * h)) ^ 3) :=
        Finset.sum_le_sum hbad_le
    _ = (Kdyad : ℝ) * (4 * Cprog * Real.sqrt (mLim : ℝ) * (Real.log (3 * h)) ^ 3) := by simp
    _ = 4 * (Kdyad : ℝ) * Cprog * Real.sqrt (mLim : ℝ) * (Real.log (3 * h)) ^ 3 := by ring

-- 4. Universal constant eps0 and Lemma 81: lower bound on sum_{n in I, Even n} rhoMinus * rhoPlus.
def C_F2 : ℝ := Real.exp ((2 ^ (2 * 1 + 1) : ℕ) : ℝ)
def C_F2sq : ℝ := Real.exp ((2 ^ (2 * 2 + 1) : ℕ) : ℝ)
def C_pair : ℝ := 512 * C_sieve

def eps0Const : ℝ :=
  min (1 / 2 : ℝ)
    (min (1 / (600 * C_pair * C_F2))
         (1 / (600 * C_pair * Real.sqrt C_F2sq) ^ 2))

lemma eps0Const_pos : 0 < eps0Const := by
  unfold eps0Const C_pair C_F2 C_F2sq
  have := C_sieve_pos
  positivity

lemma eps0Const_lt_one : eps0Const < 1 := by
  have h : eps0Const ≤ 1 / 2 := min_le_left _ _
  linarith

-- Pair count bound for Q = primes in [ceil(X/a), floor((X+H)/a)] at shift d >= 1.
lemma close_prime_pairs_shift_le (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (X H : ℝ) (hX : 16 ≤ X) (hH : 2 * (a : ℝ) ≤ H)
    (hlog_Ha : Real.log X / 4 ≤ Real.log (H / (a : ℝ))) :
    let Q := (Finset.Icc (Nat.ceil (X / (a : ℝ))) (Nat.floor ((X + H) / (a : ℝ)))).filter Nat.Prime
    ((Q.filter (fun q => q + d ∈ Q)).card : ℝ) ≤
      C_pair * (H / ((a : ℝ) * (Real.log X) ^ 2)) * F_t 2 d := by
  classical
  intro Q
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hH_pos : 0 < H := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  let a0 : ℕ := Nat.ceil (X / (a : ℝ))
  let L : ℕ := Nat.floor (H / (a : ℝ)) + 2
  have hHa_le_L : H / (a : ℝ) ≤ (L : ℝ) := by
    have := Nat.lt_floor_add_one (H / (a : ℝ))
    dsimp [L]; push_cast; linarith
  have hL_le_2Ha : (L : ℝ) ≤ 2 * (H / (a : ℝ)) := by
    have hfl : (Nat.floor (H / (a : ℝ)) : ℝ) ≤ H / (a : ℝ) := Nat.floor_le (by positivity)
    have h2 : (2 : ℝ) ≤ H / (a : ℝ) := by rw [le_div_iff₀ haR]; linarith
    dsimp [L]; push_cast; linarith
  have hL2 : 2 ≤ L := by dsimp [L]; omega
  let u : Fin 2 → ℕ := fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => d
  have hu_mono : StrictMono u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [u] <;> omega
  have hsub : Q.filter (fun q => q + d ∈ Q) ⊆
      (Finset.Ico a0 (a0 + L)).filter (fun q => ∀ i : Fin 2, Nat.Prime (q + u i)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqQ, hqdQ⟩
    rcases Finset.mem_filter.mp hqQ with ⟨hqI, hqp⟩
    rcases Finset.mem_filter.mp hqdQ with ⟨_, hqdp⟩
    rcases Finset.mem_Icc.mp hqI with ⟨hq1, hq2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq1, ?_⟩, ?_⟩
    · have hqR : (q : ℝ) ≤ (X + H) / (a : ℝ) :=
        (Nat.cast_le.mpr hq2).trans (Nat.floor_le (by positivity))
      have ha0R : X / (a : ℝ) ≤ (a0 : ℝ) := Nat.le_ceil _
      have hLgt : H / (a : ℝ) + 1 < (L : ℝ) := by
        have := Nat.lt_floor_add_one (H / (a : ℝ))
        dsimp [L]; push_cast; linarith
      have hlt : (q : ℝ) < ((a0 + L : ℕ) : ℝ) := by
        push_cast
        have : (X + H) / (a : ℝ) = X / (a : ℝ) + H / (a : ℝ) := by ring
        linarith
      exact_mod_cast hlt
    · intro i
      fin_cases i
      · simpa [u] using hqp
      · simpa [u] using hqdp
  have hcard : ((Q.filter (fun q => q + d ∈ Q)).card : ℝ) ≤
      (((Finset.Ico a0 (a0 + L)).filter (fun q => ∀ i : Fin 2, Nat.Prime (q + u i))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hsieve := prime_tuple_sieve_le 2 (by omega) (by omega) a0 L hL2 u hu_mono
  have hpe : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun ij => ij.1 < ij.2)) =
      {((0 : Fin 2), (1 : Fin 2))} := by decide
  rw [hpe, Finset.prod_singleton] at hsieve
  dsimp [u] at hsieve
  have hlogL_ge : Real.log X / 4 ≤ Real.log (L : ℝ) :=
    hlog_Ha.trans (Real.log_le_log (div_pos (by linarith) haR) hHa_le_L)
  have hfrac : (L : ℝ) / (Real.log (L : ℝ)) ^ 2 ≤ 32 * (H / ((a : ℝ) * (Real.log X) ^ 2)) := by
    have h1 := div_le_div₀ (by positivity : 0 ≤ 2 * (H / (a : ℝ))) hL_le_2Ha
      (by positivity : 0 < (Real.log X / 4) ^ 2) (pow_le_pow_left₀ (by positivity) hlogL_ge 2)
    have h2 : 2 * (H / (a : ℝ)) / (Real.log X / 4) ^ 2 = 32 * (H / ((a : ℝ) * (Real.log X) ^ 2)) := by
      field_simp [haR.ne', hlogX_pos.ne']
      ring
    linarith
  have h32 : 32 * C_sieve ≤ C_pair := by unfold C_pair; linarith [C_sieve_pos]
  have hF_nn : 0 ≤ F_t 2 d := (F_t_pos 2 d).le
  have hfac_nn : 0 ≤ H / ((a : ℝ) * (Real.log X) ^ 2) := by positivity
  calc ((Q.filter (fun q => q + d ∈ Q)).card : ℝ)
      ≤ C_sieve * ((L : ℝ) / (Real.log (L : ℝ)) ^ 2) * F_t 2 d := hcard.trans hsieve
    _ ≤ C_sieve * (32 * (H / ((a : ℝ) * (Real.log X) ^ 2))) * F_t 2 d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac C_sieve_pos.le) hF_nn
    _ ≤ C_pair * (H / ((a : ℝ) * (Real.log X) ^ 2)) * F_t 2 d := by
        have hrew : C_sieve * (32 * (H / ((a : ℝ) * (Real.log X) ^ 2))) * F_t 2 d =
            (32 * C_sieve) * ((H / ((a : ℝ) * (Real.log X) ^ 2)) * F_t 2 d) := by ring
        have hrew2 : C_pair * (H / ((a : ℝ) * (Real.log X) ^ 2)) * F_t 2 d =
            C_pair * ((H / ((a : ℝ) * (Real.log X) ^ 2)) * F_t 2 d) := by ring
        rw [hrew, hrew2]
        exact mul_le_mul_of_nonneg_right h32 (mul_nonneg hfac_nn hF_nn)

-- Lemma 81: Lower bound on sum_{n in I, Even n} rhoMinus(n) * rhoPlus(n).
theorem lemma81_lower_bound (a : ℕ) (ha : 1 ≤ a) (haOdd : Odd a)
    (X H h : ℝ) (hX : 16 ≤ X) (hXa : 2 < X / (a : ℝ)) (hh : 3 ≤ h)
    (hH_6h : 6 * h ≤ H) (h2a_h : 2 * (a : ℝ) ≤ h)
    (h288 : 288 * (a : ℝ) * Real.log X ≤ h)
    (hlog_Ha : Real.log X / 4 ≤ Real.log (H / (a : ℝ)))
    (hQ_lo : H / (4 * (a : ℝ) * Real.log X) ≤
      (((Finset.Icc (Nat.ceil (X / (a : ℝ))) (Nat.floor ((X + H) / (a : ℝ)))).filter Nat.Prime).card : ℝ))
    (hQ_hi : (((Finset.Icc (Nat.ceil (X / (a : ℝ))) (Nat.floor ((X + H) / (a : ℝ)))).filter Nat.Prime).card : ℝ) ≤
      3 * H / ((a : ℝ) * Real.log X))
    (hEbad : (((Finset.Icc 1 (Nat.floor (h / (a : ℝ)))).filter (fun d : ℕ =>
      Even d ∧ eps0Const * h / (a : ℝ) ≤ (d : ℝ) ∧
      (rOdd (a * d) : ℝ) < eps0Const * h / (4 * (Real.log h) ^ 2))).card : ℝ) ≤
      eps0Const * h / (a : ℝ)) :
    let I := Finset.Icc (Nat.ceil X) (Nat.floor (X + H))
    let Ma := h / ((a : ℝ) * Real.log X * Real.log h)
    (eps0Const / 2400) * H * Ma ^ 2 ≤
      ∑ n ∈ I.filter Even, (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ) := by
  classical
  intro I Ma
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hL_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  have hH_pos : 0 < H := by linarith
  let Q := (Finset.Icc (Nat.ceil (X / (a : ℝ))) (Nat.floor ((X + H) / (a : ℝ)))).filter Nat.Prime
  let w : ℕ := Nat.floor (h / (a : ℝ))
  have hw_ge2 : 2 ≤ w := by
    apply Nat.le_floor
    rw [le_div_iff₀ haR]
    push_cast
    linarith
  have hw_ge_half : h / (2 * (a : ℝ)) ≤ (w : ℝ) := by
    have hlt : h / (a : ℝ) < (w : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge2
    linarith [show h / (2 * (a : ℝ)) = (h / (a : ℝ)) / 2 by ring]
  have hw_le : (w : ℝ) ≤ h / (a : ℝ) := Nat.floor_le (by positivity)
  -- Step A: Quadruple injection into sum_{n in I, Even n} rhoMinus(n) * rhoPlus(n).
  let ClosePairs := (Q ×ˢ Q).filter (fun qq => qq.1 < qq.2 ∧ qq.2 - qq.1 ≤ w)
  have hquad : ∑ qq ∈ ClosePairs, (rOdd (a * (qq.2 - qq.1)) : ℝ) ≤
      ∑ n ∈ I.filter Even, (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ) := by
    -- Rewrite both sides as cardinalities of finite sets of triples.
    let LHSset := ClosePairs.sigma (fun qq =>
      (Finset.Icc 3 (a * (qq.2 - qq.1))).filter (fun p =>
        Nat.Prime p ∧ 3 ≤ a * (qq.2 - qq.1) - p ∧ Nat.Prime (a * (qq.2 - qq.1) - p)))
    let RHSset := (I.filter Even).sigma (fun n =>
      ((Finset.Icc 3 (Nat.floor h)).filter (fun p =>
        Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) - (p : ℤ) = (a : ℤ) * (q : ℤ))) ×ˢ
      ((Finset.Icc 3 (Nat.floor h)).filter (fun p' =>
        Nat.Prime p' ∧ ∃ q' : ℕ, Nat.Prime q' ∧ (n : ℤ) + (p' : ℤ) = (a : ℤ) * (q' : ℤ))))
    have hLHS_card : (LHSset.card : ℝ) = ∑ qq ∈ ClosePairs, (rOdd (a * (qq.2 - qq.1)) : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      rfl
    have hRHS_card : (RHSset.card : ℝ) = ∑ n ∈ I.filter Even, (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.card_product, Nat.cast_mul]
      rfl
    rw [← hLHS_card, ← hRHS_card]
    have hcard_le : LHSset.card ≤ RHSset.card := by
      refine Finset.card_le_card_of_injOn
        (fun x => ⟨a * x.1.1 + x.2, (x.2, a * (x.1.2 - x.1.1) - x.2)⟩) ?_ ?_
      · intro ⟨⟨q, q'⟩, p⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨hqq, hp⟩
        rcases Finset.mem_filter.mp hqq with ⟨hqqP, hlt, hdiff⟩
        rcases Finset.mem_product.mp hqqP with ⟨hqQ, hq'Q⟩
        rcases Finset.mem_filter.mp hqQ with ⟨hqI, hqp⟩
        rcases Finset.mem_filter.mp hq'Q with ⟨hq'I, hq'p⟩
        rcases Finset.mem_filter.mp hp with ⟨hpI, hpp, hmp3, hmpp⟩
        rcases Finset.mem_Icc.mp hpI with ⟨hp3, hp_le⟩
        dsimp only at hlt hdiff hp3 hp_le hmp3 hpp hmpp hqp hq'p hqI hq'I
        have hq_gt2 : 2 < q := by
          have h1 : X / (a : ℝ) ≤ (q : ℝ) := Nat.ceil_le.mp (Finset.mem_Icc.mp hqI).1
          have h2 : (2 : ℝ) < (q : ℝ) := lt_of_lt_of_le hXa h1
          exact_mod_cast h2
        have hq_odd : Odd q := hqp.odd_of_ne_two (by omega)
        have hp_odd : Odd p := hpp.odd_of_ne_two (by omega)
        have hn_even : Even (a * q + p) := by
          obtain ⟨k1, hk1⟩ := haOdd.mul hq_odd
          obtain ⟨k2, hk2⟩ := hp_odd
          exact ⟨k1 + k2 + 1, by omega⟩
        have haq_ge_X : X ≤ ((a * q : ℕ) : ℝ) := by
          have h1 : X / (a : ℝ) ≤ (q : ℝ) := Nat.ceil_le.mp (Finset.mem_Icc.mp hqI).1
          rw [div_le_iff₀ haR] at h1
          push_cast; linarith
        have haq'_le_XH : ((a * q' : ℕ) : ℝ) ≤ X + H := by
          have h1 : (q' : ℝ) ≤ (X + H) / (a : ℝ) :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hq'I).2).trans (Nat.floor_le (by positivity))
          rw [le_div_iff₀ haR] at h1
          push_cast; linarith
        have hn_lt_aq' : a * q + p < a * q' := by
          have h1 : a * (q' - q) = a * q' - a * q := Nat.mul_sub a q' q
          have h2 : a * q ≤ a * q' := Nat.mul_le_mul_left a hlt.le
          omega
        have hnI : a * q + p ∈ I := by
          refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩
          · have : ((a * q : ℕ) : ℝ) ≤ ((a * q + p : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
            linarith
          · have : ((a * q + p : ℕ) : ℝ) ≤ ((a * q' : ℕ) : ℝ) := by exact_mod_cast hn_lt_aq'.le
            linarith
        have ha_diff_le_h : a * (q' - q) ≤ Nat.floor h := by
          apply Nat.le_floor
          have h1 : ((q' - q : ℕ) : ℝ) ≤ h / (a : ℝ) := (Nat.cast_le.mpr hdiff).trans hw_le
          rw [le_div_iff₀ haR] at h1
          push_cast; linarith
        have hp_le_fl : p ≤ Nat.floor h := hp_le.trans ha_diff_le_h
        have hp'_le_fl : a * (q' - q) - p ≤ Nat.floor h := (Nat.sub_le _ _).trans ha_diff_le_h
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hnI, hn_even⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hp_le_fl⟩, hpp, q, hqp, ?_⟩
          push_cast; ring
        · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmp3, hp'_le_fl⟩, hmpp, q', hq'p, ?_⟩
          have hmul_sub : a * (q' - q) = a * q' - a * q := Nat.mul_sub a q' q
          have hle1 : a * q ≤ a * q' := Nat.mul_le_mul_left a hlt.le
          have hnat : a * q + p + (a * (q' - q) - p) = a * q' := by omega
          exact_mod_cast hnat
      · intro ⟨⟨q1, q1'⟩, p1⟩ hx1 ⟨⟨q2, q2'⟩, p2⟩ hx2 heq
        rcases Finset.mem_sigma.mp hx1 with ⟨hqq1, hp1⟩
        rcases Finset.mem_sigma.mp hx2 with ⟨hqq2, hp2⟩
        have hlt1 : q1 < q1' := (Finset.mem_filter.mp hqq1).2.1
        have hlt2 : q2 < q2' := (Finset.mem_filter.mp hqq2).2.1
        have hp1_le : p1 ≤ a * (q1' - q1) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
        have hp2_le : p2 ≤ a * (q2' - q2) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).2
        have hn_eq : a * q1 + p1 = a * q2 + p2 := congrArg Sigma.fst heq
        have hp_pair_eq : (p1, a * (q1' - q1) - p1) = (p2, a * (q2' - q2) - p2) := by
          have := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          exact this
        have hp_eq : p1 = p2 := congrArg Prod.fst hp_pair_eq
        have hp'_eq : a * (q1' - q1) - p1 = a * (q2' - q2) - p2 := congrArg Prod.snd hp_pair_eq
        have hq_eq : q1 = q2 := by
          have h1 : a * q1 = a * q2 := by omega
          exact Nat.eq_of_mul_eq_mul_left ha h1
        have hq'_eq : q1' = q2' := by
          have h1 : a * (q1' - q1) = a * (q2' - q2) := by omega
          have h2 : q1' - q1 = q2' - q2 := Nat.eq_of_mul_eq_mul_left ha h1
          omega
        subst hq_eq; subst hq'_eq; subst hp_eq; rfl
    exact_mod_cast hcard_le
  -- Step B: Pigeonhole + Cauchy lower bound on ClosePairs.card.
  let q0 : ℕ := Nat.ceil (X / (a : ℝ))
  let q1 : ℕ := Nat.floor ((X + H) / (a : ℝ))
  let Kbins : ℕ := (q1 - q0) / w + 1
  have hKbins_pos : 1 ≤ Kbins := Nat.le_add_left 1 _
  have hKbins_le : (Kbins : ℝ) ≤ 3 * H / h := by
    have hq1_le : (q1 : ℝ) ≤ (X + H) / (a : ℝ) := Nat.floor_le (by positivity)
    have hq0_ge : X / (a : ℝ) ≤ (q0 : ℝ) := Nat.le_ceil _
    have hdiff_le : ((q1 - q0 : ℕ) : ℝ) ≤ H / (a : ℝ) := by
      by_cases hle : q0 ≤ q1
      · rw [Nat.cast_sub hle]
        have : (X + H) / (a : ℝ) - X / (a : ℝ) = H / (a : ℝ) := by ring
        linarith
      · have : q1 - q0 = 0 := by omega
        rw [this, Nat.cast_zero]; positivity
    have hdiv_le : (((q1 - q0) / w : ℕ) : ℝ) ≤ (H / (a : ℝ)) / (w : ℝ) :=
      (Nat.cast_div_le).trans (div_le_div_of_nonneg_right hdiff_le (Nat.cast_nonneg w))
    have hHw_le : (H / (a : ℝ)) / (w : ℝ) ≤ 2 * H / h := by
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ H / (a : ℝ)) (by positivity) hw_ge_half
      have h2 : (H / (a : ℝ)) / (h / (2 * (a : ℝ))) = 2 * H / h := by
        field_simp [haR.ne', (show h ≠ 0 by linarith)]
      linarith
    have h1_le : (1 : ℝ) ≤ H / h := by rw [one_le_div (by linarith)]; linarith
    dsimp [Kbins]; push_cast
    linarith [show 2 * H / h + H / h = 3 * H / h by ring]
  let bin : ℕ → Finset ℕ := fun j => Q.filter (fun q => (q - q0) / w = j)
  have hbin_sum : ∑ j ∈ Finset.range Kbins, (bin j).card = Q.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_range, bin, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hqQ, _⟩; exact hqQ
      · intro hqQ
        have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hqQ).1
        have hdiv : (q - q0) / w ≤ (q1 - q0) / w := Nat.div_le_div_right (by omega)
        exact ⟨(q - q0) / w, by dsimp [Kbins]; omega, hqQ, rfl⟩
    · intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
  -- Pairs inside the same bin are all in ClosePairs and disjoint across bins.
  have hbin_pairs : ∑ j ∈ Finset.range Kbins, ((bin j).card.choose 2) ≤ ClosePairs.card := by
    let binPairs : ℕ → Finset (ℕ × ℕ) := fun j => (bin j ×ˢ bin j).filter (fun qq => qq.1 < qq.2)
    have hdisj : Set.PairwiseDisjoint (Finset.range Kbins : Set ℕ) binPairs := by
      intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨q, q'⟩ h1 h2
      have e1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).2
      exact hne (e1.symm.trans e2)
    have hsub : (Finset.range Kbins).biUnion binPairs ⊆ ClosePairs := by
      intro ⟨q, q'⟩ hqq
      obtain ⟨j, _, hmem⟩ := Finset.mem_biUnion.mp hqq
      rcases Finset.mem_filter.mp hmem with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨hq, hq'⟩
      rcases Finset.mem_filter.mp hq with ⟨hqQ, hqj⟩
      rcases Finset.mem_filter.mp hq' with ⟨hq'Q, hq'j⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqQ, hq'Q⟩, hlt, ?_⟩
      have hq0_le : q0 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqQ).1).1
      dsimp only at hlt hqj hq'j
      have hdiv_eq : (q - q0) / w = (q' - q0) / w := hqj.trans hq'j.symm
      have hdm1 : w * ((q' - q0) / w) + Nat.mod (q - q0) w = q - q0 := by
        rw [← hdiv_eq]; exact Nat.div_add_mod (q - q0) w
      have hdm2 : w * ((q' - q0) / w) + Nat.mod (q' - q0) w = q' - q0 := Nat.div_add_mod (q' - q0) w
      have hmod2 : Nat.mod (q' - q0) w < w := Nat.mod_lt _ (by omega)
      omega
    have hcard_bin : ∀ j : ℕ, (binPairs j).card = (bin j).card.choose 2 := by
      intro j
      -- Prove card of {(x, y) in S x S | x < y} = S.card.choose 2 via induction on S.
      have hgen : ∀ S : Finset ℕ, ((S ×ˢ S).filter (fun qq => qq.1 < qq.2)).card = S.card.choose 2 := by
        intro S
        induction S using Finset.induction_on_max with
        | empty => simp
        | insert m s hmax ih =>
          have hnot : m ∉ s := fun hm => lt_irrefl m (hmax m hm)
          rw [Finset.card_insert_of_notMem hnot, Nat.choose_succ_succ, Nat.choose_one_right]
          have hpart : ((insert m s ×ˢ insert m s).filter (fun qq => qq.1 < qq.2)) =
              ((s ×ˢ s).filter (fun qq => qq.1 < qq.2)) ∪ s.image (fun x => (x, m)) := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
              Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨⟨hx | hxs, hy | hys⟩, hlt⟩
              · subst hx; subst hy; exact (lt_irrefl _ hlt).elim
              · subst hx; exact (not_lt.mpr (hmax y hys).le hlt).elim
              · subst hy; exact Or.inr ⟨x, hxs, rfl⟩
              · exact Or.inl ⟨⟨hxs, hys⟩, hlt⟩
            · rintro (⟨⟨hxs, hys⟩, hlt⟩ | ⟨x', hx', heq⟩)
              · exact ⟨⟨Or.inr hxs, Or.inr hys⟩, hlt⟩
              · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                exact ⟨⟨Or.inr hx', Or.inl rfl⟩, hmax x' hx'⟩
          have hdisj2 : Disjoint ((s ×ˢ s).filter (fun qq => qq.1 < qq.2)) (s.image (fun x => (x, m))) := by
            rw [Finset.disjoint_left]
            intro ⟨x, y⟩ h1 h2
            obtain ⟨x', _, heq⟩ := Finset.mem_image.mp h2
            rcases Prod.mk.inj heq with ⟨_, rfl⟩
            exact hnot (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
          have hinj2 : Function.Injective (fun x : ℕ => (x, m)) := fun _ _ h => (Prod.mk.inj h).1
          rw [hpart, Finset.card_union_of_disjoint hdisj2, ih,
            Finset.card_image_of_injective _ hinj2, Nat.add_comm]
      exact hgen (bin j)
    calc ∑ j ∈ Finset.range Kbins, ((bin j).card.choose 2)
        = ∑ j ∈ Finset.range Kbins, (binPairs j).card := Finset.sum_congr rfl fun j _ => (hcard_bin j).symm
      _ = ((Finset.range Kbins).biUnion binPairs).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ClosePairs.card := Finset.card_le_card hsub
  -- Apply Cauchy-Schwarz to sum_j (bin j).card^2 >= Q.card^2 / Kbins.
  have hClose_ge : H * h / (192 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) ≤ (ClosePairs.card : ℝ) := by
    have hcs : (Q.card : ℝ) ^ 2 ≤ (Kbins : ℝ) * ∑ j ∈ Finset.range Kbins, ((bin j).card : ℝ) ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.range Kbins) (f := fun j => ((bin j).card : ℝ))
      simp only [Finset.card_range] at h1
      have hsumR : ∑ j ∈ Finset.range Kbins, ((bin j).card : ℝ) = (Q.card : ℝ) := by
        exact_mod_cast hbin_sum
      rwa [hsumR] at h1
    have h2choose : 2 * (ClosePairs.card : ℝ) ≥
        (∑ j ∈ Finset.range Kbins, ((bin j).card : ℝ) ^ 2) - (Q.card : ℝ) := by
      have hsum_ch : ∑ j ∈ Finset.range Kbins, (2 * (((bin j).card.choose 2 : ℕ) : ℝ)) =
          (∑ j ∈ Finset.range Kbins, ((bin j).card : ℝ) ^ 2) - (Q.card : ℝ) := by
        have hQsum : (Q.card : ℝ) = ∑ j ∈ Finset.range Kbins, ((bin j).card : ℝ) := by
          exact_mod_cast hbin_sum.symm
        rw [hQsum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hid : 2 * (bin j).card.choose 2 + (bin j).card = (bin j).card ^ 2 := by
          have h := Nat.choose_two_right (bin j).card
          cases hcard : (bin j).card with
          | zero => simp
          | succ m =>
            rw [Nat.choose_two_right]
            have heven : 2 ∣ (m + 1) * m := by
              rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · exact ⟨(2 * k + 1) * k, by ring⟩
              · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
            have hmul := Nat.mul_div_cancel' heven
            have hsub : m + 1 - 1 = m := by omega
            rw [hsub, hmul]
            ring
        have hidR : 2 * (((bin j).card.choose 2 : ℕ) : ℝ) + ((bin j).card : ℝ) = ((bin j).card : ℝ) ^ 2 := by
          exact_mod_cast hid
        linarith
      have hbpR : ∑ j ∈ Finset.range Kbins, (2 * (((bin j).card.choose 2 : ℕ) : ℝ)) ≤ 2 * (ClosePairs.card : ℝ) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbin_pairs) (by norm_num)
      linarith
    have hdiv_cs : (Q.card : ℝ) ^ 2 / (Kbins : ℝ) ≤ ∑ j ∈ Finset.range Kbins, ((bin j).card : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by exact_mod_cast hKbins_pos)]
      linarith
    have hQ2_div : H * h / (48 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) ≤ (Q.card : ℝ) ^ 2 / (Kbins : ℝ) := by
      have hQ2 : (H / (4 * (a : ℝ) * Real.log X)) ^ 2 ≤ (Q.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hQ_lo 2
      have h1 := div_le_div₀ (by positivity) hQ2 (by exact_mod_cast hKbins_pos) hKbins_le
      have h2 : (H / (4 * (a : ℝ) * Real.log X)) ^ 2 / (3 * H / h) =
          H * h / (48 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) := by
        field_simp [haR.ne', hL_pos.ne', hH_pos.ne', (show h ≠ 0 by linarith)]
        ring
      linarith
    have hQhi_small : 3 * H / ((a : ℝ) * Real.log X) ≤ H * h / (96 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 3 * H * (96 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) =
          (288 * (a : ℝ) * Real.log X) * (H * ((a : ℝ) * Real.log X)) := by ring
      have h2 : H * h * ((a : ℝ) * Real.log X) = h * (H * ((a : ℝ) * Real.log X)) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right h288 (by positivity)
    linarith [show H * h / (48 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) -
        H * h / (96 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) =
        2 * (H * h / (192 * (a : ℝ) ^ 2 * (Real.log X) ^ 2)) by ring]
  -- Step C: Subtract small-d pairs and Ebad pairs from ClosePairs.
  let Ebad := (Finset.Icc 1 w).filter (fun d : ℕ =>
    Even d ∧ eps0Const * h / (a : ℝ) ≤ (d : ℝ) ∧
    (rOdd (a * d) : ℝ) < eps0Const * h / (4 * (Real.log h) ^ 2))
  let SmallD := Finset.Icc 1 (Nat.floor (eps0Const * h / (a : ℝ)))
  let GoodPairs := ClosePairs.filter (fun qq =>
    eps0Const * h / (a : ℝ) ≤ ((qq.2 - qq.1 : ℕ) : ℝ) ∧ (qq.2 - qq.1) ∉ Ebad)
  let BadSmallPairs := ClosePairs.filter (fun qq => ((qq.2 - qq.1 : ℕ) : ℝ) < eps0Const * h / (a : ℝ))
  let BadExcPairs := ClosePairs.filter (fun qq => (qq.2 - qq.1) ∈ Ebad)
  have hpart_close : ClosePairs ⊆ GoodPairs ∪ (BadSmallPairs ∪ BadExcPairs) := by
    intro qq hqq
    by_cases h1 : ((qq.2 - qq.1 : ℕ) : ℝ) < eps0Const * h / (a : ℝ)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqq, h1⟩))
    · push_neg at h1
      by_cases h2 : (qq.2 - qq.1) ∈ Ebad
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqq, h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqq, h1, h2⟩)
  -- Helper: pairs in ClosePairs with qq.2 - qq.1 in Dset have count <= sum_{d in Dset} C_pair*(H/(a L^2))*F_t 2 d.
  have hpairs_by_diff : ∀ Dset : Finset ℕ, (∀ d ∈ Dset, 1 ≤ d) →
      ((ClosePairs.filter (fun qq => (qq.2 - qq.1) ∈ Dset)).card : ℝ) ≤
        C_pair * (H / ((a : ℝ) * (Real.log X) ^ 2)) * ∑ d ∈ Dset, F_t 2 d := by
    intro Dset hDpos
    have hsub : ClosePairs.filter (fun qq => (qq.2 - qq.1) ∈ Dset) ⊆
        Dset.biUnion (fun d => (Q.filter (fun q => q + d ∈ Q)).image (fun q => (q, q + d))) := by
      intro ⟨q, q'⟩ hqq
      rcases Finset.mem_filter.mp hqq with ⟨hclose, hdmem⟩
      rcases Finset.mem_filter.mp hclose with ⟨hprod, hlt, _⟩
      rcases Finset.mem_product.mp hprod with ⟨hqQ, hq'Q⟩
      refine Finset.mem_biUnion.mpr ⟨q' - q, hdmem, Finset.mem_image.mpr ⟨q, ?_, ?_⟩⟩
      · refine Finset.mem_filter.mpr ⟨hqQ, ?_⟩
        rwa [Nat.add_sub_of_le hlt.le]
      · exact Prod.ext rfl (Nat.add_sub_of_le hlt.le)
    have h1 : ((ClosePairs.filter (fun qq => (qq.2 - qq.1) ∈ Dset)).card : ℝ) ≤
        ∑ d ∈ Dset, ((Q.filter (fun q => q + d ∈ Q)).card : ℝ) := by
      have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hc2 : ∑ d ∈ Dset, ((Q.filter (fun q => q + d ∈ Q)).image (fun q => (q, q + d))).card ≤
          ∑ d ∈ Dset, (Q.filter (fun q => q + d ∈ Q)).card :=
        Finset.sum_le_sum fun d _ => Finset.card_image_le
      exact_mod_cast (hc.trans hc2)
    have h2 : ∑ d ∈ Dset, ((Q.filter (fun q => q + d ∈ Q)).card : ℝ) ≤
        ∑ d ∈ Dset, C_pair * (H / ((a : ℝ) * (Real.log X) ^ 2)) * F_t 2 d :=
      Finset.sum_le_sum fun d hd => close_prime_pairs_shift_le a d ha (hDpos d hd) X H hX (by linarith) hlog_Ha
    rw [← Finset.mul_sum] at h2
    exact h1.trans h2
  -- Bound BadSmallPairs <= (1 / 600) * H * h / (a^2 * L^2).
  have hBadSmall_le : (BadSmallPairs.card : ℝ) ≤ H * h / (600 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) := by
    have hsub : BadSmallPairs ⊆ ClosePairs.filter (fun qq => (qq.2 - qq.1) ∈ SmallD) := by
      intro qq hqq
      rcases Finset.mem_filter.mp hqq with ⟨hclose, hlt⟩
      have hpos : 1 ≤ qq.2 - qq.1 := by have := (Finset.mem_filter.mp hclose).2.1; omega
      exact Finset.mem_filter.mpr ⟨hclose, Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor hlt.le⟩⟩
    have h1 : (BadSmallPairs.card : ℝ) ≤
        C_pair * (H / ((a : ℝ) * (Real.log X) ^ 2)) * ∑ d ∈ SmallD, F_t 2 d :=
      (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans
        (hpairs_by_diff SmallD fun d hd => (Finset.mem_Icc.mp hd).1)
    have hsum_F := sum_F_t_pow_le 2 1 (Nat.floor (eps0Const * h / (a : ℝ)))
    simp only [pow_one] at hsum_F
    have hfl_le : (Nat.floor (eps0Const * h / (a : ℝ)) : ℝ) ≤ eps0Const * h / (a : ℝ) :=
      Nat.floor_le (by have := eps0Const_pos; positivity)
    have hF_bound : ∑ d ∈ SmallD, F_t 2 d ≤ C_F2 * (eps0Const * h / (a : ℝ)) := by
      have h1' : C_F2 * (Nat.floor (eps0Const * h / (a : ℝ)) : ℝ) ≤ C_F2 * (eps0Const * h / (a : ℝ)) :=
        mul_le_mul_of_nonneg_left hfl_le (by unfold C_F2; positivity)
      exact hsum_F.trans h1'
    have heps_c : C_pair * C_F2 * eps0Const ≤ 1 / 600 := by
      have h1' : eps0Const ≤ 1 / (600 * C_pair * C_F2) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hpos : 0 < C_pair * C_F2 := by unfold C_pair C_F2; have := C_sieve_pos; positivity
      have hmul := mul_le_mul_of_nonneg_left h1' hpos.le
      have hrew : C_pair * C_F2 * (1 / (600 * C_pair * C_F2)) = 1 / 600 := by
        have hCp : C_pair ≠ 0 := by unfold C_pair; have := C_sieve_pos; positivity
        have hCf : C_F2 ≠ 0 := by unfold C_F2; positivity
        field_simp [hCp, hCf]
      linarith
    have h2 : C_pair * (H / ((a : ℝ) * (Real.log X) ^ 2)) * ∑ d ∈ SmallD, F_t 2 d ≤
        (C_pair * C_F2 * eps0Const) * (H * h / ((a : ℝ) ^ 2 * (Real.log X) ^ 2)) := by
      have hm := mul_le_mul_of_nonneg_left hF_bound
        (show 0 ≤ C_pair * (H / ((a : ℝ) * (Real.log X) ^ 2)) by unfold C_pair; have := C_sieve_pos; positivity)
      refine hm.trans_eq ?_
      ring
    have h3 : (C_pair * C_F2 * eps0Const) * (H * h / ((a : ℝ) ^ 2 * (Real.log X) ^ 2)) ≤
        (1 / 600) * (H * h / ((a : ℝ) ^ 2 * (Real.log X) ^ 2)) :=
      mul_le_mul_of_nonneg_right heps_c (by positivity)
    linarith [h1.trans (h2.trans h3),
      show (1 / 600) * (H * h / ((a : ℝ) ^ 2 * (Real.log X) ^ 2)) =
        H * h / (600 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) by ring]
  -- Bound BadExcPairs <= (1 / 600) * H * h / (a^2 * L^2) via Cauchy-Schwarz.
  have hBadExc_le : (BadExcPairs.card : ℝ) ≤ H * h / (600 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) := by
    have h1 := hpairs_by_diff Ebad (fun d hd => (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1)
    have hcs := sq_sum_le_card_mul_sum_sq (s := Ebad) (f := fun d => F_t 2 d)
    have hE_sub : Ebad ⊆ Finset.Icc 1 w := Finset.filter_subset _ _
    have hsum_sq : ∑ d ∈ Ebad, (F_t 2 d) ^ 2 ≤ C_F2sq * (h / (a : ℝ)) := by
      have ha1 : ∑ d ∈ Ebad, (F_t 2 d) ^ 2 ≤ ∑ d ∈ Finset.Icc 1 w, (F_t 2 d) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hE_sub (fun _ _ _ => sq_nonneg _)
      have ha2 := sum_F_t_pow_le 2 2 w
      have ha3 : C_F2sq * (w : ℝ) ≤ C_F2sq * (h / (a : ℝ)) :=
        mul_le_mul_of_nonneg_left hw_le (by unfold C_F2sq; positivity)
      exact ha1.trans (ha2.trans ha3)
    have hprod_sq : (∑ d ∈ Ebad, F_t 2 d) ^ 2 ≤
        (Real.sqrt eps0Const * Real.sqrt C_F2sq * (h / (a : ℝ))) ^ 2 := by
      have h1' : (Ebad.card : ℝ) * ∑ d ∈ Ebad, (F_t 2 d) ^ 2 ≤
          (eps0Const * h / (a : ℝ)) * (C_F2sq * (h / (a : ℝ))) :=
        mul_le_mul hEbad hsum_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by have := eps0Const_pos; positivity)
      have h2' : (Real.sqrt eps0Const * Real.sqrt C_F2sq * (h / (a : ℝ))) ^ 2 =
          (eps0Const * h / (a : ℝ)) * (C_F2sq * (h / (a : ℝ))) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt eps0Const_pos.le,
          Real.sq_sqrt (by unfold C_F2sq; positivity)]
        ring
      linarith
    have hF_sum_le : ∑ d ∈ Ebad, F_t 2 d ≤ Real.sqrt eps0Const * Real.sqrt C_F2sq * (h / (a : ℝ)) := by
      have hnn : 0 ≤ Real.sqrt eps0Const * Real.sqrt C_F2sq * (h / (a : ℝ)) := by positivity
      nlinarith [sq_nonneg (∑ d ∈ Ebad, F_t 2 d - Real.sqrt eps0Const * Real.sqrt C_F2sq * (h / (a : ℝ))),
        Finset.sum_nonneg (s := Ebad) (fun d _ => (F_t_pos 2 d).le)]
    have heps_c2 : C_pair * Real.sqrt C_F2sq * Real.sqrt eps0Const ≤ 1 / 600 := by
      have h1' : eps0Const ≤ 1 / (600 * C_pair * Real.sqrt C_F2sq) ^ 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hpos : 0 < 600 * C_pair * Real.sqrt C_F2sq := by
        unfold C_pair C_F2sq; have := C_sieve_pos; positivity
      have hsq := Real.sqrt_le_sqrt h1'
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hpos.le] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ C_pair * Real.sqrt C_F2sq by
        unfold C_pair C_F2sq; have := C_sieve_pos; positivity)
      have hrew : C_pair * Real.sqrt C_F2sq * (1 / (600 * C_pair * Real.sqrt C_F2sq)) = 1 / 600 := by
        have hCp : C_pair ≠ 0 := by unfold C_pair; have := C_sieve_pos; positivity
        have hCs : Real.sqrt C_F2sq ≠ 0 := by unfold C_F2sq; positivity
        field_simp [hCp, hCs]
      linarith
    have h2 : C_pair * (H / ((a : ℝ) * (Real.log X) ^ 2)) * ∑ d ∈ Ebad, F_t 2 d ≤
        (C_pair * Real.sqrt C_F2sq * Real.sqrt eps0Const) * (H * h / ((a : ℝ) ^ 2 * (Real.log X) ^ 2)) := by
      have hm := mul_le_mul_of_nonneg_left hF_sum_le
        (show 0 ≤ C_pair * (H / ((a : ℝ) * (Real.log X) ^ 2)) by unfold C_pair; have := C_sieve_pos; positivity)
      refine hm.trans_eq ?_
      ring
    have h3 : (C_pair * Real.sqrt C_F2sq * Real.sqrt eps0Const) * (H * h / ((a : ℝ) ^ 2 * (Real.log X) ^ 2)) ≤
        (1 / 600) * (H * h / ((a : ℝ) ^ 2 * (Real.log X) ^ 2)) :=
      mul_le_mul_of_nonneg_right heps_c2 (by positivity)
    linarith [h1.trans (h2.trans h3),
      show (1 / 600) * (H * h / ((a : ℝ) ^ 2 * (Real.log X) ^ 2)) =
        H * h / (600 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) by ring]
  -- Count GoodPairs >= H * h / (600 * a^2 * L^2).
  have hGood_ge : H * h / (600 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) ≤ (GoodPairs.card : ℝ) := by
    have hc : ClosePairs.card ≤ GoodPairs.card + BadSmallPairs.card + BadExcPairs.card := by
      have h1 := (Finset.card_le_card hpart_close).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le BadSmallPairs BadExcPairs
      omega
    have hcR : (ClosePairs.card : ℝ) ≤ (GoodPairs.card : ℝ) + (BadSmallPairs.card : ℝ) + (BadExcPairs.card : ℝ) := by
      exact_mod_cast hc
    have hpos_unit : 0 ≤ H * h / ((a : ℝ) ^ 2 * (Real.log X) ^ 2) := by positivity
    linarith [show H * h / (192 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) =
        (1 / 192) * (H * h / ((a : ℝ) ^ 2 * (Real.log X) ^ 2)) by ring,
      show H * h / (600 * (a : ℝ) ^ 2 * (Real.log X) ^ 2) =
        (1 / 600) * (H * h / ((a : ℝ) ^ 2 * (Real.log X) ^ 2)) by ring]
  -- Every qq in GoodPairs has rOdd(a * (qq.2 - qq.1)) >= eps0Const * h / (4 * (log h)^2).
  have hGood_rOdd : ∀ qq ∈ GoodPairs,
      eps0Const * h / (4 * (Real.log h) ^ 2) ≤ (rOdd (a * (qq.2 - qq.1)) : ℝ) := by
    intro ⟨q, q'⟩ hqq
    rcases Finset.mem_filter.mp hqq with ⟨hclose, hlo, hnotBad⟩
    rcases Finset.mem_filter.mp hclose with ⟨hprod, hlt, hdiff⟩
    rcases Finset.mem_product.mp hprod with ⟨hqQ, hq'Q⟩
    rcases Finset.mem_filter.mp hqQ with ⟨hqI, hqp⟩
    rcases Finset.mem_filter.mp hq'Q with ⟨hq'I, hq'p⟩
    have hq_gt2 : 2 < q := by
      have h1 : X / (a : ℝ) ≤ (q : ℝ) := Nat.ceil_le.mp (Finset.mem_Icc.mp hqI).1
      exact_mod_cast (lt_of_lt_of_le hXa h1)
    have hq'_gt2 : 2 < q' := lt_trans hq_gt2 hlt
    have hdiff_even : Even (q' - q) := by
      obtain ⟨k1, hk1⟩ := hqp.odd_of_ne_two (by omega)
      obtain ⟨k2, hk2⟩ := hq'p.odd_of_ne_two (by omega)
      exact ⟨k2 - k1, by omega⟩
    by_contra hlt_r
    push_neg at hlt_r
    apply hnotBad
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hdiff⟩, hdiff_even, hlo, hlt_r⟩
  have hsum_good : (eps0Const / 2400) * H * Ma ^ 2 ≤
      ∑ qq ∈ ClosePairs, (rOdd (a * (qq.2 - qq.1)) : ℝ) := by
    have hsub_g : GoodPairs ⊆ ClosePairs := Finset.filter_subset _ _
    have h1 : ∑ qq ∈ GoodPairs, (rOdd (a * (qq.2 - qq.1)) : ℝ) ≤
        ∑ qq ∈ ClosePairs, (rOdd (a * (qq.2 - qq.1)) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_g (fun _ _ _ => Nat.cast_nonneg _)
    have h2 : (GoodPairs.card : ℝ) * (eps0Const * h / (4 * (Real.log h) ^ 2)) ≤
        ∑ qq ∈ GoodPairs, (rOdd (a * (qq.2 - qq.1)) : ℝ) := by
      calc (GoodPairs.card : ℝ) * (eps0Const * h / (4 * (Real.log h) ^ 2))
          = ∑ _qq ∈ GoodPairs, (eps0Const * h / (4 * (Real.log h) ^ 2)) := by simp
        _ ≤ ∑ qq ∈ GoodPairs, (rOdd (a * (qq.2 - qq.1)) : ℝ) := Finset.sum_le_sum hGood_rOdd
    have h3 : (H * h / (600 * (a : ℝ) ^ 2 * (Real.log X) ^ 2)) *
          (eps0Const * h / (4 * (Real.log h) ^ 2)) ≤
        (GoodPairs.card : ℝ) * (eps0Const * h / (4 * (Real.log h) ^ 2)) :=
      mul_le_mul_of_nonneg_right hGood_ge (by have := eps0Const_pos; positivity)
    have h4 : (H * h / (600 * (a : ℝ) ^ 2 * (Real.log X) ^ 2)) *
          (eps0Const * h / (4 * (Real.log h) ^ 2)) =
        (eps0Const / 2400) * H * Ma ^ 2 := by
      dsimp [Ma]
      field_simp [haR.ne', hL_pos.ne', hlogh_pos.ne']
      ring
    linarith
  exact hsum_good.trans hquad

end

end KcMultSmallPrime
