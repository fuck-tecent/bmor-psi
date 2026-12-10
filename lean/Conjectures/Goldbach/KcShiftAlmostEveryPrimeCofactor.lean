import Mathlib
import Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor.DyadicMain

/-!
# Almost every prime cofactor (Corollary 1.10)

Derives `Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor` from
`Conjectures.Goldbach.KcShiftCofactorCountDyadic` by dyadic decomposition of `(2√Q, Q]`.
-/

open scoped BigOperators
open Finset Filter KcShiftP71 KcShiftP71.TypeI KcShiftSec10

private lemma exists_dyadic_subinterval {Q x : ℝ} (hQ : 0 < Q) :
    ∀ J : ℕ, Q / (2 : ℝ) ^ J < x → x ≤ Q →
      ∃ j ∈ Finset.range J, Q / (2 : ℝ) ^ (j + 1) < x ∧ x ≤ Q / (2 : ℝ) ^ j := by
  intro J
  induction J with
  | zero =>
    intro h1 h2
    simp only [pow_zero, div_one] at h1
    linarith
  | succ m ih =>
    intro h1 h2
    by_cases hmid : Q / (2 : ℝ) ^ m < x
    · obtain ⟨j, hj, hlo, hhi⟩ := ih hmid h2
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hlo, hhi⟩
    · exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), h1, not_lt.mp hmid⟩

private lemma sum_half_pow_le_one : ∀ J : ℕ, ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
  intro J
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h J]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  linarith

private lemma dset7_nonempty {B Y Ydy : ℝ} (hB : 2 ≤ B) (hY : 100 ≤ Y) (hYdy : 10 ≤ Ydy)
    (hw0 : Ydy ≤ KcShiftSec10.wi B Y 0)
    (hdy : ∀ T : ℝ, Ydy ≤ T →
      (1 / 2 : ℝ) * T / Real.log T ≤ (((Finset.Ioc ⌊T⌋₊ ⌊2 * T⌋₊).filter Nat.Prime).card : ℝ) ∧
      (((Finset.Ioc ⌊T⌋₊ ⌊2 * T⌋₊).filter Nat.Prime).card : ℝ) ≤ 2 * T / Real.log T) :
    0 < ((KcShiftSec10.dset 7 B Y).card : ℝ) := by
  have hlogY : 2 ≤ Real.log Y := by
    have : Real.exp 2 ≤ 100 := by
      have h1 : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith [Real.exp_pos 1]
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hbox_ne : ∀ i : Fin 7, (Pbox B Y (i : ℕ)).Nonempty := by
    intro i
    have hwi_ge : Ydy ≤ KcShiftSec10.wi B Y (i : ℕ) := by
      have hmono : KcShiftSec10.wi B Y 0 ≤ KcShiftSec10.wi B Y (i : ℕ) := by
        unfold KcShiftSec10.wi
        have h1 : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
        have h2 : (Real.log Y) ^ B ≤ (Real.log Y) ^ ((7 : ℝ) ^ (i : ℕ) * B) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
        simp only [pow_zero, one_mul]; linarith
      linarith
    have hlo := (hdy (KcShiftSec10.wi B Y (i : ℕ)) hwi_ge).1
    have hpos : 0 < (((Finset.Ioc ⌊KcShiftSec10.wi B Y (i : ℕ)⌋₊ ⌊2 * KcShiftSec10.wi B Y (i : ℕ)⌋₊).filter Nat.Prime).card : ℝ) := by
      have hwi_pos : 0 < KcShiftSec10.wi B Y (i : ℕ) := by linarith
      have hlog_pos : 0 < Real.log (KcShiftSec10.wi B Y (i : ℕ)) := Real.log_pos (by linarith)
      have : 0 < (1 / 2 : ℝ) * KcShiftSec10.wi B Y (i : ℕ) / Real.log (KcShiftSec10.wi B Y (i : ℕ)) := by positivity
      linarith
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  choose f hf using hbox_ne
  have hmem : (∏ i : Fin 7, f i) ∈ KcShiftSec10.dset 7 B Y := by
    rw [mem_dset_iff (by norm_num : 1 ≤ 7) (by linarith : 3 ≤ Y)]
    refine ⟨f, fun i => ((mem_Pbox_iff (by linarith)).mp (hf i)).1, fun i => ?_, rfl⟩
    have hb := ((mem_Pbox_iff (by linarith)).mp (hf i)).2
    unfold KcShiftSec10.wi at hb
    exact ⟨hb.1, by linarith [hb.2]⟩
  exact_mod_cast Finset.card_pos.mpr ⟨∏ i : Fin 7, f i, hmem⟩

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor : (∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℤ, h ≠ 0 → Even h → ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∃ Q₀ : ℝ, 3 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q → ∃ E : Finset ℕ, (∀ q ∈ E, Nat.Prime q ∧ (q : ℝ) ≤ Q) ∧ ((E.card : ℝ) ≤ K * (((Finset.range (Nat.floor Q + 1)).filter Nat.Prime).card : ℝ) * (Real.log (Real.log Q)) ^ (-A)) ∧ ∀ q : ℕ, Nat.Prime q → (q : ℝ) ≤ Q → q ∉ E → ∃ p a : ℕ, Nat.Prime p ∧ (p : ℤ) - h = (a : ℤ) * (q : ℤ) ∧ q < p ∧ (p : ℝ) ≤ (q : ℝ) * (Real.log (q : ℝ)) ^ C ∧ Squarefree a ∧ a.primeFactors.card = 7) := by
  classical
  have hMainDyadic := KcShiftSec10.kcShiftCofactorCountDyadic_thm
  dsimp only at hMainDyadic
  obtain ⟨B, hB2, hDyadic⟩ := hMainDyadic 7 le_rfl
  set C : ℝ := ((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6 + 10
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    have : (1 : ℝ) ≤ (7 : ℝ) ^ (7 : ℕ) := by norm_num
    nlinarith
  refine ⟨C, hC0, fun h hh hhe A hA => ?_⟩
  obtain ⟨C₁, hC₁, Q₁, hQ₁, hD⟩ := hDyadic B le_rfl h hh hhe A hA
  obtain ⟨Ypi, hYpi, hpi⟩ := pi_bounds
  obtain ⟨Ydy, hYdy, hdy⟩ := pi_dyadic_bounds
  have hS_pos : 0 < Ser h := Ser_pos h
  -- Eventual threshold for Q
  have ht_sq : Tendsto (fun Q : ℝ => Real.sqrt Q) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun Q hQ => by
      have h1 : Real.sqrt (max b 0 ^ 2) ≤ Real.sqrt Q := Real.sqrt_le_sqrt hQ
      rw [Real.sqrt_sq (le_max_right b 0)] at h1
      exact le_trans (le_max_left b 0) h1⟩
  have ht_logsq : Tendsto (fun Q : ℝ => Real.log (Real.sqrt Q)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_sq
  have ht_llsq : Tendsto (fun Q : ℝ => Real.log (Real.log (Real.sqrt Q))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_logsq
  have e1 : ∀ᶠ Q : ℝ in atTop,
      max (max Q₁ Ypi) (max 1000 (2 * (h.natAbs : ℝ) + 100)) ≤ Real.sqrt Q ∧
      10 ≤ Real.log (Real.sqrt Q) :=
    (ht_sq.eventually (eventually_ge_atTop _)).and (ht_logsq.eventually (eventually_ge_atTop 10))
  have e2 : ∀ᶠ Q : ℝ in atTop, Ydy ≤ KcShiftSec10.wi B (Real.sqrt Q) 0 := by
    have h1 : ∀ᶠ Q : ℝ in atTop, Real.exp (Real.log Ydy) ≤ Real.log (Real.sqrt Q) :=
      ht_logsq.eventually (eventually_ge_atTop _)
    filter_upwards [e1, h1] with Q ⟨_, hlog10⟩ hY
    unfold KcShiftSec10.wi
    simp only [pow_zero, one_mul]
    have hlog_ge : Ydy ≤ Real.log (Real.sqrt Q) := by
      rwa [Real.exp_log (by linarith)] at hY
    have hpow : Real.log (Real.sqrt Q) ≤ (Real.log (Real.sqrt Q)) ^ B := by
      calc Real.log (Real.sqrt Q) = (Real.log (Real.sqrt Q)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Real.log (Real.sqrt Q)) ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  have e3 : ∀ᶠ Q : ℝ in atTop, C₁ * (Real.log (Real.log (Real.sqrt Q))) ^ (-A) < Ser h / 2 := by
    have hlim : Tendsto (fun t : ℝ => t ^ (-A)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hA
    have hmul : Tendsto (fun Q : ℝ => C₁ * (Real.log (Real.log (Real.sqrt Q))) ^ (-A)) atTop (nhds 0) := by
      simpa only [Function.comp_apply, mul_zero] using (hlim.comp ht_llsq).const_mul C₁
    exact hmul.eventually (gt_mem_nhds (by positivity))
  have e4 : ∀ᶠ Q : ℝ in atTop,
      2 * Real.sqrt Q + 1 ≤ ((1 / 2 : ℝ) * Q / Real.log Q) * (Real.log (Real.log Q)) ^ (-A) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (A + 1) (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show (0 : ℝ) < 1 / 12 by norm_num)
    filter_upwards [e1, ho] with Q ⟨hsq_big, hlogsq10⟩ hho
    have hsq1000 : 1000 ≤ Real.sqrt Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsq_big
    have hQ0 : 0 < Q := by
      by_contra hle; push_neg at hle
      have : Real.sqrt Q = 0 := Real.sqrt_eq_zero_of_nonpos hle
      linarith
    have hlogQ_eq : Real.log (Real.sqrt Q) = Real.log Q / 2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hQ0]; ring
    have hlogQ20 : 20 ≤ Real.log Q := by linarith
    have hllQ0 : 0 < Real.log (Real.log Q) := Real.log_pos (by linarith)
    have hllQ_le : Real.log (Real.log Q) ≤ Real.log Q := by
      have := Real.log_le_sub_one_of_pos (show 0 < Real.log Q by linarith); linarith
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log Q) _),
      abs_of_nonneg (Real.rpow_nonneg hQ0.le _)] at hho
    have hpow_ll : (Real.log (Real.log Q)) ^ A ≤ (Real.log Q) ^ A :=
      Real.rpow_le_rpow hllQ0.le hllQ_le hA.le
    have hprod : Real.log Q * (Real.log (Real.log Q)) ^ A ≤ (Real.log Q) ^ (A + 1) := by
      have h1 : Real.log Q * (Real.log (Real.log Q)) ^ A ≤ Real.log Q * (Real.log Q) ^ A :=
        mul_le_mul_of_nonneg_left hpow_ll (by linarith)
      have h2 : Real.log Q * (Real.log Q) ^ A = (Real.log Q) ^ (A + 1) := by
        rw [mul_comm, ← Real.rpow_add_one (by linarith)]
      linarith
    have hQsq : Real.sqrt Q * Q ^ (1 / 2 : ℝ) = Q := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hQ0.le]
    have h2sq : 2 * Real.sqrt Q + 1 ≤ 3 * Real.sqrt Q := by linarith
    have hinv : (Real.log (Real.log Q)) ^ (-A) = 1 / (Real.log (Real.log Q)) ^ A := by
      rw [Real.rpow_neg hllQ0.le, one_div]
    rw [hinv, mul_div_assoc', mul_one, le_div_iff₀ (Real.rpow_pos_of_pos hllQ0 A)]
    rw [le_div_iff₀ (by linarith : 0 < Real.log Q)]
    have h12 : 6 * (Real.log Q) ^ (A + 1) ≤ (1 / 2 : ℝ) * Q ^ (1 / 2 : ℝ) := by linarith
    calc (2 * Real.sqrt Q + 1) * (Real.log (Real.log Q)) ^ A * Real.log Q
        ≤ (3 * Real.sqrt Q) * (Real.log Q * (Real.log (Real.log Q)) ^ A) := by
          have : 0 ≤ Real.log Q * (Real.log (Real.log Q)) ^ A := by positivity
          nlinarith
      _ ≤ (3 * Real.sqrt Q) * (Real.log Q) ^ (A + 1) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = Real.sqrt Q * (3 * (Real.log Q) ^ (A + 1)) := by ring
      _ ≤ Real.sqrt Q * ((1 / 2 : ℝ) * Q ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg (by linarith : 0 ≤ Real.log Q) (A + 1)])
            (Real.sqrt_nonneg Q)
      _ = (1 / 2 : ℝ) * (Real.sqrt Q * Q ^ (1 / 2 : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * Q := by rw [hQsq]
  obtain ⟨Q_big, hQ_big⟩ := eventually_atTop.mp (e1.and (e2.and (e3.and e4)))
  set K : ℝ := 8 * C₁ * (2 : ℝ) ^ A + 1
  refine ⟨K, by positivity, max 100 Q_big, by linarith [le_max_left (100 : ℝ) Q_big], fun Q hQ => ?_⟩
  have ⟨⟨hsq_big, hlogsq10⟩, hw0_sq, hC1_small, hsmall_bd⟩ := hQ_big Q (le_trans (le_max_right _ _) hQ)
  have hQ0 : 0 < Q := by linarith [le_max_left (100 : ℝ) Q_big]
  have hsq_Q1 : Q₁ ≤ Real.sqrt Q := le_trans (le_max_left _ _) (le_max_left _ _) |> fun h => le_trans h hsq_big
  have hsq_Ypi : Ypi ≤ Real.sqrt Q := le_trans (le_max_right _ _) (le_max_left _ _) |> fun h => le_trans h hsq_big
  have hsq_1000 : 1000 ≤ Real.sqrt Q := le_trans (le_max_left _ _) (le_max_right _ _) |> fun h => le_trans h hsq_big
  have hsq_h : 2 * (h.natAbs : ℝ) + 100 ≤ Real.sqrt Q :=
    le_trans (le_max_right _ _) (le_max_right _ _) |> fun h => le_trans h hsq_big
  have hlogQ_eq : Real.log (Real.sqrt Q) = Real.log Q / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hQ0]; ring
  have hlogQ20 : 20 ≤ Real.log Q := by linarith
  have hllQ_ge2 : 2 ≤ Real.log (Real.log Q) := by
    have : Real.exp 2 ≤ 20 := by
      have h1 : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith [Real.exp_pos 1]
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hllQ0 : 0 < Real.log (Real.log Q) := by linarith
  have hllsq_ge2 : 2 ≤ Real.log (Real.log (Real.sqrt Q)) := by
    have : Real.exp 2 ≤ 10 := by
      have h1 : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith [Real.exp_pos 1]
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hpiQ_lo : (1 / 2 : ℝ) * Q / Real.log Q ≤
      (((Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime).card : ℝ) := by
    have hYpi_Q : Ypi ≤ Q := by
      have hQ100 : 100 ≤ Q := le_trans (le_max_left _ _) hQ
      have : Real.sqrt Q ≤ Q := by
        have h1 : Real.sqrt Q ≤ Real.sqrt (Q ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hQ0.le] at h1
      linarith
    exact (hpi Q hYpi_Q).1
  -- Dyadic partition of (2√Q, Q]
  set J : ℕ := Nat.log 2 ⌊Real.sqrt Q⌋₊
  have hfl_ge2 : 2 ≤ ⌊Real.sqrt Q⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h2J_le : (2 : ℝ) ^ J ≤ Real.sqrt Q := by
    have h1 : 2 ^ J ≤ ⌊Real.sqrt Q⌋₊ := Nat.pow_log_le_self 2 (by omega)
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.sqrt_nonneg Q))
  have hsq_lt_2J1 : Real.sqrt Q < (2 : ℝ) ^ (J + 1) := by
    have h1 : ⌊Real.sqrt Q⌋₊ < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
    have h2 : Real.sqrt Q < (⌊Real.sqrt Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt Q)
    have h3 : ((⌊Real.sqrt Q⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3; linarith
  have hQ_div_2J_lt : Q / (2 : ℝ) ^ J < 2 * Real.sqrt Q := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hsq_lt_2J1 (show 0 < Real.sqrt Q by linarith)
    rw [Real.mul_self_sqrt hQ0.le, pow_succ] at hmul
    linarith
  let Y : ℕ → ℝ := fun j => Q / (2 : ℝ) ^ (j + 1)
  have hY_ge_sq : ∀ j ∈ Finset.range J, Real.sqrt Q ≤ Y j := by
    intro j hj
    have hj_le : j + 1 ≤ J := Finset.mem_range.mp hj
    have hpow : (2 : ℝ) ^ (j + 1) ≤ Real.sqrt Q :=
      le_trans (pow_le_pow_right₀ (by norm_num) hj_le) h2J_le
    dsimp only [Y]
    rw [le_div_iff₀ (by positivity)]
    calc Real.sqrt Q * (2 : ℝ) ^ (j + 1)
        ≤ Real.sqrt Q * Real.sqrt Q := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg Q)
      _ = Q := Real.mul_self_sqrt hQ0.le
  -- Choose exceptional set E_j for each j < J
  have hE_each : ∀ j : ℕ, ∃ Ej : Finset ℕ,
      j < J →
        (∀ q ∈ Ej, Nat.Prime q ∧ Y j < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Y j) ∧
        ((Ej.card : ℝ) ≤ C₁ * (((Finset.range (⌊Y j⌋₊ + 1)).filter Nat.Prime).card : ℝ) *
          (Real.log (Real.log (Y j))) ^ (-A)) ∧
        (∀ q : ℕ, Nat.Prime q → Y j < (q : ℝ) → (q : ℝ) ≤ 2 * Y j → q ∉ Ej →
          |(((@Finset.filter ℕ (fun a : ℕ => ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) = (a : ℤ) * (q : ℤ) + h)
              (Classical.decPred _) (KcShiftSec10.dset 7 B (Y j))).card : ℝ)) -
            Ser h * ((KcShiftSec10.dset 7 B (Y j)).card : ℝ) / Real.log (Y j)| ≤
          C₁ * (Real.log (Real.log (Y j))) ^ (-A) * ((KcShiftSec10.dset 7 B (Y j)).card : ℝ) / Real.log (Y j)) := by
    intro j
    by_cases hj : j < J
    · have hYj : Q₁ ≤ Y j := le_trans hsq_Q1 (hY_ge_sq j (Finset.mem_range.mpr hj))
      obtain ⟨Ej, hEj1, hEj2, hEj3⟩ := hD (Y j) hYj
      exact ⟨Ej, fun _ => ⟨hEj1, hEj2, hEj3⟩⟩
    · exact ⟨∅, fun h' => absurd h' hj⟩
  choose Ej hEj using hE_each
  set E_small : Finset ℕ := (Finset.range (⌊2 * Real.sqrt Q⌋₊ + 1)).filter Nat.Prime
  set E : Finset ℕ := E_small ∪ (Finset.range J).biUnion Ej
  refine ⟨E, ?_, ?_, ?_⟩
  · -- Every q ∈ E is prime and ≤ Q
    intro q hq
    rcases Finset.mem_union.mp hq with hqs | hqu
    · have hpr := (Finset.mem_filter.mp hqs).2
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hqs).1
      have hle : (q : ℝ) ≤ 2 * Real.sqrt Q :=
        le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hlt) (Nat.floor_le (by positivity))
      have h2sq_Q : 2 * Real.sqrt Q ≤ Q := by
        have h1 : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ0.le
        nlinarith
      exact ⟨hpr, le_trans hle h2sq_Q⟩
    · obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp hqu
      have ⟨hpr, _, hq2Y⟩ := (hEj j (Finset.mem_range.mp hj)).1 q hqj
      have h2Y_le : 2 * Y j ≤ Q := by
        dsimp only [Y]; rw [pow_succ']
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have heq : 2 * (Q / (2 * (2 : ℝ) ^ j)) = Q / (2 : ℝ) ^ j := by
          have : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [this]
        rw [heq]; exact div_le_self hQ0.le h2j
      exact ⟨hpr, le_trans hq2Y h2Y_le⟩
  · -- Cardinality bound |E| ≤ K * π(Q) * (log log Q)^(-A)
    have hE_sub : (E.card : ℝ) ≤ (E_small.card : ℝ) + ∑ j ∈ Finset.range J, ((Ej j).card : ℝ) := by
      have h1 : E.card ≤ E_small.card + ((Finset.range J).biUnion Ej).card := Finset.card_union_le _ _
      have h2 : ((Finset.range J).biUnion Ej).card ≤ ∑ j ∈ Finset.range J, (Ej j).card := Finset.card_biUnion_le
      exact_mod_cast le_trans h1 (Nat.add_le_add_left h2 _)
    have hsmall_card : (E_small.card : ℝ) ≤
        (((Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime).card : ℝ) * (Real.log (Real.log Q)) ^ (-A) := by
      have h1 : E_small.card ≤ ⌊2 * Real.sqrt Q⌋₊ + 1 := by
        calc E_small.card ≤ (Finset.range (⌊2 * Real.sqrt Q⌋₊ + 1)).card := Finset.card_filter_le _ _
          _ = ⌊2 * Real.sqrt Q⌋₊ + 1 := Finset.card_range _
      have h2 : (E_small.card : ℝ) ≤ 2 * Real.sqrt Q + 1 := by
        have hfl : (⌊2 * Real.sqrt Q⌋₊ : ℝ) ≤ 2 * Real.sqrt Q := Nat.floor_le (by positivity)
        have hcast : (E_small.card : ℝ) ≤ (⌊2 * Real.sqrt Q⌋₊ : ℝ) + 1 := by exact_mod_cast h1
        linarith
      exact le_trans (le_trans h2 hsmall_bd) (mul_le_mul_of_nonneg_right hpiQ_lo (by positivity))
    have hEj_bd : ∀ j ∈ Finset.range J,
        ((Ej j).card : ℝ) ≤
          (8 * C₁ * (2 : ℝ) ^ A) * ((1 / 2 : ℝ) * Q / Real.log Q) *
            (Real.log (Real.log Q)) ^ (-A) * (1 / 2 : ℝ) ^ (j + 1) := by
      intro j hj
      have hYge := hY_ge_sq j hj
      have hEj_c := (hEj j (Finset.mem_range.mp hj)).2.1
      have hpiY := (hpi (Y j) (le_trans hsq_Ypi hYge)).2
      have hlogY_ge : Real.log Q / 2 ≤ Real.log (Y j) := by
        rw [← hlogQ_eq]; exact Real.log_le_log (by linarith) hYge
      have hllY_ge : Real.log (Real.log Q) / 2 ≤ Real.log (Real.log (Y j)) := by
        have h1 : Real.log (Real.log Q / 2) ≤ Real.log (Real.log (Y j)) :=
          Real.log_le_log (by linarith) hlogY_ge
        rw [Real.log_div (by linarith) (by norm_num)] at h1
        have hl2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        linarith
      have hll_pow : (Real.log (Real.log (Y j))) ^ (-A) ≤
          (2 : ℝ) ^ A * (Real.log (Real.log Q)) ^ (-A) := by
        have h1 : (Real.log (Real.log (Y j))) ^ (-A) ≤ (Real.log (Real.log Q) / 2) ^ (-A) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hllY_ge (by linarith)
        have h2 : (Real.log (Real.log Q) / 2) ^ (-A) = (2 : ℝ) ^ A * (Real.log (Real.log Q)) ^ (-A) := by
          rw [Real.div_rpow hllQ0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
        linarith
      have hpiY_le : (((Finset.range (⌊Y j⌋₊ + 1)).filter Nat.Prime).card : ℝ) ≤
          4 * (Q / Real.log Q) * (1 / 2 : ℝ) ^ (j + 1) := by
        have h1 : 2 * Y j / Real.log (Y j) ≤ 2 * Y j / (Real.log Q / 2) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) hlogY_ge
        have h2 : 2 * Y j / (Real.log Q / 2) = 4 * (Q / Real.log Q) * (1 / 2 : ℝ) ^ (j + 1) := by
          dsimp only [Y]; rw [one_div_pow]; field_simp [(by positivity : (2 : ℝ) ^ (j + 1) ≠ 0), (by linarith : Real.log Q ≠ 0)]; ring
        linarith
      calc ((Ej j).card : ℝ)
          ≤ C₁ * (((Finset.range (⌊Y j⌋₊ + 1)).filter Nat.Prime).card : ℝ) *
              (Real.log (Real.log (Y j))) ^ (-A) := hEj_c
        _ ≤ C₁ * (4 * (Q / Real.log Q) * (1 / 2 : ℝ) ^ (j + 1)) *
              ((2 : ℝ) ^ A * (Real.log (Real.log Q)) ^ (-A)) := by
            have h1 := mul_le_mul_of_nonneg_left hpiY_le hC₁.le
            exact mul_le_mul h1 hll_pow (Real.rpow_nonneg (by linarith) (-A)) (by positivity)
        _ = (8 * C₁ * (2 : ℝ) ^ A) * ((1 / 2 : ℝ) * Q / Real.log Q) *
              (Real.log (Real.log Q)) ^ (-A) * (1 / 2 : ℝ) ^ (j + 1) := by ring
    have hsum_Ej : ∑ j ∈ Finset.range J, ((Ej j).card : ℝ) ≤
        (8 * C₁ * (2 : ℝ) ^ A) * (((Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime).card : ℝ) *
          (Real.log (Real.log Q)) ^ (-A) := by
      calc ∑ j ∈ Finset.range J, ((Ej j).card : ℝ)
          ≤ ∑ j ∈ Finset.range J,
              (8 * C₁ * (2 : ℝ) ^ A) * ((1 / 2 : ℝ) * Q / Real.log Q) *
                (Real.log (Real.log Q)) ^ (-A) * (1 / 2 : ℝ) ^ (j + 1) := Finset.sum_le_sum hEj_bd
        _ = ((8 * C₁ * (2 : ℝ) ^ A) * ((1 / 2 : ℝ) * Q / Real.log Q) *
              (Real.log (Real.log Q)) ^ (-A)) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j + 1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((8 * C₁ * (2 : ℝ) ^ A) * ((1 / 2 : ℝ) * Q / Real.log Q) *
              (Real.log (Real.log Q)) ^ (-A)) * 1 :=
            mul_le_mul_of_nonneg_left (sum_half_pow_le_one J) (by positivity)
        _ = (8 * C₁ * (2 : ℝ) ^ A) * ((1 / 2 : ℝ) * Q / Real.log Q) *
              (Real.log (Real.log Q)) ^ (-A) := mul_one _
        _ ≤ (8 * C₁ * (2 : ℝ) ^ A) * (((Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime).card : ℝ) *
              (Real.log (Real.log Q)) ^ (-A) := by gcongr
    dsimp only [K]
    linarith
  · -- Good prime q ≤ Q, q ∉ E
    intro q hpr hqQ hqE
    have hq_not_small : q ∉ E_small := fun hs => hqE (Finset.mem_union_left _ hs)
    have hq_gt_2sq : 2 * Real.sqrt Q < (q : ℝ) := by
      by_contra hle; push_neg at hle
      have hq_in : q ∈ E_small :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)), hpr⟩
      exact hq_not_small hq_in
    obtain ⟨j, hj, hq_lo, hq_hi⟩ := exists_dyadic_subinterval hQ0 J (lt_trans hQ_div_2J_lt hq_gt_2sq) hqQ
    have hq_le_2Y : (q : ℝ) ≤ 2 * Y j := by
      dsimp only [Y]; rw [pow_succ']
      have : (2 : ℝ) ^ j ≠ 0 := by positivity
      have heq : 2 * (Q / (2 * (2 : ℝ) ^ j)) = Q / (2 : ℝ) ^ j := by field_simp [this]
      linarith
    have hq_not_Ej : q ∉ Ej j := fun hmem =>
      hqE (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hmem⟩))
    have hYge := hY_ge_sq j hj
    have hcnt_est := (hEj j (Finset.mem_range.mp hj)).2.2 q hpr hq_lo hq_le_2Y hq_not_Ej
    have hlogY_ge10 : 10 ≤ Real.log (Y j) := le_trans hlogsq10 (Real.log_le_log (by linarith) hYge)
    have hllY_ge : Real.log (Real.log (Real.sqrt Q)) ≤ Real.log (Real.log (Y j)) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hYge)
    have hC1_Y : C₁ * (Real.log (Real.log (Y j))) ^ (-A) < Ser h / 2 := by
      have h1 : (Real.log (Real.log (Y j))) ^ (-A) ≤ (Real.log (Real.log (Real.sqrt Q))) ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hllY_ge (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hC₁.le
      linarith
    have hD_pos : 0 < ((KcShiftSec10.dset 7 B (Y j)).card : ℝ) := by
      have hw0_Y : Ydy ≤ KcShiftSec10.wi B (Y j) 0 := by
        have hmono : KcShiftSec10.wi B (Real.sqrt Q) 0 ≤ KcShiftSec10.wi B (Y j) 0 := by
          unfold KcShiftSec10.wi; simp only [pow_zero, one_mul]
          have h1 := Real.log_le_log (by linarith) hYge
          have h2 := Real.rpow_le_rpow (by linarith) h1 (by linarith : 0 ≤ B)
          linarith
        linarith
      exact dset7_nonempty hB2 (by linarith) hYdy hw0_Y hdy
    have hcnt_pos : 0 < (((@Finset.filter ℕ (fun a : ℕ => ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) = (a : ℤ) * (q : ℤ) + h)
        (Classical.decPred _) (KcShiftSec10.dset 7 B (Y j))).card : ℝ)) := by
      have hlo := (abs_le.mp hcnt_est).1
      have hfac_pos : 0 < ((KcShiftSec10.dset 7 B (Y j)).card : ℝ) / Real.log (Y j) := by positivity
      have hdiff_pos : 0 < (Ser h - C₁ * (Real.log (Real.log (Y j))) ^ (-A)) *
          (((KcShiftSec10.dset 7 B (Y j)).card : ℝ) / Real.log (Y j)) :=
        mul_pos (by linarith) hfac_pos
      have heq : (Ser h - C₁ * (Real.log (Real.log (Y j))) ^ (-A)) *
            (((KcShiftSec10.dset 7 B (Y j)).card : ℝ) / Real.log (Y j)) =
          Ser h * ((KcShiftSec10.dset 7 B (Y j)).card : ℝ) / Real.log (Y j) -
          C₁ * (Real.log (Real.log (Y j))) ^ (-A) * ((KcShiftSec10.dset 7 B (Y j)).card : ℝ) / Real.log (Y j) := by ring
      linarith
    obtain ⟨a, ha_cnt⟩ := Finset.card_pos.mp (by exact_mod_cast hcnt_pos)
    have ha_dset : a ∈ KcShiftSec10.dset 7 B (Y j) := (Finset.mem_filter.mp ha_cnt).1
    obtain ⟨p, hp_pr, hp_eq⟩ := (Finset.mem_filter.mp ha_cnt).2
    have ⟨ha_sq, ha_card, _, _⟩ := dset_prime_props (by norm_num : 1 ≤ 7) hB2 (by linarith) ha_dset
    have ⟨ha_lo, ha_hi⟩ := dq_bounds (by norm_num : 1 ≤ 7) (by linarith)
      ((mem_dset_iff (by norm_num : 1 ≤ 7) (by linarith)).mp ha_dset)
    have hp_eqR : (p : ℝ) = (a : ℝ) * (q : ℝ) + (h : ℝ) := by exact_mod_cast hp_eq
    have hh_abs : |(h : ℝ)| ≤ (h.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hq_ge_h : 2 * (h.natAbs : ℝ) + 100 ≤ (q : ℝ) := by linarith
    have ha_ge128 : (128 : ℝ) < (a : ℝ) := by
      have ha0_ge : (128 : ℝ) ≤ a0 7 B (Y j) := by
        unfold a0
        have h1 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
        have h2 : (1 : ℝ) ≤ (Real.log (Y j)) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6) :=
          Real.one_le_rpow (by linarith) (by
            have : (1 : ℝ) ≤ (7 : ℝ) ^ (7 : ℕ) := by norm_num
            positivity)
        nlinarith
      linarith
    have hqp : q < p := by
      have h1 : (q : ℝ) < (p : ℝ) := by
        have hh_lo : -(h.natAbs : ℝ) ≤ (h : ℝ) := (abs_le.mp hh_abs).1
        nlinarith
      exact_mod_cast h1
    have hp_le : (p : ℝ) ≤ (q : ℝ) * (Real.log (q : ℝ)) ^ C := by
      have hlogq_ge : 10 ≤ Real.log (q : ℝ) := le_trans hlogY_ge10 (Real.log_le_log (by linarith) hq_lo.le)
      have hexp_nn : 0 ≤ ((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6 := by
        have : (1 : ℝ) ≤ (7 : ℝ) ^ (7 : ℕ) := by norm_num
        positivity
      have hpow_ge1 : (1 : ℝ) ≤ (Real.log (q : ℝ)) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6) :=
        Real.one_le_rpow (by linarith) hexp_nn
      have ha_le_q : (a : ℝ) ≤ (4 : ℝ) ^ (7 : ℕ) * (Real.log (q : ℝ)) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6) := by
        have h1 : a0 7 B (Y j) ≤ (2 : ℝ) ^ (7 : ℕ) * (Real.log (q : ℝ)) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6) := by
          unfold a0
          have hlog_mono : Real.log (Y j) ≤ Real.log (q : ℝ) := Real.log_le_log (by linarith) hq_lo.le
          have hrpow := Real.rpow_le_rpow (by linarith) hlog_mono hexp_nn
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (7 : ℕ) by positivity]
        calc (a : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) * a0 7 B (Y j) := ha_hi
          _ ≤ (2 : ℝ) ^ (7 : ℕ) * ((2 : ℝ) ^ (7 : ℕ) * (Real.log (q : ℝ)) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (4 : ℝ) ^ (7 : ℕ) * (Real.log (q : ℝ)) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6) := by ring
      have h47_le : (4 : ℝ) ^ (7 : ℕ) + 1 ≤ (Real.log (q : ℝ)) ^ (10 : ℝ) := by
        have h1 : (10 : ℝ) ^ (10 : ℝ) ≤ (Real.log (q : ℝ)) ^ (10 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hlogq_ge (by norm_num)
        rw [show (10 : ℝ) ^ (10 : ℝ) = (10 : ℝ) ^ (10 : ℕ) by norm_cast] at h1
        norm_num at h1 ⊢; linarith
      have ha1_le : (a : ℝ) + 1 ≤ (Real.log (q : ℝ)) ^ C := by
        calc (a : ℝ) + 1
            ≤ ((4 : ℝ) ^ (7 : ℕ) + 1) * (Real.log (q : ℝ)) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6) := by nlinarith
          _ ≤ (Real.log (q : ℝ)) ^ (10 : ℝ) * (Real.log (q : ℝ)) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6) :=
              mul_le_mul_of_nonneg_right h47_le (by positivity)
          _ = (Real.log (q : ℝ)) ^ C := by
              rw [← Real.rpow_add (by linarith)]; congr 1; dsimp only [C]; ring
      have hh_hi : (h : ℝ) ≤ (q : ℝ) := by linarith [(abs_le.mp hh_abs).2]
      calc (p : ℝ) = (a : ℝ) * (q : ℝ) + (h : ℝ) := hp_eqR
        _ ≤ ((a : ℝ) + 1) * (q : ℝ) := by linarith
        _ ≤ (Real.log (q : ℝ)) ^ C * (q : ℝ) := mul_le_mul_of_nonneg_right ha1_le (by positivity)
        _ = (q : ℝ) * (Real.log (q : ℝ)) ^ C := by ring
    exact ⟨p, a, hp_pr, sub_eq_of_eq_add hp_eq, hqp, hp_le, ha_sq, ha_card⟩
