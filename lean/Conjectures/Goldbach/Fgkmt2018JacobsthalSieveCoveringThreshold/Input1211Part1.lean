import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Hypotheses121
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Bertrand

/- Adapted for Goldbach Proofs from the Open Math Agents proof of Erdos 687, FGKMT variant. Apache-2.0. See provenance in the entry module. -/

namespace FgkmtInput1211

namespace OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Finset Filter Real ArithmeticFunction
open scoped Classical

lemma quadratic_div_boundary_le (a b c q r : ℝ)
    (ha : 0 ≤ a) (hr : 0 < r) (hrq : r ≤ q) :
    (a + b * q + c * q ^ 2) / q ≤ a / r + b + c * q := by
  have hq : 0 < q := hr.trans_le hrq
  have hId : (a + b * q + c * q ^ 2) / q = a / q + b + c * q := by
    field_simp [hq.ne']
  have hConst : a / q ≤ a / r := div_le_div_of_nonneg_left ha hr hrq
  rw [hId]
  linarith

lemma quadratic_div_reciprocal_kernel_le (a b c k : ℝ) (hc : 0 ≤ c) (hk : 0 < k) :
    (a + b * k + c * k ^ 2) / (k * (k + 1)) ≤
      a / (k * (k + 1)) + b / (k + 1) + c := by
  have hk1 : 0 < k + 1 := by linarith
  have hId : (a + b * k + c * k ^ 2) / (k * (k + 1)) =
      a / (k * (k + 1)) + b / (k + 1) + c - c / (k + 1) := by
    field_simp [hk.ne', hk1.ne']
    ring
  have hRem : 0 ≤ c / (k + 1) := div_nonneg hc hk1.le
  rw [hId]
  linarith

lemma mul_sub_reciprocal_eq_div_mul (a x : ℝ)
    (hx : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    a * (1 / x - 1 / (x + 1)) = a / (x * (x + 1)) := by
  field_simp [hx, hx1]
  ring

lemma sum_reciprocal_product_Ico {R Q : ℕ} (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    ∑ k ∈ Finset.Ico R Q, (1 / ((k : ℝ) * ((k : ℝ) + 1))) = 1 / (R : ℝ) - 1 / (Q : ℝ) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    have hQ : 0 < Q := Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans hRQ)
    have hQReal : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hDiff : 1 / (Q : ℝ) - 1 / ((Q : ℝ) + 1) = 1 / ((Q : ℝ) * ((Q : ℝ) + 1)) := by
      simpa only [one_mul] using mul_sub_reciprocal_eq_div_mul 1 (Q : ℝ)
        (by positivity) (by positivity)
    rw [Finset.sum_Ico_succ_top hRQ, ih, ← hDiff]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

lemma sum_one_div_add_one_Ico_le {R Q : ℕ} (hR : 1 ≤ R) :
    ∑ k ∈ Finset.Ico R Q, (1 / ((k : ℝ) + 1)) ≤ 1 + Real.log (Q : ℝ) := by
  have hSub : Finset.Ico R Q ⊆ Finset.Icc 1 Q := by
    intro k hk
    exact Finset.mem_Icc.mpr ⟨hR.trans (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
  calc ∑ k ∈ Finset.Ico R Q, (1 / ((k : ℝ) + 1))
      ≤ ∑ k ∈ Finset.Ico R Q, (1 / (k : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkPos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans (Finset.mem_Ico.mp hk).1))
        exact one_div_le_one_div_of_le hkPos (by linarith)
    _ ≤ ∑ k ∈ Finset.Icc 1 Q, (1 / (k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
    _ = (harmonic Q : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ ≤ 1 + Real.log (Q : ℝ) := harmonic_le_one_add_log Q

lemma sum_Ioc_mul_eq_abel (F g : ℕ → ℝ) {R Q : ℕ} (hRQ : R ≤ Q) :
    ∑ n ∈ Finset.Ioc R Q, F n * g n =
      (∑ n ∈ Finset.Icc 1 Q, F n) * g Q -
      (∑ n ∈ Finset.Icc 1 R, F n) * g R +
      ∑ k ∈ Finset.Ico R Q, (∑ n ∈ Finset.Icc 1 k, F n) * (g k - g (k + 1)) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [Finset.sum_Ioc_succ_top hRQ, Finset.sum_Ico_succ_top hRQ,
      Finset.sum_Icc_succ_top (Nat.succ_pos Q), ih]
    ring

lemma sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    (F : ℕ → ℝ) (L a b c : ℝ) (hL : 0 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hF : ∀ n, 0 ≤ F n)
    {R Q : ℕ} (hR : 1 ≤ R) (hRQ : R ≤ Q)
    (hBound : ∀ k : ℕ, 1 ≤ k → k ≤ Q →
      ∑ n ∈ Finset.Icc 1 k, F n ≤ L * (a + b * (k : ℝ) + c * (k : ℝ) ^ 2)) :
    ∑ n ∈ Finset.Ioc R Q, F n / (n : ℝ) ≤
      L * (2 * a / (R : ℝ) + b * (2 + Real.log (Q : ℝ)) + 2 * c * (Q : ℝ)) := by
  have hRReal : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hRQReal : (R : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hRQ
  have hAbel : ∑ n ∈ Finset.Ioc R Q, F n / (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 Q, F n) / (Q : ℝ) -
      (∑ n ∈ Finset.Icc 1 R, F n) / (R : ℝ) +
      ∑ k ∈ Finset.Ico R Q, (∑ n ∈ Finset.Icc 1 k, F n) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    have h0 := sum_Ioc_mul_eq_abel F (fun n => 1 / (n : ℝ)) hRQ
    simp only [mul_one_div] at h0
    rw [h0]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkPos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans (Finset.mem_Ico.mp hk).1))
    simp only [Nat.cast_add, Nat.cast_one]
    exact mul_sub_reciprocal_eq_div_mul (∑ n ∈ Finset.Icc 1 k, F n) (k : ℝ)
      (by positivity) (by positivity)
  have hBoundary : (∑ n ∈ Finset.Icc 1 Q, F n) / (Q : ℝ) ≤
      L * (a / (R : ℝ) + b + c * (Q : ℝ)) := by
    have h1 := hBound Q (hR.trans hRQ) (le_refl Q)
    have h2 : (∑ n ∈ Finset.Icc 1 Q, F n) / (Q : ℝ) ≤
        L * ((a + b * (Q : ℝ) + c * (Q : ℝ) ^ 2) / (Q : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg Q)
    exact h2.trans (mul_le_mul_of_nonneg_left
      (quadratic_div_boundary_le a b c (Q : ℝ) (R : ℝ) ha hRReal hRQReal) hL)
  have hKernel : ∑ k ∈ Finset.Ico R Q, (∑ n ∈ Finset.Icc 1 k, F n) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
      L * (a / (R : ℝ) + b * (1 + Real.log (Q : ℝ)) + c * (Q : ℝ)) := by
    have hStep1 : ∑ k ∈ Finset.Ico R Q, (∑ n ∈ Finset.Icc 1 k, F n) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.Ico R Q,
          L * ((a + b * (k : ℝ) + c * (k : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) + 1))) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (hBound k (hR.trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le)
        (by positivity)
    have hStep2 : ∑ k ∈ Finset.Ico R Q,
          (a + b * (k : ℝ) + c * (k : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
        a / (R : ℝ) + b * (1 + Real.log (Q : ℝ)) + c * (Q : ℝ) := by
      have hPt : ∑ k ∈ Finset.Ico R Q,
            (a + b * (k : ℝ) + c * (k : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
          ∑ k ∈ Finset.Ico R Q,
            (a / ((k : ℝ) * ((k : ℝ) + 1)) + b / ((k : ℝ) + 1) + c) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkPos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans (Finset.mem_Ico.mp hk).1))
        exact quadratic_div_reciprocal_kernel_le a b c (k : ℝ) hc hkPos
      have hRec : ∑ k ∈ Finset.Ico R Q, (1 / ((k : ℝ) * ((k : ℝ) + 1))) ≤ 1 / (R : ℝ) := by
        rw [sum_reciprocal_product_Ico hR hRQ]
        have : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
        linarith
      have hCard : ((Finset.Ico R Q).card : ℝ) ≤ (Q : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le Q R
      calc _ ≤ ∑ k ∈ Finset.Ico R Q,
              (a / ((k : ℝ) * ((k : ℝ) + 1)) + b / ((k : ℝ) + 1) + c) := hPt
        _ = a * (∑ k ∈ Finset.Ico R Q, 1 / ((k : ℝ) * ((k : ℝ) + 1))) +
            b * (∑ k ∈ Finset.Ico R Q, 1 / ((k : ℝ) + 1)) +
            ((Finset.Ico R Q).card : ℝ) * c := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              Finset.mul_sum, mul_one_div]
        _ ≤ a * (1 / (R : ℝ)) + b * (1 + Real.log (Q : ℝ)) + (Q : ℝ) * c := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hRec ha)
              (mul_le_mul_of_nonneg_left (sum_one_div_add_one_Ico_le hR) hb))
              (mul_le_mul_of_nonneg_right hCard hc)
        _ = a / (R : ℝ) + b * (1 + Real.log (Q : ℝ)) + c * (Q : ℝ) := by ring
    rw [← Finset.mul_sum] at hStep1
    exact hStep1.trans (mul_le_mul_of_nonneg_left hStep2 hL)
  have hDiscard : 0 ≤ (∑ n ∈ Finset.Icc 1 R, F n) / (R : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun n _ => hF n) (Nat.cast_nonneg R)
  have hComb : L * (a / (R : ℝ) + b + c * (Q : ℝ)) +
      L * (a / (R : ℝ) + b * (1 + Real.log (Q : ℝ)) + c * (Q : ℝ)) =
      L * (2 * a / (R : ℝ) + b * (2 + Real.log (Q : ℝ)) + 2 * c * (Q : ℝ)) := by ring
  rw [hAbel]
  linarith

lemma sum_log_reciprocal_diff {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Ico 2 N, (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) =
      1 / Real.log 2 - 1 / Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

lemma abs_sum_primesLE_le_of_vonMangoldt {x : ℕ} (hx : 2 ≤ x) (f : ℕ → ℝ) (M : ℝ)
    (hf : ∀ n ≤ x, |f n| ≤ 1)
    (hM : ∀ t ≤ x, |∑ n ∈ Finset.Icc 1 t, f n * (Λ n : ℝ)| ≤ M) :
    |∑ p ∈ Nat.primesLE x, f p| ≤ (M + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 := by
  let F : ℕ → ℝ := fun n => if n.Prime then f n * (Λ n : ℝ) else 0
  have hOne : F 1 = 0 := by simp [F]
  have hPart : ∀ k : ℕ, 1 ≤ k → k ≤ x →
      |∑ n ∈ Finset.Icc 1 k, F n| ≤ M + (Chebyshev.psi x - Chebyshev.theta x) := by
    intro k _ hk
    let S := (Finset.Icc 1 k).filter (fun n => ¬ n.Prime)
    let G : ℕ → ℝ := fun n => f n * (Λ n : ℝ)
    have hSplit : (∑ n ∈ Finset.Icc 1 k, F n) = (∑ n ∈ Finset.Icc 1 k, G n) - ∑ n ∈ S, G n := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_filter (s := Finset.Icc 1 k) Nat.Prime G]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    have hRem : |∑ n ∈ S, G n| ≤ Chebyshev.psi x - Chebyshev.theta x := by
      calc |∑ n ∈ S, G n|
          ≤ ∑ n ∈ S, |G n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ S, (Λ n : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            dsimp only [G]
            rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
            exact mul_le_of_le_one_left vonMangoldt_nonneg
              (hf n ((Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2.trans hk))
        _ ≤ Chebyshev.psi x - Chebyshev.theta x := by
            rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
            intro n hn
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
            obtain ⟨hn1, hnk⟩ := Finset.mem_Icc.mp h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hnk.trans hk⟩, h2⟩
    rw [hSplit]
    exact (abs_sub _ _).trans (add_le_add (hM k hk) hRem)
  have hAbel : ∑ n ∈ Finset.Icc 2 x, F n / Real.log (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 x, F n) / Real.log (x : ℝ) +
      ∑ k ∈ Finset.Ico 2 x, (∑ n ∈ Finset.Icc 1 k, F n) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) := by
    have h0 := sum_Ioc_mul_eq_abel F (fun n => 1 / Real.log (n : ℝ)) hx
    have hInit : ∑ n ∈ Finset.Icc 1 2, F n = F 2 := by
      norm_num [Finset.sum_Icc_succ_top, hOne]
    have hIns : Finset.Icc 2 x = insert 2 (Finset.Ioc 2 x) := (Finset.Ioc_insert_left hx).symm
    calc ∑ n ∈ Finset.Icc 2 x, F n / Real.log (n : ℝ)
        = F 2 / Real.log (2 : ℝ) + ∑ n ∈ Finset.Ioc 2 x, F n * (1 / Real.log (n : ℝ)) := by
          rw [hIns, Finset.sum_insert (by simp)]
          congr 1
          apply Finset.sum_congr rfl
          intro n _; ring
      _ = F 2 / Real.log (2 : ℝ) +
          ((∑ n ∈ Finset.Icc 1 x, F n) * (1 / Real.log (x : ℝ)) -
           (∑ n ∈ Finset.Icc 1 2, F n) * (1 / Real.log (2 : ℝ)) +
           ∑ k ∈ Finset.Ico 2 x, (∑ n ∈ Finset.Icc 1 k, F n) *
             (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1))) := by
          congr 1; simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h0
      _ = _ := by rw [hInit]; ring
  have hTele : ∑ k ∈ Finset.Ico 2 x, (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) =
      1 / Real.log 2 - 1 / Real.log (x : ℝ) := sum_log_reciprocal_diff hx
  have hEq : ∑ n ∈ Finset.Icc 2 x, F n / Real.log (n : ℝ) = ∑ p ∈ Nat.primesLE x, f p := by
    rw [Nat.primesLE_eq_filter_Icc_two, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n.Prime
    · have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn.one_lt)
      simp [F, hn, vonMangoldt_apply_prime hn, hl.ne']
    · simp [F, hn]
  rw [← hEq, hAbel]
  set D : ℝ := M + (Chebyshev.psi x - Chebyshev.theta x)
  have hLogx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  calc |(∑ n ∈ Finset.Icc 1 x, F n) / Real.log (x : ℝ) +
        ∑ k ∈ Finset.Ico 2 x, (∑ n ∈ Finset.Icc 1 k, F n) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1))|
      ≤ |(∑ n ∈ Finset.Icc 1 x, F n) / Real.log (x : ℝ)| +
        |∑ k ∈ Finset.Ico 2 x, (∑ n ∈ Finset.Icc 1 k, F n) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1))| := abs_add_le _ _
    _ ≤ D / Real.log (x : ℝ) +
        ∑ k ∈ Finset.Ico 2 x, D * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) := by
        apply add_le_add
        · rw [abs_div, abs_of_pos hLogx]
          exact div_le_div_of_nonneg_right (hPart x (by omega) (le_refl x)) hLogx.le
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          obtain ⟨hk2, hkx⟩ := Finset.mem_Ico.mp hk
          have hkLog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
          have hDiff : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hkLog
              (Real.log_le_log (by positivity) (by linarith)))
          rw [abs_mul, abs_of_nonneg hDiff]
          exact mul_le_mul_of_nonneg_right (hPart k (by omega) hkx.le) hDiff
    _ = D / Real.log 2 := by
        rw [← Finset.mul_sum, hTele]
        ring

lemma psi_sub_theta_mono {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.psi a - Chebyshev.theta a ≤ Chebyshev.psi b - Chebyshev.theta b := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Nat.floor_natCast, Nat.floor_natCast]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
  obtain ⟨h0, ha⟩ := Finset.mem_Ioc.mp h1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h0, ha.trans hab⟩, h2⟩

lemma poly_log_le_exp_sqrt (k : ℕ) {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ x : ℕ in atTop, K * (Real.log (x : ℝ)) ^ k ≤ Real.exp (a * √(Real.log (x : ℝ))) := by
  have hu : Tendsto (fun x : ℕ => √(Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun u : ℝ => (a * u) ^ (2 * k) * Real.exp (-(a * u))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k)).comp
      (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun u : ℝ => (|K| / a ^ (2 * k)) * ((a * u) ^ (2 * k) * Real.exp (-(a * u))))
      atTop (nhds 0) := by
    simpa using h1.const_mul (|K| / a ^ (2 * k))
  filter_upwards [hu.eventually (h2.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1 : ℝ))]
    with x hsmall hL1
  dsimp only [Function.comp_apply] at hL1
  set L : ℝ := Real.log (x : ℝ)
  set u : ℝ := √L
  have hL_nn : 0 ≤ L := by linarith only [hL1]
  have hu2 : u ^ (2 * k) = L ^ k := by
    rw [pow_mul, Real.sq_sqrt hL_nn]
  have hRewrite : (|K| / a ^ (2 * k)) * ((a * u) ^ (2 * k) * Real.exp (-(a * u))) =
      |K| * L ^ k / Real.exp (a * u) := by
    rw [mul_pow, ← hu2, Real.exp_neg]
    field_simp [(pow_pos ha (2 * k)).ne', (Real.exp_pos (a * u)).ne']
  rw [hRewrite] at hsmall
  have h3 : |K| * L ^ k ≤ Real.exp (a * u) := by
    have := (div_le_iff₀ (Real.exp_pos (a * u))).mp hsmall
    linarith only [this]
  have h4 : K * L ^ k ≤ |K| * L ^ k :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg hL_nn k)
  exact h4.trans h3

lemma rpow_five_sixths_le_exp_sqrt {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      K * (Real.log (x : ℝ)) ^ 6 * (x : ℝ) ^ (5 / 6 : ℝ) ≤
        (x : ℝ) * Real.exp (-a * √(Real.log (x : ℝ))) := by
  have h1 : ∀ᶠ x : ℕ in atTop,
      K * (Real.log (x : ℝ)) ^ 6 ≤ Real.exp (a * √(Real.log (x : ℝ))) :=
    poly_log_le_exp_sqrt 6 ha K
  have hL : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun x : ℕ => √(Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hL
  filter_upwards [h1,
    hL.eventually (eventually_ge_atTop (1 : ℝ)),
    hsqrt.eventually (eventually_ge_atTop (12 * a)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 : ℝ))]
    with x hpoly hL1 hsq hx2
  set X : ℝ := (x : ℝ)
  set L : ℝ := Real.log X
  have hXpos : 0 < X := by linarith only [hx2]
  have hLpos : 0 < L := by linarith only [hL1]
  have h2a_le : 2 * a * √L ≤ (1 / 6 : ℝ) * L := by
    have hsq2 : √L * √L = L := Real.mul_self_sqrt hLpos.le
    nlinarith only [hsq, hsq2, ha]
  have hexp : Real.exp (2 * a * √L) ≤ X ^ (1 / 6 : ℝ) := by
    have h3 : Real.exp (2 * a * √L) ≤ Real.exp ((1 / 6 : ℝ) * L) := Real.exp_le_exp.mpr h2a_le
    have h4 : Real.exp ((1 / 6 : ℝ) * L) = X ^ (1 / 6 : ℝ) := by
      rw [Real.rpow_def_of_pos hXpos, mul_comm]
    rwa [h4] at h3
  have h56 : X ^ (5 / 6 : ℝ) * X ^ (1 / 6 : ℝ) = X := by
    rw [← Real.rpow_add hXpos]; norm_num
  have hstep1 : K * L ^ 6 * X ^ (5 / 6 : ℝ) ≤ Real.exp (a * √L) * X ^ (5 / 6 : ℝ) :=
    mul_le_mul_of_nonneg_right hpoly (by positivity)
  have hstep2 : Real.exp (a * √L) * Real.exp (a * √L) = Real.exp (2 * a * √L) := by
    rw [← Real.exp_add]; congr 1; ring
  have hstep3 : Real.exp (a * √L) * X ^ (5 / 6 : ℝ) ≤ X * Real.exp (-a * √L) := by
    have hpos := Real.exp_pos (a * √L)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos]
    calc Real.exp (a * √L) * X ^ (5 / 6 : ℝ) * Real.exp (a * √L)
        = X ^ (5 / 6 : ℝ) * Real.exp (2 * a * √L) := by rw [← hstep2]; ring
      _ ≤ X ^ (5 / 6 : ℝ) * X ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = X := h56
  exact hstep1.trans hstep3

def H1 : Prop :=
  ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) ∧
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) → Nat.Coprime d B →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
          ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
            C * (x : ℝ) * Real.exp (-c₂ * √(Real.log x))

def H2 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0 : ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Finset.Icc 1 k, (d : ℝ) * P x d ≤ (C * Real.log ((x : ℝ) * k) ^ 3) *
      (x + (x : ℝ) ^ (5 / 6 : ℝ) * k + (x : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2)

def H3 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∀ x Q B : ℕ, 2 < x → ∃ M : ℕ → ℝ,
    (∀ q ∈ Finset.Icc 1 Q, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
      |∑ n ∈ Finset.Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0)
        - 1 / (q.totient : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ)| ≤ M q) ∧
    ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q B), M q ≤
      (1 + Real.log Q) ^ 2 * (∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B), P x d) +
      (Q : ℝ) * Real.log Q * Real.log x / Real.log 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hLP hVaugh hChar
  obtain ⟨c₁, c₂, C₁, hc₁, hc₁₂, hC₁, hLP_ev⟩ := hLP
  obtain ⟨V, hV, hvaughan⟩ := hVaugh
  set δ : ℝ := min (c₂ - c₁) c₁ with hδ_def
  have hδ_pos : 0 < δ := lt_min (by linarith) hc₁
  have hδ_le1 : δ ≤ c₂ - c₁ := min_le_left _ _
  have hδ_le2 : δ ≤ c₁ := min_le_right _ _
  set c₂' : ℝ := δ / 4 with hc₂'_def
  have hc₂'_pos : 0 < c₂' := by positivity
  refine ⟨c₁, c₂', 1, hc₁, hc₂'_pos, one_pos, ?_⟩
  have hL : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp_c1 : Tendsto (fun x : ℕ => Real.exp (c₁ * √(Real.log (x : ℝ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((Real.tendsto_sqrt_atTop.comp hL).const_mul_atTop hc₁)
  let hK1 : ℝ := (2 / Real.log 2) * 4 * (C₁ + 32 * V) * 4
  let hK2 : ℝ := (2 / Real.log 2) * (4 * (8 * V * 4) + 1 / Real.log 2 + 2) * 4
  filter_upwards [hLP_ev,
    eventually_ge_atTop 100,
    hL.eventually (eventually_ge_atTop (4 : ℝ)),
    hexp_c1.eventually (eventually_ge_atTop (4 : ℝ)),
    poly_log_le_exp_sqrt 5 (a := 3 * δ / 4) (by positivity) hK1,
    rpow_five_sixths_le_exp_sqrt (a := c₂') hc₂'_pos hK2]
    with x hxLP hx100 hL4 hexp4 hDom1 hDom2
  obtain ⟨B, hBprime, hBbound, hLP_x⟩ := hxLP
  set X : ℝ := (x : ℝ)
  set L : ℝ := Real.log X
  set Q : ℕ := ⌊X ^ (1 / 3 : ℝ)⌋₊
  set R : ℕ := ⌊Real.exp (c₁ * √L)⌋₊
  have hXpos : 0 < X := Nat.cast_pos.mpr (by omega)
  have hX1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast (by omega : 1 ≤ x)
  have hLpos : 0 < L := by linarith only [hL4]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let P (d : ℕ) : ℝ := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  have hP_nn : ∀ d : ℕ, 0 ≤ P d := fun d => by
    dsimp only [P]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro χ _
    exact (norm_nonneg _).trans (Finset.le_sup' (fun y => ‖∑ n ∈ Finset.Icc 1 y,
      (Λ n : ℂ) * χ (n : ZMod d)‖) (by simp : 0 ∈ Finset.range (x + 1)))
  have hR_le : (R : ℝ) ≤ Real.exp (c₁ * √L) := Nat.floor_le (Real.exp_pos _).le
  have hR_ge_half : Real.exp (c₁ * √L) / 2 ≤ (R : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (c₁ * √L))
    linarith only [hlt, hexp4]
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ (R : ℝ) := by linarith only [hR_ge_half, hexp4]
    exact_mod_cast this
  have hQ_le : (Q : ℝ) ≤ X ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hQ_le_X : (Q : ℝ) ≤ X := hQ_le.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 3 : ℝ) ≤ 1))
  have hlogQ_le : Real.log (Q : ℝ) ≤ L := by
    by_cases hQ0 : Q = 0
    · simp [hQ0, hLpos.le]
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hQ0) hQ_le_X
  have h1logQ_sq : (1 + Real.log (Q : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
    have h1 : 0 ≤ Real.log (Q : ℝ) := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ0)
    have h2 : 1 + Real.log (Q : ℝ) ≤ 2 * L := by linarith only [hlogQ_le, hL4]
    have h3 : 0 ≤ 1 + Real.log (Q : ℝ) := by linarith only [h1]
    nlinarith only [h2, h3]
  have hSmall : ∑ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B), P d ≤
      C₁ * X * Real.exp (-δ * √L) := by
    have hEach : ∀ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B),
        P d ≤ C₁ * X * Real.exp (-c₂ * √L) := by
      intro d hd
      obtain ⟨hdIcc, hdCop⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdR⟩ := Finset.mem_Icc.mp hdIcc
      have hd_le_exp : (d : ℝ) ≤ Real.exp (c₁ * √L) :=
        (Nat.cast_le.mpr hdR).trans hR_le
      have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
      dsimp only [P]
      rw [div_le_iff₀ htot_pos]
      set T_d := (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1
      have hcard : T_d.card ≤ d.totient := by
        have h1 := Finset.card_le_univ T_d
        have : NeZero d := ⟨by omega⟩
        simpa only [← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using h1
      calc ∑ χ ∈ T_d, (Finset.range (x + 1)).sup' (by simp)
            (fun y => ‖∑ n ∈ Finset.Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖)
          ≤ ∑ _χ ∈ T_d, (C₁ * X * Real.exp (-c₂ * √L)) := by
            apply Finset.sum_le_sum
            intro χ hχ
            apply Finset.sup'_le
            intro y hy
            have hprim := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hχ)).2
            have hne1 := (Finset.mem_erase.mp hχ).1
            exact hLP_x d hd1 hd_le_exp hdCop χ hprim hne1 y (by have := Finset.mem_range.mp hy; omega)
        _ = (T_d.card : ℝ) * (C₁ * X * Real.exp (-c₂ * √L)) := by simp
        _ ≤ (d.totient : ℝ) * (C₁ * X * Real.exp (-c₂ * √L)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = C₁ * X * Real.exp (-c₂ * √L) * (d.totient : ℝ) := by ring
    have hSum : ∑ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B), P d ≤
        (R : ℝ) * (C₁ * X * Real.exp (-c₂ * √L)) := by
      have h1 := Finset.sum_le_sum hEach
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_le : (((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)).card : ℝ) ≤ (R : ℝ) := by
        have h2 : ((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)).card ≤ (Finset.Icc 1 R).card :=
          Finset.card_filter_le _ _
        rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
        exact_mod_cast h2
      exact h1.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
    have hExp : Real.exp (c₁ * √L) * Real.exp (-c₂ * √L) ≤ Real.exp (-δ * √L) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsqrt_nn : 0 ≤ √L := Real.sqrt_nonneg L
      nlinarith only [hδ_le1, hsqrt_nn]
    calc ∑ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B), P d
        ≤ Real.exp (c₁ * √L) * (C₁ * X * Real.exp (-c₂ * √L)) :=
          hSum.trans (mul_le_mul_of_nonneg_right hR_le (by positivity))
      _ = C₁ * X * (Real.exp (c₁ * √L) * Real.exp (-c₂ * √L)) := by ring
      _ ≤ C₁ * X * Real.exp (-δ * √L) := mul_le_mul_of_nonneg_left hExp (by positivity)
  have hTotalPrim : ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B), P d ≤
      (C₁ + 32 * V) * L ^ 3 * X * Real.exp (-δ * √L) +
      8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ) := by
    by_cases hRQ : R ≤ Q
    · have hSplit : (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B) ⊆
          ((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)) ∪ Finset.Ioc R Q := by
        intro d hd
        obtain ⟨hdIcc, hdCop⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.mp hdIcc
        rw [Finset.mem_union]
        by_cases hdR : d ≤ R
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdR⟩, hdCop⟩)
        · exact Or.inr (Finset.mem_Ioc.mpr ⟨by omega, hdQ⟩)
      have hDisj : Disjoint ((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)) (Finset.Ioc R Q) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
        have hgt := (Finset.mem_Ioc.mp hd2).1
        omega
      have hSub : ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B), P d ≤
          (∑ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B), P d) +
          ∑ d ∈ Finset.Ioc R Q, P d := by
        calc _ ≤ ∑ d ∈ ((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)) ∪ Finset.Ioc R Q, P d :=
              Finset.sum_le_sum_of_subset_of_nonneg hSplit (fun d _ _ => hP_nn d)
          _ = _ := Finset.sum_union hDisj
      have hQ1 : 1 ≤ Q := hR1.trans hRQ
      have hlogXQ : Real.log (X * (Q : ℝ)) ≤ 2 * L := by
        have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        rw [Real.log_mul hXpos.ne' hQpos.ne']
        linarith only [hlogQ_le]
      have hlogXQ_nn : 0 ≤ Real.log (X * (Q : ℝ)) := by
        have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        exact Real.log_nonneg (by nlinarith only [hX1, hQ1R])
      have hTail : ∑ d ∈ Finset.Ioc R Q, P d ≤
          (V * (2 * L) ^ 3) * (2 * X / (R : ℝ) + X ^ (5 / 6 : ℝ) * (2 + L) + 2 * X ^ (1 / 2 : ℝ) * (Q : ℝ)) := by
        have hCut : ∑ d ∈ Finset.Ioc R Q, P d = ∑ d ∈ Finset.Ioc R Q, ((d : ℝ) * P d) / (d : ℝ) := by
          apply Finset.sum_congr rfl
          intro d hd
          have hdpos : (0 : ℝ) < (d : ℝ) := by
            have := (Finset.mem_Ioc.mp hd).1
            exact_mod_cast (by omega : 0 < d)
          field_simp [hdpos.ne']
        rw [hCut]
        have hAbel := sum_Ioc_div_le_of_scaled_quadratic_partial_sums
          (fun d => (d : ℝ) * P d) (V * Real.log (X * (Q : ℝ)) ^ 3) X (X ^ (5 / 6 : ℝ)) (X ^ (1 / 2 : ℝ))
          (by positivity) hXpos.le (by positivity) (by positivity)
          (fun d => mul_nonneg (Nat.cast_nonneg d) (hP_nn d)) hR1 hRQ
          (fun k hk hkQ => by
            have hv := hvaughan x k (by omega) hk
            have hlogk : Real.log (X * (k : ℝ)) ≤ Real.log (X * (Q : ℝ)) := by
              apply Real.log_le_log (by positivity)
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkQ) hXpos.le
            have hlogk_nn : 0 ≤ Real.log (X * (k : ℝ)) := by
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              exact Real.log_nonneg (by nlinarith only [hX1, hk1])
            have hpow3 : Real.log (X * (k : ℝ)) ^ 3 ≤ Real.log (X * (Q : ℝ)) ^ 3 :=
              pow_le_pow_left₀ hlogk_nn hlogk 3
            exact hv.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow3 hV.le) (by positivity)))
        refine hAbel.trans ?_
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogXQ_nn hlogXQ 3) hV.le
        · have h1 : 2 + Real.log (Q : ℝ) ≤ 2 + L := by linarith only [hlogQ_le]
          have h2 : X ^ (5 / 6 : ℝ) * (2 + Real.log (Q : ℝ)) ≤ X ^ (5 / 6 : ℝ) * (2 + L) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith only [h2]
        · have hQ_nn : 0 ≤ 2 + Real.log (Q : ℝ) := by
            have h1 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
            linarith only [h1]
          positivity
        · positivity
      have hTerm1 : 2 * X / (R : ℝ) ≤ 4 * X * Real.exp (-δ * √L) := by
        have h1 : 2 * X / (R : ℝ) ≤ 2 * X / (Real.exp (c₁ * √L) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hR_ge_half
        have h2 : 2 * X / (Real.exp (c₁ * √L) / 2) = 4 * X * Real.exp (-c₁ * √L) := by
          rw [neg_mul, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; ring
        have h3 : Real.exp (-c₁ * √L) ≤ Real.exp (-δ * √L) := by
          apply Real.exp_le_exp.mpr
          have := Real.sqrt_nonneg L
          nlinarith only [hδ_le2, this]
        calc 2 * X / (R : ℝ) ≤ 4 * X * Real.exp (-c₁ * √L) := h1.trans_eq h2
          _ ≤ 4 * X * Real.exp (-δ * √L) := mul_le_mul_of_nonneg_left h3 (by positivity)
      have hTerm23 : X ^ (5 / 6 : ℝ) * (2 + L) + 2 * X ^ (1 / 2 : ℝ) * (Q : ℝ) ≤
          4 * L * X ^ (5 / 6 : ℝ) := by
        have hXQ : X ^ (1 / 2 : ℝ) * (Q : ℝ) ≤ X ^ (5 / 6 : ℝ) := by
          calc X ^ (1 / 2 : ℝ) * (Q : ℝ)
              ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hQ_le (by positivity)
            _ = X ^ (5 / 6 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
        have h56_nn : 0 ≤ X ^ (5 / 6 : ℝ) := by positivity
        nlinarith only [hXQ, hL4, h56_nn]
      have hTail2 : ∑ d ∈ Finset.Ioc R Q, P d ≤
          32 * V * L ^ 3 * X * Real.exp (-δ * √L) + 8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ) := by
        have hStep : (V * (2 * L) ^ 3) * (2 * X / (R : ℝ) + X ^ (5 / 6 : ℝ) * (2 + L) + 2 * X ^ (1 / 2 : ℝ) * (Q : ℝ)) ≤
            (V * (2 * L) ^ 3) * (4 * X * Real.exp (-δ * √L) + 4 * L * X ^ (5 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hTerm1, hTerm23]) (by positivity)
        have hEq : (V * (2 * L) ^ 3) * (4 * X * Real.exp (-δ * √L) + 4 * L * X ^ (5 / 6 : ℝ)) =
            32 * V * L ^ 3 * X * Real.exp (-δ * √L) + 8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ) := by ring
        linarith only [hTail, hStep, hEq]
      have hL3_ge1 : (1 : ℝ) ≤ L ^ 3 := by
        have : (1 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL4]) 3
        linarith only [this]
      have hSmall2 : C₁ * X * Real.exp (-δ * √L) ≤ C₁ * L ^ 3 * X * Real.exp (-δ * √L) := by
        have := mul_le_mul_of_nonneg_left hL3_ge1 (show 0 ≤ C₁ * X * Real.exp (-δ * √L) by positivity)
        linarith only [this]
      linarith only [hSub, hSmall, hSmall2, hTail2]
    · have hSub : (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B) ⊆
          (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B) := by
        apply Finset.filter_subset_filter
        exact Finset.Icc_subset_Icc_right (by omega)
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun d _ _ => hP_nn d)).trans hSmall
      have hL3_ge1 : (1 : ℝ) ≤ L ^ 3 := by
        have : (1 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL4]) 3
        linarith only [this]
      have h2 : C₁ * X * Real.exp (-δ * √L) ≤ C₁ * L ^ 3 * X * Real.exp (-δ * √L) := by
        have := mul_le_mul_of_nonneg_left hL3_ge1 (show 0 ≤ C₁ * X * Real.exp (-δ * √L) by positivity)
        linarith only [this]
      have hExtra1 : 0 ≤ 32 * V * L ^ 3 * X * Real.exp (-δ * √L) := by positivity
      have hExtra2 : 0 ≤ 8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ) := by positivity
      linarith only [h1, h2, hExtra1, hExtra2]
  obtain ⟨Mψ, hMψ_pt, hMψ_sum⟩ := hChar x Q B (by omega)
  let M : ℕ → ℝ := fun q => (2 * Mψ q + 2 * (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2
  refine ⟨B, hBprime, hBbound, M, ?_, ?_⟩
  · intro q hq _ a
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have htot1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    let f : ℕ → ℝ := fun n =>
      (if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0) - 1 / (q.totient : ℝ)
    have hf_abs : ∀ n : ℕ, |f n| ≤ 1 := fun n => by
      dsimp only [f]
      have hinv_nn : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
      have hinv_le : 1 / (q.totient : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith only [htot1])]; exact htot1
      split_ifs
      · rw [abs_le]; constructor <;> linarith only [hinv_nn, hinv_le]
      · rw [abs_le]; constructor <;> linarith only [hinv_nn, hinv_le]
    have hAb1 := abs_sum_primesLE_le_of_vonMangoldt (by omega : 2 ≤ x) f (Mψ q)
      (fun n _ => hf_abs n) (fun t ht => hMψ_pt q hq a t ht)
    have hAb2 := abs_sum_primesLE_le_of_vonMangoldt (by omega : 2 ≤ x / 2) f (Mψ q)
      (fun n _ => hf_abs n) (fun t ht => hMψ_pt q hq a t (ht.trans (Nat.div_le_self x 2)))
    have hSub_eq : (∑ p ∈ Nat.primesLE x, f p) - (∑ p ∈ Nat.primesLE (x / 2), f p) =
        (((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
        (((Finset.Ioc (x / 2) x).filter Nat.Prime).card : ℝ) / (q.totient : ℝ) := by
      have hIoc : Nat.primesLE x = Nat.primesLE (x / 2) ∪ (Finset.Ioc (x / 2) x).filter Nat.Prime := by
        ext p
        simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨hp1, hp2⟩
          by_cases hle : p ≤ x / 2
          · exact Or.inl ⟨hle, hp2⟩
          · exact Or.inr ⟨⟨by omega, hp1⟩, hp2⟩
        · rintro (⟨h1, h2⟩ | ⟨⟨_, h2⟩, h3⟩)
          · exact ⟨by omega, h2⟩
          · exact ⟨h2, h3⟩
      have hDisj : Disjoint (Nat.primesLE (x / 2)) ((Finset.Ioc (x / 2) x).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Nat.mem_primesLE.mp hp1).1
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
        omega
      rw [hIoc, Finset.sum_union hDisj, add_sub_cancel_left]
      dsimp only [f]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      congr 1
      rw [Finset.sum_boole, Finset.filter_filter]
    have hMono := psi_sub_theta_mono (Nat.div_le_self x 2)
    have hAb2' : |∑ p ∈ Nat.primesLE (x / 2), f p| ≤
        (Mψ q + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 :=
      hAb2.trans (div_le_div_of_nonneg_right (by linarith only [hMono]) hlog2_pos.le)
    rw [← hSub_eq]
    have hTri := (abs_sub _ _).trans (add_le_add hAb1 hAb2')
    have hEqM : (Mψ q + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 +
        (Mψ q + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 = M q := by
      dsimp only [M]; ring
    linarith only [hTri, hEqM]
  · set S := (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q B)
    have hCard_S : (S.card : ℝ) ≤ (Q : ℝ) := by
      have h1 : S.card ≤ (Finset.Icc 1 Q).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact_mod_cast h1
    have hPsiTh : Chebyshev.psi x - Chebyshev.theta x ≤ 2 * √X * L :=
      Chebyshev.psi_sub_theta_le hX1
    have hSumM : ∑ q ∈ S, M q ≤
        (2 / Real.log 2) * (∑ q ∈ S, Mψ q) + (2 / Real.log 2) * (Q : ℝ) * (2 * √X * L) := by
      have hEq : ∑ q ∈ S, M q =
          (2 / Real.log 2) * (∑ q ∈ S, Mψ q) +
          (2 / Real.log 2) * (S.card : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
        dsimp only [M]
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hEq]
      have hPsiTh_nn : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
        exact Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
      have h1 : (S.card : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) ≤ (Q : ℝ) * (2 * √X * L) :=
        mul_le_mul hCard_S hPsiTh hPsiTh_nn (Nat.cast_nonneg Q)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / Real.log 2 by positivity)
      linarith only [h2]
    have hQ_sqrt : (Q : ℝ) * (2 * √X * L) ≤ 2 * L ^ 6 * X ^ (5 / 6 : ℝ) := by
      have hQX : (Q : ℝ) * √X ≤ X ^ (5 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc (Q : ℝ) * X ^ (1 / 2 : ℝ)
            ≤ X ^ (1 / 3 : ℝ) * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hQ_le (by positivity)
          _ = X ^ (5 / 6 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
      have hL6 : L ≤ L ^ 6 := by
        have hL5_1 : (1 : ℝ) ≤ L ^ 5 := by
          have : (1 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL4]) 5
          linarith only [this]
        have : L * 1 ≤ L * L ^ 5 := mul_le_mul_of_nonneg_left hL5_1 hLpos.le
        linarith only [this]
      calc (Q : ℝ) * (2 * √X * L) = 2 * L * ((Q : ℝ) * √X) := by ring
        _ ≤ 2 * L ^ 6 * X ^ (5 / 6 : ℝ) := mul_le_mul (by linarith only [hL6]) hQX (by positivity) (by positivity)
    have hQloglog : (Q : ℝ) * Real.log (Q : ℝ) * L / Real.log 2 ≤
        (1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ) := by
      have hQ_56 : (Q : ℝ) ≤ X ^ (5 / 6 : ℝ) := hQ_le.trans
        (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 3 : ℝ) ≤ 5 / 6))
      have hL2_6 : L ^ 2 ≤ L ^ 6 := by
        have hL4_1 : (1 : ℝ) ≤ L ^ 4 := by
          have : (1 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL4]) 4
          linarith only [this]
        have : L ^ 2 * 1 ≤ L ^ 2 * L ^ 4 := mul_le_mul_of_nonneg_left hL4_1 (sq_nonneg L)
        linarith only [this]
      have hQL : (Q : ℝ) * Real.log (Q : ℝ) * L ≤ L ^ 6 * X ^ (5 / 6 : ℝ) := by
        have h1 : (Q : ℝ) * Real.log (Q : ℝ) * L ≤ (Q : ℝ) * L * L := by
          have := mul_le_mul_of_nonneg_left hlogQ_le (Nat.cast_nonneg Q)
          exact mul_le_mul_of_nonneg_right this hLpos.le
        have h2 : (Q : ℝ) * L * L = L ^ 2 * (Q : ℝ) := by ring
        have h3 : L ^ 2 * (Q : ℝ) ≤ L ^ 6 * X ^ (5 / 6 : ℝ) :=
          mul_le_mul hL2_6 hQ_56 (Nat.cast_nonneg Q) (by positivity)
        linarith only [h1, h2, h3]
      have hdiv := div_le_div_of_nonneg_right hQL hlog2_pos.le
      have heq : L ^ 6 * X ^ (5 / 6 : ℝ) / Real.log 2 = (1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ) := by ring
      linarith only [hdiv, heq]
    have hSumMψ : ∑ q ∈ S, Mψ q ≤
        4 * (C₁ + 32 * V) * L ^ 5 * X * Real.exp (-δ * √L) +
        (4 * (8 * V * 4) + 1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ) := by
      have h1 := hMψ_sum
      have hP_nonneg : 0 ≤ ∑ d ∈ S, P d := Finset.sum_nonneg fun d _ => hP_nn d
      have h2 : (1 + Real.log (Q : ℝ)) ^ 2 * (∑ d ∈ S, P d) ≤
          4 * L ^ 2 * ((C₁ + 32 * V) * L ^ 3 * X * Real.exp (-δ * √L) +
            8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ)) :=
        mul_le_mul h1logQ_sq hTotalPrim hP_nonneg (by positivity)
      have hExpand : 4 * L ^ 2 * ((C₁ + 32 * V) * L ^ 3 * X * Real.exp (-δ * √L) +
            8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ)) =
          4 * (C₁ + 32 * V) * L ^ 5 * X * Real.exp (-δ * √L) +
          4 * (8 * V * 4) * L ^ 6 * X ^ (5 / 6 : ℝ) := by ring
      linarith only [h1, h2, hExpand, hQloglog]
    have hBig1 : (2 / Real.log 2) * (4 * (C₁ + 32 * V) * L ^ 5 * X * Real.exp (-δ * √L)) ≤
        (1 / 4 : ℝ) * X * Real.exp (-c₂' * √L) := by
      have hFactor : (2 / Real.log 2) * 4 * (C₁ + 32 * V) * 4 * L ^ 5 ≤ Real.exp ((3 * δ / 4) * √L) := hDom1
      have hExpComb : Real.exp ((3 * δ / 4) * √L) * Real.exp (-δ * √L) = Real.exp (-c₂' * √L) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c₂']; ring
      have hMul := mul_le_mul_of_nonneg_right hFactor (show 0 ≤ X * Real.exp (-δ * √L) by positivity)
      have hLhs : (2 / Real.log 2) * (4 * (C₁ + 32 * V) * L ^ 5 * X * Real.exp (-δ * √L)) * 4 =
          (2 / Real.log 2) * 4 * (C₁ + 32 * V) * 4 * L ^ 5 * (X * Real.exp (-δ * √L)) := by ring
      have hRhs : Real.exp ((3 * δ / 4) * √L) * (X * Real.exp (-δ * √L)) = X * Real.exp (-c₂' * √L) := by
        rw [← hExpComb]; ring
      linarith only [hMul, hLhs, hRhs]
    have hBig2 : (2 / Real.log 2) * ((4 * (8 * V * 4) + 1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ)) +
        (2 / Real.log 2) * (2 * L ^ 6 * X ^ (5 / 6 : ℝ)) ≤
        (1 / 4 : ℝ) * X * Real.exp (-c₂' * √L) := by
      have hLhs : ((2 / Real.log 2) * ((4 * (8 * V * 4) + 1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ)) +
          (2 / Real.log 2) * (2 * L ^ 6 * X ^ (5 / 6 : ℝ))) * 4 =
          hK2 * L ^ 6 * X ^ (5 / 6 : ℝ) := by dsimp only [hK2]; ring
      linarith only [hDom2, hLhs]
    have hSumM' : ∑ q ∈ S, M q ≤
        (2 / Real.log 2) * (∑ q ∈ S, Mψ q) + (2 / Real.log 2) * ((Q : ℝ) * (2 * √X * L)) := by
      have : (2 / Real.log 2) * (Q : ℝ) * (2 * √X * L) = (2 / Real.log 2) * ((Q : ℝ) * (2 * √X * L)) := by ring
      linarith only [hSumM, this]
    have hComb := hSumM'.trans (add_le_add (mul_le_mul_of_nonneg_left hSumMψ (by positivity))
      (mul_le_mul_of_nonneg_left hQ_sqrt (by positivity)))
    have hHalf : (1 / 4 : ℝ) * X * Real.exp (-c₂' * √L) + (1 / 4 : ℝ) * X * Real.exp (-c₂' * √L) ≤
        1 * X * Real.exp (-c₂' * √L) := by
      have : 0 ≤ X * Real.exp (-c₂' * √L) := by positivity
      linarith only [this]
    linarith only [hComb, hBig1, hBig2, hHalf]

end OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H1_R1

noncomputable section
open Complex MeasureTheory Set Filter Topology DirichletCharacter Metric
open scoped ArithmeticFunction.vonMangoldt BigOperators FourierTransform Real
namespace M
abbrev Ā {s : ℂ} (h : 1 < s.re) := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr h
abbrev ā {s : ℂ} (h : 1 < s.re) := ArithmeticFunction.LSeriesSummable_vonMangoldt h
abbrev Ă {s : ℂ} (h : 1 < s.re) := ArithmeticFunction.LSeries_zeta_eq_riemannZeta h
abbrev ă {n} := ArithmeticFunction.vonMangoldt_nonneg (n := n)
abbrev Ą {n} := ArithmeticFunction.vonMangoldt_le_log (n := n)
abbrev ą {x y z : ℝ} (h1 : 1 ≤ x) (h2 : y ≤ z) := Real.rpow_le_rpow_of_exponent_le h1 h2
abbrev Ć {a : ℂ} (h : a.re < 0) (c : ℝ) := integrableOn_exp_mul_complex_Ioi h c
abbrev ć {s : ℂ} (h : 1 ≤ s.re) := riemannZeta_ne_zero_of_one_le_re h
abbrev Ĉ := ArithmeticFunction.vonMangoldt
abbrev ĉ {N} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (h1 : χ ≠ 1 ∨ s ≠ 1) (h2 : 1 ≤ s.re) := LFunction_ne_zero_of_one_le_re χ h1 h2
abbrev Ċ {N} (χ : DirichletCharacter ℂ N) (a : ZMod N) := χ.norm_le_one a
abbrev ċ {x} := ArithmeticFunction.zeta_apply (x := x)
abbrev Č {E} [PseudoMetricSpace E] {x : E} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) := Metric.closedBall_subset_closedBall (x := x) h
abbrev č {x : ℝ} (h : 0 < x) (y : ℂ) := norm_cpow_eq_rpow_re_of_pos h y
abbrev Ď {a c : ℝ} (h1 : c < -1) (h2 : 0 < a) := integrableOn_Ioi_rpow_of_lt h1 h2
abbrev ď := ArithmeticFunction.moebius
abbrev Đ {x : ℝ} (h : 0 < x) := Real.log_le_sub_one_of_pos h
abbrev đ {α} [MulZeroClass α] [PartialOrder α] [MulPosMono α] {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_right h hc
abbrev Ē {a b c : ℝ} (h1 : a ≤ b) (h2 : 0 ≤ c) := div_le_div_of_nonneg_right h1 h2
abbrev ē {α} [MulZeroClass α] [PartialOrder α] [PosMulMono α] {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_left h hc
abbrev Ĕ {N} [NeZero N] {χ : DirichletCharacter ℂ N} (h : χ ≠ 1) := differentiable_LFunction h
abbrev ĕ {n} (h : 0 < n) (s : ℂ) := norm_natCast_cpow_of_pos h s
abbrev Ė {f : ℕ → ℂ} {s : ℂ} {n} (h : n ≠ 0) := LSeries.term_of_ne_zero (f := f) (s := s) h
abbrev ė := ZMod.isUnit_iff_coprime
abbrev Ę {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_right h1 h2
abbrev ę {E} [PseudoMetricSpace E] {x : E} {r : ℝ} := @Metric.ball_subset_closedBall E _ x r
abbrev Ě := convex_halfSpace_re_gt
abbrev ě {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : E) {s : Set ℂ} := differentiableOn_const (𝕜 := ℂ) (s := s) c
abbrev Ĝ {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_left h1 h2
abbrev ĝ {α} {a b : α} (h : a ∈ [b]) := List.mem_singleton.mp h
abbrev Ğ := Real.exp_one_lt_three
abbrev ğ := DirichletCharacter ℂ
abbrev Ġ {N} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (h : 1 < s.re) := LFunction_eq_LSeries χ h
abbrev ġ {x : ℝ} (h : 0 < x) (y : ℝ) := Real.rpow_def_of_pos h y
abbrev Ģ {α} {f : Filter α} {p : α → Prop} (h : ∀ x, p x) := Filter.Eventually.of_forall (f := f) h
abbrev ģ {R} [AddMonoidWithOne R] [CharZero R] {n : ℕ} (h : n ≠ 0) : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr h
abbrev Ĥ {α} (b : α) {a : α} {l : List α} (h : a ∈ l) := List.mem_cons_of_mem b h
abbrev ĥ {a : ℝ} (h : 1 ≤ a) : 0 < a := zero_lt_one.trans_le h
abbrev Ħ {x : ℂ} (h : x ≠ 0) (y : ℂ) := cpow_def_of_ne_zero h y
abbrev ħ {r : ℝ} (h : 0 ≤ r) := Real.norm_of_nonneg h
abbrev Ĩ {x y : ℝ} (h : x ≤ y) := Real.exp_le_exp.mpr h
abbrev ĩ {E} [PseudoMetricSpace E] {x : E} {r : ℝ} (h : 0 ≤ r) := Metric.mem_closedBall_self (x := x) h
abbrev Ī {α} [Preorder α] (a : α) := Filter.eventually_ge_atTop a
abbrev ī {x : ℂ} := differentiableAt_id (𝕜 := ℂ) (x := x)
abbrev Ĭ {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (s : Set ℂ) := DifferentiableOn ℂ f s
abbrev ĭ {a : ℝ} (h : a ≠ 0) : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr h
abbrev Į {n} (h : n ≠ 0) := Nat.pos_of_ne_zero h
abbrev į {α} {a : α} {l : List α} : a ∈ a :: l := List.mem_cons_self
abbrev İ := normSq_eq_norm_sq
abbrev ı := measurable_ofReal
abbrev Ĳ {a : ℝ} := measurableSet_Ioi (a := a)
abbrev ĳ {a : ℝ} (h : 1 < a) : 0 < a := zero_lt_one.trans h
abbrev Ĵ {x : ℝ} (h : 0 < x) := Real.sqrt_pos.mpr h
abbrev ĵ {α β} [AddCommMonoid β] {s t : Finset α} {f g : α → β} (h1 : s = t) (h2 : ∀ x ∈ t, f x = g x) := Finset.sum_congr h1 h2
abbrev Ķ := Complex.exp_zero
abbrev ķ {x : ℝ} (h : 0 ≤ x) (y : ℝ) := Real.rpow_nonneg h y
abbrev ĸ := Real.norm_eq_abs
abbrev Ĺ {a b : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ b) (n : ℕ) := pow_le_pow_left₀ h1 h2 n
abbrev ĺ {E} [NormedAddCommGroup E] {a : E} (h : a ≠ 0) : 0 < ‖a‖ := norm_pos_iff.mpr h
abbrev Ļ {R} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {n : ℕ} (h : 0 < n) : (0 : R) < n := Nat.cast_pos.mpr h
abbrev ļ {X Y} [TopologicalSpace X] [TopologicalSpace Y] {y : Y} := @continuous_const X Y _ _ y
abbrev Ľ {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (s : Set ℂ) := AnalyticOnNhd ℂ f s
abbrev ľ := Complex.exp_add
abbrev Ŀ {x : ℝ} (h : 1 ≤ x) := Real.log_nonneg h
abbrev ŀ {x y : ℝ} (h1 : 0 < x) (h2 : x ≤ y) := Real.log_le_log h1 h2
abbrev Ł {a b c d : ℝ} (h1 : 0 < b) (h2 : 0 < d) := div_le_div_iff₀ (a := a) (c := c) h1 h2
abbrev ł {R} [Semiring R] [PartialOrder R] [IsOrderedRing R] (n : ℕ) : (0 : R) ≤ n := Nat.cast_nonneg n
abbrev Ń {G} [AddGroup G] {a b : G} (h : a ≠ b) := sub_ne_zero.mpr h
abbrev ń {a b c : ℕ} := @Finset.mem_Icc ℕ _ _ a b c
abbrev Ņ := abs_re_le_norm
abbrev ņ := ofReal_natCast
abbrev Ň {E} [PseudoMetricSpace E] {x y : E} {r : ℝ} := @Metric.mem_closedBall E _ x y r
abbrev ň {G} [DivisionMonoid G] (a b : G) := div_eq_mul_inv a b
abbrev ŉ {a b : ℝ} (h : b ≤ a) : 0 ≤ a - b := sub_nonneg.mpr h
abbrev Ŋ := Complex.normSq
abbrev ŋ := starRingEnd ℂ
abbrev Ō := re_ofReal_mul
abbrev ō := continuous_re
abbrev Ŏ {x : ℝ} (h : 0 ≤ x) (y : ℝ) := Real.rpow_neg h y
abbrev ŏ := Real.one_rpow
abbrev Ő {α β} {f : α → β} {a : α} {l : List α} := @List.map_cons α β f a l
abbrev ő {α} [Add α] [Zero α] {a : α} {l : List α} := @List.sum_cons α _ _ a l
abbrev Œ := Real.rpow_two
abbrev œ := Finset.range
abbrev Ŕ := normSq_apply
abbrev ŕ {x y : ℝ} (h1 : x ≠ 0) (h2 : y ≠ 0) := Real.log_mul h1 h2
abbrev Ŗ := Real.log_exp
abbrev ŗ := Real.log_pow
abbrev Ř := Real.exp_pos
abbrev ř := Real.exp_add
abbrev Ś := Real.exp_neg
abbrev ś {E} [SeminormedAddCommGroup E] (a b : E) := dist_eq_norm a b
abbrev Ŝ {R} [AddMonoidWithOne R] : ((1 : ℕ) : R) = 1 := Nat.cast_one
abbrev ŝ {α β} {f : α → β} := @List.map_nil α β f
abbrev Ş {α} [Add α] [Zero α] := @List.sum_nil α _ _
abbrev ş {a : ℝ} (h : 0 ≤ a) := Nat.floor_le h
abbrev Š (a b : ℝ) := le_max_right a b
abbrev š {x : ℝ} (h : 0 ≤ x) (y : ℝ) := ofReal_cpow h y
abbrev Ţ := reCLM_apply
abbrev ţ := ofReal_zero
abbrev Ť {E} [SeminormedAddCommGroup E] (a : E) := norm_nonneg a
abbrev ť {z w : ℂ} (h1 : z.re = w.re) (h2 : z.im = w.im) := Complex.ext h1 h2
abbrev Ŧ (a b : ℝ) := le_max_left a b
abbrev ŧ := @Finset.Icc ℕ _
abbrev Ũ := ofReal_div
abbrev ũ := ofReal_one
abbrev Ū {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) := mul_le_mul h1 h2 hc hb
abbrev ū (n : ℕ) [NeZero n] := NeZero.pos n
abbrev Ŭ {a : ℝ} (h : 0 < a) := abs_of_pos h
abbrev ŭ {a b : ℝ} (h : -b ≤ a ∧ a ≤ b) := abs_le.mpr h
abbrev Ů := norm_real
abbrev ů := ofReal_re
abbrev Ű := ofReal_im
abbrev ű := cpow_zero
abbrev Ų := @sq_nonneg ℝ _ _ _
abbrev ų {a b : ℝ} (h : ¬ a < b) := not_lt.mp h
abbrev Ŵ {G} [Semigroup G] (a b c : G) := mul_assoc a b c
abbrev ŵ {a b : ℝ} (h : |a| ≤ b) := abs_le.mp h
abbrev Ŷ {E} [PseudoMetricSpace E] {x y : E} {r : ℝ} := @Metric.mem_ball E _ x y r
abbrev ŷ {E} [SeminormedRing E] [NormMulClass E] (a b : E) := norm_mul a b
abbrev Ÿ {E} [NormedDivisionRing E] (a b : E) := norm_div a b
abbrev Ź {M} [MulZeroClass M] (a : M) := mul_zero a
abbrev ź {M} [MulZeroClass M] (a : M) := zero_mul a
abbrev Ż {M} [AddZeroClass M] (a : M) := add_zero a
abbrev ż {G} [SubNegZeroMonoid G] (a : G) := sub_zero a
abbrev Ž {α} (a b : α) := eq_or_ne a b
abbrev ž {α β} [AddCommMonoid α] [TopologicalSpace α] (f : β → α) := Summable f
abbrev ſ {α β : Sort*} (f : α → β) {a₁ a₂ : α} (h : a₁ = a₂) := congrArg f h
abbrev ἀ := zero_re
abbrev ἁ {G} [DivInvMonoid G] (a : G) := one_div a
abbrev ἂ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) := div_pos ha hb
abbrev ἃ {M} [MulOneClass M] (a : M) := one_mul a
abbrev ἄ {M} [MulOneClass M] (a : M) := mul_one a
abbrev ἅ (n : ℕ) := NeZero n
abbrev ἆ := sub_re
abbrev ἇ := add_re
abbrev Ἀ := mul_re
abbrev Ἁ := one_re
abbrev Ἂ := inv_re
abbrev Ἃ := sub_im
variable (t : ℝ)
lemma Ô {s : ℂ} (ἰ : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) : 1 / 4 < s.re := by
  have h := Ņ (s - (2 + I * t)); rw [Ŷ, ś] at ἰ
  norm_num [ἆ, ἇ, Ἀ] at h; linarith [neg_abs_le (s.re - 2)]
lemma ϵ {s : ℂ} (ἱ : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) : ‖s‖ ≤ 4 + |t| := by
  rw [Ŷ, ś] at ἱ; have := norm_sub_norm_le s (2 + I * t); have ἰ := norm_add_le (2 : ℂ) (I * t); simp at ἰ; linarith
noncomputable def Ð {N : ℕ} [ἅ N] (χ : ğ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)
lemma ù {N : ℕ} [ἅ N] (χ : ğ N) (ἰ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    Ð χ k s = ∑ j : ZMod N, χ j * (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [Ð]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, χ.sum_eq_zero_of_ne_one ἰ, ź, ż]
lemma ώ {N : ℕ} [ἅ N] (χ : ğ N) (ἱ : χ ≠ 1) (k : ℕ) :
    Ĭ (Ð χ k) (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) := by
  have ἲ : N ≠ 1 := λ h ↦ by subst N; exact ἱ (Subsingleton.elim _ _)
  rw [show Ð χ k = λ s ↦ ∑ j : ZMod N, χ j * (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by funext s; exact ù χ ἱ k s]
  refine λ s _ ↦ (DifferentiableAt.fun_sum λ j _ ↦ ?_).differentiableWithinAt
  by_cases ἰ : j = 0
  · subst j; rw [χ.map_zero' ἲ]; simp
  · have ἳ : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := ģ (by have := (ZMod.val_ne_zero j).mpr ἰ; omega)
    have ἴ : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := ģ (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((ī.neg).const_cpow (Or.inl ἳ)).sub ((ī.neg).const_cpow (Or.inl ἴ))).const_mul (χ j)
lemma Ϧ {s : ℂ} {x y : ℝ} (ἲ : 1 ≤ x) (ἰ : x ≤ y) (Ô : (1 / 4 : ℝ) ≤ s.re) (ἶ : ‖s‖ ≤ 4 + |t|) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤ (4 + |t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have ἳ : -s ≠ 0 := λ h ↦ by have := neg_eq_zero.mp h; subst s; norm_num at Ô
  have ἴ := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := λ u : ℝ => (u : ℂ) ^ (-s)) (C := (4 + |t|) * x ^ (-5 / 4 : ℝ))
    (λ (u : ℝ) (ἱ : u ∈ Icc x y) ↦ (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le zero_lt_one (ἲ.trans ἱ.1)).ne' ἳ).hasDerivWithinAt)
    (λ u ἱ ↦ by
      have ἵ : 0 < u := lt_of_lt_of_le zero_lt_one (ἲ.trans ἱ.1)
      rw [ŷ, norm_neg, č ἵ]
      exact Ū ἶ ((ą (ἲ.trans ἱ.1) (by simp; linarith)).trans
        (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one ἲ) ἱ.1 (by norm_num))) (ķ ἵ.le _) (by positivity))
    (left_mem_Icc.mpr ἰ) (right_mem_Icc.mpr ἰ)
  rw [norm_sub_rev, ĸ, abs_of_nonneg (ŉ ἰ)] at ἴ
  linarith [show ((4 + |t|) * x ^ (-5 / 4 : ℝ)) * (y - x) = (4 + |t|) * (y - x) * x ^ (-5 / 4 : ℝ) by ring]
noncomputable def Ê (N k : ℕ) : ℝ :=
  (4 + |t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)
lemma ã {N : ℕ} [ἅ N] (χ : ğ N) (Ἰ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (Ἱ : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    ‖Ð χ k s‖ ≤ Ê t N k := by
  have Ἲ : N ≠ 1 := λ h ↦ by subst N; exact Ἰ (Subsingleton.elim _ _)
  rw [ù χ Ἰ]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := λ _ ↦ (4 + |t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) λ j _ ↦ ?_).trans_eq ?_)
  · by_cases ἴ : j = 0
    · subst j; rw [χ.map_zero' Ἲ]; simp only [ź, norm_zero]; positivity
    · have Ἳ := (ZMod.val_ne_zero j).mpr ἴ; have ἷ := j.val_lt; have ἵ := ū N
      have ἰ : k * N + j.val ≤ (k + 1) * N := by rw [Nat.add_mul, ἃ]; omega
      have ἱ : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
        rw [← Nat.cast_sub ἰ]; exact_mod_cast (show (k + 1) * N - (k * N + j.val) ≤ N by rw [Nat.add_mul, ἃ]; omega)
      have ἶ : ((k + 1 : ℕ) : ℝ) ≤ (k * N + j.val : ℕ) := by
        have Ἴ : k ≤ k * N := by simpa using Nat.mul_le_mul_left k ἵ
        exact_mod_cast (show k + 1 ≤ k * N + j.val by omega)
      have ἲ := Ϧ t (show (1 : ℝ) ≤ (k * N + j.val : ℕ) by exact_mod_cast (show 1 ≤ k * N + j.val by omega))
        (show ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) by exact_mod_cast ἰ) (Ô t Ἱ).le (ϵ t Ἱ)
      have ἳ : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) ἶ (by norm_num)
      rw [ŷ]
      exact (Ĝ (Ť _) (χ.norm_le_one j)).trans (ἲ.trans
        (Ū (ē ἱ (by positivity)) ἳ (ķ (by positivity) _) (by positivity)))
  · simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Ê]; ring
noncomputable def Î {N : ℕ} [ἅ N] (χ : ğ N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, Ð χ k s
lemma à (N : ℕ) : ž (Ê t N) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))).mul_left ((4 + |t|) * (N : ℝ) ^ 2)
lemma ò {N : ℕ} [ἅ N] (χ : ğ N) (ἰ : χ ≠ 1) :
    Ĭ (Î χ) (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :=
  Complex.differentiableOn_tsum_of_summable_norm (à t N)
    (λ k ↦ ώ t χ ἰ k) isOpen_ball (λ k _ ἱ ↦ ã t χ ἰ k ἱ)
lemma â {N : ℕ} [ἅ N] (χ : ğ N) (ἵ : N ≠ 1) {s : ℂ} (ἴ : 1 < s.re) :
    χ.LFunction s = Î χ s := by
  have ἰ : (λ n : ℕ ↦ χ n) 0 = 0 := by simpa using χ.map_zero' ἵ
  have ἲ : ž (λ n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by rw [← funext (LSeries.term_def₀ ἰ s)]; exact LSeriesSummable_of_one_lt_re χ ἴ
  have ἱ : ∀ (j : ZMod N) (k : ℕ), χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) = χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := λ j k ↦ by
    rw [show ((j.val + N * k : ℕ) : ZMod N) = j by simp [Nat.cast_add, Nat.cast_mul]]; congr 2; simp only [Nat.add_comm, Nat.mul_comm]
  have ἳ : ∀ j : ZMod N, ž (λ k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := λ j =>
    (ἲ.comp_injective λ _ _ h ↦ Nat.mul_left_cancel (ū N) (Nat.add_left_cancel h)).congr (ἱ j)
  calc χ.LFunction s = LSeries (χ ·) s := Ġ χ ἴ
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by rw [LSeries_def₀ ἰ]; exact tsum_congr λ n ↦ by rw [cpow_neg, ň]
    _ = ∑ j : ZMod N, ∑' k : ℕ, χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) := Nat.sumByResidueClasses ἲ N
    _ = ∑ j : ZMod N, ∑' k : ℕ, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := ĵ rfl λ j _ ↦ tsum_congr (ἱ j)
    _ = Î χ s := by unfold Î Ð; simpa only [Finset.mem_univ, ↓reduceIte] using (Summable.tsum_finsetSum (s := Finset.univ) λ j _ ↦ ἳ j).symm
lemma ϋ {N : ℕ} [ἅ N] (χ : ğ N) (ἰ : χ ≠ 1) {s : ℂ}
    (ἱ : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) : χ.LFunction s = Î χ s :=
  ((Ĕ ἰ).differentiableOn.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    ((ò t χ ἰ).analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
    (show (2 + I * t : ℂ) ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ) by rw [Ŷ]; norm_num)
    (by filter_upwards [(ō.isOpen_preimage (Set.Ioi (1 : ℝ)) isOpen_Ioi).mem_nhds (by norm_num [Ἀ] : (2 + I * t : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
        exact â χ (by rintro rfl; exact ἰ (Subsingleton.elim _ _)) hz) ἱ
lemma ì {s : ℂ} (ἰ : 1 < s.re) :
    LSeries (λ n ↦ (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s := by
  simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div ἰ
lemma Û {N : ℕ} [ἅ N]
    (χ : ğ N) {s : ℂ} (ἰ : 1 < s.re) :
    LSeries (λ n ↦ χ n * (Λ n : ℂ)) s =
      -deriv (LFunction χ) s / LFunction χ s := by
  rw [Ġ χ ἰ, deriv_LFunction_eq_deriv_LSeries χ ἰ]
  exact LSeries_twist_vonMangoldt_eq χ ἰ
def Æ (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s
def Â {q : ℕ} [ἅ q] (χ : ğ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
lemma Å {s : ℂ} (ἰ : 1 < s.re) :
    Æ s = LSeries (λ n ↦ (Λ n : ℂ)) s :=
  (ì ἰ).symm
lemma Ã {q : ℕ} [ἅ q] (χ : ğ q)
    {s : ℂ} (ἰ : 1 < s.re) :
    Â χ s = LSeries (λ n ↦ χ n * (Λ n : ℂ)) s :=
  (Û χ ἰ).symm
lemma ϳ {f : ℕ → ℂ} (ἳ : ∀ n, ‖f n‖ ≤ 1) {σ : ℝ} (ἴ : 1 < σ) (t : ℝ) :
    ž (λ n : ℕ ↦ Λ n * (n : ℝ) ^ (-σ) * (f n * (n : ℂ) ^ (-(I * (t : ℂ)))).re) ∧
    (LSeries (λ n ↦ f n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ))).re =
      ∑' n : ℕ, Λ n * (n : ℝ) ^ (-σ) * (f n * (n : ℂ) ^ (-(I * (t : ℂ)))).re := by
  have ἰ : LSeriesSummable (λ n ↦ f n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
    refine Summable.of_norm ((ā (s := (σ : ℂ)) (by simpa)).norm.of_nonneg_of_le
      (λ _ ↦ Ť _) λ n ↦ ?_)
    rcases Ž n 0 with rfl | ἱ; · simp [LSeries.term]
    rw [Ė ἱ, Ė ἱ, Ÿ, Ÿ, ŷ,
      ĕ (Į ἱ),
      ĕ (Į ἱ)]
    simpa using Ē (Ĝ (Ť (Λ n : ℂ)) (ἳ n)) (by positivity)
  have ἲ : ∀ n : ℕ, (LSeries.term (λ k ↦ f k * (Λ k : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n).re =
      Λ n * (n : ℝ) ^ (-σ) * (f n * (n : ℂ) ^ (-(I * (t : ℂ)))).re := by
    intro n; rcases Ž n 0 with rfl | ἱ; · simp [LSeries.term]
    rw [Ė ἱ, ň, ← cpow_neg,
      show -((σ : ℂ) + I * (t : ℂ)) = ((-σ : ℝ) : ℂ) + -(I * (t : ℂ)) by push_cast; ring,
      cpow_add _ _ (ģ ἱ), ← ņ,
      ← š (ł n), ņ, ← Ŵ,
      show f n * (Λ n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (t : ℂ))) =
        (((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) * (f n * (n : ℂ) ^ (-(I * (t : ℂ)))) by push_cast; ring,
      Ō]
  refine ⟨by simpa [ἲ] using reCLM.summable ἰ, ?_⟩
  unfold LSeries; rw [← Ţ, reCLM.map_tsum ἰ]; exact tsum_congr ἲ
lemma Ö {σ : ℝ} (Ἲ : 1 < σ) (L : List (ℝ × (ℕ → ℂ) × ℝ))
    (Ἳ : ∀ p ∈ L, ∀ n, ‖p.2.1 n‖ ≤ 1)
    (ἶ : ∀ n : ℕ, n ≠ 0 → 0 ≤ (L.map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum) :
    0 ≤ (L.map (λ p ↦ p.1 * (LSeries (λ n ↦ p.2.1 n * (Λ n : ℂ)) ((σ : ℂ) + I * (p.2.2 : ℂ))).re)).sum := by
  have ἵ : ∀ M : List (ℝ × (ℕ → ℂ) × ℝ), (∀ p ∈ M, ∀ n, ‖p.2.1 n‖ ≤ 1) →
      ž (λ n : ℕ ↦ Λ n * (n : ℝ) ^ (-σ) * (M.map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum) ∧
      (M.map (λ p ↦ p.1 * (LSeries (λ n ↦ p.2.1 n * (Λ n : ℂ)) ((σ : ℂ) + I * (p.2.2 : ℂ))).re)).sum =
        ∑' n : ℕ, Λ n * (n : ℝ) ^ (-σ) * (M.map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum := by
    intro M; induction M with
    | nil => intro _; simp [summable_zero]
    | cons a t ih =>
      intro ἷ
      obtain ⟨ἱ, ἳ⟩ := ϳ (ἷ a į) Ἲ a.2.2
      obtain ⟨ἲ, ἴ⟩ := ih (λ p Ἱ ↦ ἷ p (Ĥ a Ἱ))
      have ἰ : (λ n : ℕ ↦ Λ n * (n : ℝ) ^ (-σ) * ((a :: t).map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum) =
          λ n ↦ a.1 * (Λ n * (n : ℝ) ^ (-σ) * (a.2.1 n * (n : ℂ) ^ (-(I * (a.2.2 : ℂ)))).re) +
            Λ n * (n : ℝ) ^ (-σ) * (t.map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum := by
        funext n; simp only [Ő, ő]; ring
      refine ⟨ἰ ▸ (ἱ.mul_left a.1).add ἲ, ?_⟩
      rw [ἰ]; simp only [Ő, ő, ἳ, ἴ, ← tsum_mul_left,
        ← (ἱ.mul_left a.1).tsum_add ἲ]
  rw [(ἵ L Ἳ).2]; refine tsum_nonneg λ n ↦ ?_
  rcases Ž n 0 with rfl | Ἰ; · simp
  exact mul_nonneg (mul_nonneg (ă (n := n)) (ķ (ł n) _)) (ἶ n Ἰ)
lemma ϟ {z : ℂ} (ἰ : ‖z‖ = 1) : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have ἱ : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := ſ (· ^ 2) ἰ; rw [← İ, Ŕ] at this; linarith
  have ἲ : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Ἀ]; ring
  nlinarith [Ų (1 + z.re)]
lemma ç {q : ℕ} [ἅ q] (χ : ğ q)
    {σ : ℝ} (Ἰ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (Æ (σ : ℂ)).re +
        4 * (Â χ ((σ : ℂ) + I * (t : ℂ))).re +
        (Â (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h := Ö Ἰ [(3, λ _ ↦ 1, 0), (4, λ n ↦ χ n, t), (1, λ n ↦ (χ ^ 2) n, 2 * t)]
    (by intro p ἵ n; simp only [List.mem_cons, List.not_mem_nil, or_false] at ἵ
        rcases ἵ with rfl | rfl | rfl <;> simp [Ċ])
    λ n ἶ ↦ by
      simp only [Ő, ŝ, ő, Ş, Ż, ţ,
        Ź, neg_zero, ű, ἃ, Ἁ, ἄ]
      by_cases ἰ : χ n = 0
      · have : (χ ^ 2) n = 0 := by rw [sq, MulChar.mul_apply, ἰ, ź]
        simp [ἰ, this]
      · obtain ⟨u, ἷ⟩ : IsUnit (n : ZMod q) := by by_contra ἴ; exact ἰ (χ.map_nonunit ἴ)
        set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
        have ἱ : ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by rw [ĕ (Į ἶ)]; simp
        have ἲ : ‖z‖ = 1 := by rw [ŷ, ἱ, ἄ, ← ἷ]; exact χ.unit_norm_eq_one u
        have ἳ : (χ ^ 2) n * (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))) = z ^ 2 := by
          rw [sq, MulChar.mul_apply, sq, show (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))) =
            (n : ℂ) ^ (-(I * (t : ℂ))) * (n : ℂ) ^ (-(I * (t : ℂ))) by
            rw [← cpow_add _ _ (ģ ἶ)]; congr 1; push_cast; ring]; ring
        rw [ἳ]; linarith [ϟ ἲ]
  simp only [Ő, ŝ, ő, Ş, Ż, ἃ,
    ţ, Ź, Ż] at h
  rw [Å (by simpa), Ã χ (by simpa),
    Ã (χ ^ 2) (by simpa),
    show (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) by push_cast; ring]
  linarith
lemma è {f : ℂ → ℂ} {ἰ z : ℂ} {M R r : ℝ}
    (ἶ : 0 < R) (Ἲ : r < R) (Ἳ : Ĭ f (ball ἰ R))
    (Ô : ∀ w ∈ ball ἰ R, (f w).re ≤ M) (ὂ : ‖z - ἰ‖ ≤ r) :
    ‖f z - f ἰ‖ ≤ (2 * r / (R - r)) * (M - (f ἰ).re) := by
  have ἱ : z - ἰ ∈ ball (0 : ℂ) R := by rw [Ŷ, dist_zero_right]; linarith
  have Ἴ : 0 ≤ M - (f ἰ).re := ŉ (Ô ἰ (mem_ball_self ἶ))
  set g : ℂ → ℂ := λ w ↦ f (ἰ + w) - f ἰ
  have ἲ : Ĭ g (ball (0 : ℂ) R) :=
    (Ἳ.comp (ě ἰ |>.fun_add differentiableOn_id) λ w ἵ ↦ by
      simpa [Ŷ, ś] using ἵ).sub (ě _)
  have ἷ : ∀ ε : ℝ, 0 < ε → ‖f z - f ἰ‖ ≤ (2 * r / (R - r)) * (M - (f ἰ).re + ε) := λ ε Ἱ ↦ by
    have ἳ := Complex.borelCaratheodory_zero (by linarith : 0 < M - (f ἰ).re + ε) ἲ
      (λ w ἵ ↦ by
        have ἴ : ἰ + w ∈ ball ἰ R := by simpa [Ŷ, ś] using ἵ
        show (f (ἰ + w) - f ἰ).re ≤ _; rw [ἆ]; linarith [Ô _ ἴ])
      ἶ ἱ (by simp [g])
    have Ἰ : ‖z - ἰ‖ / (R - ‖z - ἰ‖) ≤ r / (R - r) := by
      rw [Ł (by linarith) (by linarith)]; nlinarith [Ť (z - ἰ)]
    have Ἵ := ē Ἰ (by linarith : 0 ≤ 2 * (M - (f ἰ).re + ε))
    simp only [g, add_sub_cancel] at ἳ
    linarith [show 2 * (M - (f ἰ).re + ε) * (‖z - ἰ‖ / (R - ‖z - ἰ‖)) = 2 * (M - (f ἰ).re + ε) * ‖z - ἰ‖ / (R - ‖z - ἰ‖) by ring,
      show 2 * (M - (f ἰ).re + ε) * (r / (R - r)) = (2 * r / (R - r)) * (M - (f ἰ).re + ε) by ring]
  refine le_of_forall_pos_le_add λ δ ὁ ↦ ?_
  have Ἶ : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith [Ť (z - ἰ)]) (by linarith)
  have Ἷ := ἷ (δ / (2 * r / (R - r) + 1)) (by positivity)
  have ὀ : (2 * r / (R - r)) * (δ / (2 * r / (R - r) + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f ἰ).re + δ / (2 * r / (R - r) + 1)) =
      (2 * r / (R - r)) * (M - (f ἰ).re) + (2 * r / (R - r)) * (δ / (2 * r / (R - r) + 1)) by ring]
lemma ό {f : ℂ → ℂ} {ἰ : ℂ} {M R : ℝ}
    (ἳ : 0 < R) (ἴ : Ĭ f (ball ἰ R))
    (Ô : ∀ w ∈ ball ἰ R, (f w).re ≤ M) :
    ‖deriv f ἰ‖ ≤ (2 / R) * (M - (f ἰ).re) := by
  have ἵ := (ἴ.differentiableAt (ball_mem_nhds ἰ ἳ)).hasDerivAt
  have ἶ : Tendsto (λ w : ℂ ↦ (f (ἰ + w) - f ἰ) / w) (𝓝[≠] 0) (𝓝 (deriv f ἰ)) :=
    ἵ.tendsto_slope_zero.congr' (Ģ λ _ ↦ by simp [div_eq_inv_mul])
  have ἷ : Tendsto (λ t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ἲ; exact ĭ (ne_of_gt ἲ))
  have ἱ : ContinuousAt (λ t : ℝ ↦ (2 / (R - t)) * (M - (f ἰ).re)) 0 :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simpa using ἳ.ne')).mul continuousAt_const
  refine le_of_tendsto_of_tendsto (ἶ.comp ἷ).norm (by simpa using ἱ.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT ἳ] with t ἲ
  have Ἰ := è ἳ ἲ.2 ἴ Ô (z := ἰ + (t : ℂ)) (r := t) (by simp [ħ ἲ.1.le])
  dsimp only [Function.comp_apply]
  rw [Ÿ, Ů, ħ ἲ.1.le, div_le_iff₀ ἲ.1]
  linarith [show (2 / (R - t)) * (M - (f ἰ).re) * t = (2 * t / (R - t)) * (M - (f ἰ).re) by ring]
lemma ϝ {f : ℂ → ℂ} {ἰ z : ℂ} {M R r : ℝ}
    (Ἰ : 0 < R) (Ἳ : r < R) (ἶ : Ĭ f (closedBall ἰ R))
    (Ô : ∀ ζ ∈ closedBall ἰ R, (f ζ).re ≤ M) (Ἴ : ‖z - ἰ‖ ≤ r) :
    ‖deriv f z‖ ≤ (8 * R / (R - r) ^ 2) * (M - (f ἰ).re) := by
  have ἱ : ∀ w : ℂ, ‖w - ἰ‖ ≤ ‖w - z‖ + ‖z - ἰ‖ := λ w ↦ by
    have := norm_add_le (w - z) (z - ἰ); rwa [show (w - z) + (z - ἰ) = w - ἰ by ring] at this
  have ἲ : closedBall z ((R - r) / 2) ⊆ ball ἰ R := λ w ἵ ↦ by
    rw [Ŷ, ś]; rw [Ň, ś] at ἵ; linarith [ἱ w]
  have Ἱ : 0 ≤ M - (f ἰ).re := ŉ (Ô ἰ (ĩ Ἰ.le))
  have ἳ : ∀ w ∈ sphere z ((R - r) / 2), ‖f w - f ἰ‖ ≤ (4 * R / (R - r)) * (M - (f ἰ).re) := λ w ἵ ↦ by
    rw [mem_sphere, ś] at ἵ
    have ἴ := è Ἰ (by linarith : (R + r) / 2 < R)
      (ἶ.mono ę) (λ u Ἲ ↦ Ô u (ę Ἲ)) (show ‖w - ἰ‖ ≤ (R + r) / 2 by linarith [ἱ w])
    exact ἴ.trans (đ (by rw [show R - (R + r) / 2 = (R - r) / 2 by ring, Ł (by linarith) (by linarith)]; nlinarith) Ἱ)
  have ἷ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < (R - r) / 2)
    ⟨(ἶ.sub_const _).mono (ę.trans (ἲ.trans ę)),
     (ἶ.sub_const _).continuousOn.mono (closure_ball_subset_closedBall.trans (ἲ.trans ę))⟩ ἳ
  rw [deriv_sub_const] at ἷ
  refine ἷ.trans_eq ?_; field_simp [(by linarith : R - r ≠ 0)]; ring
def À (ἰ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ))
lemma Õ {ἰ ρ z : ℂ} {R : ℝ} (ἳ : 0 < R) (ἴ : ‖ρ - ἰ‖ < R) (ἵ : ‖z - ἰ‖ ≤ R) :
    (R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ) ≠ 0 := λ ἲ ↦ by
  have ἱ := ſ norm (sub_eq_zero.mp ἲ)
  rw [norm_pow, Ů, ħ ἳ.le, ŷ, norm_conj] at ἱ
  nlinarith [Ť (ρ - ἰ), Ť (z - ἰ)]
lemma ú {ἰ ρ z : ℂ} {R : ℝ} (ἶ : 0 < R) (ἷ : ‖ρ - ἰ‖ < R) (ἱ : z ∈ sphere ἰ R) :
    ‖À ἰ R ρ z‖ = 1 := by
  rw [mem_sphere, ś] at ἱ
  rw [À, Ÿ, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (Õ ἶ ἷ ἱ.le))]
  have ἲ : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ)‖ ^ 2 := by
    rw [← İ, ← İ]
    set a := ρ - ἰ; set w := z - ἰ
    have ἳ : Ŋ w = R ^ 2 := by rw [İ, ἱ]
    have ἴ : Ŋ (w - a) = Ŋ w - 2 * (w * ŋ a).re + Ŋ a := by
      rw [normSq_sub]; ring
    have Ô : ((R : ℂ) ^ 2 * ŋ (ŋ a * w)).re = R ^ 2 * (w * ŋ a).re := by
      rw [map_mul, conj_conj, show ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) by push_cast; rfl, Ō]
      have := conj_re (a * ŋ w); rw [map_mul, conj_conj, mul_comm] at this; rw [← this]
    have ἵ : Ŋ ((R : ℂ) ^ 2 - ŋ a * w) = R ^ 4 - 2 * R ^ 2 * (w * ŋ a).re + Ŋ a * Ŋ w := by
      rw [normSq_sub, map_pow, normSq_ofReal, map_mul, normSq_conj, Ô]; ring
    rw [show z - ρ = w - a by simp [a, w], map_mul, normSq_ofReal, ἴ, ἵ, ἳ]; ring
  nlinarith [Ť ((R : ℂ) * (z - ρ)), Ť ((R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ))]
lemma Ü {ἰ ρ : ℂ} {R : ℝ} (ἱ : 0 < R) :
    À ἰ R ρ ἰ = -(ρ - ἰ) / (R : ℂ) := by
  unfold À; simp only [sub_self, Ź, ż]; field_simp [ĭ ἱ.ne']; ring
lemma ð {ἰ ρ : ℂ} {R : ℝ} (ἱ : 0 < R) :
    ‖À ἰ R ρ ἰ‖ = ‖ρ - ἰ‖ / R := by
  rw [Ü ἱ, Ÿ, norm_neg, Ů, ħ ἱ.le]
lemma Ñ {ἰ ρ : ℂ} {R : ℝ} (ἲ : 0 < R) :
    HasDerivAt (À ἰ R ρ) (1 / (R : ℂ) - (ρ - ἰ) * ŋ (ρ - ἰ) / (R : ℂ) ^ 3) ἰ := by
  have ἱ := ĭ ἲ.ne'
  refine (((((hasDerivAt_id' ἰ).sub_const ρ).const_mul (R : ℂ)).div
    ((hasDerivAt_const ἰ ((R : ℂ) ^ 2)).fun_sub (((hasDerivAt_id' ἰ).sub_const ἰ).const_mul (ŋ (ρ - ἰ))))
    (by simp [pow_ne_zero 2 ἱ]))).congr_deriv ?_
  simp only [sub_self, Ź, ż, zero_sub, ἄ]; field_simp [ἱ]; ring
lemma Þ {ἰ ρ : ℂ} {R : ℝ} (ἳ : 0 < R) (ἱ : ρ ≠ ἰ) :
    (deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ).re =
      (ἰ - ρ).re * (1 / ‖ἰ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  have ἲ : deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ =
      1 / (ἰ - ρ) - ŋ (ἰ - ρ) / (R : ℂ) ^ 2 := by
    rw [(Ñ ἳ).deriv, Ü ἳ,
      show ŋ (ρ - ἰ) = -ŋ (ἰ - ρ) by rw [← map_neg]; congr 1; ring]
    field_simp [ĭ ἳ.ne', Ń ἱ.symm, Ń ἱ]; ring
  rw [ἲ, ἆ, ἁ, Ἂ, İ,
    show ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re, conj_re]; ring
lemma ϖ {g : ℂ → ℂ} {ἰ : ℂ} {R r M₀ : ℝ}
    (὘ : 0 < r) (ἷ : r < R) (὜ : Ľ g (closedBall ἰ R))
    (ὐ : g ἰ ≠ 0) (Ὑ : ∀ z ∈ sphere ἰ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ closedBall ἰ r ∧ ρ ≠ ἰ ∧ g ρ = 0) ∧
      (∀ ρ ∈ closedBall ἰ r, g ρ = 0 → ρ ∈ L) ∧
      Ľ h (closedBall ἰ R) ∧
      (∀ z ∈ closedBall ἰ r, h z ≠ 0) ∧
      (∀ z ∈ closedBall ἰ R, g z = h z * (L.map (λ ρ ↦ À ἰ R ρ z)).prod) ∧
      (∀ z ∈ closedBall ἰ R, ‖h z‖ ≤ M₀) := by
  have Ἲ := lt_trans ὘ ἷ
  set q : ℝ := R / r
  obtain ⟨N, ὕ⟩ : ∃ N : ℕ, M₀ < ‖g ἰ‖ * q ^ N := by
    obtain ⟨N, ὕ⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ὘).mpr ἷ)).eventually
      (eventually_gt_atTop (M₀ / ‖g ἰ‖))).exists
    exact ⟨N, by have := (div_lt_iff₀ (ĺ ὐ)).mp ὕ; linarith⟩
  have ἵ : ∀ {f : ℂ → ℂ}, Ľ f (closedBall ἰ R) →
      (∀ z ∈ sphere ἰ R, ‖f z‖ ≤ M₀) → ∀ z ∈ closedBall ἰ R, ‖f z‖ ≤ M₀ := λ Ἰ Ἴ z ὂ =>
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨(Ἰ.mono ę).differentiableOn, by rw [closure_ball ἰ Ἲ.ne']; exact Ἰ.continuousOn⟩
      (λ w ὑ ↦ Ἴ w (by
        rw [mem_sphere]
        have ὄ : w ∈ closedBall ἰ R := by rw [← closure_ball ἰ Ἲ.ne']; exact ὑ.1
        have Ὓ : w ∉ ball ἰ R := by rw [← interior_eq_iff_isOpen.mpr isOpen_ball]; exact ὑ.2
        exact le_antisymm (Ň.mp ὄ) (ų (Ŷ.not.mp Ὓ))))
      (by rwa [closure_ball ἰ Ἲ.ne'])
  have ὅ : ∀ (n : ℕ) (f : ℂ → ℂ), Ľ f (closedBall ἰ R) → f ἰ ≠ 0 →
      (∀ z ∈ sphere ἰ R, ‖f z‖ ≤ M₀) → M₀ < ‖f ἰ‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ closedBall ἰ r ∧ ρ ≠ ἰ) ∧
        Ľ h (closedBall ἰ R) ∧
        (∀ z ∈ closedBall ἰ r, h z ≠ 0) ∧
        (∀ z ∈ closedBall ἰ R, f z = h z * (L.map (λ ρ ↦ À ἰ R ρ z)).prod) ∧
        (∀ z ∈ closedBall ἰ R, ‖h z‖ ≤ M₀) := by
    intro n; induction n with
    | zero => intro f Ἰ _ Ἴ ὀ; simp only [pow_zero, ἄ] at ὀ; linarith [ἵ Ἰ Ἴ ἰ (ĩ Ἲ.le)]
    | succ k ih =>
      intro f Ἰ ὎ Ἴ ὀ
      by_cases ὆ : ∀ z ∈ closedBall ἰ r, f z ≠ 0
      · exact ⟨[], f, by simp, Ἰ, ὆, λ _ _ ↦ by simp, ἵ Ἰ Ἴ⟩
      · push Not at ὆; obtain ⟨ρ, ἱ, ἲ⟩ := ὆
        have ὇ : ρ ≠ ἰ := λ h ↦ ὎ (h ▸ ἲ)
        have ἶ : ‖ρ - ἰ‖ ≤ r := by simpa [Ň, ś] using ἱ
        have Ἵ : ‖ρ - ἰ‖ < R := lt_of_le_of_lt ἶ ἷ
        set Ἶ : ℂ → ℂ := λ z ↦ (((R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ)) / (R : ℂ)) * dslope f ρ z
        have ὃ : Ľ Ἶ (closedBall ἰ R) := by
          have ὚ := isOpen_analyticAt ℂ f
          have Ὀ := ((Complex.differentiableOn_dslope (὚.mem_nhds (Ἰ ρ (Č ἷ.le ἱ)))).mpr
            (λ _ ὂ ↦ ὂ.differentiableAt.differentiableWithinAt)).analyticOnNhd ὚ |>.mono Ἰ
          exact (((analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
            analyticOnNhd_const λ _ _ ↦ ĭ Ἲ.ne').mul Ὀ)
        have Ἳ : ∀ z ∈ closedBall ἰ R, f z = Ἶ z * À ἰ R ρ z := λ z ὂ ↦ by
          have Ὀ : (z - ρ) * dslope f ρ z = f z := by simpa [ἲ] using sub_smul_dslope f ρ z
          have Ἷ := Õ Ἲ Ἵ (by simpa [Ň, ś] using ὂ)
          have Ὂ := ĭ Ἲ.ne'
          dsimp only [Ἶ, À]; rw [← Ὀ]; field_simp [Ὂ, Ἷ]
        have Ὃ : Ἶ ἰ ≠ 0 := λ ὔ ↦ ὎ (by rw [Ἳ ἰ (ĩ Ἲ.le), ὔ, ź])
        have Ὄ : ∀ z ∈ sphere ἰ R, ‖Ἶ z‖ ≤ M₀ := λ z ὂ ↦ by
          have ὄ := ſ norm (Ἳ z (sphere_subset_closedBall ὂ))
          rw [ŷ, ú Ἲ Ἵ ὂ, ἄ] at ὄ; exact ὄ ▸ Ἴ z ὂ
        have Ὅ : M₀ < ‖Ἶ ἰ‖ * q ^ k := by
          have ὄ := ſ norm (Ἳ ἰ (ĩ Ἲ.le))
          rw [ŷ, ð Ἲ] at ὄ
          have ὓ : ‖f ἰ‖ * q ≤ ‖Ἶ ἰ‖ := by
            rw [ὄ, show q = R / r by rfl, mul_div_assoc', div_le_iff₀ ὘, show ‖Ἶ ἰ‖ * (‖ρ - ἰ‖ / R) * R = ‖Ἶ ἰ‖ * ‖ρ - ἰ‖ by field_simp [Ἲ.ne']]
            exact ē ἶ (Ť _)
          calc M₀ < ‖f ἰ‖ * q ^ (k + 1) := ὀ
            _ = (‖f ἰ‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖Ἶ ἰ‖ * q ^ k := đ ὓ (by positivity)
        obtain ⟨L₁, h, ὖ, Ἱ, ἴ, ἳ, ὁ⟩ := ih Ἶ ὃ Ὃ Ὄ Ὅ
        exact ⟨ρ :: L₁, h, λ w ὑ ↦ (List.mem_cons.mp ὑ).elim (λ e ↦ e ▸ ⟨ἱ, ὇⟩) (ὖ w),
          Ἱ, ἴ, λ z ὂ ↦ by rw [Ἳ z ὂ, ἳ z ὂ, Ő, List.prod_cons]; ring, ὁ⟩
  obtain ⟨L, h, Ὁ, Ἱ, ἴ, ἳ, ὁ⟩ := ὅ N g ὜ ὐ Ὑ ὕ
  refine ⟨L, h, λ ρ ὒ ↦ ⟨(Ὁ ρ ὒ).1, (Ὁ ρ ὒ).2, ?_⟩, λ ρ ἱ ἲ ↦ ?_, Ἱ, ἴ, ἳ, ὁ⟩
  · rw [ἳ ρ (Č ἷ.le (Ὁ ρ ὒ).1),
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ, ὒ, by simp [À]⟩), Ź]
  · have ὔ := (mul_eq_zero.mp (ἲ ▸ ἳ ρ (Č ἷ.le ἱ)).symm).resolve_left (ἴ ρ ἱ)
    obtain ⟨w, ὏, ὗ⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp ὔ)
    have Ἷ := Õ Ἲ ((by simpa [Ň, ś] using (Ὁ w ὏).1 : ‖w - ἰ‖ ≤ r).trans_lt ἷ)
      (by simpa [Ň, ś] using Č ἷ.le ἱ)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp ὗ).resolve_right Ἷ)).resolve_left (ĭ Ἲ.ne'))) ▸ ὏
lemma í {h : ℂ → ℂ} {ἰ : ℂ} {r : ℝ} (Ἰ : 0 < r)
    (ἷ : Ĭ h (ball ἰ r)) (ἲ : ∀ z ∈ ball ἰ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L ἰ = 0 ∧
      (∀ z ∈ ball ἰ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ ball ἰ r, cexp (L z) = h z / h ἰ) := by
  obtain ⟨F, Ἲ⟩ := ((ἷ.deriv isOpen_ball).div ἷ ἲ).isExactOn_ball
  set L : ℂ → ℂ := λ w ↦ F w - F ἰ
  have ἳ : ∀ z ∈ ball ἰ r, HasDerivAt L (deriv h z / h z) z := λ z ἶ ↦ (Ἲ z ἶ).sub_const _
  refine ⟨L, sub_self _, ἳ, λ z ἶ ↦ ?_⟩
  have ἴ : ∀ w ∈ ball ἰ r, HasDerivAt (λ x ↦ h x * cexp (-L x)) 0 w := λ w ἱ ↦ by
    refine ((ἷ.differentiableAt (isOpen_ball.mem_nhds ἱ)).hasDerivAt.mul (ἳ w ἱ).neg.cexp).congr_deriv ?_
    field_simp [ἲ w ἱ]; ring
  have ἵ := (convex_ball ἰ r).is_const_of_fderivWithin_eq_zero
    (λ w ἱ ↦ ((ἴ w ἱ).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
    (λ w ἱ ↦ by rw [fderivWithin_of_isOpen isOpen_ball ἱ, ((ἴ w ἱ).hasFDerivAt.restrictScalars ℝ).fderiv]; simp)
    ἶ (mem_ball_self Ἰ)
  simp only [L, sub_self, neg_zero, Ķ, ἄ] at ἵ
  have Ἱ : h z = h ἰ * cexp (L z) := by
    rw [← ἵ, Ŵ, ← ľ, neg_add_cancel, Ķ, ἄ]
  rw [Ἱ, mul_div_cancel_left₀ _ (ἲ ἰ (mem_ball_self Ἰ))]
lemma ϗ {ἱ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (ἴ : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) ἱ) (ἲ : ∀ ρ ∈ L, F ρ ἱ ≠ 0) :
    HasDerivAt (λ z ↦ (L.map (λ ρ ↦ F ρ z)).prod)
      ((L.map (λ ρ ↦ F ρ ἱ)).prod * (L.map (λ ρ ↦ F' ρ / F ρ ἱ)).sum) ἱ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ἰ : (λ z ↦ ((a :: t).map (λ ρ ↦ F ρ z)).prod) = λ z ↦ F a z * (t.map (λ ρ ↦ F ρ z)).prod := by funext z; simp
    rw [ἰ]
    refine ((ἴ a (į ..)).fun_mul (ih (λ ρ ἳ ↦ ἴ ρ (Ĥ a ἳ))
      (λ ρ ἳ ↦ ἲ ρ (Ĥ a ἳ)))).congr_deriv ?_
    simp only [Ő, List.prod_cons, ő]; field_simp [ἲ a (į ..)]
lemma û {g : ℂ → ℂ} {ἰ : ℂ} {R r M : ℝ}
    (Ὃ : 0 < r) (Ἱ : r < R) (ὤ : 1 ≤ M)
    (ὣ : Ľ g (closedBall ἰ R)) (὘ : g ἰ ≠ 0)
    (Ὑ : ∀ z ∈ closedBall ἰ R, ‖g z‖ ≤ M * ‖g ἰ‖)
    (ὃ : ∀ ρ ∈ closedBall ἰ r, g ρ = 0 → ρ.re ≤ ἰ.re)
    {S : List ℂ} (὚ : S.Nodup) (Ὕ : ∀ ρ ∈ S, ρ ∈ closedBall ἰ r ∧ g ρ = 0) :
    (-deriv g ἰ / g ἰ).re ≤ (2 / r) * Real.log M -
      (S.map (λ ρ ↦ (1 / (ἰ - ρ)).re - (ἰ - ρ).re / R ^ 2)).sum := by
  have Ἲ := lt_trans Ὃ Ἱ
  obtain ⟨L, h, ὕ, ὂ, Ἷ, ἳ, ἴ, ὒ⟩ :=
    ϖ Ὃ Ἱ ὣ ὘ (λ z ἷ ↦ Ὑ z (sphere_subset_closedBall ἷ))
  have ὀ : ‖(L.map (λ ρ ↦ À ἰ R ρ ἰ)).prod‖ ≤ 1 := by
    have Ὄ : ∀ l : List ℂ, (∀ ρ ∈ l, ‖ρ - ἰ‖ ≤ R) → ‖(l.map (λ ρ ↦ À ἰ R ρ ἰ)).prod‖ ≤ 1 := λ l ↦ by
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro ὜; simp only [Ő, List.prod_cons, ŷ]
        have ὞ : ‖À ἰ R a ἰ‖ ≤ 1 := by rw [ð Ἲ, div_le_one Ἲ]; exact ὜ a (į ..)
        exact (Ū ὞ (ih λ ρ ἱ ↦ ὜ ρ (Ĥ a ἱ)) (Ť _) zero_le_one).trans_eq (ἃ 1)
    exact Ὄ L λ ρ ἱ ↦ (by simpa [Ň, ś] using (ὕ ρ ἱ).1 : ‖ρ - ἰ‖ ≤ r).trans Ἱ.le
  have ὁ : ‖g ἰ‖ ≤ ‖h ἰ‖ := by
    have ὔ := ſ norm (ἴ ἰ (ĩ Ἲ.le)); rw [ŷ] at ὔ
    exact ὔ.le.trans (Ę (Ť _) ὀ)
  have ἲ := ἳ ἰ (ĩ Ὃ.le)
  obtain ⟨Log, Ὁ, ἵ, Ἰ⟩ := í Ὃ
    (Ἷ.mono (ę.trans (Č Ἱ.le))).differentiableOn
    (λ z ἷ ↦ ἳ z (ę ἷ))
  have ὖ : ‖deriv h ἰ / h ἰ‖ ≤ (2 / r) * Real.log M := by
    have ὔ := ό Ὃ (λ z ἷ ↦ (ἵ z ἷ).differentiableAt.differentiableWithinAt)
      (λ z ἷ ↦ by
        have Ὗ : rexp (Log z).re = ‖h z / h ἰ‖ := by rw [← norm_exp, Ἰ z ἷ]
        rw [← Ŗ (Log z).re, Ὗ]
        exact ŀ (by rw [Ÿ]; exact ἂ (ĺ (ἳ z (ę ἷ))) (ĺ ἲ))
          (by rw [Ÿ, div_le_iff₀ (ĺ ἲ)]
              exact (ὒ z (Č Ἱ.le (ę ἷ))).trans (ē ὁ (by linarith))))
    rwa [(ἵ ἰ (mem_ball_self Ὃ)).deriv, Ὁ, ἀ, ż] at ὔ
  have Ἳ : ∀ ρ ∈ L, À ἰ R ρ ἰ ≠ 0 := λ ρ ἱ ↦ by
    rw [Ü Ἲ]
    exact div_ne_zero (neg_ne_zero.mpr (Ń (ὕ ρ ἱ).2.1)) (ĭ Ἲ.ne')
  have Ὅ := ϗ (L := L)
    (F := λ ρ z ↦ À ἰ R ρ z) (F' := λ ρ ↦ deriv (À ἰ R ρ) ἰ)
    (λ ρ _ ↦ (Ñ Ἲ).congr_deriv (Ñ Ἲ).deriv.symm) Ἳ
  have ἶ : g =ᶠ[𝓝 ἰ] λ z ↦ h z * (L.map (λ ρ ↦ À ἰ R ρ z)).prod := by
    filter_upwards [closedBall_mem_nhds ἰ Ἲ] with z ἷ; exact ἴ z ἷ
  have ὅ : (L.map (λ ρ ↦ À ἰ R ρ ἰ)).prod ≠ 0 :=
    List.prod_ne_zero λ Ὂ ↦ by obtain ⟨ρ, ἱ, ὡ⟩ := List.mem_map.mp Ὂ; exact Ἳ ρ ἱ ὡ
  have ὆ : deriv g ἰ / g ἰ = deriv h ἰ / h ἰ + (L.map (λ ρ ↦ deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ)).sum := by
    rw [ἶ.deriv_eq, ((Ἷ ἰ (ĩ Ἲ.le)).differentiableAt.hasDerivAt.fun_mul Ὅ).deriv,
      ἴ ἰ (ĩ Ἲ.le)]
    field_simp [ἲ, ὅ]
  set φ : ℂ → ℝ := λ ρ ↦ (1 / (ἰ - ρ)).re - (ἰ - ρ).re / R ^ 2
  have Ἴ : ∀ ρ ∈ L, (deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ).re = φ ρ := λ ρ ἱ ↦ by
    rw [Þ Ἲ (ὕ ρ ἱ).2.1]
    have ὎ : (1 / (ἰ - ρ)).re = (ἰ - ρ).re / ‖ἰ - ρ‖ ^ 2 := by rw [ἁ, Ἂ, İ]
    dsimp only [φ]; rw [὎]; ring
  have Ἵ : ((L.map (λ ρ ↦ deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ)).sum).re = (L.map φ).sum := by
    have Ὂ : ((L.map (λ ρ ↦ deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ)).sum).re =
        (L.map (λ ρ ↦ (deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ).re)).sum := by
      simpa [List.map_map, Function.comp_def] using map_list_sum reAddGroupHom (L.map (λ ρ ↦ deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ))
    rw [Ὂ]; congr 1; exact List.map_congr_left λ ρ ἱ ↦ Ἴ ρ ἱ
  have ὇ : ∀ ρ ∈ L, 0 ≤ φ ρ := λ ρ ἱ ↦ by
    obtain ⟨Ὂ, ὓ, ἷ⟩ := ὕ ρ ἱ
    rw [← Ἴ ρ ἱ, Þ Ἲ ὓ]
    have ὄ : 0 < ‖ἰ - ρ‖ := ĺ (Ń ὓ.symm)
    have ὗ : ‖ἰ - ρ‖ < R := by rw [norm_sub_rev]; exact (by simpa [Ň, ś] using Ὂ : ‖ρ - ἰ‖ ≤ r).trans_lt Ἱ
    exact mul_nonneg (by simp [ὃ ρ Ὂ ἷ]) (ŉ (by rw [ἁ, ἁ]; exact inv_anti₀ (sq_pos_of_pos ὄ) (Ĺ ὄ.le ὗ.le 2)))
  have ὏ : ∀ {A B : List ℂ}, A.Nodup → (∀ ρ ∈ A, ρ ∈ B) → (∀ ρ ∈ B, 0 ≤ φ ρ) → (A.map φ).sum ≤ (B.map φ).sum := by
    intro A; induction A with
    | nil => intro B _ _ Ὀ; exact List.sum_nonneg λ x ὢ => by obtain ⟨ρ, ἱ, rfl⟩ := List.mem_map.mp ὢ; exact Ὀ ρ ἱ
    | cons a t ih =>
      intro B ὐ ὑ Ὀ
      have Ἶ := List.nodup_cons.mp ὐ
      have Ὓ := ((List.perm_cons_erase (ὑ a (į ..))).map φ).sum_eq
      simp only [Ő, ő] at Ὓ ⊢
      rw [Ὓ]; linarith [ih Ἶ.2 (λ ρ ἱ ↦ (List.mem_erase_of_ne (λ e ↦ by subst e; exact Ἶ.1 ἱ)).mpr (ὑ ρ (Ĥ a ἱ)))
        (λ ρ ἱ ↦ Ὀ ρ (List.mem_of_mem_erase ἱ))]
  have ὠ := ὏ ὚ (λ ρ ἱ ↦ ὂ ρ (Ὕ ρ ἱ).1 (Ὕ ρ ἱ).2) ὇
  rw [show -deriv g ἰ / g ἰ = -(deriv g ἰ / g ἰ) by ring, ὆, neg_add, ἇ, neg_re, neg_re, Ἵ]
  linarith [(ŵ (Ņ (deriv h ἰ / h ἰ))).1]
end M
end
end FgkmtInput1211
