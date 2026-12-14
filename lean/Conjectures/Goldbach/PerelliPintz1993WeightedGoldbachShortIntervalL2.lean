import Mathlib
import Main
import Conjectures.Goldbach.PerelliPintz1993ShortIntervalMinorArcL2
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsPrep
import Conjectures.Goldbach.PerelliPintz1993WeightedGoldbachShortIntervalL2.MajorModel
import Conjectures.Goldbach.PerelliPintz1993WeightedGoldbachShortIntervalL2.Arithmetic

namespace PerelliPintzMajor

open Filter Real
open KcOmegaVeryShortAsymptotic.Basic
open KcOmegaVeryShortAsymptotic.MajorArcs
open scoped BigOperators

noncomputable section

lemma norm_coefficient_le_one {q : ℕ} (hq : 1 ≤ q) :
    ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have hμ : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hφ : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  exact div_le_one_of_le₀ (hμ.trans hφ) (by linarith)

private theorem prefix_bound
    (C : ℝ) (hC : 0 < C)
    (hGRH : ∀ (q t : ℕ) (a : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q → 2 ≤ t →
      ‖(∑ n ∈ Finset.Icc 1 t, (ArithmeticFunction.vonMangoldt n : ℂ) *
          ee ((a : ℝ) * (n : ℝ) / (q : ℝ))) -
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * (t : ℂ)‖ ≤
      C * (q : ℝ) * Real.sqrt (t : ℝ) * Real.log (2 * (q : ℝ) * (t : ℝ) + 2) ^ 2)
    {N q a t : ℕ} (hN : 4 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N) (ha : Nat.Coprime a q)
    (htN : t ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 t,
      ((ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a : ℝ) * (n : ℝ) / (q : ℝ)) -
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ))‖ ≤
      9 * (C + 1) * (q : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
  classical
  let c : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlN : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < N)]
    linarith [Real.exp_one_lt_d9]
  have hsN : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N by linarith)
  by_cases ht2 : 2 ≤ t
  · have hsum : ∑ n ∈ Finset.Icc 1 t, c = c * (t : ℂ) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      rw [show t + 1 - 1 = t by omega, mul_comm]
    change ‖∑ n ∈ Finset.Icc 1 t,
      ((ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a : ℝ) * (n : ℝ) / (q : ℝ)) - c)‖ ≤ _
    rw [Finset.sum_sub_distrib, hsum]
    have hap := hGRH q t (a : ℤ) hq (by simpa using ha) ht2
    push_cast at hap
    refine hap.trans ?_
    have hq' : (q : ℝ) ≤ N := by exact_mod_cast hqN
    have ht' : (t : ℝ) ≤ N := by exact_mod_cast htN
    have ht₂ : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    have hlog : Real.log (2 * (q : ℝ) * (t : ℝ) + 2) ≤ 3 * Real.log (N : ℝ) := by
      rw [← show Real.log ((N : ℝ) ^ (3 : ℕ)) = 3 * Real.log (N : ℝ) by rw [Real.log_pow]; norm_num]
      apply Real.log_le_log (by positivity)
      have hprod : (q : ℝ) * (t : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
        mul_le_mul hq' ht' (by positivity) (by positivity)
      have hlarge := mul_nonneg (show 0 ≤ (N : ℝ) - 3 by linarith) (sq_nonneg (N : ℝ))
      nlinarith
    have hlog0 : 0 ≤ Real.log (2 * (q : ℝ) * (t : ℝ) + 2) := by
      apply Real.log_nonneg
      have hnonneg : 0 ≤ 2 * (q : ℝ) * (t : ℝ) := by positivity
      linarith
    have hsq := pow_le_pow_left₀ hlog0 hlog 2
    calc
      _ ≤ ((C + 1) * (q : ℝ) * Real.sqrt (N : ℝ)) * (3 * Real.log (N : ℝ)) ^ 2 := by
        apply mul_le_mul _ hsq (sq_nonneg _) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (Real.sqrt_le_sqrt ht') (by positivity) (by positivity)
      _ = _ := by ring
  · have hsmall : ‖∑ n ∈ Finset.Icc 1 t,
        ((ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a : ℝ) * (n : ℝ) / (q : ℝ)) - c)‖ ≤ 1 := by
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · simp
      · simpa [c] using norm_coefficient_le_one hq
    refine hsmall.trans ?_
    have h1 : (1 : ℝ) ≤ 9 * (C + 1) := by linarith
    have h2 : (1 : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by nlinarith
    simpa only [one_mul] using mul_le_mul
      (mul_le_mul (mul_le_mul h1 hq1 (by norm_num) (by positivity)) hsN
        (by norm_num) (by positivity)) h2 (by norm_num) (by positivity)

private theorem grh_approx_raw :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q a Q : ℕ), 4 ≤ N → 1 ≤ q → q ≤ Q → Q ≤ N →
      Nat.Coprime a q → ∀ β : ℝ, |β| ≤ (Q : ℝ) / (N : ℝ) →
      ‖PerelliPintzDraft.primeSum N ((a : ℝ) / (q : ℝ) + β) -
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
          (∑ n ∈ Finset.Icc 1 N, ee ((n : ℝ) * β))‖ ≤
        C * (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
  classical
  obtain ⟨C, hC, hGRH⟩ := grh_exp_sum_vonMangoldt_approx LFunction_eq_zero_re
  refine ⟨90 * (C + 1), by positivity, ?_⟩
  intro N q a Q hN hq hqQ hQN ha β hβ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hq.trans hqQ
  let w : ℕ → ℂ := fun n => ee ((n : ℝ) * β)
  let c : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)
  let g : ℕ → ℂ := fun n =>
    (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a : ℝ) * (n : ℝ) / (q : ℝ)) - c
  let E : ℝ := 9 * (C + 1) * (q : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hA := norm_weighted_sum_le_of_partial_bound (A := 1) (B := N)
    le_rfl (by omega) w g hE (fun t ht => prefix_bound C hC hGRH hN hq (hqQ.trans hQN) ha ht)
  have hidentity :
      PerelliPintzDraft.primeSum N ((a : ℝ) / (q : ℝ) + β) -
        c * (∑ n ∈ Finset.Icc 1 N, ee ((n : ℝ) * β)) =
      ∑ n ∈ Finset.Icc 1 N, w n * g n := by
    rw [PerelliPintzWindow.prime_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [w, g]
    rw [show (n : ℝ) * ((a : ℝ) / (q : ℝ) + β) =
      (a : ℝ) * (n : ℝ) / (q : ℝ) + (n : ℝ) * β by ring, ee_add]
    ring
  rw [hidentity]
  have hdiff (n : ℕ) : ‖w n - w (n + 1)‖ ≤ 2 * Real.pi * |β| := by
    dsimp [w]
    have he := norm_ee_sub_le ((n : ℝ) * β) (((n + 1 : ℕ) : ℝ) * β)
    rwa [show (n : ℝ) * β - ((n + 1 : ℕ) : ℝ) * β = -β by push_cast; ring, abs_neg] at he
  have hsum : ∑ n ∈ Finset.Icc 1 (N - 1), ‖w n - w (n + 1)‖ ≤ 2 * Real.pi * (Q : ℝ) := by
    have hcard : ((Finset.Icc 1 (N - 1)).card : ℝ) ≤ N := by
      rw [Nat.card_Icc]
      exact_mod_cast (show N - 1 + 1 - 1 ≤ N by omega)
    have hNβ : (N : ℝ) * |β| ≤ Q := by
      simpa only [mul_comm] using (le_div_iff₀ hNpos).mp hβ
    calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 (N - 1), (2 * Real.pi * |β|) := Finset.sum_le_sum fun n _ => hdiff n
      _ ≤ (N : ℝ) * (2 * Real.pi * |β|) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * Real.pi * ((N : ℝ) * |β|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNβ (by positivity)
  have hw (n : ℕ) : ‖w n‖ = 1 := norm_ee _
  have hv : ‖w N‖ + ‖w 1‖ + ∑ n ∈ Finset.Icc 1 (N - 1), ‖w n - w (n + 1)‖ ≤ 10 * (Q : ℝ) := by
    rw [hw, hw]
    have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
    nlinarith [mul_nonneg (show 0 ≤ 4 - Real.pi by linarith) (Nat.cast_nonneg (α := ℝ) Q)]
  calc
    _ ≤ E * (10 * (Q : ℝ)) := hA.trans (mul_le_mul_of_nonneg_left hv hE)
    _ ≤ _ := by
      dsimp only [E]
      have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
      have hle := mul_le_mul_of_nonneg_right hqQ'
        (show 0 ≤ 90 * (C + 1) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 * (Q : ℝ) by positivity)
      convert hle using 1 <;> ring

theorem grh_approx (B D : ℝ) (_hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ (q a : ℕ), 1 ≤ q → q ≤ Nat.floor (Real.log (N : ℝ) ^ B) →
      Nat.Coprime a q → ∀ β : ℝ,
      |β| ≤ (Nat.floor (Real.log (N : ℝ) ^ B) : ℝ) / (N : ℝ) →
      ‖PerelliPintzDraft.primeSum N ((a : ℝ) / (q : ℝ) + β) -
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
          (∑ n ∈ Finset.Icc 1 N, ee ((n : ℝ) * β))‖ ≤
        (N : ℝ) * Real.log (N : ℝ) ^ (-D) := by
  obtain ⟨C, hC, hraw⟩ := grh_approx_raw
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    PerelliPintzBudget.pp_log_budget B 1 1 (by norm_num) (by norm_num),
    PerelliPintzBudget.pp_log_budget (2 * B + 2 + D) (1 / 2) C⁻¹ (by norm_num) (by positivity)]
    with N hN hsize hbudget
  intro q a hq hqQ ha β hβ
  let L := Real.log (N : ℝ)
  let Q := Nat.floor (L ^ B)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < L := Real.log_pos hN1
  have hQ : (Q : ℝ) ≤ L ^ B := Nat.floor_le (by positivity)
  have hQN : Q ≤ N := by
    rw [Real.rpow_one, one_mul] at hsize
    exact_mod_cast hQ.trans hsize
  refine (hraw N q a Q hN hq hqQ hQN ha β hβ).trans ?_
  have hpower : (L ^ B) ^ 2 * L ^ 2 = L ^ (2 * B + 2) := by
    rw [← Real.rpow_natCast (L ^ B) 2, ← Real.rpow_mul hL.le,
      ← Real.rpow_natCast L 2, ← Real.rpow_add hL]
    congr 1
    push_cast
    ring
  have hscaled := mul_le_mul_of_nonneg_right hbudget
    (show 0 ≤ C * Real.sqrt (N : ℝ) * L ^ (-D) by positivity)
  change L ^ (2 * B + 2 + D) * (C * Real.sqrt (N : ℝ) * L ^ (-D)) ≤ _ at hscaled
  have hleft :
      L ^ (2 * B + 2 + D) * (C * Real.sqrt (N : ℝ) * L ^ (-D)) =
        C * Real.sqrt (N : ℝ) * L ^ (2 * B + 2) := by
    rw [show L ^ (2 * B + 2 + D) * (C * Real.sqrt (N : ℝ) * L ^ (-D)) =
      C * Real.sqrt (N : ℝ) * (L ^ (2 * B + 2 + D) * L ^ (-D)) by ring,
        ← Real.rpow_add hL, show 2 * B + 2 + D + -D = 2 * B + 2 by ring]
  have hright :
      C⁻¹ * (N : ℝ) ^ ((1 : ℝ) / 2) * (C * Real.sqrt (N : ℝ) * L ^ (-D)) =
        (N : ℝ) * L ^ (-D) := by
    rw [← Real.sqrt_eq_rpow, show C⁻¹ * Real.sqrt (N : ℝ) * (C * Real.sqrt (N : ℝ) * L ^ (-D)) =
      (C⁻¹ * C) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * L ^ (-D) by ring,
      inv_mul_cancel₀ hC.ne', one_mul, Real.mul_self_sqrt hN0.le]
  rw [hleft, hright] at hscaled
  calc
    _ ≤ C * (L ^ B) ^ 2 * Real.sqrt (N : ℝ) * L ^ 2 := by
      gcongr
    _ = C * Real.sqrt (N : ℝ) * L ^ (2 * B + 2) := by rw [← hpower]; ring
    _ ≤ _ := hscaled

end

end PerelliPintzMajor

namespace PerelliPintzWeighted

open Filter MeasureTheory
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
open KcOmegaVeryShortAsymptotic.MinorArcs
open PerelliPintzDraft
open scoped Classical

noncomputable section

def trigSum (w : ℕ → ℂ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, w n * ee ((n : ℝ) * θ)

def integrand (N k : ℕ) (θ : ℝ) : ℂ :=
  (primeSum N θ) ^ 2 * ee (-(k : ℝ) * θ)

def window (X H : ℕ) : Finset ℕ :=
  (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k)

def majorIntegral (N Q k : ℕ) : ℂ :=
  ∫ θ in Set.Icc (0 : ℝ) 1 ∩ majorArcs N Q Q, integrand N k θ

def minorIntegral (N Q k : ℕ) : ℂ :=
  ∫ θ in Set.Icc (0 : ℝ) 1 ∩ minorArcs N Q Q, integrand N k θ

private theorem trigSum_periodic (w : ℕ → ℂ) (N : ℕ) :
    Function.Periodic (trigSum w N) 1 := by
  intro θ
  unfold trigSum
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  rw [show (n : ℝ) * (θ + 1) = (n : ℝ) * θ + ((n : ℤ) : ℝ) by push_cast; ring,
    ee_add_int]

private theorem convolution (w : ℕ → ℂ) (N k : ℕ) (hk : k ≤ N) (hw : w 0 = 0) :
    (∫ θ in (0 : ℝ)..1, (trigSum w N θ) ^ 2 * ee (-(k : ℝ) * θ)) =
      ∑ m ∈ Finset.Icc 1 k, w m * w (k - m) := by
  let freq : ℕ → ℕ → ℤ := fun m n => (m : ℤ) + (n : ℤ) - (k : ℤ)
  let F := fun (m n : ℕ) (θ : ℝ) =>
    (w m * w n) * ee ((freq m n : ℝ) * θ)
  have hF (m n : ℕ) : Continuous (F m n) :=
    continuous_const.mul (continuous_ee_mul _)
  have hexpand (θ : ℝ) :
      (trigSum w N θ) ^ 2 * ee (-(k : ℝ) * θ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, F m n θ := by
    unfold trigSum
    simp only [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [F]
    rw [show (freq m n : ℝ) * θ =
      ((m : ℝ) * θ + (n : ℝ) * θ) + -(k : ℝ) * θ by dsimp [freq]; push_cast; ring]
    rw [ee_add, ee_add]
    ring
  simp_rw [hexpand]
  rw [intervalIntegral_finset_sum_helper]
  · have hterm (m n : ℕ) : (∫ θ in (0 : ℝ)..1, F m n θ) =
        if m + n = k then w m * w n else 0 := by
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul, integral_ee_int]
      have hiff : freq m n = 0 ↔ m + n = k := by dsimp [freq]; omega
      by_cases h : m + n = k
      · simp [h, hiff.mpr h]
      · have hf : freq m n ≠ 0 := fun hzero => h (hiff.mp hzero)
        simp [h, hf]
    simp_rw [intervalIntegral_finset_sum_helper _ (F _) (fun n _ =>
      (hF _ n).intervalIntegrable _ _), hterm]
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hk) ?_).symm.trans ?_
    · intro m hm hmk
      apply Finset.sum_eq_zero
      intro n hn
      rw [ite_eq_right]
      have hm₁ := (Finset.mem_Icc.mp hm).1
      have hmk' : ¬ m ≤ k := fun h => hmk (Finset.mem_Icc.mpr ⟨hm₁, h⟩)
      omega
    · apply Finset.sum_congr rfl
      intro m hm
      have hmk := (Finset.mem_Icc.mp hm).2
      simp_rw [show ∀ n : ℕ, m + n = k ↔ n = k - m by intro n; omega]
      simp only [Finset.sum_ite_eq', Finset.mem_Icc]
      by_cases h : m = k
      · subst m
        simp [hw]
      · rw [ite_eq_left]
        omega
  · intro m hm
    exact (continuous_sum_helper _ (F m) (fun n _ => hF m n)).intervalIntegrable _ _

theorem prime_convolution (N k : ℕ) (hk : k ≤ N) :
    (∫ θ in (0 : ℝ)..1, integrand N k θ) =
      ((∑ m ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt m *
        ArithmeticFunction.vonMangoldt (k - m) : ℝ) : ℂ) := by
  simp_rw [integrand, PerelliPintzWindow.prime_eq]
  push_cast
  exact convolution (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) N k hk (by simp)

theorem unit_weight_convolution (N k : ℕ) (hk : k ≤ N) :
    (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (∑ n ∈ Finset.Icc 1 N, ee ((n : ℝ) * θ)) ^ 2 * ee (-(k : ℝ) * θ)) =
      ((k - 1 : ℕ) : ℂ) := by
  let w : ℕ → ℂ := fun n => if n = 0 then 0 else 1
  have hw : w 0 = 0 := by simp [w]
  have hsum (θ : ℝ) : (∑ n ∈ Finset.Icc 1 N, ee ((n : ℝ) * θ)) = trigSum w N θ := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn₀ : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [w, hn₀]
  simp_rw [hsum]
  have hphase : Function.Periodic (fun θ : ℝ => ee (-(k : ℝ) * θ)) 1 := by
    intro θ
    change ee (-(k : ℝ) * (θ + 1)) = ee (-(k : ℝ) * θ)
    rw [show -(k : ℝ) * (θ + 1) =
      -(k : ℝ) * θ + ((-(k : ℤ)) : ℝ) by push_cast; ring]
    exact ee_add_int _ (-(k : ℤ))
  have hper : Function.Periodic (fun θ : ℝ => (trigSum w N θ) ^ 2 * ee (-(k : ℝ) * θ)) 1 := by
    intro θ
    have hp := hphase θ
    dsimp only at hp ⊢
    rw [trigSum_periodic w N θ, hp]
  have hshift := hper.intervalIntegral_add_eq (-1 / 2 : ℝ) 0
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] at hshift
  rw [hshift, convolution w N k hk hw]
  have hfilter : (Finset.Icc 1 k).filter (fun m : ℕ => k - m ≠ 0) =
      Finset.Icc 1 (k - 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  calc
    _ = ∑ m ∈ Finset.Icc 1 k, if k - m ≠ 0 then (1 : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      have hm₀ : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
      by_cases h : k - m = 0 <;> simp [w, hm₀, h]
    _ = _ := by rw [← Finset.sum_filter, hfilter]; simp [Nat.card_Icc]

private theorem convolution_split (N k Q : ℕ) (hk : k ≤ N) :
    ((∑ m ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt m *
        ArithmeticFunction.vonMangoldt (k - m) : ℝ) : ℂ) =
      majorIntegral N Q k + minorIntegral N Q k := by
  rw [← prime_convolution N k hk]
  have hcont : Continuous (integrand N k) :=
    ((PerelliPintzTransfer.cont_sharp N).pow 2).mul (continuous_ee_mul _)
  have hminor : MeasurableSet (Set.Icc (0 : ℝ) 1 ∩ minorArcs N Q Q) :=
    measurableSet_Icc.inter (measurableSet_minorArcs _ _ _)
  have hdisj : Disjoint (Set.Icc (0 : ℝ) 1 ∩ majorArcs N Q Q)
      (Set.Icc 0 1 ∩ minorArcs N Q Q) := by
    exact Set.disjoint_left.mpr fun θ hm hn => hn.2 hm.2
  have hunion : (Set.Icc (0 : ℝ) 1 ∩ majorArcs N Q Q) ∪
      (Set.Icc 0 1 ∩ minorArcs N Q Q) = Set.Icc 0 1 := by
    rw [← Set.inter_union_distrib_left, minorArcs, Set.union_compl_self, Set.inter_univ]
  have hi : IntegrableOn (integrand N k) (Set.Icc (0 : ℝ) 1) volume := hcont.integrableOn_Icc
  unfold majorIntegral minorIntegral
  rw [← setIntegral_union hdisj hminor (hi.mono_set Set.inter_subset_left)
    (hi.mono_set Set.inter_subset_left), hunion,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]

private theorem minor_as_indicator (N Q k : ℕ) :
    minorIntegral N Q k =
      ∫ θ in (0 : ℝ)..1, if θ ∈ minorArcs N Q Q then
        primeSum N θ * primeSum N θ * ee (-(k : ℝ) * θ) else 0 := by
  unfold minorIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let f := fun θ : ℝ => primeSum N θ * primeSum N θ * ee (-(k : ℝ) * θ)
  change _ = ∫ θ in Set.Ioc (0 : ℝ) 1, (minorArcs N Q Q).indicator f θ
  rw [setIntegral_indicator (measurableSet_minorArcs N Q Q),
    setIntegral_congr_set (ae_eq_set_inter Ioc_ae_eq_Icc .rfl)]
  simp only [integrand, f, pow_two]

private theorem floor_mono_rpow (L B B₀ : ℝ) (hL : 1 ≤ L) (hB : B ≤ B₀) :
    Nat.floor (L ^ B) ≤ Nat.floor (L ^ B₀) :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hL hB)

/-- The starting point of the coefficient window is independent of the sum cutoff. -/
theorem minor_window (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ (B c : ℝ) (N₀ : ℕ), 0 < B ∧ 0 < c ∧
      ∀ (N X H : ℕ) (B₀ : ℝ), N₀ ≤ N → 4 ≤ N → 1 ≤ Real.log (N : ℝ) →
        (N : ℝ) ^ (1 / 3 + ε) ≤ H → H ≤ N → B ≤ B₀ →
        let Q := Nat.floor (Real.log (N : ℝ) ^ B₀)
        (∑ k ∈ window X H, ‖minorIntegral N Q k‖ ^ 2) ≤ c * (H : ℝ) * (N : ℝ) ^ 2 *
          Real.log (N : ℝ) ^ (-A) := by
  obtain ⟨B, c, N₀, hB, hc, hloc⟩ :=
    PerelliPintzFinal.local_input LFunction_eq_zero_re (A + 2) ε (by linarith) hε
  refine ⟨B, (Real.pi ^ 2 / 2) * c, N₀, hB, by positivity, ?_⟩
  intro N X H B₀ hN hN₄ hL hlo hhi hBB₀ Q
  have hQ : Nat.floor (Real.log (N : ℝ) ^ B) ≤ Q :=
    floor_mono_rpow _ _ _ hL hBB₀
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hHpos : (0 : ℝ) < H := (Real.rpow_pos_of_pos hNpos _).trans_le hlo
  have hH : 1 ≤ H := by exact_mod_cast hHpos
  have hs : minorArcs N Q Q ⊆
      minorArcs N (Nat.floor (Real.log (N : ℝ) ^ B)) (Nat.floor (Real.log (N : ℝ) ^ B)) := by
    intro θ hθ h
    obtain ⟨q, a, hq, hqQ, ha, hnear⟩ := h
    have hQr : ((Nat.floor (Real.log (N : ℝ) ^ B) : ℕ) : ℝ) ≤ Q := by exact_mod_cast hQ
    exact hθ ⟨q, a, hq, hqQ.trans hQr, ha,
      hnear.trans (div_le_div_of_nonneg_right hQr hNpos.le)⟩
  let V := c * (N : ℝ) * Real.log (N : ℝ) ^ (-(A + 2))
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hwindow (θ : ℝ) :
      (∫ β in (θ - 1 / (4 * (H : ℝ)))..(θ + 1 / (4 * (H : ℝ))),
        if β ∈ minorArcs N Q Q then ‖primeSum N β‖ ^ 2 else 0) ≤ V := by
    refine le_trans ?_ (hloc N H hN hN₄ hlo hhi θ)
    have hab : θ - 1 / (4 * (H : ℝ)) ≤ θ + 1 / (4 * (H : ℝ)) := by
      have : 0 ≤ 1 / (4 * (H : ℝ)) := by positivity
      linarith
    let g := fun β : ℝ => ‖primeSum N β‖ ^ 2
    have hg : Continuous g := (PerelliPintzTransfer.cont_sharp N).norm.pow 2
    change (∫ β in _.._, (minorArcs N Q Q).indicator g β) ≤
      ∫ β in _.._, (minorArcs N _ _).indicator g β
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    apply integral_mono
    · exact ((hg.intervalIntegrable _ _).1).indicator (measurableSet_minorArcs _ _ _)
    · exact ((hg.intervalIntegrable _ _).1).indicator (measurableSet_minorArcs _ _ _)
    · intro β
      by_cases hm : β ∈ minorArcs N Q Q
      · simp [Set.indicator_of_mem hm, Set.indicator_of_mem (hs hm)]
      · rw [Set.indicator_of_notMem hm]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hp := short_interval_parseval (measurableSet_minorArcs N Q Q)
    (minorArcs_periodic N Q Q) (PerelliPintzTransfer.cont_sharp N) (PerelliPintzWindow.prime_per N)
    (PerelliPintzTransfer.cont_sharp N) (PerelliPintzWindow.prime_per N) X H hH hV hwindow
  simp_rw [← minor_as_indicator] at hp
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hlpow : Real.log (N : ℝ) ^ 2 * Real.log (N : ℝ) ^ (-(A + 2)) =
      Real.log (N : ℝ) ^ (-A) := by
    rw [← Real.rpow_natCast (Real.log (N : ℝ)) 2, ← Real.rpow_add hLpos]
    congr 1
    push_cast
    ring
  calc
    _ ≤ ∑ k ∈ Finset.Icc X (X + H), ‖minorIntegral N Q k‖ ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
        exact Finset.mem_Icc.mpr ⟨hk₁.le, hk₂⟩
      · intro k _ _
        exact sq_nonneg _
    _ ≤ _ := hp
    _ ≤ (Real.pi ^ 2 / 2) * (H : ℝ) * V * ((N : ℝ) * Real.log (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (PerelliPintzWindow.unit_energy N) (by positivity)
    _ = _ := by dsimp [V]; rw [← hlpow]; ring

private theorem tendsto_double : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
  tendsto_atTop_mono (fun X => by change X ≤ 2 * X; omega) tendsto_id

private theorem log_ge_one {X : ℕ} (hX : 4 ≤ X) : 1 ≤ Real.log (X : ℝ) := by
  have hX' : (4 : ℝ) ≤ X := by exact_mod_cast hX
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.exp_one_lt_d9]

private theorem log_double_ge {X : ℕ} (hX : 4 ≤ X) :
    Real.log (X : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ) := by
  exact Real.log_le_log (by exact_mod_cast (show 0 < X by omega))
    (by exact_mod_cast (show X ≤ 2 * X by omega))

private theorem interval_length_double (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      ((2 * X : ℕ) : ℝ) ^ (1 / 3 + ε / 2) ≤ (X : ℝ) ^ (1 / 3 + ε) := by
  have ht := (tendsto_rpow_atTop (show 0 < ε / 2 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop ((2 : ℝ) ^ (1 / 3 + ε / 2)),
    eventually_ge_atTop (1 : ℕ)] with X h hp
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  push_cast
  calc
    _ = (2 : ℝ) ^ (1 / 3 + ε / 2) * (X : ℝ) ^ (1 / 3 + ε / 2) :=
      Real.mul_rpow (by norm_num) hx.le
    _ ≤ (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (1 / 3 + ε / 2) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

private theorem scale_double (A : ℝ) (hA : 0 < A) (X H : ℕ) (hX : 4 ≤ X) :
    (H : ℝ) * (((2 * X : ℕ) : ℝ) ^ 2) * Real.log ((2 * X : ℕ) : ℝ) ^ (-A) ≤
      4 * weight A X H := by
  have hl := log_ge_one hX
  have hlog := log_double_ge hX
  have hs : Real.log ((2 * X : ℕ) : ℝ) ^ (-A) ≤ Real.log (X : ℝ) ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hlog (by linarith)
  unfold weight
  push_cast at *
  calc
    _ ≤ (H : ℝ) * (2 * (X : ℝ)) ^ 2 * Real.log (X : ℝ) ^ (-A) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

def totalError (σ : ℕ → ℝ) (X H : ℕ) : ℝ :=
  ∑ k ∈ window X H, |(∑ m ∈ Finset.Icc 1 k,
    ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m)) -
      (k : ℝ) * σ k| ^ 2

private theorem split_error (σ : ℕ → ℝ) (X H Q : ℕ) (hH : H ≤ X) :
    totalError σ X H ≤
      2 * (∑ k ∈ window X H, ‖majorIntegral (2 * X) Q k - (k : ℂ) * (σ k : ℂ)‖ ^ 2) +
      2 * (∑ k ∈ window X H, ‖minorIntegral (2 * X) Q k‖ ^ 2) := by
  unfold totalError
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  have hkN : k ≤ 2 * X := by
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2
    omega
  let v := (∑ m ∈ Finset.Icc 1 k,
    ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m))
  have hcast :
      |v - (k : ℝ) * σ k| =
        ‖(majorIntegral (2 * X) Q k - (k : ℂ) * (σ k : ℂ)) + minorIntegral (2 * X) Q k‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rw [show (v : ℂ) = _ from convolution_split (2 * X) k Q hkN]
    congr 1
    ring
  rw [show (∑ m ∈ Finset.Icc 1 k,
    ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m)) = v from rfl,
    hcast]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖majorIntegral (2 * X) Q k - (k : ℂ) * (σ k : ℂ)‖ -
    ‖minorIntegral (2 * X) Q k‖)]

private theorem major_window_of_bounds (A : ℝ) (X H Q : ℕ) (hX : 4 ≤ X) (hH : H ≤ X)
    (σ : ℕ → ℝ) (r : ℕ → ℂ) (u v c₁ c₂ : ℝ)
    (huA : u ^ 2 ≤ 16 * ((2 * X : ℕ) : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A))
    (hvA : (v + 1) ^ 2 ≤ 16 * ((2 * X : ℕ) : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A))
    (hpoint : ∀ k ∈ window X H,
      ‖majorIntegral (2 * X) Q k - ((k - 1 : ℕ) : ℂ) * r k‖ ≤ u + v * ‖r k‖)
    (hr : (∑ k ∈ Finset.Ioc X (X + H), ‖r k‖ ^ 2) ≤ c₁ * (H : ℝ))
    (hσ : (∑ k ∈ window X H, ‖r k - (σ k : ℂ)‖ ^ 2) ≤
      c₂ * (H : ℝ) * Real.log (X : ℝ) ^ (-A)) :
    (∑ k ∈ window X H, ‖majorIntegral (2 * X) Q k - (k : ℂ) * (σ k : ℂ)‖ ^ 2) ≤
      (192 + 192 * c₁ + 12 * c₂) * weight A X H := by
  let N : ℕ := 2 * X
  have hcard : (window X H).card ≤ H := by
    unfold window
    exact (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ioc])
  have hr' : (∑ k ∈ window X H, ‖r k‖ ^ 2) ≤ c₁ * (H : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ => sq_nonneg ‖r k‖)).trans hr
  have hterm (k : ℕ) (hk : k ∈ window X H) :
      ‖majorIntegral N Q k - (k : ℂ) * (σ k : ℂ)‖ ^ 2 ≤
        3 * (u ^ 2 + (v + 1) ^ 2 * ‖r k‖ ^ 2 + (N : ℝ) ^ 2 * ‖r k - (σ k : ℂ)‖ ^ 2) := by
    have hkI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
    have hk₀ : 1 ≤ k := by omega
    have hkN : k ≤ N := by dsimp [N]; omega
    have hdecomp : majorIntegral N Q k - (k : ℂ) * (σ k : ℂ) =
        (majorIntegral N Q k - ((k - 1 : ℕ) : ℂ) * r k) +
          (-r k + (k : ℂ) * (r k - (σ k : ℂ))) := by
      rw [Nat.cast_sub hk₀, Nat.cast_one]
      ring
    have hbound :
        ‖majorIntegral N Q k - (k : ℂ) * (σ k : ℂ)‖ ≤
          u + (v + 1) * ‖r k‖ + (N : ℝ) * ‖r k - (σ k : ℂ)‖ := by
      rw [hdecomp]
      have h₁ := norm_add_le (majorIntegral N Q k - ((k - 1 : ℕ) : ℂ) * r k)
        (-r k + (k : ℂ) * (r k - (σ k : ℂ)))
      have h₂ := norm_add_le (-r k) ((k : ℂ) * (r k - (σ k : ℂ)))
      rw [norm_neg, norm_mul, Complex.norm_natCast] at h₂
      have h₃ := mul_le_mul_of_nonneg_right
        (show (k : ℝ) ≤ N by exact_mod_cast hkN) (norm_nonneg (r k - (σ k : ℂ)))
      linarith only [h₁, h₂, h₃, hpoint k hk]
    refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ?_
    nlinarith only [sq_nonneg (u - (v + 1) * ‖r k‖),
      sq_nonneg (u - (N : ℝ) * ‖r k - (σ k : ℂ)‖),
      sq_nonneg ((v + 1) * ‖r k‖ - (N : ℝ) * ‖r k - (σ k : ℂ)‖)]
  have hU : ((window X H).card : ℝ) * u ^ 2 ≤
      (H : ℝ) * (16 * (N : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A)) :=
    mul_le_mul (by exact_mod_cast hcard) huA (sq_nonneg _) (by positivity)
  have hV : (v + 1) ^ 2 * (∑ k ∈ window X H, ‖r k‖ ^ 2) ≤
      (16 * (N : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A)) * (c₁ * (H : ℝ)) := by
    have hnonneg := (Finset.sum_nonneg (fun k (_ : k ∈ window X H) =>
      sq_nonneg ‖r k‖)).trans hr'
    exact mul_le_mul hvA hr' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hS := mul_le_mul_of_nonneg_left hσ (sq_nonneg (N : ℝ))
  calc
    _ ≤ ∑ k ∈ window X H,
        3 * (u ^ 2 + (v + 1) ^ 2 * ‖r k‖ ^ 2 + (N : ℝ) ^ 2 * ‖r k - (σ k : ℂ)‖ ^ 2) :=
      Finset.sum_le_sum hterm
    _ = 3 * (((window X H).card : ℝ) * u ^ 2 +
        (v + 1) ^ 2 * (∑ k ∈ window X H, ‖r k‖ ^ 2) +
        (N : ℝ) ^ 2 * (∑ k ∈ window X H, ‖r k - (σ k : ℂ)‖ ^ 2)) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * ((H : ℝ) * (16 * (N : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A)) +
        (16 * (N : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A)) * (c₁ * (H : ℝ)) +
        (N : ℝ) ^ 2 * (c₂ * (H : ℝ) * Real.log (X : ℝ) ^ (-A))) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hU hV) hS) (by norm_num)
    _ = _ := by unfold N weight; push_cast; ring

/-- The kernel tail is multiplied by the Ramanujan sum before averaging over the window. -/
private theorem major_analytic (A B₀ : ℝ) (hA : 0 < A) (hB : 0 < B₀) (hBA : A ≤ 2 * B₀) :
    ∀ᶠ X : ℕ in atTop, 4 ≤ X →
      let N := 2 * X
      let Q := Nat.floor (Real.log (N : ℝ) ^ B₀)
      let u := 4 * (N : ℝ) * Real.log (X : ℝ) ^ (-A)
      let v := (N : ℝ) / (Q : ℝ)
      u ^ 2 ≤ 16 * (N : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A) ∧
        (v + 1) ^ 2 ≤ 16 * (N : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A) ∧
        ∀ k : ℕ, k ≤ N →
          ‖majorIntegral N Q k - ((k - 1 : ℕ) : ℂ) * PerelliPintzWeightedMajor.ramSeries Q k‖ ≤
            u + v * ‖PerelliPintzWeightedMajor.ramSeries Q k‖ := by
  let d := 3 * B₀ + A + 1
  have happrox := tendsto_double.eventually (PerelliPintzMajor.grh_approx B₀ d hB)
  have hsize := tendsto_double.eventually
    (PerelliPintzBudget.pp_log_budget (3 * B₀) 1 (1 / 4) (by norm_num) (by norm_num))
  filter_upwards [happrox, hsize] with X hGRH hsize
  intro hX N Q u v
  change Real.log (N : ℝ) ^ (3 * B₀) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (1 : ℝ) at hsize
  let l := Real.log (N : ℝ)
  let L := Real.log (X : ℝ)
  have hN₀ : 0 < N := by dsimp [N]; omega
  have hN : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hL : 1 ≤ L := log_ge_one hX
  have hLl : L ≤ l := log_double_ge hX
  have hl : 1 ≤ l := hL.trans hLl
  have hLpos : 0 < L := by linarith
  have hlpos : 0 < l := by linarith
  have hrp : 1 ≤ l ^ B₀ := Real.one_le_rpow hl hB.le
  have hQ₀ : 1 ≤ Q := Nat.le_floor (by simpa using hrp)
  have hQ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ₀
  have hQpos : (0 : ℝ) < Q := by linarith
  have hfloor_lo : l ^ B₀ / 2 ≤ (Q : ℝ) := (Nat.div_two_lt_floor hrp).le
  have hfloor_hi : (Q : ℝ) ≤ l ^ B₀ := Nat.floor_le (by positivity)
  have hqpow : (Q : ℝ) ^ 2 * (Q : ℝ) ≤ l ^ (3 * B₀) := by
    refine (mul_le_mul (pow_le_pow_left₀ hQpos.le hfloor_hi 2) hfloor_hi
      hQpos.le (sq_nonneg _)).trans_eq ?_
    rw [← Real.rpow_natCast (l ^ B₀) 2, ← Real.rpow_mul hlpos.le, ← Real.rpow_add hlpos]
    congr 1
    push_cast
    ring
  have hdis : 2 * (Q : ℝ) ^ 2 * (Q : ℝ) < (N : ℝ) := by
    rw [Real.rpow_one] at hsize
    linarith only [hsize, hqpow, hN]
  have hQle : (Q : ℝ) ≤ N := by
    have hqq : 1 ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQ
    have hmul := mul_le_mul_of_nonneg_right hqq hQpos.le
    nlinarith only [hdis, hmul, hQpos]
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hpowA : L ^ (-A) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have huA : u ^ 2 ≤ 16 * (N : ℝ) ^ 2 * L ^ (-A) := by
    have hs := mul_le_mul_of_nonneg_left hpowA (Real.rpow_nonneg hLpos.le (-A))
    have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 16 * (N : ℝ) ^ 2 by positivity)
    change (4 * (N : ℝ) * L ^ (-A)) ^ 2 ≤ _
    nlinarith only [hs']
  have hv₀ : 1 ≤ v := (one_le_div hQpos).2 hQle
  have hvB : v + 1 ≤ 4 * (N : ℝ) * L ^ (-B₀) := by
    have hlb : 0 < l ^ B₀ := Real.rpow_pos_of_pos hlpos _
    have hxB : l ^ (-B₀) ≤ L ^ (-B₀) :=
      Real.rpow_le_rpow_of_nonpos hLpos hLl (by linarith)
    calc
      _ ≤ 2 * v := by linarith
      _ ≤ 2 * ((N : ℝ) / (l ^ B₀ / 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hN.le
          (by positivity) hfloor_lo) (by norm_num)
      _ = 4 * (N : ℝ) * l ^ (-B₀) := by
        rw [Real.rpow_neg hlpos.le]
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxB (by positivity)
  have hvA : (v + 1) ^ 2 ≤ 16 * (N : ℝ) ^ 2 * L ^ (-A) := by
    refine (pow_le_pow_left₀ (by linarith) hvB 2).trans ?_
    rw [mul_pow, ← Real.rpow_natCast (L ^ (-B₀)) 2, ← Real.rpow_mul hLpos.le]
    rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
    push_cast
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith : -B₀ * 2 ≤ -A)) (by positivity)
  refine ⟨huA, hvA, ?_⟩
  intro k hk
  let err := 2 * (N : ℝ) ^ 2 * l ^ (1 - d)
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hlocal : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      ∀ β ∈ Set.Icc (-((Q : ℝ) / N)) ((Q : ℝ) / N),
        ‖primeSum N ((a : ℝ) / q + β) ^ 2 -
          (PerelliPintzWeightedMajor.coefficient q * PerelliPintzWeightedMajor.vSum N β) ^ 2‖ ≤
            err := by
    intro q hq a ha β hβ
    have hq' := Finset.mem_Icc.mp hq
    have hcop := (Finset.mem_filter.mp ha).2
    let z := primeSum N ((a : ℝ) / q + β)
    let w := PerelliPintzWeightedMajor.coefficient q * PerelliPintzWeightedMajor.vSum N β
    have hz : ‖z‖ ≤ (N : ℝ) * l := PerelliPintzWeightedMajor.norm_primeSum_le _ _
    have hw : ‖w‖ ≤ (N : ℝ) := by
      dsimp [w]
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul
        (PerelliPintzWeightedMajor.norm_coefficient_le_one q hq'.1)
        (PerelliPintzWeightedMajor.norm_vSum_le N β) (norm_nonneg _) (by norm_num)
    have hzw : ‖z - w‖ ≤ (N : ℝ) * l ^ (-d) :=
      hGRH q a hq'.1 hq'.2 hcop β (abs_le.mpr hβ)
    have hsum : ‖z + w‖ ≤ 2 * (N : ℝ) * l := by
      have h := mul_le_mul_of_nonneg_left hl hN.le
      exact (norm_add_le z w).trans (by linarith only [hz, hw, h])
    change ‖z ^ 2 - w ^ 2‖ ≤ err
    rw [show z ^ 2 - w ^ 2 = (z - w) * (z + w) by ring, norm_mul]
    calc
      _ ≤ ((N : ℝ) * l ^ (-d)) * (2 * (N : ℝ) * l) :=
        mul_le_mul hzw hsum (norm_nonneg _) (by positivity)
      _ = err := by
        dsimp only [err]
        rw [show 1 - d = -d + 1 by ring, Real.rpow_add hlpos, Real.rpow_one]
        ring
  have hmain := PerelliPintzWeightedMajor.major_estimate (show 1 ≤ N by omega) hQ₀ hdis
    herr hlocal (unit_weight_convolution N k hk)
  have hreplace : 2 * ((Q : ℝ) / N) * (Q : ℝ) ^ 2 * err ≤ u := by
    calc
      _ = 4 * (N : ℝ) * ((Q : ℝ) ^ 2 * (Q : ℝ)) * l ^ (1 - d) := by
        dsimp only [err]
        field_simp
        <;> ring
      _ ≤ 4 * (N : ℝ) * l ^ (3 * B₀) * l ^ (1 - d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqpow (by positivity))
          (Real.rpow_nonneg hlpos.le _)
      _ = 4 * (N : ℝ) * l ^ (-A) := by
        rw [mul_assoc, ← Real.rpow_add hlpos]
        congr 1
        dsimp [d]
        ring
      _ ≤ u := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hLpos hLl (by linarith))
        (by positivity)
  have hv_eq : 1 / ((Q : ℝ) / N) = v := by simp [v, one_div_div]
  exact hmain.trans (add_le_add hreplace (by rw [hv_eq]))

private theorem ramSeries_eq (Q k : ℕ) :
    PerelliPintzWeightedMajor.ramSeries Q k = PerelliPintzArithmetic.ramSeries Q k := by
  simp only [PerelliPintzWeightedMajor.ramSeries, PerelliPintzWeightedMajor.coefficient,
    PerelliPintzArithmetic.ramSeries, PerelliPintzArithmetic.coefficient,
    RamanujanDivisorExpansion.E_eq, ee]

private theorem assemble (A ε B₀ cMinor cMajor : ℝ) (hA : 0 < A) (hε : 0 < ε)
    (hcMinor : 0 < cMinor) (hcMajor : 0 < cMajor) (σ : ℕ → ℕ → ℝ)
    (hminor : ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      ((2 * X : ℕ) : ℝ) ^ (1 / 3 + ε / 2) ≤ H → H ≤ X →
      let N := 2 * X
      let Q := Nat.floor (Real.log (N : ℝ) ^ B₀)
      (∑ k ∈ window X H, ‖minorIntegral N Q k‖ ^ 2) ≤
        cMinor * (H : ℝ) * (N : ℝ) ^ 2 * Real.log (N : ℝ) ^ (-A))
    (hmajor : ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      (X : ℝ) ^ (1 / 3 + ε) ≤ H → H ≤ X →
      let N := 2 * X
      let Q := Nat.floor (Real.log (N : ℝ) ^ B₀)
      (∑ k ∈ window X H, ‖majorIntegral N Q k - (k : ℂ) * (σ X k : ℂ)‖ ^ 2) ≤
        cMajor * weight A X H) :
    ∃ C : ℝ, 0 < C ∧ ∀ X H : ℕ, 4 ≤ X → (X : ℝ) ^ (1 / 3 + ε) ≤ H → H ≤ X →
      totalError (σ X) X H ≤ C * weight A X H := by
  have he : ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, 4 ≤ X → (X : ℝ) ^ (1 / 3 + ε) ≤ H → H ≤ X →
      totalError (σ X) X H ≤ (2 * cMajor + 8 * cMinor) * weight A X H := by
    filter_upwards [hminor, hmajor, interval_length_double ε hε] with X hm hM hlen
    intro H hX hlo hhi
    have hm' := hm H (hlen.trans hlo) hhi
    have hM' := hM H hlo hhi
    have hscale := mul_le_mul_of_nonneg_left (scale_double A hA X H hX) hcMinor.le
    simp only [mul_assoc] at hm' hscale
    have hsum := split_error (σ X) X H (Nat.floor (Real.log ((2 * X : ℕ) : ℝ) ^ B₀)) hhi
    exact hsum.trans (by
      dsimp only at hM' hm'
      linarith only [hM', hm'.trans hscale])
  obtain ⟨X₀, hlarge⟩ := eventually_atTop.mp he
  obtain ⟨c, hc⟩ := finite_patch (fun X H => totalError (σ X) X H / weight A X H) X₀
  refine ⟨max (2 * cMajor + 8 * cMinor) c,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hH : (0 : ℝ) < H := (Real.rpow_pos_of_pos hXpos _).trans_le hlo
  have hlog : 0 < Real.log (X : ℝ) := by linarith [log_ge_one hX]
  have hw : 0 < weight A X H := by unfold weight; positivity
  by_cases hX₀ : X₀ ≤ X
  · exact (hlarge X hX₀ H hX hlo hhi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le)
  · exact (div_le_iff₀ hw).mp ((hc X H (by omega) (by omega)).trans (le_max_right _ _))

end

end PerelliPintzWeighted

open PerelliPintzWeighted PerelliPintzArithmetic
open Filter

set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.PerelliPintz1993WeightedGoldbachShortIntervalL2 : (letI := Classical.propDecidable;
∀ (A ε : ℝ), 0 < A → 0 < ε →
  ∃ (B C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ (X H : ℕ),
      4 ≤ X → ((X : ℝ) ^ (((1 : ℝ) / 3) + ε)) ≤ (H : ℝ) → H ≤ X →
      let P : ℕ := max 3 (Nat.floor ((Real.log (X : ℝ)) ^ B));
      let sing : ℕ → ℝ := fun k =>
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      (∑ k ∈ (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k),
        |(∑ m ∈ Finset.Icc 1 k,
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m)) -
          (k : ℝ) * sing k| ^ 2) ≤
        C * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) := by
  classical
  intro A ε hA hε
  obtain ⟨b, cMinor, N₀, hb, hcMinor, hminor⟩ :=
    minor_window A (ε / 2) hA (by linarith)
  obtain ⟨c₁, hc₁, hram⟩ := ramSeries_window_bound
  obtain ⟨c₂, hc₂, hcompare⟩ := log_comparison_window A hA
  let B := 8 * A + 1
  let B₀ := max b B
  let σ := fun (X k : ℕ) => singular (max 3 (Nat.floor (Real.log (X : ℝ) ^ B))) k
  have hB : 0 < B := by dsimp [B]; positivity
  have hB₀ : 0 < B₀ := hb.trans_le (le_max_left _ _)
  have hBbig : 8 * A ≤ B := by dsimp [B]; linarith
  have hB₀big : 8 * A ≤ B₀ := hBbig.trans (le_max_right _ _)
  have hBA : A ≤ 2 * B₀ := by linarith
  let cMajor := 192 + 192 * c₁ + 12 * c₂
  have hcMajor : 0 < cMajor := by dsimp [cMajor]; positivity
  refine ⟨B, ?_⟩
  have hm : ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      ((2 * X : ℕ) : ℝ) ^ (1 / 3 + ε / 2) ≤ H → H ≤ X →
      let N := 2 * X
      let Q := Nat.floor (Real.log (N : ℝ) ^ B₀)
      (∑ k ∈ window X H, ‖minorIntegral N Q k‖ ^ 2) ≤
        cMinor * (H : ℝ) * (N : ℝ) ^ 2 * Real.log (N : ℝ) ^ (-A) := by
    filter_upwards [eventually_ge_atTop (max N₀ 4)] with X hX
    intro H hlo hhi
    have hN₀ := (le_max_left N₀ 4).trans hX
    have hX₄ := (le_max_right N₀ 4).trans hX
    have hN₄ : 4 ≤ 2 * X := by omega
    exact hminor (2 * X) X H B₀ (by omega) hN₄ (log_ge_one hN₄) hlo (by omega) (le_max_left _ _)
  have hM : ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (X : ℝ) ^ (1 / 3 + ε) ≤ H → H ≤ X →
      let N := 2 * X
      let Q := Nat.floor (Real.log (N : ℝ) ^ B₀)
      (∑ k ∈ window X H, ‖majorIntegral N Q k - (k : ℂ) * (σ X k : ℂ)‖ ^ 2) ≤
        cMajor * PerelliPintzDraft.weight A X H := by
    filter_upwards [major_analytic A B₀ hA hB₀ hBA, eventually_ge_atTop (4 : ℕ)] with X hMa hX
    intro H hlo hhi N Q
    have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hroot : (X : ℝ) ^ (1 / 3 : ℝ) ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith : (1 / 3 : ℝ) ≤ 1 / 3 + ε)).trans hlo
    obtain ⟨huA, hvA, hp⟩ := hMa hX
    simp_rw [ramSeries_eq] at hp
    refine major_window_of_bounds A X H Q hX hhi (σ X) (ramSeries Q) _ _ c₁ c₂ huA hvA ?_
      (hram X H Q (by omega) hhi hroot) (hcompare B B₀ X H hBbig hB₀big hX hhi hroot)
    intro k hk
    apply hp k
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2
    omega
  obtain ⟨C, hC, hfinal⟩ := assemble A ε B₀ cMinor cMajor hA hε hcMinor hcMajor σ hm hM
  refine ⟨C, hB, hC, ?_⟩
  intro X H hX hlo hhi
  have hbound : totalError (σ X) X H ≤
      C * (H : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A) := by
    calc
      _ ≤ C * PerelliPintzDraft.weight A X H := hfinal X H hX hlo hhi
      _ = _ := by unfold PerelliPintzDraft.weight; ring
  dsimp only
  refine le_trans ?_ hbound
  apply le_of_eq
  unfold totalError σ singular window
  refine Finset.sum_congr ?_ ?_
  · ext k
    simp only [Finset.mem_filter]
  · intro k hk
    congr 6 <;> try apply Subsingleton.elim
    · apply Finset.prod_congr
      · ext p
        simp only [Finset.mem_filter]
      · intro p _
        rfl
    · ext p
      simp only [Finset.mem_filter]
