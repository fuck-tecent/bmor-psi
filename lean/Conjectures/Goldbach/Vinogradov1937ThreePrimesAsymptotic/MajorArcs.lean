import Mathlib
import Conjectures.Goldbach.VinogradovThreePrimes
import Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.SingularSeries

open Finset Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology

namespace Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic

noncomputable section

open GoldbachMajorArc

/-- Target weighted ternary Goldbach representation count. -/
def rep3 (N : ℕ) : ℝ :=
  Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun p1 : ℕ =>
    Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun p2 : ℕ =>
      if p1 + p2 + 2 ≤ N ∧ Nat.Prime (N - p1 - p2)
      then Real.log (p1 : ℝ) * Real.log (p2 : ℝ) * Real.log ((N - p1 - p2 : ℕ) : ℝ)
      else 0))

lemma phase_add' (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_phase' (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma phase_int' (m : ℤ) : phase (m : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma phase_conj' (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma continuous_phase' : Continuous phase := by
  unfold phase
  fun_prop

lemma continuous_primeSum' (N : ℕ) : Continuous (primeSum N) := by
  unfold primeSum
  exact continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_phase'.comp (continuous_const.mul continuous_id))

lemma continuous_kernel' (N : ℕ) : Continuous (kernel N) := by
  unfold kernel
  exact continuous_finsetSum _ fun _ _ =>
    continuous_phase'.comp (continuous_const.mul continuous_id)

lemma integral_phase_int (a : ℝ) (m : ℤ) :
    (∫ t in a..(a + 1), phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  have hrew : (∫ t in a..(a + 1), phase ((m : ℝ) * t)) =
      ∫ t in a..(a + 1), Complex.exp (((2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I) * (t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold phase
    congr 1
    push_cast
    ring
  rw [hrew]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hc : (2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) Complex.I_ne_zero
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hm
    rw [integral_exp_mul_complex hc]
    have hper : Complex.exp ((2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I * ((a + 1 : ℝ) : ℂ)) =
        Complex.exp ((2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I * (a : ℂ)) := by
      have harg : (2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I * ((a + 1 : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I * (a : ℂ) +
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div, ite_eq_right hm]

lemma primeSum_eq_sum_primes (N : ℕ) (t : ℝ) :
    primeSum N t = ∑ p ∈ (Icc 2 N).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * phase ((p : ℝ) * t) := by
  unfold primeSum primeWeight
  have hrew : ∀ k : ℕ, ((if k.Prime then Real.log (k : ℝ) else 0 : ℝ) : ℂ) * phase ((k : ℝ) * t) =
      if k.Prime then (Real.log (k : ℝ) : ℂ) * phase ((k : ℝ) * t) else 0 := fun k => by
    split_ifs <;> simp
  simp_rw [hrew]
  rw [← sum_filter]
  have hset : (range (N + 1)).filter Nat.Prime = (Icc 2 N).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨hpN, hpr⟩
      exact ⟨⟨hpr.two_le, Nat.lt_succ_iff.mp hpN⟩, hpr⟩
    · rintro ⟨⟨_, hpN⟩, hpr⟩
      exact ⟨Nat.lt_succ_of_le hpN, hpr⟩
  rw [hset]

lemma integral_primeSum_cube (N : ℕ) :
    (∫ t in (0 : ℝ)..1, (primeSum N t) ^ 3 * phase (-(N : ℝ) * t)) = (rep3 N : ℂ) := by
  let P : Finset ℕ := (Icc 2 N).filter Nat.Prime
  let term : ℕ → ℕ → ℕ → ℝ → ℂ := fun p1 p2 p3 t =>
    ((Real.log (p1 : ℝ) * Real.log (p2 : ℝ) * Real.log (p3 : ℝ) : ℝ) : ℂ) *
      phase (((((p1 : ℤ) + p2 + p3 - N : ℤ) : ℝ)) * t)
  have hcont (p1 p2 p3 : ℕ) : Continuous (term p1 p2 p3) := by
    dsimp only [term]
    exact continuous_const.mul (continuous_phase'.comp (continuous_const.mul continuous_id))
  have hpoint (t : ℝ) :
      (primeSum N t) ^ 3 * phase (-(N : ℝ) * t) =
        ∑ p1 ∈ P, ∑ p2 ∈ P, ∑ p3 ∈ P, term p1 p2 p3 t := by
    rw [primeSum_eq_sum_primes]
    have hpow : ∀ z : ℂ, z ^ 3 * phase (-(N : ℝ) * t) = z * (z * (z * phase (-(N : ℝ) * t))) :=
      fun z => by ring
    rw [hpow, Finset.sum_mul]
    refine sum_congr rfl fun p1 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun p2 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun p3 _ => ?_
    dsimp only [term]
    have hph : phase ((p1 : ℝ) * t) * phase ((p2 : ℝ) * t) *
        phase ((p3 : ℝ) * t) * phase (-(N : ℝ) * t) =
        phase (((((p1 : ℤ) + p2 + p3 - N : ℤ) : ℝ)) * t) := by
      rw [← phase_add', ← phase_add', ← phase_add']
      congr 1
      push_cast
      ring
    calc ((Real.log (p1 : ℝ) : ℂ) * phase ((p1 : ℝ) * t)) *
            (((Real.log (p2 : ℝ) : ℂ) * phase ((p2 : ℝ) * t)) *
              (((Real.log (p3 : ℝ) : ℂ) * phase ((p3 : ℝ) * t)) *
                phase (-(N : ℝ) * t)))
        = ((Real.log (p1 : ℝ) : ℂ) * (Real.log (p2 : ℝ) : ℂ) * (Real.log (p3 : ℝ) : ℂ)) *
            (phase ((p1 : ℝ) * t) * phase ((p2 : ℝ) * t) *
              phase ((p3 : ℝ) * t) * phase (-(N : ℝ) * t)) := by ring
      _ = ((Real.log (p1 : ℝ) * Real.log (p2 : ℝ) * Real.log (p3 : ℝ) : ℝ) : ℂ) *
            phase (((((p1 : ℤ) + p2 + p3 - N : ℤ) : ℝ)) * t) := by
          rw [hph, Complex.ofReal_mul, Complex.ofReal_mul]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum fun p1 _ =>
    (continuous_finsetSum P fun p2 _ => continuous_finsetSum P fun p3 _ =>
      hcont p1 p2 p3).intervalIntegrable _ _]
  unfold rep3
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun p1 hp1 => ?_
  rw [intervalIntegral.integral_finsetSum fun p2 _ =>
    (continuous_finsetSum P fun p3 _ => hcont p1 p2 p3).intervalIntegrable _ _]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun p2 hp2 => ?_
  rw [intervalIntegral.integral_finsetSum fun p3 _ => (hcont p1 p2 p3).intervalIntegrable _ _]
  have hinner :
      (∑ p3 ∈ P, ∫ t in (0 : ℝ)..1, term p1 p2 p3 t) =
        ∑ p3 ∈ P, if p1 + p2 + p3 = N then
          ((Real.log (p1 : ℝ) * Real.log (p2 : ℝ) * Real.log (p3 : ℝ) : ℝ) : ℂ)
        else 0 := by
    refine sum_congr rfl fun p3 _ => ?_
    dsimp only [term]
    rw [intervalIntegral.integral_const_mul]
    have hint := integral_phase_int 0 ((p1 : ℤ) + p2 + p3 - N)
    simp only [zero_add] at hint
    rw [hint]
    by_cases heq : p1 + p2 + p3 = N
    · have hz : (p1 : ℤ) + p2 + p3 - N = 0 := by omega
      simp [heq, hz]
    · have hz : (p1 : ℤ) + p2 + p3 - N ≠ 0 := by omega
      simp [heq, hz]
  rw [hinner]
  have hp1_ge2 : 2 ≤ p1 := (mem_Icc.mp (mem_filter.mp hp1).1).1
  have hp2_ge2 : 2 ≤ p2 := (mem_Icc.mp (mem_filter.mp hp2).1).1
  by_cases hcond : p1 + p2 + 2 ≤ N ∧ Nat.Prime (N - p1 - p2)
  · rw [ite_eq_left hcond]
    have hmem : N - p1 - p2 ∈ P := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hcond.2⟩
    rw [sum_eq_single_of_mem (N - p1 - p2) hmem]
    · rw [ite_eq_left (by omega)]
    · intro p3 _ hne
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hcond, Complex.ofReal_zero]
    refine sum_eq_zero fun p3 hp3 => ?_
    have hp3_ge2 : 2 ≤ p3 := (mem_Icc.mp (mem_filter.mp hp3).1).1
    have hp3_pr : p3.Prime := (mem_filter.mp hp3).2
    rw [ite_eq_right]
    intro heq
    apply hcond
    refine ⟨by omega, ?_⟩
    have : N - p1 - p2 = p3 := by omega
    rwa [this]

lemma finite_parseval_primeSum (N : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖primeSum N t‖ ^ 2) = ∑ k ∈ range (N + 1), (primeWeight k) ^ 2 := by
  let T := range (N + 1)
  let z : ℝ → ℂ := fun t => ∑ k ∈ T, ∑ j ∈ T,
    ((primeWeight k : ℂ) * (primeWeight j : ℂ)) * phase (((j : ℤ) - (k : ℤ) : ℤ) * t)
  have hpoint (t : ℝ) : (‖primeSum N t‖ ^ 2 : ℝ) = (z t).re := by
    have hns : (Complex.normSq (primeSum N t) : ℂ) = z t := by
      rw [Complex.normSq_eq_conj_mul_self]
      unfold primeSum
      rw [map_sum, sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      simp only [map_mul, Complex.conj_ofReal, phase_conj']
      have hmul : phase (-((k : ℝ) * t)) * phase ((j : ℝ) * t) =
          phase (((((j : ℤ) - (k : ℤ) : ℤ) : ℝ)) * t) := by
        rw [← phase_add']
        congr 1
        push_cast
        ring
      calc ((primeWeight k : ℂ) * phase (-((k : ℝ) * t))) *
              ((primeWeight j : ℂ) * phase ((j : ℝ) * t))
          = ((primeWeight k : ℂ) * (primeWeight j : ℂ)) *
              (phase (-((k : ℝ) * t)) * phase ((j : ℝ) * t)) := by ring
        _ = _ := by rw [hmul]
    have := congrArg Complex.re hns
    simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using this
  have hcont_term (k j : ℕ) : Continuous (fun t : ℝ =>
      ((primeWeight k : ℂ) * (primeWeight j : ℂ)) * phase (((((j : ℤ) - (k : ℤ) : ℤ) : ℝ)) * t)) :=
    continuous_const.mul (continuous_phase'.comp (continuous_const.mul continuous_id))
  have hcont_row (k : ℕ) : Continuous (fun t : ℝ => ∑ j ∈ T,
      ((primeWeight k : ℂ) * (primeWeight j : ℂ)) * phase (((((j : ℤ) - (k : ℤ) : ℤ) : ℝ)) * t)) :=
    continuous_finsetSum T fun j _ => hcont_term k j
  have hcont_z : Continuous z := continuous_finsetSum T fun k _ => hcont_row k
  have hmain : (∫ t in (0 : ℝ)..1, z t) = ((∑ k ∈ T, (primeWeight k) ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    rw [intervalIntegral.integral_finsetSum fun k _ => (hcont_row k).intervalIntegrable _ _]
    have hstep : ∀ k ∈ T,
        (∫ t in (0 : ℝ)..1, ∑ j ∈ T,
          ((primeWeight k : ℂ) * (primeWeight j : ℂ)) *
            phase (((((j : ℤ) - (k : ℤ) : ℤ) : ℝ)) * t)) =
          ((primeWeight k) ^ 2 : ℂ) := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum fun j _ => (hcont_term k j).intervalIntegrable _ _]
      have hinner :
          (∑ j ∈ T, ∫ t in (0 : ℝ)..1,
            ((primeWeight k : ℂ) * (primeWeight j : ℂ)) *
              phase (((((j : ℤ) - (k : ℤ) : ℤ) : ℝ)) * t)) =
            ∑ j ∈ T, if j = k then ((primeWeight k : ℂ) * (primeWeight j : ℂ)) else 0 := by
        refine sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
        have hint := integral_phase_int 0 ((j : ℤ) - (k : ℤ))
        simp only [zero_add] at hint
        rw [hint]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
          simp [hjk, hne]
      rw [hinner, sum_ite_eq' T k, ite_eq_left hk, sq]
    rw [sum_congr rfl hstep]
    push_cast
    rfl
  calc (∫ t in (0 : ℝ)..1, ‖primeSum N t‖ ^ 2)
      = ∫ t in (0 : ℝ)..1, (z t).re := intervalIntegral.integral_congr fun t _ => hpoint t
    _ = (∫ t in (0 : ℝ)..1, z t).re :=
        intervalIntegral.intervalIntegral_re (hcont_z.intervalIntegrable 0 1)
    _ = ∑ k ∈ T, (primeWeight k) ^ 2 := by rw [hmain]; exact Complex.ofReal_re _

lemma sum_primeWeight_sq_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ range (N + 1), (primeWeight k) ^ 2 ≤ ((N : ℝ) + 1) * (Real.log (N : ℝ)) ^ 2 := by
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  calc ∑ k ∈ range (N + 1), (primeWeight k) ^ 2
      ≤ ∑ _k ∈ range (N + 1), (Real.log (N : ℝ)) ^ 2 := by
        refine sum_le_sum fun k hk => ?_
        unfold primeWeight
        split_ifs with hpr
        · have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hlk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
          exact pow_le_pow_left₀ hlk_nn (Real.log_le_log (by exact_mod_cast hpr.pos) hkN) 2
        · simp [sq_nonneg]
    _ = ((N : ℝ) + 1) * (Real.log (N : ℝ)) ^ 2 := by simp

lemma rep3_bounds {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ rep3 N ∧ rep3 N ≤ ((N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 3 := by
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  let P : Finset ℕ := (Icc 2 N).filter Nat.Prime
  have hcard : (P.card : ℝ) ≤ (N : ℝ) := by
    have h1 : P.card ≤ (Icc 2 N).card := card_filter_le _ _
    have h2 : (Icc 2 N).card ≤ N := by rw [Nat.card_Icc]; omega
    exact_mod_cast (h1.trans h2)
  constructor
  · unfold rep3
    refine sum_nonneg fun p1 hp1 => sum_nonneg fun p2 hp2 => ?_
    split_ifs with hc
    · have h1 : 0 ≤ Real.log (p1 : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp1).2.one_le)
      have h2 : 0 ≤ Real.log (p2 : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp2).2.one_le)
      have h3 : 0 ≤ Real.log ((N - p1 - p2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hc.2.one_le)
      positivity
    · exact le_rfl
  · unfold rep3
    calc ∑ p1 ∈ P, ∑ p2 ∈ P,
            (if p1 + p2 + 2 ≤ N ∧ Nat.Prime (N - p1 - p2)
             then Real.log (p1 : ℝ) * Real.log (p2 : ℝ) * Real.log ((N - p1 - p2 : ℕ) : ℝ)
             else 0)
        ≤ ∑ _p1 ∈ P, ∑ _p2 ∈ P, (Real.log (N : ℝ)) ^ 3 := by
          refine sum_le_sum fun p1 hp1 => sum_le_sum fun p2 hp2 => ?_
          split_ifs with hc
          · have h1 : Real.log (p1 : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by exact_mod_cast (mem_filter.mp hp1).2.pos)
                (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp1).1).2)
            have h2 : Real.log (p2 : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by exact_mod_cast (mem_filter.mp hp2).2.pos)
                (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp2).1).2)
            have h3 : Real.log ((N - p1 - p2 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by exact_mod_cast hc.2.pos) (by exact_mod_cast (show N - p1 - p2 ≤ N by omega))
            have h1_nn : 0 ≤ Real.log (p1 : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp1).2.one_le)
            have h2_nn : 0 ≤ Real.log (p2 : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp2).2.one_le)
            have h3_nn : 0 ≤ Real.log ((N - p1 - p2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hc.2.one_le)
            have h12 : Real.log (p1 : ℝ) * Real.log (p2 : ℝ) ≤ Real.log (N : ℝ) * Real.log (N : ℝ) :=
              mul_le_mul h1 h2 h2_nn hlogN_nn
            have h123 : Real.log (p1 : ℝ) * Real.log (p2 : ℝ) * Real.log ((N - p1 - p2 : ℕ) : ℝ) ≤
                (Real.log (N : ℝ) * Real.log (N : ℝ)) * Real.log (N : ℝ) :=
              mul_le_mul h12 h3 h3_nn (mul_nonneg hlogN_nn hlogN_nn)
            linarith [show (Real.log (N : ℝ) * Real.log (N : ℝ)) * Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 3 by ring]
          · exact pow_nonneg hlogN_nn 3
      _ = ((P.card : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 3 := by simp [sq, mul_assoc]
      _ ≤ ((N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity)

private lemma sum_range_desc (N : ℕ) :
    (∑ k ∈ range (N + 1), (((N + 1 - k : ℕ) : ℝ))) = ((N + 1 : ℝ) * ((N : ℝ) + 2)) / 2 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hshift : (∑ k ∈ range (m + 1), ((m + 1 + 1 - (k + 1) : ℕ) : ℝ)) =
        ∑ k ∈ range (m + 1), ((m + 1 - k : ℕ) : ℝ) := by
      refine sum_congr rfl fun k _ => ?_
      congr 1
      omega
    rw [hshift, ih]
    push_cast
    ring

lemma integral_kernel_cube_full (N : ℕ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (kernel N β) ^ 3 * phase (-(N : ℝ) * β)) =
      (((N + 1 : ℝ) * ((N : ℝ) + 2) / 2 : ℝ) : ℂ) := by
  let R := range (N + 1)
  let term : ℕ → ℕ → ℕ → ℝ → ℂ := fun k1 k2 k3 β =>
    phase (((((k1 : ℤ) + k2 + k3 - N : ℤ) : ℝ)) * β)
  have hcont (k1 k2 k3 : ℕ) : Continuous (term k1 k2 k3) :=
    continuous_phase'.comp (continuous_const.mul continuous_id)
  have hpoint (β : ℝ) :
      (kernel N β) ^ 3 * phase (-(N : ℝ) * β) =
        ∑ k1 ∈ R, ∑ k2 ∈ R, ∑ k3 ∈ R, term k1 k2 k3 β := by
    unfold kernel
    have hpow : ∀ z : ℂ, z ^ 3 = z * (z * z) := fun z => by ring
    rw [hpow]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => sum_congr rfl fun k3 _ => ?_
    dsimp only [term]
    rw [← phase_add', ← phase_add', ← phase_add']
    congr 1
    push_cast
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum fun k1 _ =>
    (continuous_finsetSum R fun k2 _ => continuous_finsetSum R fun k3 _ =>
      hcont k1 k2 k3).intervalIntegrable _ _]
  have h12 : (-(1 / 2 : ℝ)) + 1 = (1 / 2 : ℝ) := by norm_num
  have hsum :
      (∑ k1 ∈ R, ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∑ k2 ∈ R, ∑ k3 ∈ R, term k1 k2 k3 β) =
        ∑ k1 ∈ R, (((N + 1 - k1 : ℕ) : ℝ) : ℂ) := by
    refine sum_congr rfl fun k1 hk1 => ?_
    have hk1_le : k1 ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk1)
    rw [intervalIntegral.integral_finsetSum fun k2 _ =>
      (continuous_finsetSum R fun k3 _ => hcont k1 k2 k3).intervalIntegrable _ _]
    have hmid :
        (∑ k2 ∈ R, ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ∑ k3 ∈ R, term k1 k2 k3 β) =
          ∑ k2 ∈ R, if k2 ≤ N - k1 then (1 : ℂ) else 0 := by
      refine sum_congr rfl fun k2 hk2 => ?_
      rw [intervalIntegral.integral_finsetSum fun k3 _ => (hcont k1 k2 k3).intervalIntegrable _ _]
      have hinner :
          (∑ k3 ∈ R, ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), term k1 k2 k3 β) =
            ∑ k3 ∈ R, if k1 + k2 + k3 = N then (1 : ℂ) else 0 := by
        refine sum_congr rfl fun k3 _ => ?_
        dsimp only [term]
        have hint := integral_phase_int (-(1 / 2 : ℝ)) ((k1 : ℤ) + k2 + k3 - N)
        rw [h12] at hint
        rw [hint]
        by_cases heq : k1 + k2 + k3 = N
        · have hz : (k1 : ℤ) + k2 + k3 - N = 0 := by omega
          simp [heq, hz]
        · have hz : (k1 : ℤ) + k2 + k3 - N ≠ 0 := by omega
          simp [heq, hz]
      rw [hinner]
      by_cases hle : k2 ≤ N - k1
      · rw [ite_eq_left hle]
        have hmem : N - k1 - k2 ∈ R := mem_range.mpr (by omega)
        rw [sum_eq_single_of_mem (N - k1 - k2) hmem]
        · rw [ite_eq_left (by omega)]
        · intro k3 _ hne
          rw [ite_eq_right (by omega)]
      · rw [ite_eq_right hle]
        refine sum_eq_zero fun k3 _ => ?_
        rw [ite_eq_right (by omega)]
    rw [hmid]
    have hfilt : R.filter (fun k2 => k2 ≤ N - k1) = range (N + 1 - k1) := by
      ext k2
      simp only [R, mem_filter, mem_range]
      omega
    rw [← sum_filter, hfilt, sum_const, card_range, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
  rw [hsum, ← Complex.ofReal_sum, sum_range_desc N]

lemma norm_kernel_le_inv_two_abs (N : ℕ) {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖kernel N β‖ ≤ 1 / (2 * |β|) := by
  have hpi_abs_nn : 0 ≤ Real.pi * |β| := mul_nonneg Real.pi_pos.le (abs_nonneg β)
  have hpi_abs_le : Real.pi * |β| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_lower : 2 * |β| ≤ |Real.sin (Real.pi * β)| := by
    have h1 := Real.mul_le_sin hpi_abs_nn hpi_abs_le
    have h2 : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by field_simp [Real.pi_ne_zero]
    rw [h2] at h1
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |β|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hpi_abs_nn (by linarith [Real.pi_pos])
    have habs_sin : Real.sin (Real.pi * |β|) = |Real.sin (Real.pi * β)| := by
      rcases le_total 0 β with h0 | h0
      · rw [abs_of_nonneg h0] at hsin_nn ⊢
        exact (abs_of_nonneg hsin_nn).symm
      · rw [abs_of_nonpos h0, mul_neg, Real.sin_neg] at hsin_nn ⊢
        exact (abs_of_nonpos (by linarith)).symm
    linarith
  have habs_pos : 0 < |β| := abs_pos.mpr hβ0
  let z : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ))
  have hk_eq : kernel N β = ∑ j ∈ range (N + 1), z ^ j := by
    unfold kernel phase
    refine sum_congr rfl fun j _ => ?_
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal (2 * Real.pi * β)
  have hz_sub : ‖z - 1‖ = 2 * |Real.sin (Real.pi * β)| := by
    dsimp only [z]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    have h2 : 2 * Real.pi * β / 2 = Real.pi * β := by ring
    rw [h2, Real.norm_eq_abs, abs_mul]
    norm_num
  have hz_sub_ge : 4 * |β| ≤ ‖z - 1‖ := by linarith
  have hz_sub_pos : 0 < ‖z - 1‖ := by linarith
  have hgeom : (∑ j ∈ range (N + 1), z ^ j) * (z - 1) = z ^ (N + 1) - 1 :=
    geom_sum_mul z (N + 1)
  have hnum : ‖z ^ (N + 1) - 1‖ ≤ 2 := by
    calc ‖z ^ (N + 1) - 1‖ ≤ ‖z ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ (N + 1) + 1 := by simp [norm_pow]
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  have hprod : ‖∑ j ∈ range (N + 1), z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    exact hnum
  rw [hk_eq]
  calc ‖∑ j ∈ range (N + 1), z ^ j‖
      ≤ 2 / ‖z - 1‖ := (le_div_iff₀ hz_sub_pos).mpr hprod
    _ ≤ 2 / (4 * |β|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hz_sub_ge
    _ = 1 / (2 * |β|) := by field_simp [habs_pos.ne']; ring

lemma norm_kernel_cube_tail_le (N : ℕ) {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    ‖(∫ β in (-w)..w, (kernel N β) ^ 3 * phase (-(N : ℝ) * β)) -
      (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (kernel N β) ^ 3 * phase (-(N : ℝ) * β))‖ ≤
      1 / (8 * w ^ 2) := by
  let g : ℝ → ℂ := fun β => (kernel N β) ^ 3 * phase (-(N : ℝ) * β)
  have hg_cont : Continuous g :=
    ((continuous_kernel' N).pow 3).mul (continuous_phase'.comp (continuous_const.mul continuous_id))
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (-w))
    (hg_cont.intervalIntegrable (μ := volume) (-w) w)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) w)
    (hg_cont.intervalIntegrable (μ := volume) w (1 / 2 : ℝ))
  have hdiff : (∫ β in (-w)..w, g β) - (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), g β) =
      -((∫ β in (-(1 / 2 : ℝ))..(-w), g β) + (∫ β in w..(1 / 2 : ℝ), g β)) := by
    rw [← hsplit2, ← hsplit1]
    ring
  have hnorm_g : ∀ β : ℝ, β ≠ 0 → |β| ≤ 1 / 2 → ‖g β‖ ≤ (1 / 8 : ℝ) * |β| ^ (-(3 : ℝ)) := by
    intro β hβ0 hβ
    dsimp only [g]
    rw [norm_mul, norm_pow, norm_phase', mul_one]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_kernel_le_inv_two_abs N hβ0 hβ) 3
    have habs_pos : 0 < |β| := abs_pos.mpr hβ0
    refine h1.trans_eq ?_
    rw [Real.rpow_neg habs_pos.le]
    norm_cast
    ring
  have hpow_int : (∫ u in w..(1 / 2 : ℝ), (1 / 8 : ℝ) * u ^ (-(3 : ℝ))) ≤ 1 / (16 * w ^ 2) := by
    rw [intervalIntegral.integral_const_mul]
    have h0_nmem : (0 : ℝ) ∉ Set.uIcc w (1 / 2 : ℝ) := by
      rw [Set.uIcc_of_le hw]
      intro h0
      linarith [h0.1]
    rw [integral_rpow (Or.inr ⟨by norm_num, h0_nmem⟩)]
    have hexp : -(3 : ℝ) + 1 = -(2 : ℝ) := by norm_num
    rw [hexp]
    have hw_neg2 : w ^ (-(2 : ℝ)) = 1 / w ^ 2 := by
      rw [Real.rpow_neg hw0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    have hhalf_neg2 : (1 / 2 : ℝ) ^ (-(2 : ℝ)) = 4 := by
      rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hw_neg2, hhalf_neg2]
    have h1 : (1 / 8 : ℝ) * ((4 - 1 / w ^ 2) / -(2 : ℝ)) = 1 / (16 * w ^ 2) - 1 / 4 := by
      field_simp [hw0.ne']
      ring
    linarith
  have hrpow_intble : IntervalIntegrable (fun u : ℝ => (1 / 8 : ℝ) * u ^ (-(3 : ℝ))) volume w (1 / 2 : ℝ) := by
    have h0_nmem : (0 : ℝ) ∉ Set.uIcc w (1 / 2 : ℝ) := by
      rw [Set.uIcc_of_le hw]
      intro h0
      linarith [h0.1]
    exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0_nmem)).const_mul _
  have hright : ‖∫ β in w..(1 / 2 : ℝ), g β‖ ≤ 1 / (16 * w ^ 2) := by
    calc ‖∫ β in w..(1 / 2 : ℝ), g β‖
        ≤ ∫ β in w..(1 / 2 : ℝ), ‖g β‖ := intervalIntegral.norm_integral_le_integral_norm hw
      _ ≤ ∫ β in w..(1 / 2 : ℝ), (1 / 8 : ℝ) * β ^ (-(3 : ℝ)) := by
          refine intervalIntegral.integral_mono_on hw (hg_cont.norm.intervalIntegrable _ _) hrpow_intble ?_
          intro β hβ
          have hβ_pos : 0 < β := hw0.trans_le hβ.1
          have := hnorm_g β hβ_pos.ne' (by rw [abs_of_pos hβ_pos]; exact hβ.2)
          rwa [abs_of_pos hβ_pos] at this
      _ ≤ 1 / (16 * w ^ 2) := hpow_int
  have hleft : ‖∫ β in (-(1 / 2 : ℝ))..(-w), g β‖ ≤ 1 / (16 * w ^ 2) := by
    have hcomp : (∫ β in (-(1 / 2 : ℝ))..(-w), ‖g β‖) = ∫ u in w..(1 / 2 : ℝ), ‖g (-u)‖ := by
      have h := intervalIntegral.integral_comp_neg (f := fun β : ℝ => ‖g β‖) (a := w) (b := 1 / 2)
      simpa using h.symm
    calc ‖∫ β in (-(1 / 2 : ℝ))..(-w), g β‖
        ≤ ∫ β in (-(1 / 2 : ℝ))..(-w), ‖g β‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = ∫ u in w..(1 / 2 : ℝ), ‖g (-u)‖ := hcomp
      _ ≤ ∫ u in w..(1 / 2 : ℝ), (1 / 8 : ℝ) * u ^ (-(3 : ℝ)) := by
          refine intervalIntegral.integral_mono_on hw
            ((hg_cont.comp continuous_neg).norm.intervalIntegrable _ _) hrpow_intble ?_
          intro u hu
          have hu_pos : 0 < u := hw0.trans_le hu.1
          have := hnorm_g (-u) (neg_ne_zero.mpr hu_pos.ne')
            (by rw [abs_neg, abs_of_pos hu_pos]; exact hu.2)
          rwa [abs_neg, abs_of_pos hu_pos] at this
      _ ≤ 1 / (16 * w ^ 2) := hpow_int
  rw [hdiff, norm_neg]
  calc ‖(∫ β in (-(1 / 2 : ℝ))..(-w), g β) + (∫ β in w..(1 / 2 : ℝ), g β)‖
      ≤ ‖∫ β in (-(1 / 2 : ℝ))..(-w), g β‖ + ‖∫ β in w..(1 / 2 : ℝ), g β‖ := norm_add_le _ _
    _ ≤ 1 / (16 * w ^ 2) + 1 / (16 * w ^ 2) := add_le_add hleft hright
    _ = 1 / (8 * w ^ 2) := by ring

lemma singular_integral_approx {N : ℕ} (hN : 1 ≤ N) {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    ‖(∫ β in (-w)..w, (kernel N β) ^ 3 * phase (-(N : ℝ) * β)) -
      (((1 / 2 : ℝ) * ((N : ℝ) ^ 2) : ℝ) : ℂ)‖ ≤
      1 / (8 * w ^ 2) + 3 * (N : ℝ) := by
  have htail := norm_kernel_cube_tail_le N hw0 hw
  have hfull := integral_kernel_cube_full N
  have hcount : ‖(((N + 1 : ℝ) * ((N : ℝ) + 2) / 2 : ℝ) : ℂ) -
      (((1 / 2 : ℝ) * ((N : ℝ) ^ 2) : ℝ) : ℂ)‖ ≤ 3 * (N : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have halg : ((N + 1 : ℝ) * ((N : ℝ) + 2) / 2) - (1 / 2 : ℝ) * ((N : ℝ) ^ 2) =
        (3 / 2 : ℝ) * (N : ℝ) + 1 := by ring
    rw [halg, abs_of_nonneg (by positivity)]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  calc ‖(∫ β in (-w)..w, (kernel N β) ^ 3 * phase (-(N : ℝ) * β)) -
          (((1 / 2 : ℝ) * ((N : ℝ) ^ 2) : ℝ) : ℂ)‖
      ≤ ‖(∫ β in (-w)..w, (kernel N β) ^ 3 * phase (-(N : ℝ) * β)) -
          (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (kernel N β) ^ 3 * phase (-(N : ℝ) * β))‖ +
        ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (kernel N β) ^ 3 * phase (-(N : ℝ) * β)) -
          (((1 / 2 : ℝ) * ((N : ℝ) ^ 2) : ℝ) : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1 / (8 * w ^ 2) + 3 * (N : ℝ) := by
        have htail' := htail
        rw [hfull] at htail' ⊢
        exact add_le_add htail' hcount

theorem major_arc_approx {Q N : ℕ} {E : ℝ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hsep : 2 * Q ^ 2 < N)
    (hE : 0 ≤ E)
    (hpref : ∀ q a : ℕ, 0 < q → q ≤ Q →
      prefixError N ((a : ℝ) / q) (unitMean q a) ≤ (q : ℝ) * E) :
    ‖GoldbachBlockGeometry.majorContribution Q N
        (fun t => (primeSum N t) ^ 3 * phase (-(N : ℝ) * t)) -
      (((1 / 2 : ℝ) * singSeries N * ((N : ℝ) ^ 2) : ℝ) : ℂ)‖ ≤
      384 * (Q : ℝ) ^ 3 * (N : ℝ) * E +
        4608 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) +
        36864 * (N : ℝ) := by
  let F : ℝ → ℂ := fun t => (primeSum N t) ^ 3 * phase (-(N : ℝ) * t)
  let K : ℝ → ℂ := fun β => (kernel N β) ^ 3 * phase (-(N : ℝ) * β)
  let C : ℕ → ℕ → ℂ := fun q a => (unitMean q a) ^ 3 * phase (-(N : ℝ) * ((a : ℝ) / q))
  have hF_cont : Continuous F :=
    ((continuous_primeSum' N).pow 3).mul (continuous_phase'.comp (continuous_const.mul continuous_id))
  have hK_cont : Continuous K :=
    ((continuous_kernel' N).pow 3).mul (continuous_phase'.comp (continuous_const.mul continuous_id))
  have hC1 : C 1 0 = C 1 1 := by
    have hu0 : unitMean 1 0 = 1 := by
      rw [unitMean_eq_ram (by decide : Nat.Coprime 0 1), ram_one]; simp
    have hu1 : unitMean 1 1 = 1 := by
      rw [unitMean_eq_ram (by decide : Nat.Coprime 1 1), ram_one]; simp
    dsimp only [C]
    rw [hu0, hu1]
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, div_one, mul_one]
    have hneg : phase (-(N : ℝ)) = 1 := by
      simpa using phase_int' (-(N : ℤ))
    rw [hneg]
    simp [phase]
  have hmaj_err := GoldbachBlockGeometry.major_error (Q := Q) F K hF_cont hK_cont C hC1 hsep
  let M_sum : ℂ := ∑ q ∈ Icc 1 Q,
    coeff3 q N * ∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q), K β
  have hM_eq : (∑ q ∈ Icc 1 Q,
      (∑ a ∈ (range q).filter (fun a => a.Coprime q), C q a) *
        ∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q), K β) =
      M_sum := by
    refine sum_congr rfl fun q _ => ?_
    rw [show (∑ a ∈ (range q).filter (fun a => a.Coprime q), C q a) = coeff3 q N from
      sum_centers_eq_coeff3 q N]
  rw [hM_eq] at hmaj_err
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  -- Step 1: Bound the approximation error between majorContribution and M_sum
  have herr1 : ‖GoldbachBlockGeometry.majorContribution Q N F - M_sum‖ ≤
      384 * (Q : ℝ) ^ 3 * (N : ℝ) * E := by
    refine hmaj_err.trans ?_
    have hq_bound : ∀ q ∈ Icc 1 Q,
        (∑ a ∈ range (q + 1),
          ∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q),
            ‖F (GoldbachBlockGeometry.center q a + β) - C q a * K β‖) ≤
          384 * (Q : ℝ) ^ 2 * (N : ℝ) * E := by
      intro q hq
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hqQ : q ≤ Q := (mem_Icc.mp hq).2
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hqR_le : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
      have hw_nn : 0 ≤ GoldbachBlockGeometry.width Q N q :=
        GoldbachBlockGeometry.width_nonneg N q
      have ha_bound : ∀ a ∈ range (q + 1),
          (∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q),
            ‖F (GoldbachBlockGeometry.center q a + β) - C q a * K β‖) ≤
            192 * (Q : ℝ) ^ 2 * (N : ℝ) * E / (q : ℝ) := by
        intro a _
        have hpt : ∀ β ∈ Set.Icc (-(GoldbachBlockGeometry.width Q N q))
            (GoldbachBlockGeometry.width Q N q),
            ‖F (GoldbachBlockGeometry.center q a + β) - C q a * K β‖ ≤
              96 * (Q : ℝ) * (N : ℝ) ^ 2 * E := by
          intro β hβ
          have hβ_abs : |β| ≤ (Q : ℝ) / ((q : ℝ) * (N : ℝ)) := abs_le.mpr hβ
          let r : ℝ := (a : ℝ) / q
          have heq_f : F (GoldbachBlockGeometry.center q a + β) - C q a * K β =
              ((primeSum N (r + β)) ^ 3 - (unitMean q a * kernel N β) ^ 3) *
                phase (-(N : ℝ) * (r + β)) := by
            dsimp only [F, C, K, GoldbachBlockGeometry.center, r]
            have hph : phase (-(N : ℝ) * (r + β)) = phase (-(N : ℝ) * r) * phase (-(N : ℝ) * β) := by
              rw [← phase_add']; congr 1; ring
            rw [hph, mul_pow]
            ring
          rw [heq_f, norm_mul, norm_phase', mul_one]
          let z : ℂ := primeSum N (r + β)
          let u : ℂ := unitMean q a * kernel N β
          have hcube : z ^ 3 - u ^ 3 = (z - u) * (z ^ 2 + z * u + u ^ 2) := by ring
          rw [hcube, norm_mul]
          have hz_le : ‖z‖ ≤ 2 * (N : ℝ) := BulkCircle.norm_primeSum_le N (r + β)
          have hu_le : ‖u‖ ≤ 2 * (N : ℝ) := by
            dsimp only [u]
            rw [norm_mul]
            have h1 : ‖unitMean q a‖ ≤ 1 := BulkCircle.unitMean_norm q a hq1
            have h2 : ‖kernel N β‖ ≤ (N : ℝ) + 1 := BulkCircle.norm_kernel_le N β
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            calc ‖unitMean q a‖ * ‖kernel N β‖ ≤ 1 * ((N : ℝ) + 1) :=
                  mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
              _ ≤ 2 * (N : ℝ) := by linarith
          have hquad : ‖z ^ 2 + z * u + u ^ 2‖ ≤ 12 * (N : ℝ) ^ 2 := by
            calc ‖z ^ 2 + z * u + u ^ 2‖
                ≤ ‖z ^ 2 + z * u‖ + ‖u ^ 2‖ := norm_add_le _ _
              _ ≤ (‖z ^ 2‖ + ‖z * u‖) + ‖u ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
              _ = ‖z‖ ^ 2 + ‖z‖ * ‖u‖ + ‖u‖ ^ 2 := by simp only [norm_pow, norm_mul]
              _ ≤ (2 * (N : ℝ)) ^ 2 + (2 * (N : ℝ)) * (2 * (N : ℝ)) + (2 * (N : ℝ)) ^ 2 := by
                  nlinarith [norm_nonneg z, norm_nonneg u]
              _ = 12 * (N : ℝ) ^ 2 := by ring
          have hdiff_le : ‖z - u‖ ≤ 8 * (Q : ℝ) * E := by
            have hrat := GoldbachMajorArc.Polylog.rational_arc_error (Q := Q) (a := a) hN hq1 hβ_abs
            have hp := hpref q a hq1 hqQ
            have hpi : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
            calc ‖z - u‖
                ≤ prefixError N r (unitMean q a) * (1 + 2 * Real.pi * ((Q : ℝ) / q)) := hrat
              _ ≤ ((q : ℝ) * E) * (1 + 2 * Real.pi * ((Q : ℝ) / q)) :=
                  mul_le_mul_of_nonneg_right hp (by positivity)
              _ = E * ((q : ℝ) + 2 * Real.pi * (Q : ℝ)) := by field_simp [hq_pos.ne']
              _ ≤ E * (8 * (Q : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ hE
                  nlinarith [hQ_pos]
              _ = 8 * (Q : ℝ) * E := by ring
          calc ‖z - u‖ * ‖z ^ 2 + z * u + u ^ 2‖
              ≤ (8 * (Q : ℝ) * E) * (12 * (N : ℝ) ^ 2) :=
                mul_le_mul hdiff_le hquad (norm_nonneg _) (by positivity)
            _ = 96 * (Q : ℝ) * (N : ℝ) ^ 2 * E := by ring
        have hcont_diff : Continuous (fun β => ‖F (GoldbachBlockGeometry.center q a + β) - C q a * K β‖) :=
          ((hF_cont.comp (continuous_const.add continuous_id)).sub (continuous_const.mul hK_cont)).norm
        calc (∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q),
                ‖F (GoldbachBlockGeometry.center q a + β) - C q a * K β‖)
            ≤ ∫ _β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q),
                (96 * (Q : ℝ) * (N : ℝ) ^ 2 * E) :=
              intervalIntegral.integral_mono_on (by linarith)
                (hcont_diff.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hpt
          _ = (2 * GoldbachBlockGeometry.width Q N q) * (96 * (Q : ℝ) * (N : ℝ) ^ 2 * E) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              ring
          _ = 192 * (Q : ℝ) ^ 2 * (N : ℝ) * E / (q : ℝ) := by
              unfold GoldbachBlockGeometry.width
              field_simp [hq_pos.ne', hN_pos.ne']
              ring
      calc (∑ a ∈ range (q + 1),
              ∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q),
                ‖F (GoldbachBlockGeometry.center q a + β) - C q a * K β‖)
          ≤ ∑ _a ∈ range (q + 1), (192 * (Q : ℝ) ^ 2 * (N : ℝ) * E / (q : ℝ)) :=
            sum_le_sum ha_bound
        _ = ((q : ℝ) + 1) * (192 * (Q : ℝ) ^ 2 * (N : ℝ) * E / (q : ℝ)) := by simp
        _ ≤ (2 * (q : ℝ)) * (192 * (Q : ℝ) ^ 2 * (N : ℝ) * E / (q : ℝ)) := by
            have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 384 * (Q : ℝ) ^ 2 * (N : ℝ) * E := by
            field_simp [hq_pos.ne']
            ring
    calc (∑ q ∈ Icc 1 Q, ∑ a ∈ range (q + 1),
            ∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q),
              ‖F (GoldbachBlockGeometry.center q a + β) - C q a * K β‖)
        ≤ ∑ _q ∈ Icc 1 Q, (384 * (Q : ℝ) ^ 2 * (N : ℝ) * E) := sum_le_sum hq_bound
      _ = (Q : ℝ) * (384 * (Q : ℝ) ^ 2 * (N : ℝ) * E) := by simp [Nat.card_Icc]
      _ = 384 * (Q : ℝ) ^ 3 * (N : ℝ) * E := by ring
  -- Step 2: Bound the error between M_sum and (1/2) * S3(N) * N^2
  have herr2 : ‖M_sum - (((1 / 2 : ℝ) * singSeries N * ((N : ℝ) ^ 2) : ℝ) : ℂ)‖ ≤
      4608 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) + 36864 * (N : ℝ) := by
    let mainInt : ℂ := (((1 / 2 : ℝ) * ((N : ℝ) ^ 2) : ℝ) : ℂ)
    have hsplit_M : M_sum - (((1 / 2 : ℝ) * singSeries N * ((N : ℝ) ^ 2) : ℝ) : ℂ) =
        (∑ q ∈ Icc 1 Q, coeff3 q N *
          ((∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q), K β) -
            mainInt)) +
        ((∑ q ∈ Icc 1 Q, coeff3 q N) - (singSeries N : ℂ)) * mainInt := by
      dsimp only [M_sum, mainInt]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      push_cast
      ring
    rw [hsplit_M]
    have hterm1 : ‖∑ q ∈ Icc 1 Q, coeff3 q N *
        ((∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q), K β) -
          mainInt)‖ ≤ 512 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) + 36864 * (N : ℝ) := by
      calc ‖∑ q ∈ Icc 1 Q, coeff3 q N *
              ((∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q), K β) -
                mainInt)‖
          ≤ ∑ q ∈ Icc 1 Q, ‖coeff3 q N‖ *
              ‖(∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q), K β) -
                mainInt‖ := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
            rw [norm_mul]
        _ ≤ ∑ q ∈ Icc 1 Q, (4096 * (q : ℝ) ^ (-(3 : ℝ) / 2)) *
              (((q : ℝ) ^ 2 * (N : ℝ) ^ 2) / (8 * (Q : ℝ) ^ 2) + 3 * (N : ℝ)) := by
            refine sum_le_sum fun q hq => ?_
            have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
            have hqQ : q ≤ Q := (mem_Icc.mp hq).2
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
            have hw_pos : 0 < GoldbachBlockGeometry.width Q N q := by
              unfold GoldbachBlockGeometry.width; positivity
            have hw_half : GoldbachBlockGeometry.width Q N q ≤ 1 / 2 := by
              unfold GoldbachBlockGeometry.width
              rw [div_le_div_iff₀ (mul_pos hq_pos hN_pos) (by norm_num)]
              have h2Q_lt_N : 2 * Q < N := by
                have hle : Q ≤ Q ^ 2 := by nlinarith
                omega
              have h2Q_le_qN : Q * 2 ≤ 1 * (q * N) := by
                have : 1 * N ≤ q * N := Nat.mul_le_mul_right N hq1
                omega
              exact_mod_cast h2Q_le_qN
            have hsi := singular_integral_approx hN hw_pos hw_half
            have hw_eq : 1 / (8 * (GoldbachBlockGeometry.width Q N q) ^ 2) =
                ((q : ℝ) ^ 2 * (N : ℝ) ^ 2) / (8 * (Q : ℝ) ^ 2) := by
              unfold GoldbachBlockGeometry.width
              field_simp [hq_pos.ne', hN_pos.ne', hQ_pos.ne']
            rw [hw_eq] at hsi
            exact mul_le_mul (norm_coeff3_le hq1 N) hsi (norm_nonneg _) (by positivity)
        _ = (512 * (N : ℝ) ^ 2 / (Q : ℝ) ^ 2) *
              (∑ q ∈ Icc 1 Q, (q : ℝ) ^ (-(3 : ℝ) / 2) * (q : ℝ) ^ 2) +
            (12288 * (N : ℝ)) * (∑ q ∈ Icc 1 Q, (q : ℝ) ^ (-(3 : ℝ) / 2)) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun q _ => ?_
            ring
        _ ≤ (512 * (N : ℝ) ^ 2 / (Q : ℝ) ^ 2) * ((Q : ℝ) * Real.sqrt (Q : ℝ)) +
            (12288 * (N : ℝ)) * 3 := by
            have hsq_sum : ∑ q ∈ Icc 1 Q, (q : ℝ) ^ (-(3 : ℝ) / 2) * (q : ℝ) ^ 2 ≤
                (Q : ℝ) * Real.sqrt (Q : ℝ) := by
              calc ∑ q ∈ Icc 1 Q, (q : ℝ) ^ (-(3 : ℝ) / 2) * (q : ℝ) ^ 2
                  ≤ ∑ _q ∈ Icc 1 Q, Real.sqrt (Q : ℝ) := by
                    refine sum_le_sum fun q hq => ?_
                    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
                    have hq_le : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (mem_Icc.mp hq).2
                    have heq : (q : ℝ) ^ (-(3 : ℝ) / 2) * (q : ℝ) ^ 2 = Real.sqrt (q : ℝ) := by
                      rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_add hq_pos, Real.sqrt_eq_rpow]
                      norm_num
                    rw [heq]
                    exact Real.sqrt_le_sqrt hq_le
                _ = (Q : ℝ) * Real.sqrt (Q : ℝ) := by simp [Nat.card_Icc]
            exact add_le_add
              (mul_le_mul_of_nonneg_left hsq_sum (by positivity))
              (mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_three_halves_le Q) (by positivity))
        _ = 512 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) + 36864 * (N : ℝ) := by
            have hsqQ : (Real.sqrt (Q : ℝ)) ^ 2 = (Q : ℝ) := Real.sq_sqrt hQ_pos.le
            have hsQ_ne : Real.sqrt (Q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
            field_simp [hQ_pos.ne', hsQ_ne]
            nlinarith [hsqQ]
    have hterm2 : ‖((∑ q ∈ Icc 1 Q, coeff3 q N) - (singSeries N : ℂ)) * mainInt‖ ≤
        4096 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) := by
      rw [norm_mul]
      have hmn : ‖mainInt‖ = (1 / 2 : ℝ) * ((N : ℝ) ^ 2) := by
        dsimp only [mainInt]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hmn]
      calc ‖(∑ q ∈ Icc 1 Q, coeff3 q N) - (singSeries N : ℂ)‖ * ((1 / 2 : ℝ) * ((N : ℝ) ^ 2))
          ≤ (8192 / Real.sqrt (Q : ℝ)) * ((1 / 2 : ℝ) * ((N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (norm_sum_coeff3_sub_singSeries_le hQ N) (by positivity)
        _ = 4096 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) := by ring
    calc ‖(∑ q ∈ Icc 1 Q, coeff3 q N *
              ((∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q), K β) -
                mainInt)) +
            ((∑ q ∈ Icc 1 Q, coeff3 q N) - (singSeries N : ℂ)) * mainInt‖
        ≤ ‖∑ q ∈ Icc 1 Q, coeff3 q N *
              ((∫ β in -(GoldbachBlockGeometry.width Q N q)..(GoldbachBlockGeometry.width Q N q), K β) -
                mainInt)‖ +
          ‖((∑ q ∈ Icc 1 Q, coeff3 q N) - (singSeries N : ℂ)) * mainInt‖ := norm_add_le _ _
      _ ≤ (512 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) + 36864 * (N : ℝ)) +
            4096 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) := add_le_add hterm1 hterm2
      _ = 4608 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) + 36864 * (N : ℝ) := by ring
  calc ‖GoldbachBlockGeometry.majorContribution Q N F -
          (((1 / 2 : ℝ) * singSeries N * ((N : ℝ) ^ 2) : ℝ) : ℂ)‖
      ≤ ‖GoldbachBlockGeometry.majorContribution Q N F - M_sum‖ +
        ‖M_sum - (((1 / 2 : ℝ) * singSeries N * ((N : ℝ) ^ 2) : ℝ) : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 384 * (Q : ℝ) ^ 3 * (N : ℝ) * E +
        (4608 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) + 36864 * (N : ℝ)) := add_le_add herr1 herr2
    _ = 384 * (Q : ℝ) ^ 3 * (N : ℝ) * E +
        4608 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) +
        36864 * (N : ℝ) := by ring

end

end Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic
