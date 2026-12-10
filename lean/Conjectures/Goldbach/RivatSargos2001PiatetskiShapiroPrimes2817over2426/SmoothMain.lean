import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RivatSargos2001

open Finset Filter

private noncomputable def weightedIncrements (w P : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, w k * (P (k + 1) - P k)

private theorem summation_by_parts (w P : ℕ → ℝ) (n : ℕ) :
    weightedIncrements w P n + w 0 * P 0 =
      w n * P n + ∑ k ∈ range n, (w k - w (k + 1)) * P (k + 1) := by
  induction n with
  | zero => simp [weightedIncrements]
  | succ n ih =>
    unfold weightedIncrements at ih ⊢
    rw [sum_range_succ, sum_range_succ]
    linarith only [ih]

private theorem compare_prefixes {w P Q : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hstep : ∀ k, w (k + 1) ≤ w k) (hPQ : ∀ k, P k ≤ Q k) (n : ℕ) :
    weightedIncrements w P n + w 0 * P 0 ≤
    weightedIncrements w Q n + w 0 * Q 0 := by
  rw [summation_by_parts, summation_by_parts]
  exact add_le_add (mul_le_mul_of_nonneg_left (hPQ n) (hw n))
    (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hPQ _) (sub_nonneg.mpr (hstep k))))

/-- Positive decreasing weights transfer a linear error in all prefixes to an
error proportional to their total mass.  The constant costs only the first weight. -/
theorem weighted_error_from_prefixes {w P : ℕ → ℝ} {C ε : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hstep : ∀ k, w (k+1) ≤ w k) (hz : P 0 = 0)
    (herr : ∀ k : ℕ, |P k| ≤ C + ε * k) (n : ℕ) :
    |∑ k ∈ range n, w k * (P (k+1) - P k)| ≤ C*w 0 + ε * ∑ k ∈ range n, w k := by
  let Q := fun k : ℕ => C + ε * k
  have hq : weightedIncrements w Q n = ε * ∑ k ∈ range n, w k := by
    rw [weightedIncrements, mul_sum]
    apply sum_congr rfl
    intro k _
    dsimp [Q]
    push_cast
    ring
  have hp := compare_prefixes hw hstep (fun k => (le_abs_self (P k)).trans (herr k)) n
  have hm := compare_prefixes hw hstep (P := fun k => -P k) (Q := Q)
    (fun k => (neg_le_abs (P k)).trans (herr k)) n
  change weightedIncrements w P n + _ ≤ weightedIncrements w Q n + _ at hp
  have hn : weightedIncrements w (fun k => -P k) n = -weightedIncrements w P n := by
    rw [weightedIncrements, weightedIncrements, ← sum_neg_distrib]
    exact sum_congr rfl (fun k _ => by ring)
  rw [hq, hn] at hm
  rw [hq] at hp
  simp only [hz, neg_zero, mul_zero, add_zero, Q, Nat.cast_zero] at hp hm
  change |weightedIncrements w P n| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hp, hm]

/-- The length of the real interval of preimages for the output integer k. -/
noncomputable def powerIncrement (γ : ℝ) (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ

theorem powerIncrement_nonneg {γ : ℝ} (hg : 0 ≤ γ) (k : ℕ) :
    0 ≤ powerIncrement γ k := by
  exact sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) hg)

theorem powerIncrement_decreasing {γ : ℝ} (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (k : ℕ) :
    powerIncrement γ (k + 1) ≤ powerIncrement γ k := by
  have conc := (Real.concaveOn_rpow hg hg1).2
  have h := @conc (k : ℝ) (Set.mem_Ici.mpr (Nat.cast_nonneg k : (0 : ℝ) ≤ k)) ((k : ℝ) + 2)
    (Set.mem_Ici.mpr (show (0 : ℝ) ≤ k + 2 by positivity)) (1/2 : ℝ) (1/2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2 : ℝ) * k + (1/2 : ℝ) * ((k : ℝ)+2) = (k : ℝ)+1 by ring] at h
  unfold powerIncrement
  push_cast
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  linarith only [h]

theorem sum_powerIncrement {γ : ℝ} (hg : 0 < γ) (n : ℕ) :
    ∑ k ∈ range n, powerIncrement γ k = (n : ℝ)^γ := by
  induction n with
  | zero => simp [Real.zero_rpow hg.ne']
  | succ n ih =>
    rw [sum_range_succ, ih, powerIncrement]
    ring

/-- The smooth main term for the Piatetski–Shapiro indicator follows from
ordinary mean density, for every exponent in (0,1]. -/
theorem smooth_main_of_prefix_density (a : ℕ → ℝ) {γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1)
    (hpnt : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k ≥ K,
      |(∑ i ∈ range k, a i) - k| ≤ η*k) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(∑ k ∈ range n, a k * powerIncrement γ k) - (n : ℝ)^γ| ≤ ε * (n : ℝ)^γ := by
  intro ε hε
  let P := fun k : ℕ => (∑ i ∈ range k, a i) - k
  obtain ⟨K,hK⟩ := hpnt (ε/2) (by positivity)
  let C := ∑ i ∈ range K, |P i|
  have hC : 0 ≤ C := sum_nonneg (fun i _ => abs_nonneg _)
  have hP (k : ℕ) : |P k| ≤ C + ε/2*k := by
    by_cases hk : k < K
    · have hsmall : |P k| ≤ C :=
        single_le_sum (f := fun i => |P i|) (fun i _ => abs_nonneg _) (mem_range.mpr hk)
      exact hsmall.trans (le_add_of_nonneg_right (by positivity))
    · exact (hK k (by omega)).trans (le_add_of_nonneg_left hC)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)^γ) atTop atTop :=
    (tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (C / (ε / 2)))
  refine ⟨N, fun n hn => ?_⟩
  have hw := weighted_error_from_prefixes (powerIncrement_nonneg hg.le)
    (powerIncrement_decreasing hg.le hg1) (show P 0 = 0 by simp [P]) hP n
  have zeroWeight : powerIncrement γ 0 = 1 := by
    simp [powerIncrement, Real.zero_rpow hg.ne']
  rw [zeroWeight, mul_one, sum_powerIncrement hg] at hw
  have heq : (∑ k ∈ range n, powerIncrement γ k * (P (k+1) - P k)) =
      (∑ k ∈ range n, a k * powerIncrement γ k) - (n : ℝ)^γ := by
    rw [← sum_powerIncrement hg n, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    simp only [P, sum_range_succ, Nat.cast_add, Nat.cast_one]
    ring
  rw [heq] at hw
  have hc := (div_le_iff₀ (show 0 < ε / 2 by positivity)).mp (hN n hn)
  linarith only [hw,hc]

end RivatSargos2001
