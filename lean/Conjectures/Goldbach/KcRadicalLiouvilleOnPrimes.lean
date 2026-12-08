import Mathlib
import Conjectures.Goldbach.KcRadicalLiouvilleOnPrimes.Cone

namespace GoldbachOffline.KcLiouvilleGlue_kr
open Finset

theorem core
    (hB : ∃ N₀:ℕ, ∀ N≥ N₀, ∀ b:Bool,
      GoldbachOffline.BlueInterface.Pass N b (GoldbachOffline.BlueInterface.scale N))
    (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ p ∈ (Finset.range N).filter Nat.Prime, ((ArithmeticFunction.liouville (N - p) : ℤ) : ℝ)| ≤
        δ * (((Finset.range N).filter Nat.Prime).card : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := hB
  refine ⟨max (max N₁ ⌈Real.exp (Real.exp (1/δ))⌉₊) 1, fun N hN => ?_⟩
  have h1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have h2 : ⌈Real.exp (Real.exp (1/δ))⌉₊ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have h3 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast h3
  have hn : (⌈Real.exp (Real.exp (1/δ))⌉₊ : ℝ) ≤ N := by exact_mod_cast h2
  have he : Real.exp (Real.exp (1/δ)) ≤ (N:ℝ)+16 := (Nat.le_ceil _).trans (by linarith)
  have hi : Real.exp (1/δ) ≤ Real.log ((N:ℝ)+16) := (Real.le_log_iff_exp_le (by positivity)).mpr he
  have hll : 1/δ ≤ Real.log (Real.log ((N:ℝ)+16)) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hi)).mpr hi
  have hlog : (1:ℝ) ≤ Real.log ((N:ℝ)+2) := by
    have h3' : Real.exp 1 ≤ (N:ℝ)+2 := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h3'
  have hP := hN₁ N h1 false 0 N (Nat.zero_le _) le_rfl 1 1 one_pos one_pos
    (by simpa using hlog) (by simpa using hlog) 0 one_pos 1 zero_le_one le_rfl
  have hset : (Ioc 0 N).filter (fun p => p.Prime ∧ p < N ∧ (Nat.mod p 1) = 0 ∧ 1^2 ∣ N - p) =
      (Finset.range N).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_range]
    constructor
    · rintro ⟨_, hp, hlt, _, _⟩
      exact ⟨hlt, hp⟩
    · rintro ⟨hlt, hp⟩
      exact ⟨⟨hp.pos, hlt.le⟩, hp, hlt, Nat.mod_one p, by simp⟩
  rw [hset] at hP
  have hsum : (∑ p ∈ (Finset.range N).filter Nat.Prime,
      (let m := (N - p) / 1^2
       if false = true then (ArithmeticFunction.moebius m : ℝ) * (1:ℝ) ^ ArithmeticFunction.cardFactors m
       else (-(1:ℝ)) ^ ArithmeticFunction.cardFactors m)) =
      ∑ p ∈ (Finset.range N).filter Nat.Prime, ((ArithmeticFunction.liouville (N - p) : ℤ) : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hlt : p < N := mem_range.mp (mem_filter.mp hp).1
    have hne : N - p ≠ 0 := by omega
    simp only [Bool.false_eq_true, ite_false, one_pow, Nat.div_one]
    rw [ArithmeticFunction.liouville_apply hne]
    push_cast
    rfl
  rw [hsum] at hP
  refine hP.trans ?_
  have hc : (0:ℝ) ≤ (((Finset.range N).filter Nat.Prime).card : ℝ) := Nat.cast_nonneg _
  have hpos : 0 < Real.log (Real.log ((N:ℝ)+16)) := lt_of_lt_of_le (by positivity) hll
  unfold GoldbachOffline.BlueInterface.scale
  rw [div_le_iff₀ hpos]
  have hge : 1 ≤ δ * Real.log (Real.log ((N:ℝ)+16)) := by
    have hm := mul_le_mul_of_nonneg_left hll hδ.le
    rwa [mul_one_div_cancel hδ.ne'] at hm
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hge)]
end GoldbachOffline.KcLiouvilleGlue_kr


theorem Conjectures.Goldbach.KcRadicalLiouvilleOnPrimes : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    ∀ As : ℝ, 1 ≤ As → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      rad N ≤ (Real.log (N : ℝ)) ^ As →
      |∑ p ∈ (Finset.range N).filter Nat.Prime, ((ArithmeticFunction.liouville (N - p) : ℤ) : ℝ)| ≤
        ε * (Nat.primeCounting' N : ℝ)) := by
  intro rad As _ ε hε
  obtain ⟨N₀, h⟩ := GoldbachOffline.KcLiouvilleGlue_kr.core GoldbachOffline.SparseMarkedAssembly.blue_kr_proved ε hε
  refine ⟨max N₀ 3, le_max_right _ _, fun N hN _ => ?_⟩
  have h0 := h N ((le_max_left _ _).trans hN)
  rw [Nat.primeCounting', Nat.count_eq_card_filter_range]
  exact h0
