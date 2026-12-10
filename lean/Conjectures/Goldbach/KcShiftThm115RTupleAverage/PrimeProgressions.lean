import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Step3
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SieveClasses

open Finset

namespace KcShiftTuple

/-- Summing the prime progression discrepancy over a set of reduced classes. -/
theorem weighted_reduced_progressions {d : ℕ} (S : Finset ℕ) (hd1 : 1 ≤ d)
    (hS : ∀ c ∈ S, c < d ∧ c.Coprime d) {lo hi : ℕ} (hlh : lo ≤ hi) {Y B : ℝ}
    (hY : 0 ≤ Y) (hhi : (hi : ℝ) ≤ Y) (hB : 0 ≤ B)
    (w : ℕ → ℝ) (hw0 : ∀ n, lo < n → n ≤ hi → 0 ≤ w n)
    (hwB : ∀ n, lo < n → n ≤ hi → w n ≤ B)
    (hmono : ∀ n, lo < n → n < hi → w n ≤ w (n + 1)) :
    |∑ q ∈ Ioc lo hi, (if q.Prime ∧ q % d ∈ S then w q else 0) -
      (S.card : ℝ) / d.totient * ∑ q ∈ Ioc lo hi, (if q.Prime then w q else 0)| ≤
      (S.card : ℝ) * (4 * B * (ChenCore.maxPrimeAPError Y d +
        ChenCore.maxPrimeAPError Y 1 / d.totient)) := by
  classical
  let all := ∑ q ∈ Ioc lo hi, if q.Prime then w q else 0
  let term := fun c => ∑ q ∈ Ioc lo hi, if q.Prime ∧ q % d = c then w q else 0
  have hsum : (∑ q ∈ Ioc lo hi, if q.Prime ∧ q % d ∈ S then w q else 0) =
      ∑ c ∈ S, term c := by
    unfold term
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    by_cases hq : q.Prime <;> simp [hq]
  have herr (c : ℕ) (hc : c ∈ S) :
      |term c - (1 / (d.totient : ℝ)) * all| ≤
      4 * B * (ChenCore.maxPrimeAPError Y d + ChenCore.maxPrimeAPError Y 1 / d.totient) := by
    obtain ⟨hc', hcop⟩ := hS c hc
    exact KcShiftP71.TypeI.step3_progression Y hY d hd1 c hc' hcop lo hi hlh hhi w B hB hw0 hwB hmono
  change |(∑ q ∈ Ioc lo hi, if q.Prime ∧ q % d ∈ S then w q else 0) -
      (S.card : ℝ) / d.totient * all| ≤ _
  rw [hsum]
  have hmain : (S.card : ℝ) / d.totient * all =
      ∑ _c ∈ S, (1 / (d.totient : ℝ)) * all := by simp; ring
  rw [hmain, ← sum_sub_distrib]
  calc
    _ ≤ ∑ c ∈ S, |term c - 1 / (d.totient : ℝ) * all| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ S, (4 * B * (ChenCore.maxPrimeAPError Y d +
        ChenCore.maxPrimeAPError Y 1 / d.totient)) := sum_le_sum herr
    _ = _ := by simp

/-- The contribution of one squarefree modulus in the Brun expansion of Lemma 15.2.
The error is charged once for each reduced root class. -/
theorem weighted_squarefree_progressions {r d : ℕ} (N : ℤ) (a : Fin r → ℕ)
    (hd : Squarefree d) {lo hi : ℕ} (hlh : lo ≤ hi) {Y B : ℝ}
    (hY : 0 ≤ Y) (hhi : (hi : ℝ) ≤ Y) (hB : 0 ≤ B)
    (w : ℕ → ℝ) (hw0 : ∀ n, lo < n → n ≤ hi → 0 ≤ w n)
    (hwB : ∀ n, lo < n → n ≤ hi → w n ≤ B)
    (hmono : ∀ n, lo < n → n < hi → w n ≤ w (n + 1)) :
    let nroots : ℝ := ↑(∏ p ∈ d.primeFactors, (roots N a p).card)
    |∑ q ∈ Ioc lo hi, (if q.Prime ∧ q % d ∈ roots N a d then w q else 0) -
      nroots / d.totient * ∑ q ∈ Ioc lo hi, (if q.Prime then w q else 0)| ≤
      nroots * (4 * B * (ChenCore.maxPrimeAPError Y d +
        ChenCore.maxPrimeAPError Y 1 / d.totient)) := by
  intro nroots
  have hs (c : ℕ) (hc : c ∈ roots N a d) : c < d ∧ c.Coprime d := by
    simp only [roots, mem_filter, mem_range] at hc
    exact ⟨hc.1, hc.2.1⟩
  simpa only [nroots, ← card_roots_squarefree N a hd] using
    weighted_reduced_progressions (roots N a d) (Nat.one_le_iff_ne_zero.mpr hd.ne_zero)
      hs hlh hY hhi hB w hw0 hwB hmono

end KcShiftTuple
