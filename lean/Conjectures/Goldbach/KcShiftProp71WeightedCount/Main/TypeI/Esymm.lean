import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Brun

/-!
# Elementary symmetric sums (Step 2 of Proposition I.8.3)

The `k`-th elementary symmetric sum of nonnegative numbers is at most `S^k / k!`, where `S` is
their sum.  For a squarefree `g` and a function that is multiplicative on the divisors of `g`, this
bounds the sum over the divisors `e ∣ g` with `ω(e) = k`.
-/

namespace KcShiftP71.TypeI

open Finset

theorem pow_add_mul_le_add_pow {S x : ℝ} (hS : 0 ≤ S) (hx : 0 ≤ x) (n : ℕ) :
    S ^ (n + 1) + ((n : ℝ) + 1) * x * S ^ n ≤ (S + x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ S ^ n := pow_nonneg hS n
    have h2 : 0 ≤ (S + x) ^ (n + 1) := pow_nonneg (by linarith) _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc S ^ (n + 1 + 1) + (((n + 1 : ℕ) : ℝ) + 1) * x * S ^ (n + 1)
        ≤ (S + x) * (S ^ (n + 1) + ((n : ℝ) + 1) * x * S ^ n) := by
          push_cast
          rw [pow_succ S (n + 1), pow_succ S n]
          nlinarith [mul_nonneg (mul_nonneg hx hx) h1, mul_nonneg (mul_nonneg hx hS) h1,
            mul_nonneg hn (mul_nonneg (mul_nonneg hx hx) h1)]
      _ ≤ (S + x) * (S + x) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (S + x) ^ (n + 1 + 1) := by rw [pow_succ (S + x) (n + 1), mul_comm]

/-- `e_k ≤ S^k / k!`. -/
theorem esymm_le {α : Type*} [DecidableEq α] (P : Finset α) (g : α → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p) (k : ℕ) :
    ∑ T ∈ P.powersetCard k, ∏ p ∈ T, g p ≤ (∑ p ∈ P, g p) ^ k / (k.factorial : ℝ) := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
  | insert a P ha ih =>
    have hgP : ∀ p ∈ P, 0 ≤ g p := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a P)
    have hS : 0 ≤ ∑ p ∈ P, g p := Finset.sum_nonneg hgP
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image]
        · have h2 : ∑ T ∈ P.powersetCard k, ∏ p ∈ insert a T, g p =
              g a * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, g p := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro T hT
            have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
            rw [Finset.prod_insert haT]
          rw [h2, Finset.sum_insert ha]
          have i1 := ih hgP (k + 1)
          have i2 := ih hgP k
          have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
          have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
            push_cast [Nat.factorial_succ]
            ring
          have key := pow_add_mul_le_add_pow hS hga k
          calc ∑ T ∈ P.powersetCard (k + 1), ∏ p ∈ T, g p +
                g a * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, g p
              ≤ (∑ p ∈ P, g p) ^ (k + 1) / ((k + 1).factorial : ℝ) +
                g a * ((∑ p ∈ P, g p) ^ k / (k.factorial : ℝ)) := by
                exact add_le_add i1 (mul_le_mul_of_nonneg_left i2 hga)
            _ = ((∑ p ∈ P, g p) ^ (k + 1) + ((k : ℝ) + 1) * g a * (∑ p ∈ P, g p) ^ k) /
                ((k + 1).factorial : ℝ) := by
                rw [hfac]
                field_simp
            _ ≤ (g a + ∑ p ∈ P, g p) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                rw [add_comm (g a)]
                exact key
        · intro T hT U hU hTU
          have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).1 h)
          have haU : a ∉ U := fun h => ha ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU)).1 h)
          have := congrArg (fun X => Finset.erase X a) hTU
          simpa [Finset.erase_insert haT, Finset.erase_insert haU] using this
      · rw [Finset.disjoint_left]
        intro T hT hT'
        rw [Finset.mem_image] at hT'
        obtain ⟨U, _, rfl⟩ := hT'
        exact ha ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self a U))

/-- For a squarefree `g` and `F` multiplicative on the divisors of `g`, the sum of `F` over the
divisors with exactly `k` prime factors is at most `(Σ_(p ∣ g) F p)^k / k!`. -/
theorem sum_divisors_omega_le {g : ℕ} (hg : Squarefree g) (F : ℕ → ℝ)
    (hF : ∀ s ⊆ g.primeFactors, F (∏ p ∈ s, p) = ∏ p ∈ s, F p)
    (hF0 : ∀ p ∈ g.primeFactors, 0 ≤ F p) (k : ℕ) :
    ∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card = k), F e ≤
      (∑ p ∈ g.primeFactors, F p) ^ k / (k.factorial : ℝ) := by
  rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hg]
  have h : ∀ s ∈ g.primeFactors.powerset,
      (if (∏ p ∈ s, p).primeFactors.card = k then F (∏ p ∈ s, p) else 0) =
        if s ∈ g.primeFactors.powersetCard k then ∏ p ∈ s, F p else 0 := by
    intro s hs
    have hs' := Finset.mem_powerset.mp hs
    rw [card_primeFactors_prod_of_subset hs', hF s hs']
    simp only [Finset.mem_powersetCard, hs', true_and]
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter]
  have hsub : g.primeFactors.powerset.filter (fun s => s ∈ g.primeFactors.powersetCard k) =
      g.primeFactors.powersetCard k := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    tauto
  rw [hsub]
  exact esymm_le _ F hF0 k

end KcShiftP71.TypeI
