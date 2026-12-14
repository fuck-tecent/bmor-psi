import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RectApprox
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Collision

namespace GBDiag
noncomputable section
open Finset GreenTao
open scoped BigOperators

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- The size of the main term depends on local pair collisions.
    Only indices whose sieve support can involve the prime need be tested. -/
theorem rectMain_bound (W : σ → ℕ) (R : ℕ) (hR : 1 ≤ R) (Pr : Finset ℕ)
    (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) R, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (α : ℕ → Finset σ → ℝ) (e : ℕ → ℕ) (he : ∀ p ∈ Pr, e p ≤ 2)
    (hα0 : ∀ p ∈ Pr, α p ∅ = 1)
    (hα1 : ∀ p ∈ Pr, ∀ A : Finset σ, (∀ s ∈ A, ¬ p ∣ W s) →
      A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ p ∈ Pr, ∀ A : Finset σ, (∀ s ∈ A, ¬ p ∣ W s) →
      2 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / (p : ℝ) ^ e p) :
    |rectMain W R Pr α - 1| ≤
      ∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e p) - 1 :=
  mixedCollision W R hR Pr hPr hcov α e he hα0 hα1 hα2

/-- A mixed Selberg linear forms estimate on a translated integer rectangle.
    A pair count is required only at the good primes, where the exponent is two. -/
theorem rectForms (W : σ → ℕ) (Z M : ℕ) (hZ : 1 ≤ Z) (hM : 1 ≤ M)
    (I : ι → Finset ℤ) (hI : ∀ i, ∃ a b : ℤ, I i = Icc a b)
    (hl : ∀ i, M ≤ (I i).card)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) Z, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (L : σ → (ι → ℤ) → ℤ) (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p)
    (hcast : ∀ p ∈ Pr, ∀ s y, (L s y : ZMod p) = Lp p s (fun i => (y i : ZMod p)))
    (e : ℕ → ℕ) (he : ∀ p ∈ Pr, e p ≤ 2)
    (hone : ∀ p ∈ Pr, ∀ [NeZero p], ∀ s, ¬ p ∣ W s →
      ((univ.filter (fun z => Lp p s z = 0)).card : ℝ) / (p:ℝ)^Fintype.card ι = 1 / p)
    (htwo : ∀ p ∈ Pr, ∀ [NeZero p], 2 ≤ e p → ∀ s t, s ≠ t → ¬ p ∣ W s → ¬ p ∣ W t →
      ((univ.filter (fun z => Lp p s z = 0 ∧ Lp p t z = 0)).card : ℝ) /
        (p:ℝ)^Fintype.card ι ≤ 1 / (p:ℝ)^2) :
    |(𝔼 y ∈ Fintype.piFinset I, ∏ s, nu (W s) Z (L s y)) - 1| ≤
      (∏ p ∈ Pr, (1 + (36 : ℝ)^Fintype.card σ / (p:ℝ)^e p) - 1) +
        2^Fintype.card ι * (Z:ℝ)^(5 * Fintype.card σ) / M := by
  let α : ℕ → Finset σ → ℝ := fun p A =>
    if h : p = 0 then 0 else
      letI : NeZero p := ⟨h⟩
      ((univ.filter (fun z => ∀ s ∈ A, Lp p s z = 0)).card : ℝ) / (p:ℝ)^Fintype.card ι
  have hα : ∀ p, ∀ [NeZero p], ∀ A : Finset σ,
      ((univ.filter (fun z => ∀ s ∈ A, Lp p s z = 0)).card : ℝ) /
        (p:ℝ)^Fintype.card ι = α p A := by
    intro p _ A
    simp only [α, NeZero.ne p, ↓reduceDIte]
  have hα0 : ∀ p ∈ Pr, α p ∅ = 1 := by
    intro p hp
    have hp0 := (hPr p hp).pos
    have : NeZero p := ⟨hp0.ne'⟩
    rw [← hα p ∅]
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      Finset.card_univ, Fintype.card_fun, ZMod.card, Nat.cast_pow]
    exact div_self (by positivity)
  have hα1 : ∀ p ∈ Pr, ∀ A : Finset σ, (∀ s ∈ A, ¬ p ∣ W s) →
      A.card = 1 → α p A = 1 / p := by
    intro p hp A hact hA
    have : NeZero p := ⟨(hPr p hp).ne_zero⟩
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hA
    rw [← hα p {s}]
    simp only [Finset.mem_singleton, forall_eq]
    exact hone p hp s (hact s (Finset.mem_singleton_self _))
  have hα2 : ∀ p ∈ Pr, ∀ A : Finset σ, (∀ s ∈ A, ¬ p ∣ W s) →
      2 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / (p : ℝ)^e p := by
    intro p hp A hact hA
    have : NeZero p := ⟨(hPr p hp).ne_zero⟩
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp hA
    rw [← hα p A]
    refine ⟨div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _), ?_⟩
    by_cases h2 : 2 ≤ e p
    · rw [le_antisymm (he p hp) h2]
      refine le_trans ?_ (htwo p hp h2 s t hst (hact s hs) (hact t ht))
      apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hu, hz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hu, hz s hs, hz t ht⟩
    · have he1 : e p ≤ 1 := by omega
      have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (hPr p hp).one_le
      have hpow : (p : ℝ)^e p ≤ (p : ℝ) := by
        simpa only [pow_one] using pow_le_pow_right₀ hp1 he1
      refine le_trans ?_ (one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hp1) _) hpow)
      rw [← hone p hp s (hact s hs)]
      apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hu, hz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hu, hz s hs⟩
  have hmain := rectMain_bound W Z hZ Pr hPr hcov α e he hα0 hα1 hα2
  have hrect := rectApprox W Z M hZ hM I hI hl Pr hPr hcov L Lp hcast α
    (fun p _ _ A _ => hα p A)
  rw [add_comm]
  exact (abs_sub_le _ (rectMain W Z Pr α) 1).trans (add_le_add hrect hmain)

end
end GBDiag
