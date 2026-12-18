import Mathlib

theorem Conjectures.EhMomentFrontier.EhTotientLowerPrimeFactors : (by
  classical
  exact ∀ q : ℕ, 0 < q →
    q ≤ (q.primeFactors.card + 1) * q.totient) := by
  intro q _
  have aux (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
      (∏ p ∈ s, p) ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s h ih =>
      have ha := hs a (Finset.mem_insert_self _ _)
      have hn : a ∉ s := fun h' => lt_irrefl a (h a h')
      have hh : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have sub : s ⊆ Finset.Ico 2 a := fun p hp => Finset.mem_Ico.mpr ⟨hh p hp, h p hp⟩
      have cs := Finset.card_le_card sub
      rw [Nat.card_Ico] at cs
      have step : a * (s.card + 1) ≤ (s.card + 1 + 1) * (a - 1) := by
        have e : a = a - 1 + 1 := by omega
        nlinarith [congrArg (fun n : ℕ => n * (s.card + 1)) e, show s.card + 1 ≤ a - 1 by omega]
      rw [Finset.prod_insert hn, Finset.prod_insert hn, Finset.card_insert_of_notMem hn]
      exact (Nat.mul_le_mul_left a (ih hh)).trans (by
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ step)
  have hp : ∀ p ∈ q.primeFactors, 2 ≤ p := fun _ h => (Nat.prime_of_mem_primeFactors h).two_le
  have hpos : 0 < ∏ p ∈ q.primeFactors, (p - 1) :=
    Finset.prod_pos fun p h => by have := hp p h; omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [← Nat.totient_mul_prod_primeFactors, mul_assoc]
  calc
    _ ≤ q.totient * ((q.primeFactors.card + 1) * ∏ p ∈ q.primeFactors, (p - 1)) :=
      Nat.mul_le_mul_left _ (aux _ hp)
    _ = _ := by ring

