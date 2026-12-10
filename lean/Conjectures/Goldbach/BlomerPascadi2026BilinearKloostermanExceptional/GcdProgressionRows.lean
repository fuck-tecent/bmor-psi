import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.AnchoredQuarticDivisors

section

open scoped BigOperators

namespace BlomerPascadiResearch

private theorem sum_mapped_nat {A : Type*} (s : Finset A) (t : Finset ℕ)
    (f : A → ℕ) (g : ℕ → ℕ) (hf : Set.InjOn f (s : Set A)) (hmap : ∀ a ∈ s, f a ∈ t) :
    (∑ a ∈ s, g (f a)) ≤ ∑ k ∈ t, g k := by
  classical
  rw [← Finset.sum_image hf]
  apply Finset.sum_le_sum_of_subset
  intro k hk
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
  exact hmap a ha

/-- A row of nonzero gcd weights on a finite interval is bounded by two one-sided rows. -/
theorem interval_gcd_row (q L : ℕ) (hq : 0 < q) (i : Fin L) :
    (∑ j : Fin L, if j = i then 0 else q.gcd ((i.val : ℤ) - j.val).natAbs) ≤
      2 * (q.divisors.card * L) := by
  classical
  have split (j : Fin L) : (if j = i then 0 else q.gcd ((i.val : ℤ) - j.val).natAbs) =
      (if j < i then q.gcd (i.val - j.val) else 0) +
        (if i < j then q.gcd (j.val - i.val) else 0) := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · have he : (i.val : ℤ) - j.val = ((i.val - j.val : ℕ) : ℤ) :=
        (Int.natCast_sub (Nat.le_of_lt hj)).symm
      simp [hj, hj.ne, not_lt_of_ge hj.le, he]
    · simp
    · have he : (i.val : ℤ) - j.val = -((j.val - i.val : ℕ) : ℤ) := by
        rw [Int.natCast_sub (Nat.le_of_lt hj)]
        ring
      simp [hj, hj.ne', not_lt_of_ge hj.le, he]
  let I := Finset.Icc 1 L
  have hleft : (∑ j ∈ Finset.univ.filter (fun j : Fin L => j < i), q.gcd (i.val - j.val)) ≤
      ∑ k ∈ I, q.gcd k := by
    apply sum_mapped_nat
    · intro a ha b hb he
      have ha' : a.val < i.val := (Finset.mem_filter.mp ha).2
      have hb' : b.val < i.val := (Finset.mem_filter.mp hb).2
      apply Fin.ext
      change i.val - a.val = i.val - b.val at he
      omega
    · intro a ha
      have ha' : a.val < i.val := (Finset.mem_filter.mp ha).2
      exact Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
  have hright : (∑ j ∈ Finset.univ.filter (fun j : Fin L => i < j), q.gcd (j.val - i.val)) ≤
      ∑ k ∈ I, q.gcd k := by
    apply sum_mapped_nat
    · intro a ha b hb he
      have ha' : i.val < a.val := (Finset.mem_filter.mp ha).2
      have hb' : i.val < b.val := (Finset.mem_filter.mp hb).2
      apply Fin.ext
      change a.val - i.val = b.val - i.val at he
      omega
    · intro a ha
      have ha' : i.val < a.val := (Finset.mem_filter.mp ha).2
      exact Finset.mem_Icc.mpr ⟨by omega, by have := a.isLt; omega⟩
  simp_rw [split]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  exact (Nat.add_le_add (hleft.trans (positive_difference_gcd_sum q L hq))
    (hright.trans (positive_difference_gcd_sum q L hq))).trans_eq (two_mul _).symm

/-- A common translation has no effect on differences, and a step coprime to q
preserves all gcd weights. -/
theorem progression_gcd_row (q L d : ℕ) (hq : 0 < q) (hcop : d.Coprime q)
    (a : ℤ) (i : Fin L) :
    (∑ j : Fin L, if j = i then 0 else
      q.gcd ((a + d * (i.val : ℤ)) - (a + d * (j.val : ℤ))).natAbs) ≤
      2 * (q.divisors.card * L) := by
  have hr (j : Fin L) : q.gcd ((a + d * (i.val : ℤ)) - (a + d * (j.val : ℤ))).natAbs =
      q.gcd ((i.val : ℤ) - j.val).natAbs := by
    rw [show (a + d * (i.val : ℤ)) - (a + d * (j.val : ℤ)) =
      d * ((i.val : ℤ) - j.val) by ring, Int.natAbs_mul, Int.natAbs_natCast]
    exact hcop.gcd_mul_left_cancel_right _
  simpa only [hr] using interval_gcd_row q L hq i

end BlomerPascadiResearch

end
