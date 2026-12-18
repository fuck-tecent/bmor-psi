import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Goldbach.Gs09ShortCapacity : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    let W := fun r k a : ℕ => 0<Q r a ∧ k*Q r a<r ∧ 4*(r-Q r (a+1))<r
    let S := fun r k : ℕ => (Finset.Ico 2 k).filter (fun a => W r k a)
    ∀ r k : ℕ, Nat.Prime r → 2≤k → 2*(S r k).card≤k-1) := by
  classical
  intro Q W S r k _ hk
  have hmem (a : ℕ) (ha : a ∈ S r k) : (2 ≤ a ∧ a < k) ∧ W r k a := by
    exact ⟨Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
  have hd : Disjoint (S r k) ((S r k).image Nat.succ) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have hlo : 2 * Q r (a + 1) < r :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) (hmem _ hx).2.2.1
    have hhi : 4 * (r - Q r (a + 1)) < r := (hmem a ha).2.2.2
    omega
  have hs : S r k ∪ (S r k).image Nat.succ ⊆ Finset.Icc 2 k := by
    intro x hx
    apply Finset.mem_Icc.mpr
    rcases Finset.mem_union.mp hx with ha | hb
    · exact ⟨(hmem x ha).1.1, (hmem x ha).1.2.le⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨Nat.le_succ_of_le (hmem a ha).1.1, (hmem a ha).1.2⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Nat.succ_injective,
    Nat.card_Icc] at hc
  omega
