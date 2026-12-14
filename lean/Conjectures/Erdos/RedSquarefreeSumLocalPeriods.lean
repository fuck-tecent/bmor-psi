import Mathlib

open Finset

theorem Conjectures.Erdos.RedSquarefreeSumLocalPeriods : (by
  classical
  exact
    (∀ A : Finset ℕ, (∀ a ∈ A, ∀ b ∈ A, Squarefree (a+b)) →
      (∀ a ∈ A, Odd a) ∧
      ∀ p : ℕ, Nat.Prime p → Odd p →
        2*(A.image (fun a => a % (p^2))).card + 1 ≤ p^2) ∧
    (∀ B : ℕ, ∃ D : ℕ, 0 < D ∧ ∃ A : Finset ℕ, A ⊆ Finset.range D ∧
      A.Nonempty ∧ ∀ a b : ℕ, a % D ∈ A → b % D ∈ A →
        ∀ p : ℕ, Nat.Prime p → p ≤ B → ¬ p^2 ∣ (a+b))) := by
  constructor
  · intro A hA
    constructor
    · intro a ha
      by_contra! h
      obtain ⟨k,hk⟩ := h
      apply Nat.squarefree_iff_prime_squarefree.mp (hA a ha a ha) 2 Nat.prime_two
      exact ⟨k, by omega⟩
    intro p hp _
    let n := p^2
    have hn : 0 < n := pow_pos hp.pos _
    let S := A.image (fun a => a % n)
    have avoid (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) : ¬ n ∣ a+b := by
      unfold n
      rw [sq]
      exact Nat.squarefree_iff_prime_squarefree.mp (hA a ha b hb) p hp
    have e (x : ℕ) (hx : x ∈ S) : 0 < x ∧ x < n := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      refine ⟨Nat.pos_of_ne_zero (fun h => ?_),Nat.mod_lt a hn⟩
      have hd := Nat.dvd_of_mod_eq_zero h
      exact avoid a ha a ha (dvd_add hd hd)
    let f := fun x : ℕ => n-x
    have hi : Set.InjOn f ↑S := by
      intro x hx y hy he
      have := e x hx
      have := e y hy
      unfold f at he
      omega
    have hd : Disjoint S (S.image f) := by
      apply disjoint_left.2
      intro x hx h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      have ht := e y hy
      have hxy : x+y = n := by unfold f at he; omega
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact avoid a ha b hb ((((Nat.mod_modEq a n).add
        (Nat.mod_modEq b n)).dvd_iff (dvd_refl n)).mp (by rw [hxy]))
    have hs : S ∪ S.image f ⊆ Ico 1 n := by
      intro x hx
      rw [mem_Ico]
      rcases mem_union.mp hx with h|h
      · exact e x h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      have := e y hy
      unfold f
      omega
    have hc := card_le_card hs
    rw [card_union_of_disjoint hd,card_image_of_injOn hi,Nat.card_Ico] at hc
    change 2*S.card+1 ≤ n
    omega
  · intro B
    let D := 2*B.factorial^2
    have h : 1 < D := by
      have : 0 < B.factorial ^ 2 := pow_pos (Nat.factorial_pos _) _
      unfold D
      omega
    refine ⟨D,by omega,{1},singleton_subset_iff.mpr (mem_range.mpr h),
      singleton_nonempty _,?_⟩
    intro a b ha hb p hp hB hd
    have e (x : ℕ) (hx : x % D ∈ ({1} : Finset ℕ)) : Nat.ModEq D x 1 := by
      change x % D = 1 % D
      rw [Nat.mod_eq_of_lt h]
      exact mem_singleton.mp hx
    have hh : p^2 ∣ D := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
      (Nat.dvd_factorial hp.pos hB) 2) _
    have he := ((((e a ha).add (e b hb)).dvd_iff hh).mp hd)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1+1)
      (by nlinarith [hp.two_le] : 1+1 < p^2)) he
