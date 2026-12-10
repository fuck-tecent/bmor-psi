import Mathlib

theorem Conjectures.Cuts.Refuteffb26ef724351c9e72cd4903 : ¬ (by
    classical
    exact ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      (∀ S : Finset G, (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) → 3 * S.card ≤ Fintype.card G) ∧
      (∀ (H : Finset G) (e : G),
        (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) → (0 : G) ∈ H → (∀ x ∈ H, -x ∈ H) →
        3 * H.card = Fintype.card G → e ∉ H →
        ∃ S : Finset G, (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) ∧ S.card = Fintype.card G / 3)) := by
  intro h
  have hfree : ∀ x ∈ ({1} : Finset (ZMod 2)), ∀ y ∈ ({1} : Finset (ZMod 2)),
      x + y ∉ ({1} : Finset (ZMod 2)) := by
    intro x hx y hy
    have hx1 : x = 1 := Finset.mem_singleton.mp hx
    have hy1 : y = 1 := Finset.mem_singleton.mp hy
    subst x
    subst y
    intro hmem
    exact (by decide : (1 : ZMod 2) + 1 ≠ 1) (Finset.mem_singleton.mp hmem)
  have hbad : (3 : ℕ) ≤ 2 := by
    simpa only [Finset.card_singleton, ZMod.card, Nat.mul_one] using
      (h (ZMod 2)).1 ({1} : Finset (ZMod 2)) hfree
  exact (by decide : ¬ (3 : ℕ) ≤ 2) hbad
