import Mathlib

theorem Conjectures.Goldbach.R20ZmodUnitPairCountZero : (by
    classical
    exact ∀ (n : ℕ) [NeZero n],
      ((Finset.univ : Finset (ZMod n × ZMod n)).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = 0)).card = Nat.totient n) := by
  intro n _
  rw [← ZMod.card_units_eq_totient n]
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun p => p.2.1.unit
      invFun := fun u => ⟨((u : ZMod n), -((u : ZMod n))), u.isUnit, u.isUnit.neg, add_neg_cancel _⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩⟩
    have hyx : y = -x := eq_neg_of_add_eq_zero_right hxy
    apply Subtype.ext
    simp only [Subtype.coe_mk, Prod.mk.injEq]
    constructor
    · exact IsUnit.unit_spec hx
    · rw [IsUnit.unit_spec hx, hyx]
  · intro u
    exact Units.ext (IsUnit.unit_spec u.isUnit)

