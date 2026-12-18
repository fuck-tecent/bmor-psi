import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Grafos

/-! Erdős problem 592: the frozen statement fails at γ = ω + 2. The countercolouring is
`Particion592.Rangos.por_primero` (first band refined, ξ = 1), adapted from
github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f). This file only matches the frozen statement. -/

open Ordinal Particion592.Rangos in
theorem Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2 : ¬ ((
letI := Classical.propDecidable;
let Ramsey (α β : Ordinal.{0}) : Prop := ∀ red : SimpleGraph (Ordinal.ToType α),
  (∃ s : Set (Ordinal.ToType α), red.IsClique s ∧
      @Ordinal.type (Set.Elem s) (· < ·) inferInstance = β) ∨
  (∃ s : Set (Ordinal.ToType α), (Compl.compl red).IsClique s ∧ Cardinal.mk (Set.Elem s) = 3);
∀ γ : Ordinal.{0}, Ordinal.card γ ≤ Cardinal.aleph0 →
  (∃ a b c : Ordinal.{0}, c ≤ b ∧ b ≤ a ∧
      γ = Ordinal.omega0 ^ a + Ordinal.omega0 ^ b + Ordinal.omega0 ^ c) →
  Ramsey (Ordinal.omega0 ^ (Ordinal.omega0 ^ γ)) (Ordinal.omega0 ^ (Ordinal.omega0 ^ γ))
)) := by
  intro h
  have card : Ordinal.card (ω ^ (1 : Ordinal.{0}) + ω ^ (0 : Ordinal.{0}) + ω ^ (0 : Ordinal.{0})) ≤
      Cardinal.aleph0 := by
    rw [opow_one, opow_zero, card_add, card_add, card_omega0, card_one]
    simp
  have F := (por_primero (ξ := 1) (η := 0) (ζ := 0) (de_cardinal card) zero_le le_rfl one_pos
    (by rw [opow_one]; exact one_lt_omega0)).grafos
  obtain ⟨R, B, c, r, b⟩ := F
  rcases h _ card ⟨1, 0, 0, le_rfl, zero_le, rfl⟩ R with ⟨s, hs, ht⟩ | ⟨s, hs, hc⟩
  · exact r s hs ht
  · exact b s (by rw [← c.compl_eq]; exact hs) hc
