import Mathlib

namespace FiniteActualBudget

theorem imprimitive_of_equal_totient {d q : ℕ} [NeZero d] [NeZero q]
    (hdq : d ∣ q) (hlt : d < q) (heq : d.totient = q.totient)
    (χ : DirichletCharacter ℂ q) : ¬χ.IsPrimitive := by
  classical
  let f := DirichletCharacter.changeLevel (R := ℂ) hdq
  have hinj : Function.Injective f := DirichletCharacter.changeLevel_injective hdq
  have hc : Nat.card (DirichletCharacter ℂ d) = Nat.card (DirichletCharacter ℂ q) := by
    simpa only [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using heq
  obtain ⟨ψ, rfl⟩ := ((Nat.bijective_iff_injective_and_card f).2 ⟨hinj,hc⟩).2 χ
  intro hp
  change (DirichletCharacter.changeLevel hdq ψ).conductor = q at hp
  rw [DirichletCharacter.conductor_changeLevel] at hp
  have hle := Nat.le_of_dvd (NeZero.pos d) ψ.conductor_dvd_level
  omega

theorem imprimitive_small {q : ℕ} [NeZero q] (h3 : 3 ≤ q) (h24 : q ≤ 24)
    (h2 : q % 4 = 2) (χ : DirichletCharacter ℂ q) : ¬χ.IsPrimitive := by
  have h : ∀ n : Fin 25, 3 ≤ n.val → n.val % 4 = 2 →
      n.val / 2 ∣ n.val ∧ (n.val / 2).totient = n.val.totient := by decide
  obtain ⟨hd,he⟩ := h ⟨q,by omega⟩ h3 h2
  letI : NeZero (q/2) := ⟨by omega⟩
  exact imprimitive_of_equal_totient (q:=q) (d:=q/2) hd (by omega) he χ
end FiniteActualBudget
