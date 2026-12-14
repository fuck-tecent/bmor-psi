import Mathlib
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Normalize
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Three
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Four

theorem Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates : (by
  classical
  exact
    let arc : ZMod 401 → ZMod 401 → Finset (ZMod 401) := fun v s =>
      Finset.univ.filter (fun x : ZMod 401 => (v * x - s).val < 41)
    let lo : (ZMod 401 → ℕ) → ℕ := fun f =>
      (Finset.univ : Finset (ZMod 401)).inf' ⟨0, Finset.mem_univ 0⟩ f
    let score : (Fin 11 → ZMod 401) → Finset (Fin 11) →
        (Fin 11 → ZMod 401) → ℕ := fun v A s =>
      let U := A.biUnion (fun i : Fin 11 => arc (v i) (s i))
      (41 * A.card - U.card) + (Finset.univ : Finset (Fin 11)).sum (fun r : Fin 11 =>
        if r ∈ A then 0 else lo (fun h : ZMod 401 => (U ∩ arc (v r) h).card))
    let Q : Finset (Fin 11) := {0, 6, 8, 10}
    let separation : (Fin 11 → ZMod 401) → Prop := fun v =>
      (∀ A : Finset (Fin 11), A.card = 3 →
        ∃ s : Fin 11 → ZMod 401, score v A s ≤ 50) ∧
      (∀ s : Fin 11 → ZMod 401, 51 ≤ score v Q s)
    let v₁ : Fin 11 → ZMod 401 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 71]
    let v₂ : Fin 11 → ZMod 401 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 135, 150]
    separation v₁ ∧ separation v₂) := by
  classical
  intro arc lo score Q separation v₁ v₂
  exact ⟨⟨TF.three1, TF.recover TF.v₁ TF.nz₁ TF.four1⟩,
    ⟨TF.three2, TF.recover TF.v₂ TF.nz₂ TF.four2⟩⟩
