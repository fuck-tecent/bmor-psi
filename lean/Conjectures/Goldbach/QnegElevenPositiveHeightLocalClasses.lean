import Mathlib

theorem Conjectures.Goldbach.QnegElevenPositiveHeightLocalClasses : (by
  classical
  exact
    let norm := fun x y : ℕ => x^2+x*y+3*y^2
    let ok := fun (a b : ℕ) => ∃ j ∈ Finset.Ico 1 b, ∃ x ∈ Finset.range 6,
      ∃ z ∈ Finset.range 6, (x+z) % 6 = a % 6 ∧
        (norm x j).Coprime 6 ∧ (norm z (b-j)).Coprime 6
    ∀ a b : ℕ, 2 ≤ b →
      (ok a b ↔ ((b=2 ∧ a % 3=2) ∨ (b=3 ∧ a % 3=0) ∨
        (b=4 ∧ a % 6 ≠ 1) ∨ 5 ≤ b))) := by
  intro norm ok a b hb
  have table : ∀ u : Fin 6, ∀ v : Fin 11, 2 ≤ v.val →
      (ok u.val v.val ↔ ((v.val = 2 ∧ u.val % 3 = 2) ∨
        (v.val = 3 ∧ u.val % 3 = 0) ∨
        (v.val = 4 ∧ u.val % 6 ≠ 1) ∨ 5 ≤ v.val)) := by
    dsimp only [ok, norm]
    decide
  have liftHeight (x s t : ℕ) (hst : Nat.ModEq 6 s t)
      (h : (norm x s).Coprime 6) : (norm x t).Coprime 6 := by
    have hx : Nat.ModEq 6 x x := rfl
    have hc : Nat.ModEq 6 3 3 := rfl
    have he : norm x s % 6 = norm x t % 6 :=
      ((hx.pow 2).add (hx.mul hst)).add (hc.mul (hst.pow 2))
    simpa only [Nat.Coprime, Nat.gcd_comm (norm x s) 6,
      Nat.gcd_comm (norm x t) 6, Nat.gcd_rec 6 (norm x s),
      Nat.gcd_rec 6 (norm x t), he] using h
  let u : Fin 6 := ⟨a % 6, by omega⟩
  by_cases hsmall : b < 11
  · have hs := table u ⟨b, hsmall⟩ hb
    change ok (a % 6) b ↔ _ at hs
    have ha : (a % 6) % 3 = a % 3 := by omega
    simpa only [u, ok, Nat.mod_mod, ha] using hs
  · let v := 5 + (b - 5) % 6
    have hv : 5 ≤ v := by dsimp [v]; omega
    have hw : v < 11 := by dsimp [v]; omega
    have hv₂ : 2 ≤ v := le_trans (by decide : 2 ≤ 5) hv
    have hs := (table u ⟨v, hw⟩ hv₂).2 (Or.inr (Or.inr (Or.inr hv)))
    constructor
    · intro _
      exact Or.inr (Or.inr (Or.inr (by omega)))
    · intro _
      obtain ⟨j, hj, x, hx, z, hz, ha, h₁, h₂⟩ := hs
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
      change j < v at hj₂
      refine ⟨j, Finset.mem_Ico.mpr ⟨hj₁, by omega⟩, x, hx, z, hz,
        ?_, h₁, liftHeight z (v-j) (b-j) ?_ h₂⟩
      · simpa only [u, Nat.mod_mod] using ha
      · change (v-j) % 6 = (b-j) % 6
        dsimp only [v] at hj₂ ⊢
        omega
