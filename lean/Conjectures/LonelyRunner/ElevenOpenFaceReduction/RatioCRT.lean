import Conjectures.LonelyRunner.TwoGridsCommonParameter

namespace EFace

theorem crt (q u w : Fin 2 → ℕ)
    (hw : ∀ t, 0 < q t ∧ Nat.Coprime (u t) (q t) ∧ u t*w t % q t = 1 % q t) :
    let G := Nat.gcd (q 0) (q 1)
    let score : ℕ → ℕ → ℕ → ℕ → ℤ := fun L U l r =>
      ∑ y ∈ Finset.Ico L U,
        let p : ℤ := ((u 1 * w 0 * y : ℕ) : ℤ)
        ((r : ℤ) - 1 - p) / (G : ℤ) + (p - (l : ℤ)) / (G : ℤ) + 1
    ∀ L U l r, L < U → U ≤ q 0 → l < r → r ≤ q 1 →
      (0 < score L U l r ↔ ∃ k : ℕ,
        L ≤ u 0*k % q 0 ∧ u 0*k % q 0 < U ∧ l ≤ u 1*k % q 1 ∧ u 1*k % q 1 < r) := by
  intro G score L U l r hLU hU hlr hr
  have ex := (Conjectures.LonelyRunner.TwoGridsCommonParameter
    (q 0) (q 1) (u 0) (u 1) (w 0) L U l r (hw 0).1 (hw 1).1
    (hw 0).2.1 (hw 1).2.1 (hw 0).2.2 hLU.le hU hlr.le hr).2.2.1
  unfold score
  rw [Finset.sum_Ico_eq_sub _ hLU.le, sub_pos]
  exact ex.symm

end EFace
