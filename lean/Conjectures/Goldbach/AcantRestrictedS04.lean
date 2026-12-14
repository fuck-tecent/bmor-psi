import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedS04 : (by
  classical
  exact ∀ a : ℤ,
    (((({a} : Finset ℤ) ×ˢ ({a} : Finset ℤ)).filter
      (fun x : ℤ × ℤ => x.1 ≠ x.2)).image
        (fun x => x.1 + x.2)) = ∅) := by
  classical
  intro a
  ext z
  simp
