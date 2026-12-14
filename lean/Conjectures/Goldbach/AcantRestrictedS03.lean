import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedS03 :
    (by
      classical
      exact ∀ B : Finset ℤ, (((((∅ : Finset ℤ)) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ∅) := by
  intro B
  simp
