import Mathlib

theorem Conjectures.Goldbach.AcantReprS10 : (by
  classical
  exact ∀ (A B : Finset ℤ) (n : ℤ), n ∉ (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2)) → (((A) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card = 0) := by
  classical
  aesop
