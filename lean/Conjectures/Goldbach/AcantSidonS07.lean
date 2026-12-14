import Mathlib

theorem Conjectures.Goldbach.AcantSidonS07 : (by
  classical
  exact ∀ a d : ℤ, d ≠ 0 → ¬ (∀ a₁ ∈ ({a,a+d,a+2*d} : Finset ℤ), ∀ b₁ ∈ ({a,a+d,a+2*d} : Finset ℤ), ∀ c₁ ∈ ({a,a+d,a+2*d} : Finset ℤ), ∀ d₁ ∈ ({a,a+d,a+2*d} : Finset ℤ), a₁+b₁=c₁+d₁ → Multiset.ofList [a₁,b₁]=Multiset.ofList [c₁,d₁])) := by
  intro a d hd h
  have he := h a (by simp) (a+2*d) (by simp) (a+d) (by simp) (a+d) (by simp) (by ring)
  have hm : a ∈ Multiset.ofList [a, a+2*d] := by simp
  rw [he] at hm
  simp at hm
  omega
