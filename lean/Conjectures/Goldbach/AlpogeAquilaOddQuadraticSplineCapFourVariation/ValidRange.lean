import Mathlib

namespace AquilaSpline
namespace KernelCert

def validRange (f : ℕ → Bool) (a b : ℕ) : Prop := ∀ k, a ≤ k → k < b → f k = true

theorem validRange_list {f : ℕ → Bool} {a b : ℕ}
    (h : (List.range (b-a)).all (fun r ↦ f (a+r)) = true) : validRange f a b := by
  intro k hk hl
  have hr : k-a ∈ List.range (b-a) := List.mem_range.mpr (by omega)
  have he := List.all_eq_true.mp h _ hr
  simpa only [Nat.add_sub_of_le hk] using he

theorem validRange_join {f : ℕ → Bool} {a b c : ℕ} (h₁ : validRange f a b) (h₂ : validRange f b c) :
    validRange f a c := by
  intro k hk hl
  by_cases h : k < b
  · exact h₁ k hk h
  · exact h₂ k (by omega) hl

end KernelCert
end AquilaSpline
