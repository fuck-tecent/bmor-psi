import Conjectures.Goldbach.AlpogeResearchOcticBoundary.ORPlane

namespace Goldbach.Boundary

open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R]

def digit (x : ℤ) : Prop := ∃ r : ℤ, x = 32*r ∨ x = 32*r+1 ∨ x = 32*r-1

theorem digit_eighth (a : ℕ) : digit ((a:ℤ)^8) := by
  rcases Nat.even_or_odd a with ⟨k,h⟩|⟨k,h⟩
  · subst a
    exact ⟨8*(k:ℤ)^8,.inl (by push_cast;ring)⟩
  have h₂ : ∃ r : ℤ, (a:ℤ)^2 = 1+8*r := by
    subst a
    rcases Nat.even_or_odd k with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact ⟨2*(t:ℤ)^2+t,by push_cast;ring⟩
    · exact ⟨2*(t:ℤ)^2+3*t+1,by push_cast;ring⟩
  obtain ⟨r,hr⟩ := h₂
  refine ⟨r+12*r^2+64*r^3+128*r^4,.inr (.inl ?_)⟩
  rw [show (a:ℤ)^8=((a:ℤ)^2)^4 by ring,hr]
  ring

theorem digit.neg {x : ℤ} (h : digit x) : digit (-x) := by
  obtain ⟨r,he⟩ := h
  exact ⟨-r,by omega⟩

def pairCases (x y : ℤ) : Prop :=
  (2 ∣ x ∧ 2 ∣ y ∧ 32 ∣ x+y ∧ 32 ∣ x*y) ∨
  (32 ∣ x+y ∧ 32 ∣ x*y+1) ∨ ((x+y) % 4=2 ∧ x*y % 2=1) ∨ (x+y) % 2=1

theorem classify {x y : ℤ} (hx : digit x) (hy : digit y) : pairCases x y := by
  unfold pairCases
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  rcases hr with rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl <;> ring_nf <;> omega

theorem even_fourth (m : ℤ) (h : 2 ∣ m^4) : 2 ∣ m := by
  by_contra he
  have ht : m=2*(m/2)+1 := by omega
  generalize m/2 = t at ht
  rw [ht] at h
  ring_nf at h
  omega

theorem quartic_eight {m p t : ℤ} (h : quartic m p t=0) : 8 ∣ m := by
  unfold quartic at h
  have h₀ : 2 ∣ m^4 := by ring_nf at h; omega
  obtain ⟨x,rfl⟩ := even_fourth m h₀
  have h₁ : 2 ∣ x^4 := by ring_nf at h; omega
  obtain ⟨y,rfl⟩ := even_fourth x h₁
  have h₂ : 2 ∣ y^4 := by ring_nf at h; omega
  have := even_fourth y h₂
  omega

end
end Goldbach.Boundary
