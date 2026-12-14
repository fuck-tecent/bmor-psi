import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctClone
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctEnds

/- Three weighted duplications in the four-slot construction of smooth.
Only products of distinct grid labels are tested against the majorant. -/

namespace GBDiag.Oct
open Finset Clone
open scoped BigOperators

private theorem three_steps {c x y z t b : ℝ} (hc : 0 ≤ c)
    (hx : x^2 ≤ c*y) (hy : y^2 ≤ c*z) (hz : z^2 ≤ c*t) (ht : |t| ≤ b) :
    |x|^8 ≤ c^7*b := by
  calc
    |x|^8 = (x^2)^4 := by rw [show 8 = 2*4 by decide,pow_mul,sq_abs]
    _ ≤ (c*y)^4 := pow_le_pow_left₀ (sq_nonneg _) hx _
    _ = c^4 * (y^2)^2 := by ring
    _ ≤ c^4 * (c*z)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hy _) (by positivity)
    _ = c^6 * z^2 := by ring
    _ ≤ c^6 * (c*t) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = c^7 * t := by ring
    _ ≤ c^7 * b := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) (by positivity)

theorem strong {G : Type} [Fintype G] [AddCommGroup G] {ρ : G → ℝ} {η : ℝ}
    (hlf : Grid ρ η) (h : Edge → Trip G → ℝ) (hh : Admissible ρ h) :
    |𝔼 y : Trip G, (ρ (∑ i, y i) - 1) * (dens h y)^2|^8 ≤ (1+η)^7 * (256 * η) := by
  obtain ⟨W,hW⟩ := major_of_admissible hh
  have hη : 0 ≤ η := (abs_nonneg _).trans (hlf.2 ∅)
  have h₀ := value_step (i := 0) (S := ∅) hlf hW (by decide)
  have h₁ := value_step (i := 1) (S := {0}) hlf hW (by decide)
  have h₂ := value_step (i := 2) (S := {1,0}) hlf hW (by decide)
  rw [show insert 2 ({1,0} : Finset (Fin 3)) = univ by decide] at h₂
  rw [← value_empty ρ h W]
  exact three_steps (by positivity) h₀ h₁ h₂ (value_full hlf h W)

end GBDiag.Oct
