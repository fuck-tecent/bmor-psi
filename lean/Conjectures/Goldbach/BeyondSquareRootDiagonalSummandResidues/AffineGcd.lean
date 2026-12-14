import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

/- Distinct linear combinations have a common divisor controlled by
their determinant and the gcd of the original two coordinates. -/
namespace GBDiag.Bessel
open Finset

theorem gcd_affine_dvd (C i j h g : ℤ) :
    (Int.gcd (C * (i*h+g)) (C * (j*h+g)) : ℤ) ∣
      C * (i - j) * (h.gcd g : ℤ) := by
  let a := C * (i*h+g)
  let b := C * (j*h+g)
  let d : ℤ := a.gcd b
  have hu : d ∣ C * (i - j) * h := by
    rw [show C * (i - j) * h = a - b by unfold a b; ring]
    exact dvd_sub (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  have hv : d ∣ C * (i - j) * g := by
    rw [show C * (i - j) * g = i * b - j * a by unfold a b; ring]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) i)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) j)
  change d ∣ C * (i - j) * (h.gcd g : ℤ)
  rw [Int.gcd_eq_gcd_ab h g, mul_add, ← mul_assoc _ h, ← mul_assoc _ g]
  exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _)

theorem gcd_affine {B C L G i j : ℕ} {h g : ℤ}
    (hi : i ∈ band B) (hj : j ∈ band B) (hij : i ≠ j)
    (hg : h.gcd g ≤ G) (hl : ∀ d : ℕ, 0 < d → d ≤ C * B * G → d ∣ L)
    (hC : 0 < C) (hne : (C:ℤ)*(i*h+g) ≠ 0) :
    Int.gcd ((C:ℤ)*(i*h+g)) ((C:ℤ)*(j*h+g)) ∣ L := by
  apply hl _ (Int.gcd_pos_of_ne_zero_left _ hne)
  have hp : 0 < h.gcd g := by
    by_cases hh : h = 0
    · subst h
      have hg' : g ≠ 0 := by
        intro e
        simp [e] at hne
      simpa only [Int.gcd_def, Int.natAbs_zero, Nat.gcd_zero_left] using
        Int.natAbs_pos.mpr hg'
    exact Int.gcd_pos_of_ne_zero_left _ hh
  have hd := Int.natCast_dvd.mp (gcd_affine_dvd C i j h g)
  rw [Int.natAbs_mul, Int.natAbs_mul] at hd
  simp only [Int.natAbs_natCast] at hd
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  have hp' : 0 < ((i:ℤ)-j).natAbs := by omega
  have hb : ((i:ℤ)-j).natAbs ≤ B := by omega
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hC hp') hp) hd).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hg)

end GBDiag.Bessel
