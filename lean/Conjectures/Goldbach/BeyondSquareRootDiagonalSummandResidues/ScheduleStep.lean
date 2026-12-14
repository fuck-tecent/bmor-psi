import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleDefs
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.SmallShift
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.AffineGcd
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BesselDefs

/- The scale inequalities give uniform short translations of any pair of
distinct directions, on the part of the sample space with sufficiently
large steps and small common divisor. -/

namespace GBDiag.Schedule
open Finset
open scoped BigOperators
noncomputable section

theorem rad_ne (N : ℕ) : (rad N).Nonempty :=
  ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩

theorem band_ne {B : ℕ} (hB : 0 < B) : (band B).Nonempty :=
  ⟨B, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

theorem band_card (B : ℕ) : (band B).card = B := by
  rw [band, Nat.card_Ico]
  omega

theorem space_ne (Z Y : ℕ) {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) :
    (space Z Y P Q).Nonempty :=
  ((rad_ne Z).product (rad_ne Y)).product (((Bessel.seg_ne hP).product (Bessel.seg_ne hP)).product
    ((Bessel.seg_ne hQ).product (Bessel.seg_ne hQ)))

theorem expect_space (Z Y P Q : ℕ) (f : Sample → ℝ) :
    (𝔼 s ∈ space Z Y P Q, f s) =
    𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y, 𝔼 x ∈ seg P, 𝔼 x' ∈ seg P, 𝔼 y ∈ seg Q, 𝔼 y' ∈ seg Q,
      f ((h,g),(x,x'),(y,y')) := by
  simp only [space, expect_product]

variable {j B H Z Y P Q a b C N M L m : ℕ} {s : Sample}

theorem Regular.k_ne (h : Regular j a b C B s) {i : ℕ} (hi : i ∈ band B) :
    k j C s i ≠ 0 := by
  intro hzero
  have hprod : ∏ i ∈ band B, k j C s i = 0 := prod_eq_zero hi hzero
  apply h.2.2
  rw [disc, hprod, mul_zero]

theorem k_le (hY : B ≤ Y) (hZ : j = 3 → B * Z ≤ Y) (hs : s ∈ space Z Y P Q)
    {i : ℕ} (hi : i ∈ band B) :
    (k j C s i).natAbs ≤ 4 * C * Y := by
  obtain ⟨hh, hg⟩ := mem_product.mp (mem_product.mp hs).1
  obtain ⟨hh₁, hh₂⟩ := mem_Icc.mp hh
  obtain ⟨hg₁, hg₂⟩ := mem_Icc.mp hg
  have hi' := (mem_Ico.mp hi).2.le
  have hh' : B * (if j = 3 then s.1.1 else (1:ℤ)).natAbs ≤ Y := by
    split
    · exact (Nat.mul_le_mul_left B (show s.1.1.natAbs ≤ Z by omega)).trans (hZ ‹_›)
    · simpa using hY
  have ht : ((i : ℤ) * (if j = 3 then s.1.1 else 1)).natAbs ≤ 2*Y := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_right _ hi').trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hh')
  rw [k, Int.natAbs_mul, Int.natAbs_natCast, show 4*C*Y = C*(4*Y) by ring]
  apply Nat.mul_le_mul_left
  unfold step
  exact (Int.natAbs_add_le _ _).trans (by omega)

theorem Scales.residual (h : Scales B H Y C N M L m) (hB : 0 < B) (hN : 0 < N) :
    (H : ℝ) * (m : ℝ) ^ (1/2:ℝ) / (N : ℝ)^2 ≤ 1 / (B : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h.error

theorem Scales.shift (h : Scales B H Y C N M L m)
    (hB : 0 < B) (hC : 0 < C) (hY : B ≤ Y) (hZ : j = 3 → B*Z ≤ Y)
    (hs : s ∈ space Z Y P Q) (hr : Regular j a b C B s) (hw : Wide j B Y s)
    (i : ℕ) (hi : i ∈ band B) (l : ℕ) (hl : l ∈ band B) (hne : i ≠ l)
    (t : ℤ) (ht : t ∈ seg M) :
    ∃ x y : ℤ, k j C s i*x - k j C s l*y = ↑L*t ∧
      ((|x| + |y| : ℤ) : ℝ) ≤ (3/(B:ℝ))*N := by
  have hu : ∀ r ∈ band B, (k j C s r).natAbs * B ≤ N :=
    fun r h₀ => (Nat.mul_le_mul_right _ (k_le hY hZ hs h₀)).trans h.short
  refine Bessel.small_shift_of_bounds (hr.k_ne hi) (hr.k_ne hl) ?_ hB
    (hu i hi) (hu l hl) ?_ t ht
  · have hg : (if j = 3 then s.1.1 else (1:ℤ)).gcd s.1.2 ≤ B^2 := by
      split
      · exact hw.1
      · simpa [Int.gcd_def] using Nat.one_le_pow 2 B hB
    exact Bessel.gcd_affine hi hl hne hg h.div hC (hr.k_ne hi)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < B^4 by positivity)
    calc
      _ = B^5 * (L * M) := by ring
      _ ≤ C * Y * N := h.spread
      _ ≤ C * (B^4 * (step j s l).natAbs) * N :=
        Nat.mul_le_mul_right N (Nat.mul_le_mul_left C (hw.2 l hl))
      _ = B^4 * ((k j C s l).natAbs * N) := by
        rw [k, Int.natAbs_mul, Int.natAbs_natCast]
        ring

end
end GBDiag.Schedule
