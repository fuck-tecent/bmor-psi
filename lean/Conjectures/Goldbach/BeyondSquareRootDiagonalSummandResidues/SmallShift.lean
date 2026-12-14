import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

namespace GBDiag.Bessel
open Finset

/-- Reduce the first Bezout coefficient modulo the second increment.
The second estimate is left in product form over the integers. -/
theorem short_bezout {a b u : ℤ} (hb : b ≠ 0) (hg : (a.gcd b : ℤ) ∣ u) :
    ∃ x y : ℤ, a*x - b*y = u ∧ |x| < |b| ∧ |b| * |y| ≤ |a| * |b| + |u| := by
  obtain ⟨t,rfl⟩ := hg
  let s := a.gcdA b * t
  let x := s % b
  let y := -(a.gcdB b * t) - a * (s / b)
  have he : a * x - b * y = (a.gcd b : ℤ) * t := by
    unfold x y
    rw [Int.emod_def, Int.gcd_eq_gcd_ab]
    unfold s
    ring
  have hx : |x| < |b| := by
    rw [abs_of_nonneg (show 0 ≤ x from Int.emod_nonneg _ hb), ← Int.natCast_natAbs]
    exact Int.emod_lt s hb
  refine ⟨x,y,he,hx,?_⟩
  calc
    |b| * |y| = |a*x - (a.gcd b : ℤ) * t| := by rw [← he, sub_sub_cancel, abs_mul]
    _ ≤ |a*x| + |(a.gcd b : ℤ)*t| := abs_sub _ _
    _ ≤ |a| * |b| + |(a.gcd b : ℤ) * t| := by
      rw [abs_mul a x]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hx.le (abs_nonneg a)) _

theorem small_shift {a b : ℤ} (_ha : a ≠ 0) (hb : b ≠ 0) {L M N : ℕ}
    (hg : a.gcd b ∣ L) {β : ℝ}
    (hβ : (a.natAbs : ℝ) + b.natAbs + (L : ℝ) * M / b.natAbs ≤ β*N)
    (m : ℤ) (hm : m ∈ seg M) :
    ∃ x y : ℤ, a*x - b*y = ↑L*m ∧ ((|x| + |y| : ℤ) : ℝ) ≤ β*N := by
  obtain ⟨x,y,he,hx,hy⟩ := short_bezout (a := a) hb
    (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hg) m)
  refine ⟨x,y,he,?_⟩
  obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
  have hpos : 0 < (b.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
  have hbnd : |b| * |y| ≤ |a| * |b| + (L : ℤ) * M := by
    rw [abs_mul (L : ℤ) m, abs_of_nonneg (Int.natCast_nonneg L),
      abs_of_nonneg (show 0 ≤ m by omega)] at hy
    exact hy.trans (add_le_add_right (mul_le_mul_of_nonneg_left hm₂ (Int.natCast_nonneg L)) _)
  rw [← Int.natCast_natAbs b, ← Int.natCast_natAbs a] at hbnd
  rw [← Int.natCast_natAbs b] at hx
  have hxr : ((|x| : ℤ) : ℝ) ≤ b.natAbs := by
    simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hx.le
  have hyr : (b.natAbs : ℝ) * ((|y| : ℤ) : ℝ) ≤
      a.natAbs * (b.natAbs : ℝ) + L * (M : ℝ) := by
    simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_add] using
      (Int.cast_le (R := ℝ)).mpr hbnd
  have hy' : ((|y| : ℤ) : ℝ) ≤ (a.natAbs : ℝ) + L * (M : ℝ) / b.natAbs := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hpos]
    linarith
  rw [Int.cast_add]
  apply le_trans _ hβ
  rw [add_comm (a.natAbs : ℝ) (b.natAbs : ℝ), add_assoc]
  exact add_le_add hxr hy'

theorem small_shift_of_bounds {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) {L M N B : ℕ}
    (hg : a.gcd b ∣ L) (hB : 0 < B) (hu : a.natAbs * B ≤ N) (hv : b.natAbs * B ≤ N)
    (hM : B * (L * M) ≤ b.natAbs * N) (m : ℤ) (hm : m ∈ seg M) :
    ∃ x y : ℤ, a*x - b*y = ↑L*m ∧ ((|x| + |y| : ℤ) : ℝ) ≤ (3/(B:ℝ))*N := by
  refine small_shift ha hb hg ?_ m hm
  have hBr : 0 < (B : ℝ) := by exact_mod_cast hB
  have hbr : 0 < (b.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
  have h₁ : (a.natAbs : ℝ) ≤ N / (B : ℝ) :=
    (le_div_iff₀ hBr).mpr (by exact_mod_cast hu)
  have h₂ : (b.natAbs : ℝ) ≤ N / (B : ℝ) :=
    (le_div_iff₀ hBr).mpr (by exact_mod_cast hv)
  have h₃ : (L : ℝ) * M / b.natAbs ≤ (N : ℝ) / (B : ℝ) := by
    rw [div_le_div_iff₀ hbr hBr, mul_comm, mul_comm (N : ℝ)]
    exact_mod_cast hM
  calc
    _ ≤ N / (B : ℝ) + N / (B : ℝ) + N / (B : ℝ) := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

end GBDiag.Bessel
