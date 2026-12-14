import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Euler104

/- Based on andrewli06's discriminant -164 proof, Goldbach commit
1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac (Apache-2.0).
Here the sieve is refined for the six ideal classes of discriminant -104. -/

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors
open Mine41 Real

def side (L : ℝ) : ℕ := ⌊exp (52995/10000*L)⌋₊

def precision (L : ℝ) := exp (-L/4000)

theorem side_height {L : ℝ} (hL : 1024 ≤ L) :
    1 ≤ side L ∧ exp (52995/10000*L) ≤ 2 * (side L:ℝ) ∧ (side L:ℝ) ≤ exp (52995/10000*L) := by
  have he : 2 ≤ exp (52995/10000*L) := by linarith [add_one_le_exp (52995/10000*L)]
  have hl : exp (52995/10000*L) < side L + 1 := Nat.lt_floor_add_one _
  refine ⟨Nat.le_floor (by norm_num;linarith), by linarith,Nat.floor_le (exp_pos _).le⟩

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Real

theorem area_uniform {L : ℝ} (hL : 100000000 ≤ L) {I : Idl} (hi : I ≠ 0)
    (hI : (I.absNorm:ℝ) ≤ exp (10598/1000*L)) (r : O ⧸ I) (c : ℤ) :
    |(I.absNorm:ℝ) * (fibre I r c (side L)).card - (side L:ℝ)^2| ≤
      precision L * (side L:ℝ)^2 := by
  obtain ⟨_,h,_⟩ := side_height (by linarith : 1024 ≤ L)
  apply area_error hi r c (exp_le_one_iff.mpr (by linarith))
  have hh : sqrt I.absNorm ≤ exp (5299/1000*L) := by
    rw [sqrt_le_iff]
    refine ⟨(exp_pos _).le,?_⟩
    rw [sq,← exp_add,show 5299/1000*L+5299/1000*L=10598/1000*L by ring]
    exact hI
  have he : 504 ≤ exp (1/4000*L) := by linarith [add_one_le_exp (1/4000*L)]
  have h1 := mul_le_mul he hh (sqrt_nonneg _) (exp_pos _).le
  rw [← exp_add,show 1/4000*L+5299/1000*L = -L/4000+52995/10000*L by ring,exp_add] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left h (exp_pos (-L/4000)).le]

def space (L : ℝ) := box (side L) (side L)

theorem side_unbounded : Tendsto side atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 52995/10000)))

theorem height {L : ℝ} (hL : 100000000 ≤ L) {a : R} (h : a ∈ space L) {z : R}
    (hz : |z.re| ≤ (side L:ℤ)) (hi : |z.im| < (side L:ℤ)) :
    1 < (prin (z-a)).absNorm ∧
      ((prin (z-a)).absNorm:ℝ) ≤ exp (106/10*L) := by
  obtain ⟨_,h1,h2⟩ := side_height (by linarith : 1024 ≤ L)
  change a ∈ box _ _ at h
  rw [mem_box] at h
  rw [abs_le] at hz
  rw [abs_lt] at hi
  have hn : (2:ℤ) ≤ side L := by
    have he : (2:ℝ) ≤ side L := by linarith [add_one_le_exp (52995/10000*L)]
    exact_mod_cast he
  have hb : |(z-a).re| ≤ 3 * (side L:ℤ) ∧ |(z-a).im| ≤ 3 * (side L:ℤ) := by
    change |z.re-a.re| ≤ _ ∧ |z.im-a.im| ≤ _
    rw [abs_le,abs_le]
    omega
  have b1 : |((z-a).re:ℝ)| ≤ 3 * (side L:ℝ) := by exact_mod_cast hb.1
  have b2 : |((z-a).im:ℝ)| ≤ 3 * (side L:ℝ) := by exact_mod_cast hb.2
  constructor
  · have hne : (z-a).im ≤ -1 := by change z.im-a.im ≤ _;omega
    have h3 : (1:ℤ) < (prin (z-a)).absNorm := by
      rw [norm_prin]
      nlinarith [sq_nonneg (z-a).re]
    exact_mod_cast h3
  rw [norm_cast]
  have he : 243 ≤ exp (1/1000*L) := by linarith [add_one_le_exp (1/1000*L)]
  have h3 := mul_le_mul he (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2)
    (sq_nonneg _) (exp_pos _).le
  rw [sq (exp _),← exp_add,← exp_add,show 1/1000*L+(52995/10000*L+52995/10000*L) = 106/10*L by ring] at h3
  have h4 := pow_le_pow_left₀ (abs_nonneg _) b1 2
  have h5 := pow_le_pow_left₀ (abs_nonneg _) b2 2
  rw [sq_abs] at h4 h5
  linarith only [h3,h4,h5]

end Disc104.Fine
end
