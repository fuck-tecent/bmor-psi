import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Boundary

open GaussDisk GaussianChen Finset
open scoped Classical
noncomputable section
namespace Ac05

theorem union_bad (X : ℝ) (hx : 1 ≤ X) :
    (((disk X).filter (fun z => z ≠ 0 ∧ ¬Squarefree z)).card : ℝ) ≤
      ∑ p ∈ gPrimaryPrimes ⌊X⌋₊, (((disk (X / (N p)^2)).erase 0).card : ℝ) := by
  let M (p : G) := ((disk (X / (N p)^2)).erase 0).image (fun w => p^2 * w)
  have hs : (disk X).filter (fun z => z ≠ 0 ∧ ¬Squarefree z) ⊆
      (gPrimaryPrimes ⌊X⌋₊).biUnion M := by
    intro z hz
    obtain ⟨hz,hz₀,hsq⟩ := mem_filter.mp hz
    rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hz₀] at hsq
    push Not at hsq
    obtain ⟨r,hr,hdiv⟩ := hsq
    let p := primary r
    have hp : IsPrimaryPrime p :=
      isPrimaryPrime_primary (UniqueFactorizationMonoid.irreducible_iff_prime.mp hr)
    have hpr : p ∣ r := (primary_associated r).dvd
    have hd : p^2 ∣ z := by rw [sq]; exact (mul_dvd_mul hpr hpr).trans hdiv
    have hpd : p ∣ z := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
    have hN := (N_dvd hz₀ hpd).trans (mem_disk.mp hz)
    rw [N_nat] at hN
    have hpm : p ∈ gPrimaryPrimes ⌊X⌋₊ :=
      mem_gPrimaryPrimes.mpr ⟨hp,(Nat.le_floor_iff (zero_le_one.trans hx)).mpr hN⟩
    obtain ⟨w,rfl⟩ := hd
    have hp₀ := N_pos hp.2.ne_zero
    refine mem_biUnion.mpr ⟨p,hpm,mem_image.mpr ⟨w,mem_erase.mpr
      ⟨right_ne_zero_of_mul hz₀,mem_disk.mpr ?_⟩,rfl⟩⟩
    rw [le_div_iff₀ (by positivity),mul_comm,← N_pow,← N_mul]
    exact mem_disk.mp hz
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun p _ => Nat.cast_le.mpr card_image_le

theorem shift_bad (X : ℝ) (hx : 1 ≤ X) :
    (((disk X).filter (fun z => z + 1 ≠ 0 ∧ ¬Squarefree (z + 1))).card : ℝ) ≤
      (((disk X).filter (fun z => z ≠ 0 ∧ ¬Squarefree z)).card : ℝ) + 100 * Real.sqrt X := by
  let B := (disk X).filter (fun z => z ≠ 0 ∧ ¬Squarefree z)
  let T := (disk X).filter (fun z => z + 1 ≠ 0 ∧ ¬Squarefree (z + 1))
  have hs : T ⊆ B.image (fun z => z-1) ∪ misses X 1 := by
    intro z hz
    obtain ⟨hz,hbad⟩ := mem_filter.mp hz
    by_cases hi : z + 1 ∈ disk X
    · exact mem_union_left _ (mem_image.mpr ⟨z+1,mem_filter.mpr ⟨hi,hbad⟩,add_sub_cancel_right z 1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,hi⟩)
  have hm : (T.card:ℝ) ≤ (B.card:ℝ) + (misses X 1).card := by
    exact_mod_cast ((card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right card_image_le _)))
  have h1 : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hx
  have h2 := misses_count (zero_le_one.trans hx) le_rfl h1
    (show ‖GaussDisk.ι 1‖ ≤ 1 by simp)
  rw [mul_one] at h2
  exact hm.trans (add_le_add le_rfl h2)

end Ac05
