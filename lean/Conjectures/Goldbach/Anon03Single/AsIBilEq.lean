import Conjectures.Goldbach.Anon03Single.AsIExpandDefs
import Conjectures.Goldbach.Anon03Single.AsIBox
import Conjectures.Goldbach.Anon03Single.AsIBilReindex
import Conjectures.Goldbach.Anon03Single.AsIBigEq

open Finset
namespace ASingle.TI

/-- Split the complete range of moduli into two consecutive intervals. -/
private lemma bil_partition {R Q : ℕ} (hR : R ≤ Q) (X h : ℕ) (P : Finset ℕ)
    (σ G : ℕ → ℂ) (a : ℕ → ℕ → ℝ) :
    bil X h P σ G (big 0 Q a h) =
      bil X h P σ G (big 0 R a h) + bil X h P σ G (big R Q a h) := by
  unfold bil big
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_Ioc_consecutive _ (Nat.zero_le R) hR, Complex.ofReal_add, mul_add]

/-- The representation by one marked prime produces the full Ramanujan expansion
after reindexing the cofactor and summing the box weights. -/
lemma repr_eq {X h z S W Q R : ℕ} (hX : 1 ≤ X) (hh : 1 ≤ h)
    (hQ : S*S*W*W ≤ Q) (hR : R ≤ Q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime h) (σ G : ℕ → ℂ) :
    combos z S W h X (repr P σ G) =
      bil X h P σ (divwt P G) (big 0 R (amp z S W h) h) +
      bil X h P σ (divwt P G) (big R Q (amp z S W h) h) := by
  rw [← bil_partition hR]
  calc
    _ = ∑ i ∈ box z S W h, ∑ p ∈ P, ∑ t ∈ Icc 1 (endpt X h p),
        σ p * divwt P G t * ((if scale i ∣ p*t+h then wt i else 0 : ℝ) : ℂ) := by
      unfold combos repr
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      let F := fun t => σ p * divwt P G t
      change (wt i : ℂ) * (∑ m ∈ Ioc 0 ((X - 1) / scale i),
        if p ∣ scale i * m - h ∧ 1 ≤ scale i * m - h then F ((scale i * m - h) / p) else 0) = _
      rw [repr_reindex hX hh (scale_pos hi) (hP p hp).1 F, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      split_ifs
      · exact mul_comm _ _
      · rw [Complex.ofReal_zero, mul_zero, mul_zero]
    _ = _ := by
      unfold bil
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_box_eq_big hQ (hP p hp).2 t, Complex.ofReal_sum, mul_sum]

end ASingle.TI
