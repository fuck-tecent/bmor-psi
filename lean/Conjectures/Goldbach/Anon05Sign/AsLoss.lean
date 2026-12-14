import Conjectures.Goldbach.Anon05Sign.AsTwist
import Conjectures.Goldbach.Anon05Sign.AsABase
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
namespace As05


lemma re_sq_bound (z : ℂ) (hz : ‖z‖ ≤ 1) :
    1 - (z^2).re ≤ 4 * (1 + z.re) := by
  have hn : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hz
  rw [sq,Complex.mul_re]
  nlinarith [sq_nonneg (z.re + 1)]

theorem twist_loss_eq (χ : Fn) (m : ℤ) (t X : ℝ) (hx : 0 ≤ X) :
    B2.twistLoss X Lf 0 χ m t =
    (∑ p ∈ gPrimeBall ⌊X⌋₊, (1 + (wave χ m t p).re) / N p) / 4 := by
  have hi (p : G) : p ∈ gPrimeBall ⌊X⌋₊ ↔ Prime p ∧ B2.N p ≤ X := by
    change p ∈ gPrimeBall ⌊X⌋₊ ↔ Prime p ∧ N p ≤ X
    rw [mem_gPrimeBall, N_nat, Nat.le_floor_iff hx]
  unfold B2.twistLoss
  rw [tsum_eq_sum (s := gPrimeBall ⌊X⌋₊) (fun p h => ite_eq_right (mt (hi p).mpr h))]
  congr 1
  apply sum_congr rfl
  intro p hp
  have h := (hi p).mp hp
  rw [ite_eq_left h,Lf_prime h.1,wave,ite_eq_right h.1.ne_zero,rot_eq]
  have ht : -Complex.I * (((↑((0:ℕ):ℝ) : ℂ) + ↑m) * ↑(Complex.arg (ι p)) +
      (t:ℂ) * ↑(log (B2.N p))) =
      star (Complex.I * (↑((m:ℝ)*(ι p).arg + 2*t*log ‖ι p‖) : ℂ)) := by
    rw [show B2.N p = ‖ι p‖^2 from N_sq p, Real.log_pow]
    simp
    ring
  rw [ht,Complex.star_def,Complex.exp_conj,neg_one_mul,
    neg_mul,←map_mul,Complex.neg_re,Complex.conj_re,sub_neg_eq_add]
  rfl

theorem square_loss (X : ℝ) (hx : 0 ≤ X) {q : G} {χ : Fn} {m : ℤ}
    (h : Twist q χ m) (t : ℝ) :
    (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, (1 - (wave (fun z => χ z ^ 2) (2*m) (2*t) p).re)/N p) ≤
      16 * B2.twistLoss X Lf 0 χ m t := by
  rw [twist_loss_eq χ m t X hx,show ∀ u : ℝ, 16 * (u/4) = 4*u by intro u; ring]
  have hs : gPrimaryPrimes ⌊X⌋₊ ⊆ gPrimeBall ⌊X⌋₊ := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_gPrimaryPrimes.mp hp
    exact mem_gPrimeBall.mpr ⟨hp.2,he⟩
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => ?_))
  · apply sum_le_sum
    intro p hp
    rw [wave_sq,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (re_sq_bound _ (wave_bound h t p)) (N_nn p)
  · have hu := (abs_le.mp ((Complex.abs_re_le_norm _).trans (wave_bound h t p))).1
    exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (N_nn p))

end As05
