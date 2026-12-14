import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.BohrBox

/-!
Positivity of absolutely convergent Fourier sums on discrete frequencies.

If the real total were negative, all finite sums containing some fixed
finite set F would be uniformly negative. In a positive quadratic form
on B, all the columns indexed by A contain these frequencies. The
remaining columns have a common absolute bound. The small relative
size of the boundary B ∖ A gives a contradiction.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace CesOsc

namespace Bohr

variable {G : Type*} [AddCommGroup G]

private theorem column [DecidableEq G] (B : Finset G) (f : G → ℝ) (j : G) :
    ∑ i ∈ B, f (i - j) = ∑ u ∈ B.image (fun i => i - j), f u := by
  rw [sum_image]
  exact fun _ _ _ _ h => sub_left_inj.mp h

/-- For a real summable function it suffices to test the quadratic
form on the indicators of finite sets. -/
theorem hasSum_nonneg {f : G → ℝ} {s : ℝ} (hs : HasSum f s)
    (hp : ∀ B : Finset G, 0 ≤ ∑ j ∈ B, ∑ i ∈ B, f (i - j)) : 0 ≤ s := by
  classical
  by_contra! hneg
  let δ := -s / 2
  have hδ : 0 < δ := by unfold δ; linarith
  have ht : Tendsto (fun S : Finset G => ∑ u ∈ S, f u) atTop (𝓝 s) := hs
  obtain ⟨F,hF⟩ := eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (by unfold δ; linarith : s < -δ)))
  let C := (∑' u, ‖f u‖) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => norm_nonneg _) zero_lt_one
  obtain ⟨A,B,hAB,hadd,hcard⟩ :=
    exists_boxes F (show 1 < 1 + δ / C from lt_add_of_pos_right _ (div_pos hδ hC))
  let col := fun j => ∑ i ∈ B, f (i - j)
  have hinside (j : G) (hj : j ∈ A) : col j ≤ -δ := by
    unfold col
    rw [column]
    apply le_of_lt
    apply hF
    intro u hu
    exact mem_image.mpr ⟨j + u,hadd j hj u hu,add_sub_cancel_left _ _⟩
  have hout (j : G) : col j ≤ C := by
    unfold col
    rw [column]
    calc
      _ ≤ ∑ u ∈ B.image (fun i => i - j), ‖f u‖ :=
        sum_le_sum (fun _ _ => Real.le_norm_self _)
      _ ≤ ∑' u, ‖f u‖ := hs.summable.norm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
      _ ≤ C := le_add_of_nonneg_right zero_le_one
  have hsum : 0 ≤ (#(B \ A) : ℝ) * C + (#A : ℝ) * (-δ) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul]
    calc
      0 ≤ ∑ j ∈ B, col j := hp B
      _ = (∑ j ∈ B \ A, col j) + ∑ j ∈ A, col j := (sum_sdiff hAB).symm
      _ ≤ _ := add_le_add (sum_le_card_nsmul _ _ _ (fun j _ => hout j))
        (sum_le_card_nsmul _ _ _ hinside)
  rw [card_sdiff_of_subset hAB, Nat.cast_sub (card_le_card hAB)] at hsum
  apply hcard.not_ge
  rw [mul_add, mul_one, ← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ hC]
  linarith

theorem ph_mul_star (i j t : ℝ) : ph i t * star (ph j t) = ph (i - j) t := by
  unfold ph
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, sub_mul, Complex.ofReal_sub, sub_mul]
  simp [sub_eq_add_neg]

theorem summable_ph {a : ℝ → ℂ} (hs : Summable a) (t : ℝ) :
    Summable (fun u => a u * ph u t) := by
  apply Summable.of_norm
  simpa only [norm_mul, ph, Complex.norm_exp_ofReal_mul_I, mul_one] using hs.norm

end Bohr

/-- A summable positive definite function on the additive group of
real frequencies has nonnegative Fourier sum at every real argument. -/
theorem Positive.tsum_ph_nonneg {a : ℝ → ℂ} (ha : Positive a) (hs : Summable a) (t : ℝ) :
    0 ≤ (∑' u : ℝ, a u * ph u t).re := by
  apply Bohr.hasSum_nonneg (Complex.hasSum_re (Bohr.summable_ph hs t).hasSum)
  intro B
  rw [sum_comm]
  have h := ha B (fun i => ph i t)
  simp only [Complex.re_sum, Bohr.ph_mul_star] at h
  simpa only [mul_comm (ph _ t)] using h

end CesOsc
