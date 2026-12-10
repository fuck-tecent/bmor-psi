import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.ConditionalDifference

open Finset Real
open scoped BigOperators Pointwise NNReal
namespace ShortIntervalExceptions.Spectrum
noncomputable section

lemma entropy_reflected (P : Law) : entropy (reflected P) = entropy P := by
  simp only [entropy,atoms_reflected,wt_reflected,Finset.sum_neg_index,neg_neg]

lemma reflected_twice (P : Law) : reflected (reflected P) = P := by
  ext a
  change wt (reflected (reflected P)) a = wt P a
  rw [wt_reflected,wt_reflected,neg_neg]

lemma ruzsa_symmetric (X Y : Law) : ruzsaDistance Y X=ruzsaDistance X Y := by
  have h : reflected (difference X Y) = difference Y X := by
    simp [difference,reflected_convolution,reflected_twice,mul_comm]
  simp only [ruzsaDistance,← h,entropy_reflected,add_comm (entropy X) (entropy Y)]

lemma ruzsa_nonnegative (X Y : Law) (hX : total X=1) (hY : total Y=1) :
    0 ≤ ruzsaDistance X Y := by
  have hx := entropy_mul_mono (reflected Y) X ((total_reflected Y).trans hY)
  have hy := entropy_mul_mono X (reflected Y) hX
  rw [entropy_reflected] at hy
  rw [mul_comm (reflected Y) X] at hx
  unfold ruzsaDistance difference
  linarith

/-- Smoothing the double sum by an independent reflected law, then applying
diminishing increments, bounds its entropy growth by twice the distance. -/
theorem doubling_le_twice_distance (U V : Law) (hU : total U=1) (hV : total V=1) :
    entropy (U*U)-entropy U ≤ 2*ruzsaDistance U V := by
  have hm := entropy_mul_mono (reflected V) (U*U) ((total_reflected V).trans hV)
  rw [mul_comm (reflected V) _,mul_assoc] at hm
  have hd := diminishing U (reflected V) U hU hU
  rw [entropy_reflected] at hd
  unfold ruzsaDistance difference
  linarith only [hm,hd]

theorem joint_doubling (X Y : Law) (hX : total X=1) (hY : total Y=1) (n : ℕ) :
    jointGain X Y (2*n) - jointGain X Y n ≤ 4*ruzsaDistance (X^n) (Y^n) := by
  have hx := doubling_le_twice_distance (X^n) (Y^n) (total_pow X hX n) (total_pow Y hY n)
  have hy := doubling_le_twice_distance (Y^n) (X^n) (total_pow Y hY n) (total_pow X hX n)
  rw [ruzsa_symmetric (X^n) (Y^n)] at hy
  simp only [jointGain,entropyGain,two_mul,pow_add]
  linarith only [hx,hy]

/-- The growth part of (79) from a minimizing pair and its initial bound. -/
theorem growth_for_minimizer (A : Finset ℤ) (X Y : Law)
    (hX : total X=1) (hY : total Y=1) (hxA : atoms X ⊆ A) (hyA : atoms Y ⊆ A)
    {D : ℝ} (hD : 1 ≤ Real.log D) (hDp : 0 < D) (hbase : ruzsaDistance X Y ≤ 3*D)
    (hmin : ∀ P Q : Law, total P=1 → total Q=1 → atoms P ⊆ A → atoms Q ⊆ A →
      ruzsaDistance X Y+(1/(2000*Real.log D))*(distUniform X A+distUniform Y A) ≤
      ruzsaDistance P Q+(1/(2000*Real.log D))*(distUniform P A+distUniform Q A))
    {n : ℕ} (hn : 1 ≤ n) (hN : (n:ℝ) ≤ D^8) :
    entropyGain X n ≤ (400*D)*Real.log n := by
  let b := fun k : ℕ => ruzsaDistance (X^k) (Y^k)
  have hb : b 1=ruzsaDistance X Y := by simp [b]
  apply growth_of_distance X Y hX hY b hD hDp (hb.symm ▸ ruzsa_nonnegative X Y hX hY)
    (hb.symm ▸ hbase) _ _ hn hN
  · intro k hk
    rw [hb]
    have hlam : 0 ≤ 1/(2000*Real.log D) := by apply div_nonneg <;> linarith
    exact distance_for_minimizer A X Y hX hY hxA hyA hlam hmin hk
  · intro k _
    have h := joint_doubling X Y hX hY k
    have hnneg := ruzsa_nonnegative (X^k) (Y^k) (total_pow X hX k) (total_pow Y hY k)
    dsimp [b]
    linarith only [h,hnneg]

end
end ShortIntervalExceptions.Spectrum
