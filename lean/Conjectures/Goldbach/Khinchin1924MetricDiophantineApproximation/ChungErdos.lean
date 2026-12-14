import Mathlib
-- Adapted from Khintchine1924MetricDiophantineApproximation/ChungErdos.lean, Apache-2.0.

open MeasureTheory Filter Topology

namespace Khinchin1924Aux

theorem chung_erdos {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (s : Finset ℕ) :
    (∑ n ∈ s, (μ (A n)).toReal) ^ 2 ≤
      (μ (⋃ n ∈ s, A n)).toReal * ∑ n ∈ s, ∑ m ∈ s, (μ (A n ∩ A m)).toReal := by
  classical
  let U := ⋃ n ∈ s, A n
  let I := fun (B : Set Ω) => B.indicator (1 : Ω → ℝ)
  let f := fun x => ∑ n ∈ s, I (A n) x
  have hU : MeasurableSet U := MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hA n
  have hnonneg (B : Set Ω) (x : Ω) : 0 ≤ I B x := by
    by_cases hx : x ∈ B <;> simp [I, hx]
  have hLp (B : Set Ω) (hB : MeasurableSet B) : MemLp (I B) 2 μ :=
    (memLp_const (1 : ℝ)).indicator hB.nullMeasurableSet
  have hint (B : Set Ω) (hB : MeasurableSet B) : Integrable (I B) μ :=
    (integrable_const (1 : ℝ)).indicator hB
  have hmass (B : Set Ω) (hB : MeasurableSet B) : (∫ x, I B x ∂μ) = (μ B).toReal :=
    integral_indicator_one hB
  have hmul (B C : Set Ω) (x : Ω) : I B x * I C x = I (B ∩ C) x :=
    (congrFun (Set.inter_indicator_one (M₀ := ℝ) (s := B) (t := C)) x).symm
  have htotal : (∫ x, f x ∂μ) = ∑ n ∈ s, (μ (A n)).toReal := by
    unfold f
    rw [integral_finsetSum s (fun n _ => hint _ (hA n))]
    simp only [hmass _ (hA _)]
  have hpair (x : Ω) : f x ^ 2 = ∑ n ∈ s, ∑ m ∈ s, I (A n ∩ A m) x := by
    unfold f
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum, hmul]
  have hsecond : (∫ x, f x ^ 2 ∂μ) = ∑ n ∈ s, ∑ m ∈ s, (μ (A n ∩ A m)).toReal := by
    simp_rw [hpair]
    rw [integral_finsetSum s (fun n _ => integrable_finsetSum s
      (fun m _ => hint _ ((hA n).inter (hA m))))]
    simp_rw [integral_finsetSum s (fun m _ => hint _ ((hA _).inter (hA m))),
      hmass _ ((hA _).inter (hA _))]
  have hsupport (x : Ω) : I U x * f x = f x := by
    unfold f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hsub : A n ⊆ U := Set.subset_iUnion_of_subset n (Set.subset_iUnion_of_subset hn (fun _ h => h))
    rw [hmul, Set.inter_eq_right.mpr hsub]
  have hU_sq (x : Ω) : I U x ^ 2 = I U x := by rw [sq, hmul, Set.inter_self]
  have hfLp : MemLp f 2 μ := memLp_finsetSum s fun n _ => hLp _ (hA n)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (hnonneg U))
    (Eventually.of_forall (show ∀ x, 0 ≤ f x from fun x =>
      Finset.sum_nonneg fun n _ => hnonneg (A n) x))
    (by simpa using hLp U hU) (by simpa using hfLp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hsupport, hU_sq, hmass U hU,
    htotal, hsecond] at hcs
  have hsums : 0 ≤ ∑ n ∈ s, (μ (A n)).toReal := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hpairs : 0 ≤ ∑ n ∈ s, ∑ m ∈ s, (μ (A n ∩ A m)).toReal :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  simpa only [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt hpairs] using
    pow_le_pow_left₀ hsums hcs 2

end Khinchin1924Aux
