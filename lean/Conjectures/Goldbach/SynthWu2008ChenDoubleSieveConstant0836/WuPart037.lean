import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart032
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart033

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DampedArctanMaximalPhaseSeparation

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators

noncomputable section

def phaseCosTwist (a : ℤ → ℂ) (t : ℝ) (m : ℤ) : ℂ :=
  a m * (Real.cos (t * Real.log (m : ℝ)) : ℂ)

def phaseSinTwist (a : ℤ → ℂ) (t : ℝ) (m : ℤ) : ℂ :=
  a m * (Real.sin (t * Real.log (m : ℝ)) : ℂ)

def phaseRankOneCharacterProduct
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb q : ℕ)
    (χ : PrimitiveCharacter q) : ℂ :=
  (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), a m * χ.1 (m : ZMod q)) *
    (∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), b n * χ.1 (n : ZMod q))

def dampedLogRectangularCharacterSum
    (a b : ℤ → ℂ) (y t : ℝ) (Ma Mb : ℤ) (Na Nb q : ℕ)
    (χ : PrimitiveCharacter q) : ℂ :=
  ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
    ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
      a m * b n * χ.1 ((m * n : ℤ) : ZMod q) *
        (Real.sin (t * Real.log (y / ((m * n : ℤ) : ℝ))) / t : ℂ)

theorem damped_log_term_eq_four_rankOne
    (a b : ℤ → ℂ) {y t : ℝ} {m n : ℤ} {q : ℕ}
    (χ : PrimitiveCharacter q) (hy : 0 < y) (hm : 0 < m) (hn : 0 < n)
    (_ht : 0 < t) :
    a m * b n * χ.1 ((m * n : ℤ) : ZMod q) *
        (Real.sin (t * Real.log (y / ((m * n : ℤ) : ℝ))) / t : ℂ) =
      (1 / (t : ℂ)) *
        (((Real.sin (t * Real.log y) : ℂ) *
              (phaseCosTwist a t m * χ.1 (m : ZMod q)) *
              (phaseCosTwist b t n * χ.1 (n : ZMod q))) -
          ((Real.cos (t * Real.log y) : ℂ) *
              (phaseSinTwist a t m * χ.1 (m : ZMod q)) *
              (phaseCosTwist b t n * χ.1 (n : ZMod q))) -
          ((Real.cos (t * Real.log y) : ℂ) *
              (phaseCosTwist a t m * χ.1 (m : ZMod q)) *
              (phaseSinTwist b t n * χ.1 (n : ZMod q))) -
          ((Real.sin (t * Real.log y) : ℂ) *
              (phaseSinTwist a t m * χ.1 (m : ZMod q)) *
              (phaseSinTwist b t n * χ.1 (n : ZMod q)))) := by
  rw [log_div_int_mul_eq_sub_log_sub_log hy hm hn]
  rw [show t * ((Real.log y - Real.log (m : ℝ)) - Real.log (n : ℝ)) =
      t * Real.log y - t * Real.log (m : ℝ) - t * Real.log (n : ℝ) by ring]
  rw [Real.sin_sub, Real.sin_sub, Real.cos_sub]
  simp only [phaseCosTwist, phaseSinTwist]
  rw [Int.cast_mul, map_mul]
  push_cast
  field_simp
  ring

theorem dampedLogRectangularCharacterSum_eq_four_rankOne
    (a b : ℤ → ℂ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t)
    (Ma Mb : ℤ) (Na Nb q : ℕ) (χ : PrimitiveCharacter q)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 0 < m)
    (hn : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 < n) :
    dampedLogRectangularCharacterSum a b y t Ma Mb Na Nb q χ =
      (1 / (t : ℂ)) *
        (((Real.sin (t * Real.log y) : ℂ) *
            phaseRankOneCharacterProduct (phaseCosTwist a t) (phaseCosTwist b t)
              Ma Mb Na Nb q χ) -
          ((Real.cos (t * Real.log y) : ℂ) *
            phaseRankOneCharacterProduct (phaseSinTwist a t) (phaseCosTwist b t)
              Ma Mb Na Nb q χ) -
          ((Real.cos (t * Real.log y) : ℂ) *
            phaseRankOneCharacterProduct (phaseCosTwist a t) (phaseSinTwist b t)
              Ma Mb Na Nb q χ) -
          ((Real.sin (t * Real.log y) : ℂ) *
            phaseRankOneCharacterProduct (phaseSinTwist a t) (phaseSinTwist b t)
              Ma Mb Na Nb q χ)) := by
  have hprod (c d : ℤ → ℂ) :
      phaseRankOneCharacterProduct c d Ma Mb Na Nb q χ =
        ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
          ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
            (c m * χ.1 (m : ZMod q)) * (d n * χ.1 (n : ZMod q)) := by
    unfold phaseRankOneCharacterProduct
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hmm
    rw [Finset.mul_sum]
  unfold dampedLogRectangularCharacterSum
  calc
    (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
        ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
          a m * b n * χ.1 ((m * n : ℤ) : ZMod q) *
            (Real.sin (t * Real.log (y / ((m * n : ℤ) : ℝ))) / t : ℂ)) =
      ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
        ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
          (1 / (t : ℂ)) *
            (((Real.sin (t * Real.log y) : ℂ) *
                (phaseCosTwist a t m * χ.1 (m : ZMod q)) *
                (phaseCosTwist b t n * χ.1 (n : ZMod q))) -
              ((Real.cos (t * Real.log y) : ℂ) *
                (phaseSinTwist a t m * χ.1 (m : ZMod q)) *
                (phaseCosTwist b t n * χ.1 (n : ZMod q))) -
              ((Real.cos (t * Real.log y) : ℂ) *
                (phaseCosTwist a t m * χ.1 (m : ZMod q)) *
                (phaseSinTwist b t n * χ.1 (n : ZMod q))) -
              ((Real.sin (t * Real.log y) : ℂ) *
                (phaseSinTwist a t m * χ.1 (m : ZMod q)) *
                (phaseSinTwist b t n * χ.1 (n : ZMod q)))) := by
        apply Finset.sum_congr rfl
        intro m hmm
        apply Finset.sum_congr rfl
        intro n hnn
        exact damped_log_term_eq_four_rankOne a b χ hy (hm m hmm) (hn n hnn) ht
    _ = _ := by
      rw [hprod, hprod, hprod, hprod]
      simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      ring

theorem norm_dampedLogRectangularCharacterSum_le_four_rankOne
    (a b : ℤ → ℂ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t)
    (Ma Mb : ℤ) (Na Nb q : ℕ) (χ : PrimitiveCharacter q)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 0 < m)
    (hn : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 < n) :
    ‖dampedLogRectangularCharacterSum a b y t Ma Mb Na Nb q χ‖ ≤
      (1 / t) *
        (|Real.sin (t * Real.log y)| *
            ‖phaseRankOneCharacterProduct (phaseCosTwist a t) (phaseCosTwist b t)
              Ma Mb Na Nb q χ‖ +
          |Real.cos (t * Real.log y)| *
            ‖phaseRankOneCharacterProduct (phaseSinTwist a t) (phaseCosTwist b t)
              Ma Mb Na Nb q χ‖ +
          |Real.cos (t * Real.log y)| *
            ‖phaseRankOneCharacterProduct (phaseCosTwist a t) (phaseSinTwist b t)
              Ma Mb Na Nb q χ‖ +
          |Real.sin (t * Real.log y)| *
            ‖phaseRankOneCharacterProduct (phaseSinTwist a t) (phaseSinTwist b t)
              Ma Mb Na Nb q χ‖) := by
  rw [dampedLogRectangularCharacterSum_eq_four_rankOne a b hy ht Ma Mb Na Nb q χ hm hn]
  rw [norm_mul]
  simp only [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have norm_four_sub_le (u v w z : ℂ) :
      ‖u - v - w - z‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ + ‖z‖ := by
    calc
      ‖u - v - w - z‖ ≤ ‖u - v - w‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ (‖u - v‖ + ‖w‖) + ‖z‖ := by
        exact add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖u‖ + ‖v‖ + ‖w‖ + ‖z‖ := by
        exact add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
    norm_four_sub_le
      ((Real.sin (t * Real.log y) : ℂ) *
        phaseRankOneCharacterProduct (phaseCosTwist a t) (phaseCosTwist b t)
          Ma Mb Na Nb q χ)
      ((Real.cos (t * Real.log y) : ℂ) *
        phaseRankOneCharacterProduct (phaseSinTwist a t) (phaseCosTwist b t)
          Ma Mb Na Nb q χ)
      ((Real.cos (t * Real.log y) : ℂ) *
        phaseRankOneCharacterProduct (phaseCosTwist a t) (phaseSinTwist b t)
          Ma Mb Na Nb q χ)
      ((Real.sin (t * Real.log y) : ℂ) *
        phaseRankOneCharacterProduct (phaseSinTwist a t) (phaseSinTwist b t)
          Ma Mb Na Nb q χ)

theorem abs_sin_log_halfstep_le
    {M : ℕ} (hM : 3 ≤ M) {y t : ℝ}
    (hy0 : 1 / 2 ≤ y) (hyM : y ≤ (M : ℝ) + 1 / 2) (ht : 0 < t) :
    |Real.sin (t * Real.log y)| ≤ min 1 (2 * Real.log (M : ℝ) * t) := by
  have hlog : |Real.log y| ≤ 2 * Real.log (M : ℝ) := by
    have h := abs_log_div_int_le_two_log hM hy0 hyM (m := (1 : ℤ)) (by norm_num)
      (by exact_mod_cast (le_trans (by norm_num) hM))
    simpa using h
  apply le_min (Real.abs_sin_le_one _)
  calc
    |Real.sin (t * Real.log y)| ≤ |t * Real.log y| := Real.abs_sin_le_abs
    _ = t * |Real.log y| := by rw [abs_mul, abs_of_pos ht]
    _ ≤ t * (2 * Real.log (M : ℝ)) := mul_le_mul_of_nonneg_left hlog ht.le
    _ = 2 * Real.log (M : ℝ) * t := by ring

theorem norm_dampedLogRectangularCharacterSum_le_four_rankOne_of_selector
    (a b : ℤ → ℂ) {M : ℕ} (hM : 3 ≤ M)
    (Y : (q : ℕ) → PrimitiveCharacter q → ℝ) {t : ℝ} (ht : 0 < t)
    (Ma Mb : ℤ) (Na Nb q : ℕ) (χ : PrimitiveCharacter q)
    (hY0 : ∀ q χ, 1 / 2 ≤ Y q χ)
    (hYM : ∀ q χ, Y q χ ≤ (M : ℝ) + 1 / 2)
    (hm1 : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 1 ≤ m)
    (_hmM : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), m ≤ (M : ℤ))
    (hn1 : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 1 ≤ n)
    (_hnM : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), n ≤ (M : ℤ)) :
    ‖dampedLogRectangularCharacterSum a b (Y q χ) t Ma Mb Na Nb q χ‖ ≤
      (1 / t) *
        (min 1 (2 * Real.log (M : ℝ) * t) *
            ‖phaseRankOneCharacterProduct (phaseCosTwist a t) (phaseCosTwist b t)
              Ma Mb Na Nb q χ‖ +
          ‖phaseRankOneCharacterProduct (phaseSinTwist a t) (phaseCosTwist b t)
              Ma Mb Na Nb q χ‖ +
          ‖phaseRankOneCharacterProduct (phaseCosTwist a t) (phaseSinTwist b t)
              Ma Mb Na Nb q χ‖ +
          min 1 (2 * Real.log (M : ℝ) * t) *
            ‖phaseRankOneCharacterProduct (phaseSinTwist a t) (phaseSinTwist b t)
              Ma Mb Na Nb q χ‖) := by
  have hbase := norm_dampedLogRectangularCharacterSum_le_four_rankOne
    a b (lt_of_lt_of_le (by norm_num) (hY0 q χ)) ht Ma Mb Na Nb q χ
    (fun m hm => lt_of_lt_of_le (by norm_num) (hm1 m hm))
    (fun n hn => lt_of_lt_of_le (by norm_num) (hn1 n hn))
  refine hbase.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs := abs_sin_log_halfstep_le hM (hY0 q χ) (hYM q χ) ht
  have hc := Real.abs_cos_le_one (t * Real.log (Y q χ))
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · exact mul_le_mul_of_nonneg_right hs (norm_nonneg
          (phaseRankOneCharacterProduct (phaseCosTwist a t) (phaseCosTwist b t)
            Ma Mb Na Nb q χ))
      · simpa using mul_le_mul_of_nonneg_right hc (norm_nonneg
          (phaseRankOneCharacterProduct (phaseSinTwist a t) (phaseCosTwist b t)
            Ma Mb Na Nb q χ))
    · simpa using mul_le_mul_of_nonneg_right hc (norm_nonneg
        (phaseRankOneCharacterProduct (phaseCosTwist a t) (phaseSinTwist b t)
          Ma Mb Na Nb q χ))
  · exact mul_le_mul_of_nonneg_right hs (norm_nonneg
      (phaseRankOneCharacterProduct (phaseSinTwist a t) (phaseSinTwist b t)
        Ma Mb Na Nb q χ))

theorem sum_norm_sq_phaseSinTwist_Icc_le
    (a : ℤ → ℂ) (t : ℝ) (Ma : ℤ) (Na M : ℕ)
    (hM : 1 ≤ M)
    (hm1 : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 1 ≤ m)
    (hmM : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), m ≤ (M : ℤ)) :
    ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖phaseSinTwist a t m‖ ^ 2 ≤
      (min 1 (Real.log (M : ℝ) * |t|)) ^ 2 *
        ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2 := by
  simpa only [phaseSinTwist, rightSinTwist] using
    sum_norm_sq_rightSinTwist_Icc_le a t Ma Na M hM hm1 hmM

theorem sum_norm_sq_phaseCosTwist_le
    (a : ℤ → ℂ) (t : ℝ) (s : Finset ℤ) :
    ∑ m ∈ s, ‖phaseCosTwist a t m‖ ^ 2 ≤ ∑ m ∈ s, ‖a m‖ ^ 2 := by
  simpa only [phaseCosTwist, rightCosTwist] using sum_norm_sq_rightCosTwist_le a t s

def selectorDampedLogRectangularWeightedMean
    (a b : ℤ → ℂ) (Y : (q : ℕ) → PrimitiveCharacter q → ℝ) (t : ℝ)
    (Ma Mb : ℤ) (Na Nb : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) *
    ∑ χ : PrimitiveCharacter q,
      ‖dampedLogRectangularCharacterSum a b (Y q χ) t Ma Mb Na Nb q χ‖

theorem selectorDampedLogRectangularWeightedMean_le_four_rankOne
    (a b : ℤ → ℂ) {M : ℕ} (hM : 3 ≤ M)
    (Y : (q : ℕ) → PrimitiveCharacter q → ℝ) {t : ℝ} (ht : 0 < t)
    (Ma Mb : ℤ) (Na Nb : ℕ) (S : Finset ℕ)
    (hY0 : ∀ q χ, 1 / 2 ≤ Y q χ)
    (hYM : ∀ q χ, Y q χ ≤ (M : ℝ) + 1 / 2)
    (hm1 : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 1 ≤ m)
    (hmM : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), m ≤ (M : ℤ))
    (hn1 : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 1 ≤ n)
    (hnM : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), n ≤ (M : ℤ)) :
    selectorDampedLogRectangularWeightedMean a b Y t Ma Mb Na Nb S ≤
      (1 / t) *
        (min 1 (2 * Real.log (M : ℝ) * t) *
            rankOneRectangularWeightedPrimitiveMean
              (phaseCosTwist a t) (phaseCosTwist b t) Ma Mb Na Nb S +
          rankOneRectangularWeightedPrimitiveMean
              (phaseSinTwist a t) (phaseCosTwist b t) Ma Mb Na Nb S +
          rankOneRectangularWeightedPrimitiveMean
              (phaseCosTwist a t) (phaseSinTwist b t) Ma Mb Na Nb S +
          min 1 (2 * Real.log (M : ℝ) * t) *
            rankOneRectangularWeightedPrimitiveMean
              (phaseSinTwist a t) (phaseSinTwist b t) Ma Mb Na Nb S) := by
  let d : ℝ := min 1 (2 * Real.log (M : ℝ) * t)
  have hmean (c e : ℤ → ℂ) :
      (∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖phaseRankOneCharacterProduct c e Ma Mb Na Nb q χ‖) =
        rankOneRectangularWeightedPrimitiveMean c e Ma Mb Na Nb S := by
    unfold phaseRankOneCharacterProduct rankOneRectangularWeightedPrimitiveMean
    simp only [norm_mul]
  unfold selectorDampedLogRectangularWeightedMean
  calc
    (∑ q ∈ S, (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : PrimitiveCharacter q,
          ‖dampedLogRectangularCharacterSum a b (Y q χ) t Ma Mb Na Nb q χ‖) ≤
      ∑ q ∈ S, (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : PrimitiveCharacter q, (1 / t) *
          (d * ‖phaseRankOneCharacterProduct (phaseCosTwist a t) (phaseCosTwist b t)
                Ma Mb Na Nb q χ‖ +
            ‖phaseRankOneCharacterProduct (phaseSinTwist a t) (phaseCosTwist b t)
                Ma Mb Na Nb q χ‖ +
            ‖phaseRankOneCharacterProduct (phaseCosTwist a t) (phaseSinTwist b t)
                Ma Mb Na Nb q χ‖ +
            d * ‖phaseRankOneCharacterProduct (phaseSinTwist a t) (phaseSinTwist b t)
                Ma Mb Na Nb q χ‖) := by
        apply Finset.sum_le_sum
        intro q hq
        apply mul_le_mul_of_nonneg_left
        · apply Finset.sum_le_sum
          intro χ hχ
          simpa only [d] using
            norm_dampedLogRectangularCharacterSum_le_four_rankOne_of_selector
              a b hM Y ht Ma Mb Na Nb q χ hY0 hYM hm1 hmM hn1 hnM
        · positivity
    _ = _ := by
      rw [← hmean (phaseCosTwist a t) (phaseCosTwist b t),
        ← hmean (phaseSinTwist a t) (phaseCosTwist b t),
        ← hmean (phaseCosTwist a t) (phaseSinTwist b t),
        ← hmean (phaseSinTwist a t) (phaseSinTwist b t)]
      simp only [Finset.mul_sum]
      dsimp only [d]
      ring_nf
      simp_rw [Finset.sum_add_distrib]
      simp_rw [Finset.mul_sum]
      ring

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DampedArctanHyperbolicPrimitiveL1

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset MeasureTheory Set

open scoped BigOperators

noncomputable section

def rectangularSmoothedKernelCharacterSum
    (a b : ℤ → ℂ) (ε y : ℝ) (Ma Mb : ℤ) (Na Nb q : ℕ)
    (χ : PrimitiveCharacter q) : ℂ :=
  ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
    ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
      a m * b n * χ.1 ((m * n : ℤ) : ZMod q) *
        (dampedArctanPerronKernel ε
          (Real.log (y / ((m * n : ℤ) : ℝ))) : ℂ)

def rectangularSharpHyperbolicCharacterSum
    (a b : ℤ → ℂ) (Y : ℕ) (Ma Mb : ℤ) (Na Nb q : ℕ)
    (χ : PrimitiveCharacter q) : ℂ :=
  ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
    ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
      a m * b n * χ.1 ((m * n : ℤ) : ZMod q) *
        (if m * n ≤ (Y : ℤ) then 1 else 0)

def rankOneRectangularLSRHS
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb Q : ℕ) : ℝ :=
  Real.sqrt (largeSieveBound Na (1 / (Q : ℝ) ^ 2) *
    ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2) *
  Real.sqrt (largeSieveBound Nb (1 / (Q : ℝ) ^ 2) *
    ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖ ^ 2)

def rectangularCoefficientL1
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖) *
  (∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖)

def weightedPrimitiveFamilyMass (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) * Fintype.card (PrimitiveCharacter q)

theorem rectangularDampedPerron_integrable_formula
    (a b : ℤ → ℂ) (ε y : ℝ) (hε : 0 < ε)
    (Ma Mb : ℤ) (Na Nb : ℕ) :
    ∀ q (χ : PrimitiveCharacter q),
      IntegrableOn (fun t : ℝ => (Real.exp (-ε * t) : ℂ) *
        rectangularKernelCharacterSum a b y t Ma Mb Na Nb q χ) (Set.Ioi 0) ∧
      rectangularSmoothedKernelCharacterSum a b ε y Ma Mb Na Nb q χ =
        (1 / 2 : ℂ) *
          ((∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), a m * χ.1 (m : ZMod q)) *
            (∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), b n * χ.1 (n : ZMod q))) +
        (1 / Real.pi : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-ε * t) : ℂ) *
            rectangularKernelCharacterSum a b y t Ma Mb Na Nb q χ := by
  let sM := Finset.Icc (Ma + 1) (Ma + Na)
  let sN := Finset.Icc (Mb + 1) (Mb + Nb)
  have hscalarInt : ∀ m n : ℤ, Integrable (fun t : ℝ =>
      Real.exp (-ε * t) *
        truncatedPerronIntegrand (Real.log (y / ((m * n : ℤ) : ℝ))) t)
      (volume.restrict (Set.Ioi 0)) := by
    intro m n
    have he : Integrable (fun t : ℝ => Real.exp (-ε * t)) (volume.restrict (Set.Ioi 0)) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0
    apply he.mul_bdd
    · exact (continuous_truncatedPerronIntegrand_right
        (Real.log (y / ((m * n : ℤ) : ℝ)))).aestronglyMeasurable
    · filter_upwards with t
      simpa [Real.norm_eq_abs] using abs_truncatedPerronIntegrand_le
        (Real.log (y / ((m * n : ℤ) : ℝ))) t
  have htermInt : ∀ q (χ : PrimitiveCharacter q) (m : ℤ), m ∈ sM →
      ∀ n ∈ sN,
      Integrable (fun t : ℝ =>
        (Real.exp (-ε * t) : ℂ) *
          (a m * b n * χ.1 ((m * n : ℤ) : ZMod q) *
            (truncatedPerronIntegrand
              (Real.log (y / ((m * n : ℤ) : ℝ))) t : ℂ)))
        (volume.restrict (Set.Ioi 0)) := by
    intro q χ m hm' n hn'
    have hg : Integrable (fun t : ℝ =>
        (Real.exp (-ε * t) : ℂ) *
          (truncatedPerronIntegrand (Real.log (y / ((m * n : ℤ) : ℝ))) t : ℂ))
        (volume.restrict (Set.Ioi 0)) := by
      have hs := (hscalarInt m n).ofReal (𝕜 := ℂ)
      convert hs using 1
      funext t
      rw [← Complex.ofReal_mul]
      rfl
    convert hg.mul_const (a m * b n * χ.1 ((m * n : ℤ) : ZMod q)) using 1;
      funext t; ring
  let F : (q : ℕ) → PrimitiveCharacter q → ℝ → ℂ := fun q χ t =>
    (Real.exp (-ε * t) : ℂ) *
      rectangularKernelCharacterSum a b y t Ma Mb Na Nb q χ
  have hFint : ∀ q (χ : PrimitiveCharacter q), IntegrableOn (F q χ) (Set.Ioi 0) := by
    intro q χ
    unfold F rectangularKernelCharacterSum
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum sM fun m hm' =>
      integrable_finsetSum sN (htermInt q χ m hm')
  have hkernel : ∀ q (χ : PrimitiveCharacter q),
      rectangularSmoothedKernelCharacterSum a b ε y Ma Mb Na Nb q χ =
        (1 / 2 : ℂ) *
          ((∑ m ∈ sM, a m * χ.1 (m : ZMod q)) *
            (∑ n ∈ sN, b n * χ.1 (n : ZMod q))) +
        (1 / Real.pi : ℂ) * ∫ t in Set.Ioi (0 : ℝ), F q χ t := by
    intro q χ
    unfold rectangularSmoothedKernelCharacterSum
    have hi : (∫ t in Set.Ioi (0 : ℝ), F q χ t) =
        ∑ m ∈ sM, ∑ n ∈ sN,
          a m * b n * χ.1 ((m * n : ℤ) : ZMod q) *
            (∫ t in Set.Ioi (0 : ℝ),
              (Real.exp (-ε * t) *
                truncatedPerronIntegrand
                  (Real.log (y / ((m * n : ℤ) : ℝ))) t : ℂ)) := by
      unfold F rectangularKernelCharacterSum
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum sM]
      · apply Finset.sum_congr rfl
        intro m hm'
        rw [integral_finsetSum sN]
        · apply Finset.sum_congr rfl
          intro n hn'
          rw [← MeasureTheory.integral_const_mul]
          congr 1
          funext t
          push_cast
          ring
        · intro n hn'
          exact htermInt q χ m hm' n hn'
      · intro m hm'
        exact integrable_finsetSum sN (htermInt q χ m hm')
    rw [hi]
    have hprod :
        ((∑ m ∈ sM, a m * χ.1 (m : ZMod q)) *
          (∑ n ∈ sN, b n * χ.1 (n : ZMod q))) =
        ∑ m ∈ sM, ∑ n ∈ sN,
          (a m * χ.1 (m : ZMod q)) * (b n * χ.1 (n : ZMod q)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm'
      rw [Finset.mul_sum]
    rw [hprod]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm'
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn'
    rw [dampedArctanPerronKernel_eq_half_add_integral _ _ hε]
    rw [Int.cast_mul, map_mul]
    have hcast :
        ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-ε * t) *
          truncatedPerronIntegrand (Real.log (y / ((m * n : ℤ) : ℝ))) t : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-ε * t) * truncatedPerronIntegrand
            (Real.log (y / ((m * n : ℤ) : ℝ))) t : ℂ) := by
      simpa only [Complex.ofRealCLM_apply, ← Complex.ofReal_mul] using
        (Complex.ofRealCLM.integral_comp_comm (hscalarInt m n)).symm
    have hformula :
        ((1 / 2 + (1 / Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-ε * t) *
            truncatedPerronIntegrand (Real.log (y / ((m * n : ℤ) : ℝ))) t : ℝ) : ℂ) =
          (1 / 2 : ℂ) + (1 / Real.pi : ℂ) *
            ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-ε * t) *
              truncatedPerronIntegrand (Real.log (y / ((m * n : ℤ) : ℝ))) t : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hformula]
    rw [hcast]
    ring
  exact fun q χ => ⟨hFint q χ, hkernel q χ⟩

theorem rankOneRectangularWeightedPrimitiveMean_le_scaled_energy
    (a b c d : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb Q : ℕ)
    (hQ : 0 < Q) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖c m‖ ^ 2 ≤
      u ^ 2 * ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2)
    (hd : ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖d n‖ ^ 2 ≤
      v ^ 2 * ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖ ^ 2) :
    rankOneRectangularWeightedPrimitiveMean c d Ma Mb Na Nb S ≤
      (u * v) * rankOneRectangularLSRHS a b Ma Mb Na Nb Q := by
  have hsqrt (K A C r : ℝ) (hK : 0 ≤ K) (hr : 0 ≤ r)
      (hC : C ≤ r ^ 2 * A) : Real.sqrt (K * C) ≤ r * Real.sqrt (K * A) := by
    calc
      Real.sqrt (K * C) ≤ Real.sqrt (K * (r ^ 2 * A)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hC hK)
      _ = r * Real.sqrt (K * A) := by
        rw [show K * (r ^ 2 * A) = r ^ 2 * (K * A) by ring,
          Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  refine (rankOneRectangularWeightedPrimitiveMean_le c d Ma Mb Na Nb Q hQ S hS).trans ?_
  unfold rankOneRectangularLSRHS
  calc
    _ ≤ (u * Real.sqrt (largeSieveBound Na (1 / (Q : ℝ) ^ 2) *
          ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2)) *
        (v * Real.sqrt (largeSieveBound Nb (1 / (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖ ^ 2)) :=
      mul_le_mul (hsqrt _ _ _ _ (by unfold largeSieveBound; positivity) hu hc)
        (hsqrt _ _ _ _ (by unfold largeSieveBound; positivity) hv hd)
        (Real.sqrt_nonneg _) (mul_nonneg hu (Real.sqrt_nonneg _))
    _ = _ := by ring

theorem dampedPerron_weighted_norm_integrable
    (S : Finset ℕ) (w : ℕ → ℝ)
    (F : (q : ℕ) → PrimitiveCharacter q → ℝ → ℂ) (μ : Measure ℝ)
    (hF : ∀ q χ, Integrable (F q χ) μ) :
    Integrable (fun t => ∑ q ∈ S, w q * ∑ χ, ‖F q χ t‖) μ :=
  integrable_finsetSum S fun q _ =>
    (integrable_finsetSum Finset.univ fun χ _ => (hF q χ).norm).const_mul _

theorem dampedPerron_weighted_norm_integral_le
    (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ q ∈ S, 0 ≤ w q)
    (F : (q : ℕ) → PrimitiveCharacter q → ℝ → ℂ) (μ : Measure ℝ)
    (hF : ∀ q χ, Integrable (F q χ) μ) :
    (∑ q ∈ S, w q * ∑ χ, ‖∫ t, F q χ t ∂μ‖) ≤
      ∫ t, (∑ q ∈ S, w q * ∑ χ, ‖F q χ t‖) ∂μ := by
  calc
    _ ≤ ∑ q ∈ S, w q * ∑ χ, ∫ t, ‖F q χ t‖ ∂μ :=
      Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun χ _ => norm_integral_le_integral_norm _) (hw q hq)
    _ = _ := by
      rw [integral_finsetSum S]
      · apply Finset.sum_congr rfl
        intro q hq
        rw [integral_const_mul, integral_finsetSum Finset.univ]
        exact fun χ _ => (hF q χ).norm
      · exact fun q _ =>
          (integrable_finsetSum Finset.univ fun χ _ => (hF q χ).norm).const_mul _

theorem dampedPerron_weighted_norm_add_le
    (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ q ∈ S, 0 ≤ w q)
    (D I : (q : ℕ) → PrimitiveCharacter q → ℂ)
    (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    (∑ q ∈ S, w q * ∑ χ, ‖(p : ℂ) * D q χ + (r : ℂ) * I q χ‖) ≤
      p * (∑ q ∈ S, w q * ∑ χ, ‖D q χ‖) +
        r * (∑ q ∈ S, w q * ∑ χ, ‖I q χ‖) := by
  calc
    _ ≤ ∑ q ∈ S, w q * ∑ χ, (p * ‖D q χ‖ + r * ‖I q χ‖) := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (hw q hq)
      apply Finset.sum_le_sum
      intro χ hχ
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp, abs_of_nonneg hr] using
        norm_add_le ((p : ℂ) * D q χ) ((r : ℂ) * I q χ)
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_left_comm]

theorem dampedPerron_integral_le_two_majorants
    {ε L₁ L₂ R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hR : 0 ≤ R)
    {G : ℝ → ℝ} (hGint : IntegrableOn G (Set.Ioi 0))
    (hG : ∀ t ∈ Set.Ioi (0 : ℝ), G t ≤
      (dampedPerronMajorantIntegrand ε L₁ t +
        dampedPerronMajorantIntegrand ε L₂ t) * R) :
    (∫ t in Set.Ioi (0 : ℝ), G t) ≤
      ((L₁ + Real.log (1 / ε) + 1) + (L₂ + Real.log (1 / ε) + 1)) * R := by
  have h₁ := dampedPerronMajorant_integrableOn_Ioi hε hL₁
  have h₂ := dampedPerronMajorant_integrableOn_Ioi hε hL₂
  calc
    (∫ t in Set.Ioi (0 : ℝ), G t) ≤
        ∫ t in Set.Ioi (0 : ℝ),
          (dampedPerronMajorantIntegrand ε L₁ t +
            dampedPerronMajorantIntegrand ε L₂ t) * R :=
      setIntegral_mono_on hGint ((h₁.add h₂).mul_const R) measurableSet_Ioi hG
    _ = ((∫ t in Set.Ioi (0 : ℝ), dampedPerronMajorantIntegrand ε L₁ t) +
          (∫ t in Set.Ioi (0 : ℝ), dampedPerronMajorantIntegrand ε L₂ t)) * R := by
      rw [integral_mul_const, integral_add h₁ h₂]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (dampedPerronMajorant_integral_Ioi_le hε hε1 hL₁)
        (dampedPerronMajorant_integral_Ioi_le hε hε1 hL₂)) hR

theorem rectangularSharpHyperbolicCharacterSum_norm_le_smoothed
    (a b : ℤ → ℂ) (Y M : ℕ) (Ma Mb : ℤ) (Na Nb : ℕ)
    (hM : 1 ≤ M) (hYM : Y ≤ M)
    (hmnPos : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
      ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 < m * n)
    (q : ℕ) (χ : PrimitiveCharacter q) :
    ‖rectangularSharpHyperbolicCharacterSum a b Y Ma Mb Na Nb q χ‖ ≤
      ‖rectangularSmoothedKernelCharacterSum a b (1 / (M : ℝ) ^ 2)
        (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep Y)
        Ma Mb Na Nb q χ‖ +
      (8 / (Real.pi * (M : ℝ))) * rectangularCoefficientL1 a b Ma Mb Na Nb := by
  let ε : ℝ := 1 / (M : ℝ) ^ 2
  let E : ℝ := 8 / (Real.pi * (M : ℝ))
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have herror : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
      ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
        |(if m * n ≤ (Y : ℤ) then 1 else 0 : ℝ) -
            dampedArctanPerronKernel ε
              (Real.log (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep Y /
                ((m * n : ℤ) : ℝ)))| ≤ E := by
    intro m hm n hn
    have hp := hmnPos m hm n hn
    let k : ℕ := (m * n).toNat
    have hkZ : (k : ℤ) = m * n := by
      exact Int.toNat_of_nonneg (le_of_lt hp)
    have hk0 : k ≠ 0 := by
      intro hk
      have : (m * n : ℤ) = 0 := by simpa [hk] using hkZ.symm
      omega
    have hkcut : k ≤ Y ↔ m * n ≤ (Y : ℤ) := by
      constructor
      · intro h
        rw [← hkZ]
        exact_mod_cast h
      · intro h
        rw [← hkZ] at h
        exact_mod_cast h
    have hh := abs_halfStepIndicator_sub_dampedArctanPerronKernel_le
      (ε := ε) (n := k) (Y := Y) (M := M) hε hk0 hM hYM
    have hconst : 8 * ε * (M : ℝ) / Real.pi = E := by
      dsimp [ε, E]
      field_simp [Real.pi_ne_zero, hMr.ne']
    have hkR : (k : ℝ) = ((m * n : ℤ) : ℝ) := by exact_mod_cast hkZ
    calc
      |(if m * n ≤ (Y : ℤ) then 1 else 0 : ℝ) -
          dampedArctanPerronKernel ε
            (Real.log (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep Y /
              ((m * n : ℤ) : ℝ)))| ≤ 8 * ε * (M : ℝ) / Real.pi := by
            rw [hkR] at hh
            simpa only [hkcut] using hh
      _ = E := hconst
  have hχ : ∀ q (χ : PrimitiveCharacter q) (z : ZMod q), ‖χ.1 z‖ ≤ 1 := by
    intro q χ z
    exact DirichletCharacter.norm_le_one χ.1 z
  have hpoint : ∀ q (χ : PrimitiveCharacter q)
      (m : ℤ) (_ : m ∈ Finset.Icc (Ma + 1) (Ma + Na))
      (n : ℤ) (_ : n ∈ Finset.Icc (Mb + 1) (Mb + Nb)),
      ‖a m * b n * χ.1 ((m * n : ℤ) : ZMod q) *
          (if m * n ≤ (Y : ℤ) then 1 else 0) -
        a m * b n * χ.1 ((m * n : ℤ) : ZMod q) *
          (dampedArctanPerronKernel ε
            (Real.log (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep Y /
              ((m * n : ℤ) : ℝ))) : ℂ)‖ ≤
        E * ‖a m‖ * ‖b n‖ := by
    intro q χ m hm n hn
    rw [← mul_sub]
    simp only [norm_mul]
    have hc := hχ q χ ((m * n : ℤ) : ZMod q)
    have he := herror m hm n hn
    have hE : 0 ≤ E := by
      dsimp [E]
      positivity
    have hreal :
        ‖(if m * n ≤ (Y : ℤ) then 1 else 0 : ℂ) -
            (dampedArctanPerronKernel ε
              (Real.log (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep Y /
                ((m * n : ℤ) : ℝ))) : ℂ)‖ =
          |(if m * n ≤ (Y : ℤ) then 1 else 0 : ℝ) -
            dampedArctanPerronKernel ε
              (Real.log (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep Y /
                ((m * n : ℤ) : ℝ)))| := by
      by_cases hcut : m * n ≤ (Y : ℤ)
      · simp only [ite_eq_left hcut, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      · simp only [ite_eq_right hcut, ← Complex.ofReal_zero, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖a m‖ * ‖b n‖ * ‖χ.1 ((m * n : ℤ) : ZMod q)‖ *
          ‖(if m * n ≤ (Y : ℤ) then 1 else 0 : ℂ) -
            (dampedArctanPerronKernel ε
              (Real.log (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep Y /
                ((m * n : ℤ) : ℝ))) : ℂ)‖ =
        ‖a m‖ * ‖b n‖ * ‖χ.1 ((m * n : ℤ) : ZMod q)‖ *
          |(if m * n ≤ (Y : ℤ) then 1 else 0 : ℝ) -
            dampedArctanPerronKernel ε
              (Real.log (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep Y /
                ((m * n : ℤ) : ℝ)))| := by rw [hreal]
      _ ≤
          ‖a m‖ * ‖b n‖ * 1 * E := by
            gcongr
      _ = E * ‖a m‖ * ‖b n‖ := by ring
  let A := rectangularSharpHyperbolicCharacterSum a b Y Ma Mb Na Nb q χ
  let B := rectangularSmoothedKernelCharacterSum a b ε
    (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep Y) Ma Mb Na Nb q χ
  change ‖A‖ ≤ ‖B‖ + E * rectangularCoefficientL1 a b Ma Mb Na Nb
  calc
    ‖A‖ = ‖B + (A - B)‖ := by congr 1; ring
    _ ≤ ‖B‖ + ‖A - B‖ := norm_add_le _ _
    _ ≤ ‖B‖ + E * rectangularCoefficientL1 a b Ma Mb Na Nb := by
      apply add_le_add le_rfl
      dsimp [A, B, rectangularSharpHyperbolicCharacterSum,
        rectangularSmoothedKernelCharacterSum]
      simp only [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
            ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), E * ‖a m‖ * ‖b n‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => hpoint q χ m hm n hn))
        _ = E * rectangularCoefficientL1 a b Ma Mb Na Nb := by
          simp only [rectangularCoefficientL1, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.ProductionVaughanTypeIIRectangularSharpBridge

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanTypeIIRectLeftCoeff (N u k : ℕ) (d : ℤ) : ℂ :=
  if d.toNat ∈ vaughanCanonicalDyadicBlock N u k then
    vaughanMoebiusCoeff d.toNat else 0

def vaughanTypeIIRectRightCoeff (N v l : ℕ) (t : ℤ) : ℂ :=
  ∑ e ∈ vaughanCanonicalDyadicBlock N v l,
    if e ∣ t.toNat then vaughanMangoldtCoeff e else 0

theorem vaughanBilinearTensorCoeff_one_eq_rectRightCoeff
    (N v l y d : ℕ) (t : ℤ)
    (hd : 0 < d) (ht : 1 ≤ t) (hdt : (d : ℤ) * t ≤ y) :
    vaughanBilinearTensorCoeff vaughanMangoldtCoeff (fun _ => 1) y d
        (vaughanCanonicalDyadicBlock N v l) t =
      vaughanTypeIIRectRightCoeff N v l t := by
  rw [vaughanBilinearTensorCoeff_eq_fiber]
  · unfold vaughanTypeIIRectRightCoeff vaughanTensorFiber
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    have he0 : 0 < e := (mem_vaughanCanonicalDyadicBlock.mp he).1
    have ht0 : 0 ≤ t := le_trans (by norm_num) ht
    have htcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
    by_cases het : e ∣ t.toNat
    · rw [ite_eq_left het, ite_eq_left]
      · simp
      · obtain ⟨m, hm⟩ := het
        have htNatPos : 0 < t.toNat := by
          rw [← Int.natCast_pos, htcast]
          omega
        have hm0 : 0 < m := by
          by_contra hm0
          simp only [not_lt, Nat.le_zero] at hm0
          subst m
          simp at hm htNatPos
          omega
        have hmet : ((e * m : ℕ) : ℤ) = t := by
          rw [← hm, htcast]
        refine ⟨m, Finset.mem_Icc.mpr ⟨hm0, ?_⟩, ?_⟩
        · apply (Nat.le_div_iff_mul_le (Nat.mul_pos hd he0)).2
          exact_mod_cast (show (m : ℤ) * ((d : ℤ) * e) ≤ y by
            calc
              (m : ℤ) * ((d : ℤ) * e) = (d : ℤ) * (e * m) := by ring
              _ = (d : ℤ) * t := by rw [← Nat.cast_mul, hmet]
              _ ≤ y := hdt)
        · exact hmet
    · rw [ite_eq_right het, ite_eq_right]
      rintro ⟨m, hm, hprod⟩
      apply het
      refine ⟨m, ?_⟩
      apply Int.ofNat_inj.mp
      rw [htcast]
      simpa using hprod.symm
  · intro e he
    exact (mem_vaughanCanonicalDyadicBlock.mp he).1

private theorem wu164_vaughanBilinearTensorCoeff_one_eq_ite_rectRightCoeff
    (N v l y d : ℕ) (t : ℤ) (hd : 0 < d) (ht : 1 ≤ t) :
    vaughanBilinearTensorCoeff vaughanMangoldtCoeff (fun _ => 1) y d
        (vaughanCanonicalDyadicBlock N v l) t =
      if (d : ℤ) * t ≤ y then vaughanTypeIIRectRightCoeff N v l t else 0 := by
  by_cases hdt : (d : ℤ) * t ≤ y
  · rw [ite_eq_left hdt]
    exact vaughanBilinearTensorCoeff_one_eq_rectRightCoeff N v l y d t hd ht hdt
  · rw [ite_eq_right hdt]
    unfold vaughanBilinearTensorCoeff
    apply Finset.sum_eq_zero
    intro e he
    apply Finset.sum_eq_zero
    intro m hm
    rw [ite_eq_right]
    intro hem
    apply hdt
    have he0 : 0 < e := (mem_vaughanCanonicalDyadicBlock.mp he).1
    have hde : 0 < d * e := Nat.mul_pos hd he0
    have hprod : d * e * m ≤ y := by
      simpa [mul_comm] using
        (Nat.le_div_iff_mul_le hde).mp (Finset.mem_Icc.mp hm).2
    exact_mod_cast (show (d : ℤ) * t ≤ y by
      rw [← hem]
      exact_mod_cast (by simpa [mul_assoc] using hprod))

private theorem wu164_vaughanTypeIIRectRightCoeff_eq_zero_of_lt
    (N v l : ℕ) (t : ℤ) (ht : 1 ≤ t) (hlt : t < (2 ^ l : ℕ)) :
    vaughanTypeIIRectRightCoeff N v l t = 0 := by
  unfold vaughanTypeIIRectRightCoeff
  apply Finset.sum_eq_zero
  intro e he
  rw [ite_eq_right]
  intro het
  have hepow : 2 ^ l ≤ e := (vaughanCanonicalDyadicBlock_pow_bounds he).1
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht
  have htpos : 0 < t.toNat := by
    rw [← Int.natCast_pos, Int.toNat_of_nonneg ht0]
    omega
  have hetle : e ≤ t.toNat := Nat.le_of_dvd htpos het
  have htcast := Int.toNat_of_nonneg ht0
  exact (not_lt_of_ge (show (2 ^ l : ℤ) ≤ t by
    rw [← htcast]
    exact_mod_cast hepow.trans hetle)) hlt

private theorem wu164_sum_Icc_natCast_eq_int
    (A B : ℕ) (f : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc A B, f n) =
      ∑ z ∈ Finset.Icc (A : ℤ) (B : ℤ), f z := by
  refine Finset.sum_nbij' (fun n : ℕ => (n : ℤ)) Int.toNat ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro n hn
    simpa only [Finset.mem_Icc, Nat.cast_le] using hn
  · intro z hz
    obtain ⟨hA, hB⟩ := Finset.mem_Icc.mp hz
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro n hn
    exact Int.toNat_natCast n
  · intro z hz
    exact Int.toNat_of_nonneg
      ((Nat.cast_nonneg A).trans (Finset.mem_Icc.mp hz).1)

theorem vaughanTypeIICanonicalBilinearBlock_eq_rectangularSharp
    (y N u v k l q : ℕ) (χ : PrimitiveCharacter q)
    (hyN : y ≤ N)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    vaughanTypeIICanonicalBilinearBlock (fun _ => 1) y N u v k l q χ =
      rectangularSharpHyperbolicCharacterSum
        (vaughanTypeIIRectLeftCoeff N u k)
        (vaughanTypeIIRectRightCoeff N v l) y
        ((2 ^ k : ℤ) - 1) ((2 ^ l : ℤ) - 1)
        (2 ^ k) (N / 2 ^ k - 2 ^ l + 1) q χ := by
  have hDS : ∀ d ∈ vaughanCanonicalDyadicBlock N u k, 0 < d :=
    fun d hd => (mem_vaughanCanonicalDyadicBlock.mp hd).1
  have hES : ∀ e ∈ vaughanCanonicalDyadicBlock N v l, 0 < e :=
    fun e he => (mem_vaughanCanonicalDyadicBlock.mp he).1
  have hactive' : 2 ^ k * 2 ^ l ≤ N := by
    simpa using (mem_vaughanTypeIIActiveCanonicalRectangles.mp hactive).2
  have hlDiv : 2 ^ l ≤ N / 2 ^ k :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ k)).2 (by
      simpa [mul_comm] using hactive')
  let F : ℕ → ℤ → ℂ := fun d t =>
    (vaughanMoebiusCoeff d * χ.1 (d : ZMod q)) *
      ((if (d : ℤ) * t ≤ y then vaughanTypeIIRectRightCoeff N v l t else 0) *
        χ.1 (t : ZMod q))
  change vaughanBilinearBlockOn vaughanMoebiusCoeff vaughanMangoldtCoeff
    (fun _ => 1) y (vaughanCanonicalDyadicBlock N u k)
      (vaughanCanonicalDyadicBlock N v l) q χ = _
  rw [vaughanBilinearBlockOn_eq_tensor _ _ _ _ _ _ _ _ hDS hES]
  have hleft :
      (∑ d ∈ vaughanCanonicalDyadicBlock N u k,
        (vaughanMoebiusCoeff d * χ.1 (d : ZMod q)) *
          ∑ t ∈ Finset.Icc (1 : ℤ) y,
            vaughanBilinearTensorCoeff vaughanMangoldtCoeff (fun _ => 1) y d
              (vaughanCanonicalDyadicBlock N v l) t * χ.1 (t : ZMod q)) =
      ∑ d ∈ vaughanCanonicalDyadicBlock N u k,
        ∑ t ∈ Finset.Icc (1 : ℤ) N, F d t := by
    apply Finset.sum_congr rfl
    intro d hdmem
    rw [Finset.mul_sum]
    have hsub : Finset.Icc (1 : ℤ) y ⊆ Finset.Icc (1 : ℤ) N :=
      Finset.Icc_subset_Icc_right (by exact_mod_cast hyN)
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro t htmem
      rw [wu164_vaughanBilinearTensorCoeff_one_eq_ite_rectRightCoeff
        N v l y d t (hDS d hdmem) (Finset.mem_Icc.mp htmem).1]
    · intro t htN hty
      have htgt : (y : ℤ) < t := by
        simp only [Finset.mem_Icc] at hty
        have := (Finset.mem_Icc.mp htN).1
        omega
      have hnot : ¬ (d : ℤ) * t ≤ y := by
        have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast hDS d hdmem
        nlinarith
      simp [F, hnot]
  rw [hleft]
  have hkEnd : (2 ^ k : ℤ) - 1 + (2 ^ k : ℕ) =
      ((2 ^ (k + 1) - 1 : ℕ) : ℤ) := by
    have hone : 1 ≤ 2 ^ (k + 1) := by
      have hpos : 0 < (2 : ℕ) ^ (k + 1) := pow_pos (by norm_num) _
      omega
    rw [Nat.cast_sub hone]
    push_cast
    rw [pow_succ]
    ring
  have hlEnd : (2 ^ l : ℤ) - 1 + (N / 2 ^ k - 2 ^ l + 1 : ℕ) =
      (N / 2 ^ k : ℕ) := by
    rw [Nat.cast_add, Nat.cast_sub hlDiv]
    push_cast
    ring
  unfold rectangularSharpHyperbolicCharacterSum
  rw [show (2 ^ k : ℤ) - 1 + 1 = ((2 ^ k : ℕ) : ℤ) by norm_num,
    hkEnd, show (2 ^ l : ℤ) - 1 + 1 = ((2 ^ l : ℕ) : ℤ) by norm_num, hlEnd]
  rw [← wu164_sum_Icc_natCast_eq_int (2 ^ k) (2 ^ (k + 1) - 1)]
  have hdSubset : vaughanCanonicalDyadicBlock N u k ⊆
      Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1) := by
    intro d hdmem
    have hb := vaughanCanonicalDyadicBlock_pow_bounds hdmem
    exact Finset.mem_Icc.mpr ⟨hb.1, by omega⟩
  rw [← Finset.sum_subset hdSubset]
  · apply Finset.sum_congr rfl
    intro d hdmem
    have hdpos := hDS d hdmem
    simp only [vaughanTypeIIRectLeftCoeff, Int.toNat_natCast, ite_eq_left hdmem]
    refine Eq.trans (wu164_sum_Icc_natCast_eq_int 1 N (F d)).symm ?_
    refine Eq.trans ?_ (wu164_sum_Icc_natCast_eq_int (2 ^ l) (N / 2 ^ k)
      (fun x => vaughanMoebiusCoeff d * vaughanTypeIIRectRightCoeff N v l x *
        χ.1 (((d : ℤ) * x : ℤ) : ZMod q) *
          if (d : ℤ) * x ≤ y then 1 else 0))
    have htSubset : Finset.Icc (2 ^ l : ℕ) (N / 2 ^ k) ⊆
        Finset.Icc (1 : ℕ) N := by
      intro t htmem
      have htI := Finset.mem_Icc.mp htmem
      have hlpos : 0 < (2 : ℕ) ^ l := pow_pos (by norm_num) _
      exact Finset.mem_Icc.mpr ⟨hlpos.trans_le htI.1,
        htI.2.trans (Nat.div_le_self _ _)⟩
    rw [← Finset.sum_subset htSubset]
    · apply Finset.sum_congr rfl
      intro t htmem
      dsimp [F]
      by_cases hdt : (d : ℤ) * (t : ℤ) ≤ y
      · simp [hdt]
        ring
      · simp [hdt]
    · intro t htN htRect
      have htN' := Finset.mem_Icc.mp htN
      simp only [Finset.mem_Icc] at htRect
      by_cases hlow : (t : ℕ) < 2 ^ l
      · dsimp [F]
        rw [wu164_vaughanTypeIIRectRightCoeff_eq_zero_of_lt N v l t]
        · simp []
        · exact_mod_cast htN'.1
        · exact_mod_cast hlow
      · have hhigh : N / 2 ^ k < t := by omega
        have hdk : 2 ^ k ≤ d := (vaughanCanonicalDyadicBlock_pow_bounds hdmem).1
        have hnot : ¬ (d : ℤ) * (t : ℤ) ≤ y := by
          have hmul : N < d * t := by
            have hbase : N < t * 2 ^ k :=
              (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ k)).mp hhigh
            have hbase' : N < 2 ^ k * t := by simpa [mul_comm] using hbase
            exact hbase'.trans_le (Nat.mul_le_mul_right t hdk)
          exact_mod_cast (not_le_of_gt (hyN.trans_lt hmul))
        simp [F, hnot]
  · intro d hdFull hdNot
    simp [vaughanTypeIIRectLeftCoeff, hdNot]

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DampedArctanSelectorHyperbolicPrimitiveL1

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset MeasureTheory Set

open scoped BigOperators

noncomputable section

theorem selectorRectangularSmoothedKernelWeightedPrimitiveMean_le
    (a b : ℤ → ℂ) (Y : (q : ℕ) → PrimitiveCharacter q → ℕ)
    (Ma Mb : ℤ) (Na Nb Q M : ℕ)
    (hQ : 0 < Q) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q)
    (hM : 3 ≤ M)
    (hYM : ∀ q χ, Y q χ ≤ M)
    (hm1 : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 1 ≤ m)
    (hmM : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), m ≤ (M : ℤ))
    (hn1 : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 1 ≤ n)
    (hnM : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), n ≤ (M : ℤ)) :
    (∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) *
      ∑ χ : PrimitiveCharacter q,
        ‖rectangularSmoothedKernelCharacterSum a b (1 / (M : ℝ) ^ 2)
          (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep (Y q χ))
          Ma Mb Na Nb q χ‖) ≤
      (1 / 2 + (14 * Real.log (M : ℝ) + 4) / Real.pi) *
        rankOneRectangularLSRHS a b Ma Mb Na Nb Q := by
  classical
  let ε : ℝ := 1 / (M : ℝ) ^ 2
  let L := Real.log (M : ℝ)
  let R := rankOneRectangularLSRHS a b Ma Mb Na Nb Q
  let y := fun q χ => MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep (Y q χ)
  let w := fun q : ℕ => (q : ℝ) / (q.totient : ℝ)
  let F := fun q χ t => (Real.exp (-ε * t) : ℂ) *
    rectangularKernelCharacterSum a b (y q χ) t Ma Mb Na Nb q χ
  have hM1 : 1 ≤ M := by omega
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]; exact (div_le_one (by positivity)).2 (one_le_pow₀ hMr)
  have hL : 0 ≤ L := Real.log_nonneg hMr
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hw : ∀ q ∈ S, 0 ≤ w q := by intros; dsimp [w]; positivity
  have hy0 : ∀ q χ, 1 / 2 ≤ y q χ := by
    intro q χ
    dsimp [y, MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep]
    linarith [Nat.cast_nonneg (α := ℝ) (Y q χ)]
  have hyM : ∀ q χ, y q χ ≤ (M : ℝ) + 1 / 2 := by
    intro q χ
    dsimp [y, MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep]
    have hy : (Y q χ : ℝ) ≤ M := by exact_mod_cast hYM q χ
    linarith
  have hF : ∀ q χ, IntegrableOn (F q χ) (Ioi 0) := fun q χ =>
    (rectangularDampedPerron_integrable_formula a b ε (y q χ) hε Ma Mb Na Nb q χ).1
  let G := fun t => ∑ q ∈ S, w q * ∑ χ, ‖F q χ t‖
  have hG := dampedPerron_weighted_norm_integrable S w F (volume.restrict (Ioi 0)) hF

  have hmajor : ∀ t ∈ Ioi (0 : ℝ), G t ≤
      (dampedPerronMajorantIntegrand ε (2 * L) t +
        dampedPerronMajorantIntegrand ε L t) * (2 * R) := by
    intro t ht
    change 0 < t at ht
    let s := min 1 (L * t)
    let d := min 1 (2 * L * t)
    have hs : 0 ≤ s := le_min (by norm_num) (mul_nonneg hL ht.le)
    have hd : 0 ≤ d := le_min (by norm_num) (by positivity)
    have hs1 : s ≤ 1 := min_le_left _ _
    have hsa := sum_norm_sq_phaseSinTwist_Icc_le a t Ma Na M hM1 hm1 hmM
    have hsb := sum_norm_sq_phaseSinTwist_Icc_le b t Mb Nb M hM1 hn1 hnM
    rw [abs_of_pos ht] at hsa hsb
    have hca := sum_norm_sq_phaseCosTwist_le a t (Finset.Icc (Ma + 1) (Ma + Na))
    have hcb := sum_norm_sq_phaseCosTwist_le b t (Finset.Icc (Mb + 1) (Mb + Nb))
    have ls := fun c d => rankOneRectangularWeightedPrimitiveMean_le_scaled_energy
      a b c d Ma Mb Na Nb Q hQ S hS
    have hcc : rankOneRectangularWeightedPrimitiveMean
        (phaseCosTwist a t) (phaseCosTwist b t) Ma Mb Na Nb S ≤ R := by
      simpa using ls (phaseCosTwist a t) (phaseCosTwist b t) 1 1
        (by norm_num) (by norm_num) (by simpa using hca) (by simpa using hcb)
    have hsc : rankOneRectangularWeightedPrimitiveMean
        (phaseSinTwist a t) (phaseCosTwist b t) Ma Mb Na Nb S ≤ s * R := by
      simpa using ls (phaseSinTwist a t) (phaseCosTwist b t) s 1 hs
        (by norm_num) hsa (by simpa using hcb)
    have hcs : rankOneRectangularWeightedPrimitiveMean
        (phaseCosTwist a t) (phaseSinTwist b t) Ma Mb Na Nb S ≤ s * R := by
      simpa using ls (phaseCosTwist a t) (phaseSinTwist b t) 1 s
        (by norm_num) hs (by simpa using hca) hsb
    have hss : rankOneRectangularWeightedPrimitiveMean
        (phaseSinTwist a t) (phaseSinTwist b t) Ma Mb Na Nb S ≤ R := by
      refine (ls (phaseSinTwist a t) (phaseSinTwist b t) s s hs hs hsa hsb).trans ?_
      exact mul_le_of_le_one_left hR (by nlinarith)
    have hb := selectorDampedLogRectangularWeightedMean_le_four_rankOne
      a b hM y ht Ma Mb Na Nb S hy0 hyM hm1 hmM hn1 hnM
    have hbound : selectorDampedLogRectangularWeightedMean a b y t Ma Mb Na Nb S ≤
        (1 / t) * ((d + s) * (2 * R)) := by
      refine hb.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ d * R + s * R + s * R + d * R := by
          exact add_le_add (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hcc hd) hsc) hcs)
            (mul_le_mul_of_nonneg_left hss hd)
        _ = _ := by ring
    have hident : G t = Real.exp (-ε * t) *
        selectorDampedLogRectangularWeightedMean a b y t Ma Mb Na Nb S := by
      dsimp only [G, F, selectorDampedLogRectangularWeightedMean]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      simp only [rectangularKernelCharacterSum, dampedLogRectangularCharacterSum,
        truncatedPerronIntegrand, ite_eq_right (ne_of_gt ht), Complex.ofReal_div]
      dsimp only [w]
      simp only [Finset.mul_sum, mul_left_comm]
    rw [hident]
    refine (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le).trans_eq ?_
    simp only [dampedPerronMajorantIntegrand, ite_eq_right (ne_of_gt ht)]
    dsimp [d, s]
    ring
  have hint := dampedPerron_integral_le_two_majorants hε hε1
    (by positivity : 0 ≤ 2 * L) hL (by positivity : 0 ≤ 2 * R) hG hmajor
  have hlog : Real.log (1 / ε) = 2 * L := by
    simp [ε, L, Real.log_pow]
  rw [hlog] at hint
  have hint' : (∑ q ∈ S, w q * ∑ χ, ‖∫ t in Ioi (0 : ℝ), F q χ t‖) ≤
      (14 * L + 4) * R := by
    refine (dampedPerron_weighted_norm_integral_le S w hw F
      (volume.restrict (Ioi 0)) hF).trans (hint.trans_eq ?_)
    ring

  have hadd := dampedPerron_weighted_norm_add_le S w hw
    (fun q χ => (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), a m * χ.1 (m : ZMod q)) *
      (∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), b n * χ.1 (n : ZMod q)))
    (fun q χ => ∫ t in Ioi (0 : ℝ), F q χ t) (1 / 2) (1 / Real.pi)
    (by positivity) (by positivity)
  have hbase := rankOneRectangularWeightedPrimitiveMean_le a b Ma Mb Na Nb Q hQ S hS
  simp only [norm_mul] at hadd
  change _ ≤ (1 / 2) * rankOneRectangularWeightedPrimitiveMean a b Ma Mb Na Nb S +
    (1 / Real.pi) * (∑ q ∈ S, w q * ∑ χ, ‖∫ t in Ioi (0 : ℝ), F q χ t‖) at hadd
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      congr 1
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [(rectangularDampedPerron_integrable_formula a b ε (y q χ) hε
        Ma Mb Na Nb q χ).2]
      simp only [F, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    _ ≤ _ := hadd
    _ ≤ (1 / 2) * R + (1 / Real.pi) * ((14 * L + 4) * R) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hbase (by positivity))
        (mul_le_mul_of_nonneg_left hint' (by positivity))
    _ = (1 / 2 + (14 * L + 4) / Real.pi) * R := by ring

private theorem wu166_selectorRectangularSharpHyperbolicWeightedPrimitiveMean_le_smoothed
    (a b : ℤ → ℂ) (Y : (q : ℕ) → PrimitiveCharacter q → ℕ)
    (M : ℕ) (Ma Mb : ℤ) (Na Nb : ℕ) (S : Finset ℕ)
    (hM : 1 ≤ M)
    (hYM : ∀ q χ, Y q χ ≤ M)
    (hmnPos : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
      ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 < m * n)
    (_hmnM : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
      ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), m * n ≤ (M : ℤ)) :
    (∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) *
      ∑ χ : PrimitiveCharacter q,
        ‖rectangularSharpHyperbolicCharacterSum a b (Y q χ) Ma Mb Na Nb q χ‖) ≤
      (∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖rectangularSmoothedKernelCharacterSum a b (1 / (M : ℝ) ^ 2)
            (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep (Y q χ))
            Ma Mb Na Nb q χ‖) +
      (8 / (Real.pi * (M : ℝ))) *
        rectangularCoefficientL1 a b Ma Mb Na Nb * weightedPrimitiveFamilyMass S := by
  let ε : ℝ := 1 / (M : ℝ) ^ 2
  let E : ℝ := 8 / (Real.pi * (M : ℝ))
  have hsingle := fun q χ => rectangularSharpHyperbolicCharacterSum_norm_le_smoothed
    a b (Y q χ) M Ma Mb Na Nb hM (hYM q χ) hmnPos q χ
  unfold weightedPrimitiveFamilyMass
  change _ ≤ _ + E * rectangularCoefficientL1 a b Ma Mb Na Nb * _
  calc
    ∑ q ∈ S, (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : PrimitiveCharacter q,
          ‖rectangularSharpHyperbolicCharacterSum a b (Y q χ) Ma Mb Na Nb q χ‖ ≤
      ∑ q ∈ S, (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : PrimitiveCharacter q,
          (‖rectangularSmoothedKernelCharacterSum a b ε
              (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep (Y q χ))
              Ma Mb Na Nb q χ‖ + E * rectangularCoefficientL1 a b Ma Mb Na Nb) := by
        apply Finset.sum_le_sum
        intro q hq
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun χ _ => hsingle q χ) (by positivity)
    _ = ∑ q ∈ S, (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : PrimitiveCharacter q,
            ‖rectangularSmoothedKernelCharacterSum a b ε
              (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep (Y q χ))
              Ma Mb Na Nb q χ‖ +
        E * rectangularCoefficientL1 a b Ma Mb Na Nb *
          ∑ q ∈ S, (q : ℝ) / (q.totient : ℝ) * Fintype.card (PrimitiveCharacter q) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, mul_add]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring

theorem selectorRectangularSharpHyperbolicWeightedPrimitiveMean_le
    (a b : ℤ → ℂ) (Y : (q : ℕ) → PrimitiveCharacter q → ℕ)
    (Ma Mb : ℤ) (Na Nb Q M : ℕ)
    (hQ : 0 < Q) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q)
    (hM : 3 ≤ M)
    (hYM : ∀ q χ, Y q χ ≤ M)
    (hm1 : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 1 ≤ m)
    (hmM : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), m ≤ (M : ℤ))
    (hn1 : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 1 ≤ n)
    (hnM : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), n ≤ (M : ℤ))
    (hmnPos : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
      ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 < m * n)
    (hmnM : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
      ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), m * n ≤ (M : ℤ)) :
    (∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) *
      ∑ χ : PrimitiveCharacter q,
        ‖rectangularSharpHyperbolicCharacterSum a b (Y q χ) Ma Mb Na Nb q χ‖) ≤
      (1 / 2 + (14 * Real.log (M : ℝ) + 4) / Real.pi) *
          rankOneRectangularLSRHS a b Ma Mb Na Nb Q +
        (8 / (Real.pi * (M : ℝ))) *
          rectangularCoefficientL1 a b Ma Mb Na Nb * weightedPrimitiveFamilyMass S := by
  have hsharp := wu166_selectorRectangularSharpHyperbolicWeightedPrimitiveMean_le_smoothed
    a b Y M Ma Mb Na Nb S (by omega) hYM hmnPos hmnM
  have hsmoothed := selectorRectangularSmoothedKernelWeightedPrimitiveMean_le
    a b Y Ma Mb Na Nb Q M hQ S hS hM hYM hm1 hmM hn1 hnM
  calc
    (∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) *
      ∑ χ : PrimitiveCharacter q,
        ‖rectangularSharpHyperbolicCharacterSum a b (Y q χ) Ma Mb Na Nb q χ‖) ≤
      (∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖rectangularSmoothedKernelCharacterSum a b (1 / (M : ℝ) ^ 2)
            (MathlibNt.SieveTheory.LiuWeight.liuPanPerronHalfStep (Y q χ))
            Ma Mb Na Nb q χ‖) +
      (8 / (Real.pi * (M : ℝ))) *
        rectangularCoefficientL1 a b Ma Mb Na Nb * weightedPrimitiveFamilyMass S := hsharp
    _ ≤ (1 / 2 + (14 * Real.log (M : ℝ) + 4) / Real.pi) *
          rankOneRectangularLSRHS a b Ma Mb Na Nb Q +
        (8 / (Real.pi * (M : ℝ))) *
          rectangularCoefficientL1 a b Ma Mb Na Nb * weightedPrimitiveFamilyMass S := by
      gcongr

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DampedArctanRectangularPrefixMaximalAmbient

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators

noncomputable section

def rectangularSharpHyperbolicPrefixMaxSquareUpTo
    (a b : ℤ → ℂ) (H : ℕ) (Ma Mb : ℤ) (Na Nb q : ℕ)
    (χ : PrimitiveCharacter q) : ℝ :=
  ((Finset.range (H + 1)).image fun Y =>
      ‖rectangularSharpHyperbolicCharacterSum a b Y Ma Mb Na Nb q χ‖ ^ 2).max'
    (by simp)

def rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
    (a b : ℤ → ℂ) (H : ℕ) (Ma Mb : ℤ) (Na Nb q : ℕ)
    (χ : PrimitiveCharacter q) : ℝ :=
  Real.sqrt (rectangularSharpHyperbolicPrefixMaxSquareUpTo a b H Ma Mb Na Nb q χ)

def rectangularSharpHyperbolicPrefixMaxWeightedPrimitiveMeanUpTo
    (a b : ℤ → ℂ) (H : ℕ) (Ma Mb : ℤ) (Na Nb : ℕ)
    (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) *
    ∑ χ : PrimitiveCharacter q,
      rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo a b H Ma Mb Na Nb q χ

theorem exists_rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo_eq
    (a b : ℤ → ℂ) (H : ℕ) (Ma Mb : ℤ) (Na Nb q : ℕ)
    (χ : PrimitiveCharacter q) :
    ∃ Y ≤ H,
      rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo a b H Ma Mb Na Nb q χ =
        ‖rectangularSharpHyperbolicCharacterSum a b Y Ma Mb Na Nb q χ‖ := by
  let values : Finset ℝ :=
    (Finset.range (H + 1)).image fun Y =>
      ‖rectangularSharpHyperbolicCharacterSum a b Y Ma Mb Na Nb q χ‖ ^ 2
  have hvalues : values.Nonempty := by
    dsimp [values]
    simp
  have hmax := Finset.max'_mem values hvalues
  rw [Finset.mem_image] at hmax
  obtain ⟨Y, hYrange, hYmax⟩ := hmax
  refine ⟨Y, ?_, ?_⟩
  · simpa [Finset.mem_range] using hYrange
  · unfold rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
    unfold rectangularSharpHyperbolicPrefixMaxSquareUpTo
    change Real.sqrt (values.max' hvalues) = _
    rw [← hYmax]
    exact Real.sqrt_sq (norm_nonneg _)

theorem rectangularSharpHyperbolicPrefixMaxWeightedPrimitiveMeanUpTo_le
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb Q H M : ℕ)
    (hQ : 0 < Q) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q)
    (hM : 3 ≤ M) (hHM : H ≤ M)
    (hm1 : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 1 ≤ m)
    (hmM : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), m ≤ (M : ℤ))
    (hn1 : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 1 ≤ n)
    (hnM : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), n ≤ (M : ℤ))
    (hmnPos : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
      ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 < m * n)
    (hmnM : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
      ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), m * n ≤ (M : ℤ)) :
    rectangularSharpHyperbolicPrefixMaxWeightedPrimitiveMeanUpTo
        a b H Ma Mb Na Nb S ≤
      (1 / 2 + (14 * Real.log (M : ℝ) + 4) / Real.pi) *
          rankOneRectangularLSRHS a b Ma Mb Na Nb Q +
        (8 / (Real.pi * (M : ℝ))) *
          rectangularCoefficientL1 a b Ma Mb Na Nb * weightedPrimitiveFamilyMass S := by
  choose Y hYH hYattain using fun q χ =>
    exists_rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo_eq
      a b H Ma Mb Na Nb q χ
  have hYM : ∀ q χ, Y q χ ≤ M := fun q χ => (hYH q χ).trans hHM
  unfold rectangularSharpHyperbolicPrefixMaxWeightedPrimitiveMeanUpTo
  simp_rw [hYattain]
  exact selectorRectangularSharpHyperbolicWeightedPrimitiveMean_le
    a b Y Ma Mb Na Nb Q M hQ S hS hM hYM hm1 hmM hn1 hnM hmnPos hmnM

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.ProductionVaughanTypeIIRectangularMaximalShell

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanActualCanonicalCollectedShellAmplitude
    (N u v k l q : ℕ) (χ : PrimitiveCharacter q) : ℝ :=
  Real.sqrt (vaughanCanonicalCollectedPrefixMaxSquare N u v k l q χ)

def vaughanActualCanonicalCollectedShellWeightedMean
    (N u v k l : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) *
    ∑ χ : PrimitiveCharacter q,
      vaughanActualCanonicalCollectedShellAmplitude N u v k l q χ

theorem vaughanActualCanonicalCollectedShellAmplitude_eq_rectangularSharp
    (N u v k l q : ℕ) (χ : PrimitiveCharacter q)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    vaughanActualCanonicalCollectedShellAmplitude N u v k l q χ =
      rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
        (vaughanTypeIIRectLeftCoeff N u k)
        (vaughanTypeIIRectRightCoeff N v l) N
        ((2 ^ k : ℤ) - 1) ((2 ^ l : ℤ) - 1)
        (2 ^ k) (N / 2 ^ k - 2 ^ l + 1) q χ := by
  unfold vaughanActualCanonicalCollectedShellAmplitude
  unfold rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
  congr 1
  unfold vaughanCanonicalCollectedPrefixMaxSquare
  unfold rectangularSharpHyperbolicPrefixMaxSquareUpTo
  congr 1
  apply Finset.image_congr
  intro Y hY
  dsimp only
  rw [vaughanTypeIICanonicalBilinearBlock_eq_rectangularSharp
    Y N u v k l q χ (Nat.le_of_lt_succ (Finset.mem_range.mp hY)) hactive]

theorem vaughanActualCanonicalCollectedShellWeightedMean_eq_rectangularSharp
    (N u v k l : ℕ) (S : Finset ℕ)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    vaughanActualCanonicalCollectedShellWeightedMean N u v k l S =
      rectangularSharpHyperbolicPrefixMaxWeightedPrimitiveMeanUpTo
        (vaughanTypeIIRectLeftCoeff N u k)
        (vaughanTypeIIRectRightCoeff N v l) N
        ((2 ^ k : ℤ) - 1) ((2 ^ l : ℤ) - 1)
        (2 ^ k) (N / 2 ^ k - 2 ^ l + 1) S := by
  unfold vaughanActualCanonicalCollectedShellWeightedMean
  unfold rectangularSharpHyperbolicPrefixMaxWeightedPrimitiveMeanUpTo
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  apply Finset.sum_congr rfl
  intro χ hχ
  exact vaughanActualCanonicalCollectedShellAmplitude_eq_rectangularSharp
    N u v k l q χ hactive

theorem vaughanActualCanonicalCollectedShellWeightedMean_le
    (N Q u v k l : ℕ) (hN : 3 ≤ N) (hQ : 0 < Q)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    vaughanActualCanonicalCollectedShellWeightedMean N u v k l S ≤
      (1 / 2 + (14 * Real.log ((2 * N : ℕ) : ℝ) + 4) / Real.pi) *
        rankOneRectangularLSRHS
          (vaughanTypeIIRectLeftCoeff N u k)
          (vaughanTypeIIRectRightCoeff N v l)
          ((2 ^ k : ℤ) - 1) ((2 ^ l : ℤ) - 1)
          (2 ^ k) (N / 2 ^ k - 2 ^ l + 1) Q +
      (8 / (Real.pi * ((2 * N : ℕ) : ℝ))) *
        rectangularCoefficientL1
          (vaughanTypeIIRectLeftCoeff N u k)
          (vaughanTypeIIRectRightCoeff N v l)
          ((2 ^ k : ℤ) - 1) ((2 ^ l : ℤ) - 1)
          (2 ^ k) (N / 2 ^ k - 2 ^ l + 1) *
        weightedPrimitiveFamilyMass S := by
  rw [vaughanActualCanonicalCollectedShellWeightedMean_eq_rectangularSharp
    N u v k l S hactive]
  have hcorner : 2 ^ k * 2 ^ l ≤ N :=
    (mem_vaughanTypeIIActiveCanonicalRectangles.mp hactive).2
  have hkpos : 0 < 2 ^ k := by positivity
  have hlpos : 0 < 2 ^ l := by positivity
  have hkN : 2 ^ k ≤ N := by
    exact (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero _ (by norm_num)))).trans hcorner
  have hlDiv : 2 ^ l ≤ N / 2 ^ k :=
    (Nat.le_div_iff_mul_le hkpos).2 (by simpa [mul_comm] using hcorner)
  have hkone : (1 : ℤ) ≤ (2 ^ k : ℕ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)))
  have hlone : (1 : ℤ) ≤ (2 ^ l : ℕ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)))
  have hmEnd : (2 ^ k : ℤ) - 1 + (2 ^ k : ℕ) =
      (2 : ℤ) * (2 ^ k : ℕ) - 1 := by
    push_cast
    ring
  have hnEnd : (2 ^ l : ℤ) - 1 + (N / 2 ^ k - 2 ^ l + 1 : ℕ) =
      (N / 2 ^ k : ℕ) := by
    rw [Nat.cast_add, Nat.cast_sub hlDiv]
    push_cast
    ring

  have hmBounds : ∀ m ∈ Finset.Icc ((2 ^ k : ℤ) - 1 + 1)
      ((2 ^ k : ℤ) - 1 + (2 ^ k : ℕ)),
      1 ≤ m ∧ m ≤ (2 : ℤ) * (2 ^ k : ℕ) - 1 := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    rw [hmEnd] at hm'
    omega
  have hnBounds : ∀ n ∈ Finset.Icc ((2 ^ l : ℤ) - 1 + 1)
      ((2 ^ l : ℤ) - 1 + (N / 2 ^ k - 2 ^ l + 1 : ℕ)),
      1 ≤ n ∧ n ≤ (N / 2 ^ k : ℕ) := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    rw [hnEnd] at hn'
    omega
  apply rectangularSharpHyperbolicPrefixMaxWeightedPrimitiveMeanUpTo_le
    (vaughanTypeIIRectLeftCoeff N u k)
    (vaughanTypeIIRectRightCoeff N v l)
    ((2 ^ k : ℤ) - 1) ((2 ^ l : ℤ) - 1)
    (2 ^ k) (N / 2 ^ k - 2 ^ l + 1) Q N (2 * N)
    hQ S hS (by omega) (by omega)
  · intro m hm
    exact (hmBounds m hm).1
  · intro m hm
    have hmUpper := (hmBounds m hm).2
    have hkcast : ((2 ^ k : ℕ) : ℤ) ≤ N := by exact_mod_cast hkN
    omega
  · intro n hn
    exact (hnBounds n hn).1
  · intro n hn
    have hnUpper := (hnBounds n hn).2
    have hdivN : N / 2 ^ k ≤ N := Nat.div_le_self _ _
    have hdivN' : ((N / 2 ^ k : ℕ) : ℤ) ≤ N := by exact_mod_cast hdivN
    omega
  · intro m hm n hn
    nlinarith only [(hmBounds m hm).1, (hnBounds n hn).1]
  · intro m hm n hn
    have hm' := hmBounds m hm
    have hn' := hnBounds n hn
    have hmUpper : m ≤ (2 : ℤ) * (2 ^ k : ℕ) := by omega
    have hnUpper : n ≤ (N / 2 ^ k : ℕ) := hn'.2
    have hmulDiv : 2 ^ k * (N / 2 ^ k) ≤ N := Nat.mul_div_le N (2 ^ k)
    have hnnonneg : 0 ≤ n := by omega
    calc
      m * n ≤ ((2 : ℤ) * (2 ^ k : ℕ)) * n :=
        mul_le_mul_of_nonneg_right hmUpper hnnonneg
      _ ≤ ((2 : ℤ) * (2 ^ k : ℕ)) * (N / 2 ^ k : ℕ) :=
        mul_le_mul_of_nonneg_left hnUpper (by positivity)
      _ = (2 : ℤ) * ((2 ^ k : ℕ) * (N / 2 ^ k : ℕ)) := by ring
      _ ≤ (2 : ℤ) * N := by
        gcongr
        exact_mod_cast hmulDiv

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PrimitiveWeightedFamilyMassBound

namespace AnalyticNumberTheory.LargeSieve

open Finset

private theorem wu173_primitiveCharacter_card_le_totient_mass (q : ℕ) (hq : 0 < q) :
    Fintype.card (PrimitiveCharacter q) ≤ q.totient := by
  exact primitiveCharacter_card_le_totient_basic q hq

private theorem wu173_sum_Icc_one_cast (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, (q : ℝ)) = (Q : ℝ) * ((Q : ℝ) + 1) / 2 := by
  induction Q with
  | zero => simp
  | succ Q ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ Q + 1), ih]
      push_cast
      ring

theorem weightedPrimitiveFamilyMass_le_triangular
    (Q : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 Q) :
    weightedPrimitiveFamilyMass S ≤ (Q : ℝ) * ((Q : ℝ) + 1) / 2 := by
  have hterm : ∀ q ∈ S,
      ((q : ℝ) / (q.totient : ℝ)) * Fintype.card (PrimitiveCharacter q) ≤ (q : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp (hS hq)).1
    have hq0 : 0 < q := by omega
    have htot : 0 < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq0
    have hcard : (Fintype.card (PrimitiveCharacter q) : ℝ) ≤ (q.totient : ℝ) := by
      exact_mod_cast wu173_primitiveCharacter_card_le_totient_mass q hq0
    calc
      _ ≤ ((q : ℝ) / (q.totient : ℝ)) * (q.totient : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = (q : ℝ) := div_mul_cancel₀ _ htot.ne'
  unfold weightedPrimitiveFamilyMass
  calc
    (∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) * Fintype.card (PrimitiveCharacter q)) ≤
        ∑ q ∈ S, (q : ℝ) := by
          exact sum_le_sum fun q hq => hterm q hq
    _ ≤ ∑ q ∈ Icc 1 Q, (q : ℝ) := by
      exact sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.cast_nonneg _)
    _ = (Q : ℝ) * ((Q : ℝ) + 1) / 2 := wu173_sum_Icc_one_cast Q

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.ProductionVaughanTypeIIRectangularCoeffBounds

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

theorem finite_norm_sum_sq_le_card_mul_energy
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℂ) :
    (∑ x ∈ S, ‖a x‖) ^ 2 ≤
      (S.card : ℝ) * ∑ x ∈ S, Complex.normSq (a x) := by
  calc
    (∑ x ∈ S, ‖a x‖) ^ 2 ≤
        (∑ x ∈ S, ‖a x‖ ^ 2) * (∑ _x ∈ S, (1 : ℝ) ^ 2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S
        (fun x => ‖a x‖) (fun _ => (1 : ℝ))
    _ = (S.card : ℝ) * ∑ x ∈ S, Complex.normSq (a x) := by
      simp [Complex.normSq_eq_norm_sq, mul_comm]

theorem vaughanTypeIIRectLeftCoeff_energy_le
    (N u k : ℕ) :
    (∑ d ∈ Finset.Icc ((2 ^ k : ℕ) : ℤ)
        (((2 ^ (k + 1) - 1 : ℕ) : ℤ)),
      Complex.normSq (vaughanTypeIIRectLeftCoeff N u k d)) ≤
      ((2 ^ k : ℕ) : ℝ) := by
  calc
    _ ≤ ∑ _d ∈ Finset.Icc ((2 ^ k : ℕ) : ℤ)
        (((2 ^ (k + 1) - 1 : ℕ) : ℤ)), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      unfold vaughanTypeIIRectLeftCoeff
      split_ifs with h
      · rw [Complex.normSq_eq_norm_sq]
        rcases ArithmeticFunction.moebius_eq_or d.toNat with hμ | hμ | hμ <;>
          simp [vaughanMoebiusCoeff, hμ]
      · simp
    _ = ((2 ^ k : ℕ) : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      rw [Int.card_Icc]
      have hp : 1 ≤ 2 ^ (k + 1) := (Nat.one_le_iff_ne_zero).2 (pow_ne_zero _ (by norm_num))
      rw [Nat.cast_sub hp]
      have heq : (((2 ^ (k + 1) : ℕ) : ℤ) - (1 : ℕ) + 1 -
          ((2 ^ k : ℕ) : ℤ)) = ((2 ^ k : ℕ) : ℤ) := by
        push_cast
        rw [pow_succ]
        ring
      rw [heq, Int.toNat_natCast]

theorem normSq_finset_sum_le_card_mul_energy
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℂ) :
    Complex.normSq (∑ x ∈ S, a x) ≤
      (S.card : ℝ) * ∑ x ∈ S, Complex.normSq (a x) := by
  rw [Complex.normSq_eq_norm_sq]
  calc
    ‖∑ x ∈ S, a x‖ ^ 2 ≤ (∑ x ∈ S, ‖a x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S a) 2
    _ ≤ _ := finite_norm_sum_sq_le_card_mul_energy S a

private theorem wu169_vaughanTypeIIRectRightCoeff_normSq_le_divisor
    (N v l X : ℕ) (t : ℤ) (ht : t ∈ Finset.Icc (1 : ℤ) X) :
    Complex.normSq (vaughanTypeIIRectRightCoeff N v l t) ≤
      (t.toNat.divisors.card : ℝ) ^ 2 * Real.log (X + 1 : ℕ) ^ 2 := by
  let S := (vaughanCanonicalDyadicBlock N v l).filter (fun e => e ∣ t.toNat)
  have htI := Finset.mem_Icc.mp ht
  have htpos : 0 < t := lt_of_lt_of_le Int.zero_lt_one htI.1
  have htnatpos : 0 < t.toNat := by omega
  have htX : t.toNat ≤ X := by
    have htcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg htpos.le
    exact_mod_cast htcast.trans_le htI.2
  have hSsub : S ⊆ t.toNat.divisors := by
    intro e he
    have he' := Finset.mem_filter.mp he
    exact Nat.mem_divisors.mpr ⟨he'.2, htnatpos.ne'⟩
  have hcard : (S.card : ℝ) ≤ (t.toNat.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSsub
  have hterm : ∀ e ∈ S,
      Complex.normSq (vaughanMangoldtCoeff e) ≤ Real.log (X + 1 : ℕ) ^ 2 := by
    intro e he
    have he' := Finset.mem_filter.mp he
    have hepos : 0 < e := (mem_vaughanCanonicalDyadicBlock.mp he'.1).1
    have het : e ≤ t.toNat := Nat.le_of_dvd htnatpos he'.2
    have hlog : Real.log (e : ℝ) ≤ Real.log (X + 1 : ℕ) := by
      apply Real.strictMonoOn_log.monotoneOn
      · show (0 : ℝ) < e
        exact_mod_cast hepos
      · show (0 : ℝ) < (X + 1 : ℕ)
        positivity
      · exact_mod_cast (het.trans htX).trans (Nat.le_succ X)
    rw [Complex.normSq_eq_norm_sq]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    calc
      ‖vaughanMangoldtCoeff e‖ = ArithmeticFunction.vonMangoldt e := by
        simp [vaughanMangoldtCoeff,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ Real.log (e : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (X + 1 : ℕ) := hlog
  have henergy : (∑ e ∈ S, Complex.normSq (vaughanMangoldtCoeff e)) ≤
      (S.card : ℝ) * Real.log (X + 1 : ℕ) ^ 2 := by
    calc
      _ ≤ ∑ _e ∈ S, Real.log (X + 1 : ℕ) ^ 2 := Finset.sum_le_sum hterm
      _ = _ := by simp
  have hrewrite : vaughanTypeIIRectRightCoeff N v l t =
      ∑ e ∈ S, vaughanMangoldtCoeff e := by
    unfold vaughanTypeIIRectRightCoeff S
    rw [Finset.sum_filter]
  rw [hrewrite]
  calc
    Complex.normSq (∑ e ∈ S, vaughanMangoldtCoeff e) ≤
        (S.card : ℝ) * ∑ e ∈ S, Complex.normSq (vaughanMangoldtCoeff e) :=
      normSq_finset_sum_le_card_mul_energy S _
    _ ≤ (S.card : ℝ) * ((S.card : ℝ) * Real.log (X + 1 : ℕ) ^ 2) := by
      gcongr
    _ ≤ (t.toNat.divisors.card : ℝ) *
        ((t.toNat.divisors.card : ℝ) * Real.log (X + 1 : ℕ) ^ 2) := by
      gcongr
    _ = (t.toNat.divisors.card : ℝ) ^ 2 * Real.log (X + 1 : ℕ) ^ 2 := by ring

theorem vaughanTypeIIRectRightCoeff_energy_le
    (N v k l : ℕ) :
    (∑ t ∈ Finset.Icc ((2 ^ l : ℕ) : ℤ) ((N / 2 ^ k : ℕ) : ℤ),
      Complex.normSq (vaughanTypeIIRectRightCoeff N v l t)) ≤
      27 * ((N / 2 ^ k : ℕ) : ℝ) *
        Real.log (N / 2 ^ k + 1 : ℕ) ^ 5 := by
  let X := N / 2 ^ k
  have hsub : Finset.Icc ((2 ^ l : ℕ) : ℤ) (X : ℤ) ⊆
      Finset.Icc (1 : ℤ) (X : ℤ) := by
    intro t ht
    have hpow : 1 ≤ 2 ^ l :=
      (Nat.one_le_iff_ne_zero).2 (pow_ne_zero _ (by norm_num))
    exact Finset.mem_Icc.mpr ⟨
      (show (1 : ℤ) ≤ (2 ^ l : ℕ) by exact_mod_cast hpow).trans
        (Finset.mem_Icc.mp ht).1,
      (Finset.mem_Icc.mp ht).2⟩
  calc
    (∑ t ∈ Finset.Icc ((2 ^ l : ℕ) : ℤ) (X : ℤ),
        Complex.normSq (vaughanTypeIIRectRightCoeff N v l t)) ≤
      ∑ t ∈ Finset.Icc (1 : ℤ) (X : ℤ),
        Complex.normSq (vaughanTypeIIRectRightCoeff N v l t) := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun t ht hnot => Complex.normSq_nonneg _)
    _ ≤ ∑ t ∈ Finset.Icc (1 : ℤ) (X : ℤ),
        (t.toNat.divisors.card : ℝ) ^ 2 * Real.log (X + 1 : ℕ) ^ 2 := by
          exact Finset.sum_le_sum fun t ht =>
            wu169_vaughanTypeIIRectRightCoeff_normSq_le_divisor N v l X t ht
    _ = divisorSquarePrefix X * Real.log (X + 1 : ℕ) ^ 2 := by
          unfold divisorSquarePrefix
          rw [Finset.sum_mul]
    _ ≤ (27 * (X : ℝ) * Real.log (X + 1 : ℕ) ^ 3) *
        Real.log (X + 1 : ℕ) ^ 2 := by
          gcongr
          exact divisorSquareMomentBound_27 X
    _ = 27 * (X : ℝ) * Real.log (X + 1 : ℕ) ^ 5 := by ring
    _ = 27 * ((N / 2 ^ k : ℕ) : ℝ) *
        Real.log (N / 2 ^ k + 1 : ℕ) ^ 5 := by rfl

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.ProductionVaughanTypeIIRectangularExplicitShell

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanTypeIIRectangularX (N k : ℕ) : ℕ := N / 2 ^ k

def vaughanTypeIIRectangularD (k : ℕ) : ℕ := 2 ^ k

def vaughanTypeIIRectangularT (N k l : ℕ) : ℕ :=
  vaughanTypeIIRectangularX N k - 2 ^ l + 1

def vaughanTypeIIRectangularEright (N k : ℕ) : ℝ :=
  27 * (vaughanTypeIIRectangularX N k : ℝ) *
    Real.log (vaughanTypeIIRectangularX N k + 1 : ℕ) ^ 5

def vaughanTypeIIRectangularRexp (N k l Q : ℕ) : ℝ :=
  Real.sqrt (largeSieveBound (vaughanTypeIIRectangularD k)
      (1 / (Q : ℝ) ^ 2) * (vaughanTypeIIRectangularD k : ℝ)) *
    Real.sqrt (largeSieveBound (vaughanTypeIIRectangularT N k l)
      (1 / (Q : ℝ) ^ 2) * vaughanTypeIIRectangularEright N k)

def vaughanTypeIIRectangularL1exp (N k l : ℕ) : ℝ :=
  Real.sqrt ((vaughanTypeIIRectangularD k : ℝ) *
      (vaughanTypeIIRectangularD k : ℝ)) *
    Real.sqrt ((vaughanTypeIIRectangularT N k l : ℝ) *
      vaughanTypeIIRectangularEright N k)

private theorem wu170_active_geometry
    (N u v k l : ℕ)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    2 ^ l ≤ N / 2 ^ k := by
  have hcorner : 2 ^ k * 2 ^ l ≤ N :=
    (mem_vaughanTypeIIActiveCanonicalRectangles.mp hactive).2
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ k)).2
    (by simpa [mul_comm] using hcorner)

private theorem wu170_left_upper_endpoint (k : ℕ) :
    (2 ^ k : ℤ) - 1 + (2 ^ k : ℕ) =
      (((2 ^ (k + 1) - 1 : ℕ) : ℤ)) := by
  have hp : 1 ≤ 2 ^ (k + 1) :=
    (Nat.one_le_iff_ne_zero).2 (pow_ne_zero _ (by norm_num))
  rw [Nat.cast_sub hp, pow_succ]
  push_cast
  ring

private theorem wu170_right_upper_endpoint
    (N u v k l : ℕ)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    (2 ^ l : ℤ) - 1 + (N / 2 ^ k - 2 ^ l + 1 : ℕ) =
      ((N / 2 ^ k : ℕ) : ℤ) := by
  have hl := wu170_active_geometry N u v k l hactive
  rw [Nat.cast_add, Nat.cast_sub hl]
  push_cast
  ring

private theorem wu170_rectangular_cards
    (N u v k l : ℕ)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    (Finset.Icc ((2 ^ k : ℕ) : ℤ)
        (((2 ^ (k + 1) - 1 : ℕ) : ℤ))).card = 2 ^ k ∧
    (Finset.Icc ((2 ^ l : ℕ) : ℤ)
        ((N / 2 ^ k : ℕ) : ℤ)).card =
      N / 2 ^ k - 2 ^ l + 1 := by
  have hl := wu170_active_geometry N u v k l hactive
  constructor
  · rw [Int.card_Icc]
    have hp : 1 ≤ 2 ^ (k + 1) :=
      (Nat.one_le_iff_ne_zero).2 (pow_ne_zero _ (by norm_num))
    have heq : ((((2 ^ (k + 1) - 1 : ℕ) : ℤ) + 1 - (2 ^ k : ℕ))) =
        ((2 ^ k : ℕ) : ℤ) := by
      rw [Nat.cast_sub hp, pow_succ]
      push_cast
      ring
    rw [heq, Int.toNat_natCast]
  · rw [Int.card_Icc]
    have heq : (((N / 2 ^ k : ℕ) : ℤ) + 1 - (2 ^ l : ℕ)) =
        ((N / 2 ^ k - 2 ^ l + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hl]
      push_cast
      ring
    rw [heq, Int.toNat_natCast]

theorem vaughanTypeIIRectangular_rankOneRectangularLSRHS_le_Rexp
    (N u v k l Q : ℕ) (hQ : 0 < Q)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    rankOneRectangularLSRHS
        (vaughanTypeIIRectLeftCoeff N u k)
        (vaughanTypeIIRectRightCoeff N v l)
        ((2 ^ k : ℤ) - 1) ((2 ^ l : ℤ) - 1)
        (2 ^ k) (N / 2 ^ k - 2 ^ l + 1) Q ≤
      vaughanTypeIIRectangularRexp N k l Q := by
  have hleft := vaughanTypeIIRectLeftCoeff_energy_le N u k
  have hright := vaughanTypeIIRectRightCoeff_energy_le N v k l
  have hdelta : 0 < (1 / (Q : ℝ) ^ 2) := by positivity
  have hCD : 0 ≤ largeSieveBound (2 ^ k) (1 / (Q : ℝ) ^ 2) :=
    largeSieveBound_nonneg _ hdelta
  have hCT : 0 ≤ largeSieveBound (N / 2 ^ k - 2 ^ l + 1)
      (1 / (Q : ℝ) ^ 2) := largeSieveBound_nonneg _ hdelta
  unfold rankOneRectangularLSRHS vaughanTypeIIRectangularRexp
    vaughanTypeIIRectangularD vaughanTypeIIRectangularT
    vaughanTypeIIRectangularEright vaughanTypeIIRectangularX
  rw [show (2 ^ k : ℤ) - 1 + 1 = ((2 ^ k : ℕ) : ℤ) by norm_num,
    wu170_left_upper_endpoint k,
    show (2 ^ l : ℤ) - 1 + 1 = ((2 ^ l : ℕ) : ℤ) by norm_num,
    wu170_right_upper_endpoint N u v k l hactive]
  apply mul_le_mul
  · apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hCD
    simpa [Complex.normSq_eq_norm_sq] using hleft
  · apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hCT
    simpa [Complex.normSq_eq_norm_sq] using hright
  · positivity
  · positivity

theorem vaughanTypeIIRectangular_rectangularCoefficientL1_le_L1exp
    (N u v k l : ℕ)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    rectangularCoefficientL1
        (vaughanTypeIIRectLeftCoeff N u k)
        (vaughanTypeIIRectRightCoeff N v l)
        ((2 ^ k : ℤ) - 1) ((2 ^ l : ℤ) - 1)
        (2 ^ k) (N / 2 ^ k - 2 ^ l + 1) ≤
      vaughanTypeIIRectangularL1exp N k l := by
  let A : ℝ := ∑ m ∈ Finset.Icc ((2 ^ k : ℕ) : ℤ)
      (((2 ^ (k + 1) - 1 : ℕ) : ℤ)), ‖vaughanTypeIIRectLeftCoeff N u k m‖
  let B : ℝ := ∑ n ∈ Finset.Icc ((2 ^ l : ℕ) : ℤ)
      ((N / 2 ^ k : ℕ) : ℤ),
      ‖vaughanTypeIIRectRightCoeff N v l n‖
  have hcards := wu170_rectangular_cards N u v k l hactive
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hAsq := finite_norm_sum_sq_le_card_mul_energy
    (Finset.Icc ((2 ^ k : ℕ) : ℤ) (((2 ^ (k + 1) - 1 : ℕ) : ℤ)))
    (vaughanTypeIIRectLeftCoeff N u k)
  have hBsq := finite_norm_sum_sq_le_card_mul_energy
    (Finset.Icc ((2 ^ l : ℕ) : ℤ) ((N / 2 ^ k : ℕ) : ℤ))
    (vaughanTypeIIRectRightCoeff N v l)
  rw [hcards.1] at hAsq
  rw [hcards.2] at hBsq
  have hleft := vaughanTypeIIRectLeftCoeff_energy_le N u k
  have hright := vaughanTypeIIRectRightCoeff_energy_le N v k l
  have hAle : A ≤ Real.sqrt (((2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    exact hAsq.trans (mul_le_mul_of_nonneg_left hleft (by positivity))
  have hBle : B ≤ Real.sqrt (((N / 2 ^ k - 2 ^ l + 1 : ℕ) : ℝ) *
      vaughanTypeIIRectangularEright N k) := by
    apply Real.le_sqrt_of_sq_le
    exact hBsq.trans (mul_le_mul_of_nonneg_left hright (by positivity))
  unfold rectangularCoefficientL1 vaughanTypeIIRectangularL1exp
    vaughanTypeIIRectangularD vaughanTypeIIRectangularT
  rw [show (2 ^ k : ℤ) - 1 + 1 = ((2 ^ k : ℕ) : ℤ) by norm_num,
    wu170_left_upper_endpoint k,
    show (2 ^ l : ℤ) - 1 + 1 = ((2 ^ l : ℕ) : ℤ) by norm_num,
    wu170_right_upper_endpoint N u v k l hactive]
  change A * B ≤ _
  exact mul_le_mul hAle hBle hB0 (Real.sqrt_nonneg _)

theorem vaughanActualCanonicalCollectedShellWeightedMean_le_explicit
    (N Q u v k l : ℕ) (hN : 3 ≤ N) (hQ : 0 < Q)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    vaughanActualCanonicalCollectedShellWeightedMean N u v k l S ≤
      (1 / 2 + (14 * Real.log ((2 * N : ℕ) : ℝ) + 4) / Real.pi) *
        vaughanTypeIIRectangularRexp N k l Q +
      (8 / (Real.pi * ((2 * N : ℕ) : ℝ))) *
        vaughanTypeIIRectangularL1exp N k l * weightedPrimitiveFamilyMass S := by
  calc
    vaughanActualCanonicalCollectedShellWeightedMean N u v k l S ≤
        (1 / 2 + (14 * Real.log ((2 * N : ℕ) : ℝ) + 4) / Real.pi) *
          rankOneRectangularLSRHS
            (vaughanTypeIIRectLeftCoeff N u k)
            (vaughanTypeIIRectRightCoeff N v l)
            ((2 ^ k : ℤ) - 1) ((2 ^ l : ℤ) - 1)
            (2 ^ k) (N / 2 ^ k - 2 ^ l + 1) Q +
        (8 / (Real.pi * ((2 * N : ℕ) : ℝ))) *
          rectangularCoefficientL1
            (vaughanTypeIIRectLeftCoeff N u k)
            (vaughanTypeIIRectRightCoeff N v l)
            ((2 ^ k : ℤ) - 1) ((2 ^ l : ℤ) - 1)
            (2 ^ k) (N / 2 ^ k - 2 ^ l + 1) * weightedPrimitiveFamilyMass S :=
      vaughanActualCanonicalCollectedShellWeightedMean_le N Q u v k l hN hQ S hS hactive
    _ ≤ _ := by
      have hR := vaughanTypeIIRectangular_rankOneRectangularLSRHS_le_Rexp
        N u v k l Q hQ hactive
      have hL := vaughanTypeIIRectangular_rectangularCoefficientL1_le_L1exp
        N u v k l hactive
      have hdamp : 0 ≤
          (1 / 2 + (14 * Real.log ((2 * N : ℕ) : ℝ) + 4) / Real.pi) := by
        have hlog : 0 ≤ Real.log ((2 * N : ℕ) : ℝ) := by
          apply Real.log_nonneg
          exact_mod_cast (show 1 ≤ 2 * N by omega)
        positivity
      have herr : 0 ≤ 8 / (Real.pi * ((2 * N : ℕ) : ℝ)) := by positivity
      have hmass : 0 ≤ weightedPrimitiveFamilyMass S := by
        unfold weightedPrimitiveFamilyMass
        positivity
      gcongr

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVPayload

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

def StandardBVPayload (N Q : ℕ) : ℝ :=
  discreteAbelAmplifierPrefixMax N *
    (principalBadPhysical N Q + primePowerPhysical N Q +
      2 * directConductorCorrectionMean vonMangoldtIntegerCoeff N Q)

lemma natLog2_cast_le_two_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hp : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hpR : (0 : ℝ) < (2 : ℝ) ^ Nat.log2 n := by positivity
  have hple : (2 : ℝ) ^ Nat.log2 n ≤ (n : ℝ) := by exact_mod_cast hp
  have hlog := Real.log_le_log hpR hple
  rw [Real.log_pow] at hlog
  have htwo : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  nlinarith

lemma natSqrt_cast_le_realSqrt (n : ℕ) :
    (n.sqrt : ℝ) ≤ Real.sqrt n := by
  have hsq : ((n.sqrt : ℝ) : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast (show n.sqrt ^ 2 ≤ n by simpa [pow_two] using Nat.sqrt_le n)
  have hrsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  nlinarith [Real.sqrt_nonneg (n : ℝ), (show (0 : ℝ) ≤ n.sqrt by positivity)]

theorem log_pow_le_sqrt_eventually (k : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      Real.log (N : ℝ) ^ k ≤ Real.sqrt N := by
  have hR := (Real.isLittleO_pow_log_id_atTop (n := 2 * k)).eventuallyLE
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hR
  filter_upwards [hN, eventually_ge_atTop (2 : ℕ)] with N hlog hN2
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ N by omega))
  have hs : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  simp only [id, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog0 _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ N)] at hlog
  rw [mul_comm, pow_mul] at hlog
  nlinarith [Real.sqrt_nonneg (N : ℝ), pow_nonneg hlog0 k]

theorem Q_sqrt_log_payable (A k : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ Q : ℕ,
      (Q : ℝ) ≤ Real.sqrt N / Real.log N ^ (A + k) →
      (Q : ℝ) * (Real.sqrt N + 1) * Real.log N ^ k ≤
        2 * (N : ℝ) / Real.log N ^ A := by
  filter_upwards [log_pow_le_sqrt_eventually k,
    eventually_ge_atTop (3 : ℕ)] with N hk hN Q hQ
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < N by omega))
  have hs1 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by
    exact_mod_cast (show 1 ≤ N by omega))
  have hs2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hden : 0 < Real.log (N : ℝ) ^ (A + k) := pow_pos hlog _
  have hQ' : (Q : ℝ) * Real.log (N : ℝ) ^ (A + k) ≤ Real.sqrt N :=
    (le_div_iff₀ hden).mp hQ
  have hmain : (Q : ℝ) * Real.sqrt N * Real.log N ^ k ≤
      (N : ℝ) / Real.log N ^ A := by
    apply (le_div_iff₀ (pow_pos hlog A)).2
    calc
      (Q : ℝ) * Real.sqrt N * Real.log N ^ k * Real.log N ^ A =
          Real.sqrt N * ((Q : ℝ) * Real.log N ^ (A + k)) := by
            rw [pow_add]
            ring
      _ ≤ Real.sqrt N * Real.sqrt N := by gcongr
      _ = (N : ℝ) := by rw [← sq, hs2]
  have hsmall : (Q : ℝ) * 1 * Real.log N ^ k ≤
      (Q : ℝ) * Real.sqrt N * Real.log N ^ k := by gcongr
  calc
    (Q : ℝ) * (Real.sqrt N + 1) * Real.log N ^ k =
        (Q : ℝ) * Real.sqrt N * Real.log N ^ k +
          (Q : ℝ) * 1 * Real.log N ^ k := by ring
    _ ≤ (N : ℝ) / Real.log N ^ A + (N : ℝ) / Real.log N ^ A := by
      exact add_le_add hmain (hsmall.trans hmain)
    _ = 2 * (N : ℝ) / Real.log N ^ A := by ring

theorem StandardBVPayload_le_explicit :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ Q : ℕ, Q ≤ N →
      StandardBVPayload N Q ≤
        90 * (Q : ℝ) * (Real.sqrt N + 1) * Real.log N ^ 3 := by
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN Q hQN
  by_cases hQzero : Q = 0
  · subst Q
    simp [StandardBVPayload, principalBadPhysical, primePowerPhysical,
      directConductorCorrectionMean]
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hQzero
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQpos
  have hNR : (0 : ℝ) < N := by positivity
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    have hexp : Real.exp 1 < (N : ℝ) := by
      calc
        Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        _ ≤ (N : ℝ) := by exact_mod_cast hN
    exact ((Real.lt_log_iff_exp_lt hNR).2 hexp).le
  have hlog0 : 0 ≤ Real.log (N : ℝ) := by linarith
  have hlog2N := natLog2_cast_le_two_log (show 2 ≤ N by omega)
  have hpp := primePowerPhysical_le_explicit N Q
  have hbad := principalBadPhysical_le_explicit N Q
  have hcond := directConductorCorrectionMean_vonMangoldt_le N Q
  have hsqrt := natSqrt_cast_le_realSqrt N
  have habel := discreteAbelAmplifierPrefixMax_le_two_inv_log_two N
  have hab3 : discreteAbelAmplifierPrefixMax N ≤ 3 := by
    refine habel.trans ?_
    have htwo : (2 / 3 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    rw [mul_inv_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith
  have hlogQ : (Nat.log2 Q : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    by_cases hQ2 : 2 ≤ Q
    · have hlogmono : Real.log (Q : ℝ) ≤ Real.log (N : ℝ) :=
        Real.strictMonoOn_log.monotoneOn
          (by change (0 : ℝ) < (Q : ℝ); exact_mod_cast hQpos)
          hNR (by exact_mod_cast hQN)
      linarith [natLog2_cast_le_two_log hQ2]
    · have hQle : Q ≤ 1 := by omega
      have hlog2Q : Nat.log2 Q = 0 := by interval_cases Q; rfl
      rw [hlog2Q]
      norm_num
      exact hlog0
  have hL : (Nat.log2 N + 1 : ℝ) ≤ 3 * Real.log N := by linarith
  let X : ℝ := (Q : ℝ) * (Real.sqrt N + 1) * Real.log N ^ 3
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hbad' : principalBadPhysical N Q ≤ 6 * X := by
    refine hbad.trans ?_
    dsimp [X]
    calc
      (Q : ℝ) * (Nat.log2 Q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N
          ≤ (Q : ℝ) * (2 * Real.log N) * (3 * Real.log N) * Real.log N := by
            gcongr
      _ ≤ 6 * ((Q : ℝ) * (Real.sqrt N + 1) * Real.log N ^ 3) := by
            have hs : 1 ≤ Real.sqrt (N : ℝ) + 1 := by
              linarith [Real.sqrt_nonneg (N : ℝ)]
            calc
              (Q : ℝ) * (2 * Real.log N) * (3 * Real.log N) * Real.log N =
                  (6 * (Q : ℝ) * Real.log N ^ 3) * 1 := by ring
              _ ≤ (6 * (Q : ℝ) * Real.log N ^ 3) *
                    (Real.sqrt N + 1) :=
                mul_le_mul_of_nonneg_left hs (by positivity)
              _ = 6 * ((Q : ℝ) * (Real.sqrt N + 1) * Real.log N ^ 3) := by ring
  have hcond' : 2 * directConductorCorrectionMean vonMangoldtIntegerCoeff N Q ≤
      12 * X := by
    have hc := mul_le_mul_of_nonneg_left hcond (by norm_num : (0 : ℝ) ≤ 2)
    refine hc.trans ?_
    dsimp [X]
    calc
      2 * ((Q : ℝ) *
          (2 * (Nat.log2 Q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N))
          ≤ 2 * ((Q : ℝ) *
            (2 * (2 * Real.log N) * (3 * Real.log N) * Real.log N)) := by
              gcongr
      _ ≤ 12 * ((Q : ℝ) * (Real.sqrt N + 1) * Real.log N ^ 3) := by
              have hs : 2 ≤ Real.sqrt (N : ℝ) + 1 := by
                have hsN : 1 ≤ Real.sqrt (N : ℝ) :=
                  Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ N by omega))
                linarith
              calc
                2 * ((Q : ℝ) *
                    (2 * (2 * Real.log N) * (3 * Real.log N) * Real.log N)) =
                    (12 * (Q : ℝ) * Real.log N ^ 3) * 2 := by ring
                _ ≤ (12 * (Q : ℝ) * Real.log N ^ 3) *
                      (Real.sqrt N + 1) :=
                  mul_le_mul_of_nonneg_left hs (by positivity)
                _ = 12 * ((Q : ℝ) * (Real.sqrt N + 1) * Real.log N ^ 3) := by ring
  have hpp' : primePowerPhysical N Q ≤ 6 * X := by
    refine hpp.trans ?_
    unfold primePowerCorrectionExplicitBound
    change (Q : ℝ) * (((N.sqrt + 1 : ℕ) : ℝ) *
      (Nat.log2 N + 1 : ℝ) * Real.log N) ≤ 6 * X
    dsimp [X]
    have hsN : ((N.sqrt + 1 : ℕ) : ℝ) ≤ Real.sqrt N + 1 := by
      norm_num
      linarith
    calc
      (Q : ℝ) * (((N.sqrt + 1 : ℕ) : ℝ) *
          (Nat.log2 N + 1 : ℝ) * Real.log N)
          ≤ (Q : ℝ) * ((Real.sqrt N + 1) *
            (3 * Real.log N) * Real.log N) := by gcongr
      _ ≤ 6 * ((Q : ℝ) * (Real.sqrt N + 1) * Real.log N ^ 3) := by
            have := mul_nonneg (show (0 : ℝ) ≤ (Q : ℝ) * (Real.sqrt N + 1) by positivity)
              (sq_nonneg (Real.log N))
            nlinarith
  unfold StandardBVPayload
  have hins : principalBadPhysical N Q + primePowerPhysical N Q +
      2 * directConductorCorrectionMean vonMangoldtIntegerCoeff N Q ≤ 30 * X := by
    calc
      _ ≤ 6 * X + 6 * X + 12 * X := add_le_add (add_le_add hbad' hpp') hcond'
      _ ≤ 30 * X := by nlinarith [hX0]
  have hins0 : 0 ≤ principalBadPhysical N Q + primePowerPhysical N Q +
      2 * directConductorCorrectionMean vonMangoldtIntegerCoeff N Q := by
    have hb0 : 0 ≤ principalBadPhysical N Q := by
      unfold principalBadPhysical
      positivity
    have hp0 : 0 ≤ primePowerPhysical N Q := by
      unfold primePowerPhysical
      apply Finset.sum_nonneg
      intro q hq
      unfold lambdaPrimePowerCorrectionPrefixMaxError
      exact Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)
    have hc0 : 0 ≤ directConductorCorrectionMean vonMangoldtIntegerCoeff N Q := by
      unfold directConductorCorrectionMean
      apply Finset.sum_nonneg
      intro q hq
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun χ _ => conductorErrorAmplitude_nonneg χ _ _)
    positivity
  calc
    discreteAbelAmplifierPrefixMax N *
        (principalBadPhysical N Q + primePowerPhysical N Q +
          2 * directConductorCorrectionMean vonMangoldtIntegerCoeff N Q)
        ≤ 3 * (30 * X) := mul_le_mul hab3 hins hins0 (by norm_num)
    _ = 90 * (Q : ℝ) * (Real.sqrt N + 1) * Real.log N ^ 3 := by
      dsimp [X]
      ring

theorem StandardBVPayload_payable (A : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ Q : ℕ,
      (Q : ℝ) ≤ Real.sqrt N / Real.log N ^ (A + 3) →
      StandardBVPayload N Q ≤
        180 * (N : ℝ) / Real.log N ^ A := by
  filter_upwards [StandardBVPayload_le_explicit,
    Q_sqrt_log_payable A 3, eventually_ge_atTop (3 : ℕ)] with
      N hpayload hpay hN Q hQ
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    have hNR : (0 : ℝ) < N := by positivity
    have hexp : Real.exp 1 < (N : ℝ) := by
      calc
        Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        _ ≤ (N : ℝ) := by exact_mod_cast hN
    exact ((Real.lt_log_iff_exp_lt hNR).2 hexp).le
  have hden : 1 ≤ Real.log N ^ (A + 3) := one_le_pow₀ hlog
  have hsqrt0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hcut : Real.sqrt N / Real.log N ^ (A + 3) ≤ Real.sqrt N :=
    div_le_self hsqrt0 hden
  have hsquare : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hsqrtN : Real.sqrt (N : ℝ) ≤ N := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    nlinarith
  have hQNreal : (Q : ℝ) ≤ N := hQ.trans (hcut.trans hsqrtN)
  have hQN : Q ≤ N := by exact_mod_cast hQNreal
  calc
    StandardBVPayload N Q ≤
        90 * (Q : ℝ) * (Real.sqrt N + 1) * Real.log N ^ 3 :=
      hpayload Q hQN
    _ ≤ 90 * (2 * (N : ℝ) / Real.log N ^ A) := by
      have hm := mul_le_mul_of_nonneg_left (hpay Q hQ) (by norm_num : (0 : ℝ) ≤ 90)
      simpa [mul_assoc] using hm
    _ = 180 * (N : ℝ) / Real.log N ^ A := by ring

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVSufficientAssembly

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

def StandardBVLowSiegelWalfiszSource : Prop :=
  ∀ A C B : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ᶠ N : ℕ in Filter.atTop,
      let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
      2 * discreteAbelAmplifierPrefixMax N * lowConductorPhysical N Q C +
          discreteAbelAmplifierPrefixMax N * principalGlobalPhysical N Q +
          chebyshevToLiPhysical N Q ≤
        K * (N : ℝ) / Real.log N ^ A

private lemma wu139_amplitude_three_piece
    {x a b c : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : x ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2)) :
    x ≤ 2 * (a + b + c) := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b + c)]

theorem apNormalizedPrimitiveMeanOn_vaughan_le
    (N : ℕ) (S : Finset ℕ) (u v : ℕ) :
    apNormalizedPrimitiveMeanOn vonMangoldtIntegerCoeff N S ≤
      2 * (apNormalizedPrimitiveMeanOn
          (vaughanTypeICoeff vaughanUnitIntegerCoeff u v) N S +
        apNormalizedPrimitiveMeanOn
          (vaughanTypeIICoeff vaughanUnitIntegerCoeff u v) N S +
        apNormalizedPrimitiveMeanOn
          (vaughanSmallCoeff vaughanUnitIntegerCoeff v) N S) := by
  unfold apNormalizedPrimitiveMeanOn
  calc
    _ ≤ ∑ q ∈ S, ((q.totient : ℝ)⁻¹) *
        ∑ χ : PrimitiveCharacter q,
          2 * (primitivePrefixAmplitude
              (vaughanTypeICoeff vaughanUnitIntegerCoeff u v) N q χ +
            primitivePrefixAmplitude
              (vaughanTypeIICoeff vaughanUnitIntegerCoeff u v) N q χ +
            primitivePrefixAmplitude
              (vaughanSmallCoeff vaughanUnitIntegerCoeff v) N q χ) := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum
        intro χ hχ
        apply wu139_amplitude_three_piece
        · exact primitivePrefixAmplitude_nonneg _ _ _ _
        · exact primitivePrefixAmplitude_nonneg _ _ _ _
        · exact primitivePrefixAmplitude_nonneg _ _ _ _
        · exact primitivePrefixAmplitude_nonneg _ _ _ _
        · rw [primitivePrefixAmplitude_sq, primitivePrefixAmplitude_sq,
            primitivePrefixAmplitude_sq, primitivePrefixAmplitude_sq]
          exact primitiveCharacterPrefixMaxSquare_le_three _ _ _ _ N q χ
            (fun n _ => (vaughanLambdaCoeff_unit_eq n).symm.trans
              (vaughanLambdaCoeff_eq vaughanUnitIntegerCoeff u v n))
      · positivity
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      ring

theorem directConductorMeanOn_le_apNormalizedPrimitiveMeanOn
    (a : ℤ → ℂ) (N Q : ℕ) (S : Finset ℕ) :
    directConductorMeanOn a N Q S ≤
      conductorHarmonicFactor Q ^ 2 * apNormalizedPrimitiveMeanOn a N S := by
  unfold directConductorMeanOn apNormalizedPrimitiveMeanOn
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  calc
    directConductorWeight Q d *
        (∑ ψ : PrimitiveCharacter d, primitivePrefixAmplitude a N d ψ) ≤
      (conductorHarmonicFactor Q ^ 2 / (d.totient : ℝ)) *
        (∑ ψ : PrimitiveCharacter d, primitivePrefixAmplitude a N d ψ) :=
      mul_le_mul_of_nonneg_right (directConductorWeight_le Q d)
        (Finset.sum_nonneg fun ψ _ => primitivePrefixAmplitude_nonneg a N d ψ)
    _ = conductorHarmonicFactor Q ^ 2 *
        (((d.totient : ℝ)⁻¹) *
          ∑ ψ : PrimitiveCharacter d, primitivePrefixAmplitude a N d ψ) := by
      rw [div_eq_mul_inv]
      ring

theorem highConductorPhysical_le_vaughanHybrid
    (N Q C u v : ℕ) :
    highConductorPhysical N Q C ≤
      2 * conductorHarmonicFactor Q ^ 2 *
        (highConductorVaughanTypeIMean N Q C u v +
          highConductorVaughanTypeIIMean N Q C u v +
          highConductorVaughanSmallMean N Q C v) := by
  refine (directConductorMeanOn_le_apNormalizedPrimitiveMeanOn
    vonMangoldtIntegerCoeff N Q (highConductorSet N Q C)).trans ?_
  have hv := mul_le_mul_of_nonneg_left
    (apNormalizedPrimitiveMeanOn_vaughan_le N (highConductorSet N Q C) u v)
    (sq_nonneg (conductorHarmonicFactor Q))
  unfold highConductorVaughanTypeIMean highConductorVaughanTypeIIMean
    highConductorVaughanSmallMean
  nlinarith only [hv]

theorem standardBV_sufficient_at_closed
    (A : ℕ) (B C N Q u v : ℕ) (KL KH : ℝ)
    (hN : 2 ≤ N)
    (hQ : Q = MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ))
    (hlow :
      2 * discreteAbelAmplifierPrefixMax N * lowConductorPhysical N Q C +
          discreteAbelAmplifierPrefixMax N * principalGlobalPhysical N Q +
          chebyshevToLiPhysical N Q ≤
        KL * (N : ℝ) / Real.log N ^ A)
    (hhigh :
      4 * discreteAbelAmplifierPrefixMax N * conductorHarmonicFactor Q ^ 2 *
          (highConductorVaughanTypeIMean N Q C u v +
            highConductorVaughanTypeIIMean N Q C u v +
            highConductorVaughanSmallMean N Q C v) ≤
        KH * (N : ℝ) / Real.log N ^ A)
    (hpayload : StandardBVPayload N Q ≤
      180 * (N : ℝ) / Real.log N ^ A) :
    (∑ q ∈ Finset.Icc 1
        (MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)),
      MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPPrefixMaxError N q) ≤
      (KL + KH + 180) * (N : ℝ) / Real.log N ^ A := by
  subst Q
  let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
  have habel : 0 ≤ discreteAbelAmplifierPrefixMax N := by
    have h0 : 0 ≤ discreteAbelAmplifier 0 := by unfold discreteAbelAmplifier; positivity
    exact h0.trans (by
      unfold discreteAbelAmplifierPrefixMax
      exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨0, by simp, rfl⟩))
  have hconnector := lambdaToLowHighConductorConnector N Q C
  have hhighPhysical := highConductorPhysical_le_vaughanHybrid N Q C u v
  have hpacket := sum_standardPrimeAPPrefixMaxError_le_concretePhysical N Q hN
  have hnon :
      discreteAbelAmplifierPrefixMax N * nonprincipalLambdaPhysical N Q ≤
        2 * discreteAbelAmplifierPrefixMax N *
            (lowConductorPhysical N Q C + highConductorPhysical N Q C) +
          discreteAbelAmplifierPrefixMax N *
            (2 * directConductorCorrectionMean vonMangoldtIntegerCoeff N Q) := by
    have hscaled := mul_le_mul_of_nonneg_left hconnector habel
    nlinarith only [hscaled]
  have hhigh' :
      2 * discreteAbelAmplifierPrefixMax N * highConductorPhysical N Q C ≤
        KH * (N : ℝ) / Real.log N ^ A := by
    refine (mul_le_mul_of_nonneg_left hhighPhysical
      (mul_nonneg (by norm_num) habel)).trans ?_
    change 2 * discreteAbelAmplifierPrefixMax N *
        (2 * conductorHarmonicFactor Q ^ 2 *
          (highConductorVaughanTypeIMean N Q C u v +
            highConductorVaughanTypeIIMean N Q C u v +
            highConductorVaughanSmallMean N Q C v)) ≤ _
    nlinarith only [hhigh]
  have htotal :
      (concreteStandardBVPhysicalTerms N Q).total
          (discreteAbelAmplifierPrefixMax N) ≤
        (KL + KH + 180) * (N : ℝ) / Real.log N ^ A := by
    unfold StandardBVPhysicalTerms.total concreteStandardBVPhysicalTerms
    calc
      _ ≤ (2 * discreteAbelAmplifierPrefixMax N * lowConductorPhysical N Q C +
            discreteAbelAmplifierPrefixMax N * principalGlobalPhysical N Q +
            chebyshevToLiPhysical N Q) +
          (2 * discreteAbelAmplifierPrefixMax N * highConductorPhysical N Q C) +
          discreteAbelAmplifierPrefixMax N *
            (principalBadPhysical N Q + primePowerPhysical N Q +
              2 * directConductorCorrectionMean vonMangoldtIntegerCoeff N Q) := by
        nlinarith only [hnon]
      _ ≤ KL * (N : ℝ) / Real.log N ^ A +
          KH * (N : ℝ) / Real.log N ^ A +
          180 * (N : ℝ) / Real.log N ^ A := by
        exact add_le_add (add_le_add hlow hhigh') (by
          simpa [StandardBVPayload] using hpayload)
      _ = (KL + KH + 180) * (N : ℝ) / Real.log N ^ A := by ring
  exact hpacket.trans htotal

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVHighHybridFeasibility

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

def StandardBVHighTypeITypeIIHybridMovingSource : Prop :=
  ∀ A C B : ℕ, ∃ u v : ℕ → ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ᶠ N : ℕ in Filter.atTop,
      let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
      4 * discreteAbelAmplifierPrefixMax N * conductorHarmonicFactor Q ^ 2 *
          (highConductorVaughanTypeIMean N Q C (u N) (v N) +
            highConductorVaughanTypeIIMean N Q C (u N) (v N) +
            highConductorVaughanSmallMean N Q C (v N)) ≤
        K * (N : ℝ) / Real.log N ^ A

def StandardBVHighTypeITypeIIHybridChosenSource : Prop :=
  ∀ A : ℕ, ∃ B C : ℕ, A + 3 ≤ B ∧
    ∃ u v : ℕ → ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
        4 * discreteAbelAmplifierPrefixMax N * conductorHarmonicFactor Q ^ 2 *
            (highConductorVaughanTypeIMean N Q C (u N) (v N) +
              highConductorVaughanTypeIIMean N Q C (u N) (v N) +
              highConductorVaughanSmallMean N Q C (v N)) ≤
          K * (N : ℝ) / Real.log N ^ A

private theorem wu178_panModulusCutoff_le_standardBVMargin
    (A B N : ℕ) (hAB : A + 3 ≤ B) (hN : 3 ≤ N) :
    (MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ) : ℝ) ≤
      Real.sqrt N / Real.log N ^ (A + 3) := by
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    have he1 : Real.exp 1 < (3 : ℝ) :=
      Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < N)).2
      (he1.trans_le (by exact_mod_cast hN)) |>.le
  have hlog0 : 0 ≤ Real.log (N : ℝ) := by positivity
  have hpow : Real.log (N : ℝ) ^ ((A + 3 : ℕ) : ℝ) ≤
      Real.log (N : ℝ) ^ (B : ℝ) := by
    exact Real.rpow_le_rpow_of_exponent_le hlog (by exact_mod_cast hAB)
  calc
    (MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ) : ℝ) ≤
        (N : ℝ) ^ (1 / 2 : ℝ) / Real.log N ^ (B : ℝ) := by
      exact Nat.floor_le (div_nonneg
        (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg hlog0 _))
    _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) /
        Real.log N ^ ((A + 3 : ℕ) : ℝ) := by
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hlog) _) hpow
    _ = Real.sqrt N / Real.log N ^ (A + 3) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_natCast]

theorem standardBV_of_lowSW_highTypeITypeII_chosen
    (hlow : StandardBVLowSiegelWalfiszSource)
    (hhigh : StandardBVHighTypeITypeIIHybridChosenSource) :
    ∀ A : ℕ, ∃ B : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        (∑ q ∈ Finset.Icc 1
            (MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)),
          MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPPrefixMaxError N q) ≤
          K * (N : ℝ) / Real.log N ^ A := by
  intro A
  obtain ⟨B, C, hAB, u, v, KH, hKH, hhighN⟩ := hhigh A
  obtain ⟨KL, hKL, hlowN⟩ := hlow A C B
  refine ⟨B, KL + KH + 180, by positivity, ?_⟩
  filter_upwards [hlowN, hhighN, StandardBVPayload_payable A,
    eventually_ge_atTop (3 : ℕ)] with N hLN hHN hpayload hN
  let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
  have hcut : (Q : ℝ) ≤ Real.sqrt N / Real.log N ^ (A + 3) := by
    simpa [Q] using wu178_panModulusCutoff_le_standardBVMargin A B N hAB hN
  exact standardBV_sufficient_at_closed A B C N Q (u N) (v N) KL KH
    (by omega) rfl hLN hHN (hpayload Q hcut)

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFloorDomain

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wFloorCutoff_frequency_iff {M Z : ℝ} (hM : 0 < M) (hZ : 0 ≤ Z)
    (q r : ℕ) (h : ℤ) :
    h.natAbs ≤ wFloorCutoff M Z q r ↔
      (h.natAbs : ℝ) ≤ (q.lcm r : ℝ) / M * Z := by
  unfold wFloorCutoff
  exact Nat.le_floor_iff (by positivity)

theorem wFloorCutoff_factor_interval_iff {M Z : ℝ} (hM : 0 < M) (hZ : 0 < Z)
    {q d k δ : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hg : q.gcd (d * k) = δ) (h : ℤ) :
    h.natAbs ≤ wFloorCutoff M Z q (d * k) ↔
      ⌈(h.natAbs : ℝ) * M * δ / ((q : ℝ) * d * Z)⌉₊ ≤ k := by
  have hδ : 0 < δ := hg ▸ Nat.gcd_pos_of_pos_left (d * k) hq
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hdr : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hδr : (0 : ℝ) < δ := Nat.cast_pos.mpr hδ
  have hl : (q.lcm (d * k) : ℝ) = (q : ℝ) * d * k / δ := by
    apply (eq_div_iff hδr.ne').mpr
    have he := Nat.gcd_mul_lcm q (d * k)
    rw [hg] at he
    have he' : (δ : ℝ) * (q.lcm (d * k) : ℝ) = (q : ℝ) * (d * k) := by
      exact_mod_cast he
    nlinarith
  rw [wFloorCutoff_frequency_iff hM hZ.le, Nat.ceil_le, hl]
  rw [div_le_iff₀ (by positivity : 0 < (q : ℝ) * d * Z)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hM, div_mul_eq_mul_div, le_div_iff₀ hδr]
  constructor <;> intro he <;> nlinarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
