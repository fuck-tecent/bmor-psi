import Mathlib
import Conjectures.Goldbach.FrontierType2B1B4
import Conjectures.Goldbach.FrontierType2B1B1BilinearExpansion
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.BulkDensityOneDup
import Conjectures.Goldbach.BeaumontOneSidedHoleCluster

set_option maxHeartbeats 4000000

open Finset MeasureTheory
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open scoped BigOperators
open DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters DyadicMixedB4ArcDecomposition
open DyadicMixedB4Scale DyadicMixedB4PairIntegral DyadicMixedB4LowBand

noncomputable section

namespace B1B1Port


/-- The `Λ`-weighted progression sum attached to one atom. -/
def atomWave (a U R : ℕ) (t : ℝ) : ℂ :=
  ∑ r ∈ Finset.Icc (U+1) R, (ArithmeticFunction.vonMangoldt r : ℂ) * phase ((a*r : ℕ) * t)

/-- The balanced-frontier coefficient `τ₁` as `lowBandCoefficient`, expanded into
atoms indexed by the small divisor `a ∈ (U, B₁]`. -/
theorem plainPolynomial_tau1 (n : ℕ) (t : ℝ) :
    plainPolynomial n (fun m => (lowBandCoefficient (cutoffU n) (lowCut n) m : ℂ)) t
      = ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (lowMoebiusWeight (cutoffU n) a : ℂ) * atomWave a (cutoffU n) (n / a) t := by
  have h := Conjectures.Goldbach.FrontierType2B1B1BilinearExpansion
  simp only [plainPolynomial, atomWave, lowBandCoefficient, lowMoebiusWeight,
    cutoffU, lowCut, phase, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
    Finset.mul_sum] at h ⊢
  exact h n t




/-! ### Weighted progression sums

`split_shifted_wave` is stated for the unweighted geometric progression
`wave g l r`.  For the balanced-frontier cell the progression is weighted by
`Λ`, so we redo the two structural lemmas with an arbitrary coefficient
sequence `c : ℕ → ℂ`.  The proofs are the ones from the verified `b1-b4`
module with the weight `c h` carried along; the only arithmetic input is
`q ∣ g → e(g h a/q) = 1`, which is weight-independent.
-/

/-- A weighted geometric progression. -/
def wwave (c : ℕ → ℂ) (u l r : ℕ) (t : ℝ) : ℂ :=
  ∑ h ∈ Finset.Ioc l r, c h * phase ((u*h : ℕ) * t)

/-- The weighted progression with the grid neighbourhoods removed. -/
def woffWave (c : ℕ → ℂ) (b : ℝ) (u l r : ℕ) : ℝ → ℂ :=
  (gridNear b u)ᶜ.indicator (wwave c u l r)

theorem continuous_wwave (c : ℕ → ℂ) (u l r : ℕ) : Continuous (wwave c u l r) := by
  unfold wwave
  exact continuous_finsetSum _ fun h _ =>
    continuous_const.mul (by unfold phase; fun_prop)

theorem wwave_at_cell_center {q g : ℕ} (qPositive : 0 < q) (divides : q ∣ g)
    (l r : ℕ) (c : ℕ → ℂ) (a : ℕ) (t : ℝ) :
    wwave c g l r (t + (a : ℝ) / q) = wwave c g l r t := by
  unfold wwave
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨v, identity⟩ := divides
  have centerTerm : ((g * j : ℕ) : ℝ) * ((a : ℝ) / q) = ((v * j * a : ℕ) : ℝ) := by
    rw [identity]
    push_cast
    field_simp
  rw [mul_add, phase_add, centerTerm, phase_nat, mul_one]

/-- Cell-integral reduction, weighted form. -/
theorem integral_cell_wwave {n M B H q a g : ℕ} (qLower : 1 < q) (qBound : q ≤ M)
    (aMember : a ∈ numSet q) (divides : q ∣ g) (l r : ℕ) (c : ℕ → ℂ) (k : ℤ) :
    (∫ t in (0 : ℝ)..1, (cell n M B H q a).indicator (fun x =>
      phase ((k : ℝ) * x) * wwave c g l r x) t) = phase ((k : ℝ) * ((a : ℝ) / q)) *
      ∫ t in window n M B H q, phase ((k : ℝ) * t) * wwave c g l r t := by
  rw [integral_cell_translate qLower qBound aMember, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  change phase ((k : ℝ) * (t + (a : ℝ) / q)) * wwave c g l r (t + (a : ℝ) / q) = _
  rw [wwave_at_cell_center (by omega : 0 < q) divides, mul_add, phase_add]
  ring

/-- The weighted analogue of `centered_deep_wave_integral`. -/
theorem centered_deep_wwave_integral (n M B H R g l r : ℕ) (c : ℕ → ℂ) (k : ℤ)
    (nPositive : 0 < n) (gPositive : 0 < g) (gBound : g ≤ M) (Bbound : B ≤ M)
    (width : 4 * H * M ≤ n) (Rpositive : 1 ≤ R) (Rbound : R ≤ B)
    (cover : (R : ℝ) * n * radius M ≤ H) :
    (∫ t in (0 : ℝ)..1, (gridNear (radius M) g ∩ (wide n B H)ᶜ).indicator
        (fun x => phase ((k : ℝ) * x) * wwave c g l r x) t) =
      ∑ q ∈ g.divisors.filter (fun q => R < q), ramanujan q k *
        ∫ t in window n M B H q, phase ((k : ℝ) * t) * wwave c g l r t := by
  classical
  let f (x : ℝ) := phase ((k : ℝ) * x) * wwave c g l r x
  have fContinuous : Continuous f := by
    unfold f
    exact (by unfold phase; fun_prop : Continuous fun x : ℝ => phase ((k : ℝ) * x)).mul
      (continuous_wwave c g l r)
  have cellIntegrable (q a : ℕ) : IntervalIntegrable ((cell n M B H q a).indicator f) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (fContinuous.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
      (cell_measurable n M B H q a)
  have split : (∫ t in (0 : ℝ)..1, (gridNear (radius M) g ∩ (wide n B H)ᶜ).indicator f t) =
      ∑ q ∈ g.divisors, ∑ a ∈ numSet q, ∫ t in (0 : ℝ)..1, (cell n M B H q a).indicator f t := by
    calc
      _ = ∫ t in (0 : ℝ)..1, ∑ q ∈ g.divisors, ∑ a ∈ numSet q,
            (cell n M B H q a).indicator f t := by
        apply intervalIntegral.integral_congr
        intro t _
        exact deep_cell_indicator f n M g B H nPositive gPositive gBound Bbound width t
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum]
        · refine sum_congr rfl fun q _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          exact fun a _ => cellIntegrable q a
        · intro q _
          have integrated := IntervalIntegrable.sum (numSet q) (fun a _ => cellIntegrable q a)
          convert integrated using 1
          funext t
          simp only [Finset.sum_apply]
  change (∫ t in (0 : ℝ)..1, (gridNear (radius M) g ∩ (wide n B H)ᶜ).indicator f t) = _
  rw [split, Finset.sum_filter]
  refine sum_congr rfl fun q qMember => ?_
  have qPositive := Nat.pos_of_mem_divisors qMember
  by_cases large : R < q
  · have qLower : 1 < q := Rpositive.trans_lt large
    have divides := (Nat.mem_divisors.mp qMember).1
    have qBound : q ≤ M := (Nat.le_of_dvd gPositive divides).trans gBound
    rw [if_pos large, ramanujan, sum_mul]
    exact sum_congr rfl fun a aMember => integral_cell_wwave qLower qBound aMember divides l r c k
  · rw [if_neg large]
    apply sum_eq_zero
    intro a _
    have emptyWindow := window_empty_of_small_modulus nPositive qPositive (le_of_not_gt large) Rbound cover
    have emptyCell : cell n M B H q a = ∅ := by simp [cell, emptyWindow]
    simp [emptyCell]

/-- The weighted analogue of `split_shifted_wave`: the deep-minor integral of
`shiftedPolynomial × weighted progression` splits into a far (off-grid) part and
an exact near part given by Ramanujan sums. -/
theorem split_shifted_wwave (n M B H R g l r : ℕ) (c : ℕ → ℂ) (a : ℕ → ℂ)
    (nPositive : 0 < n) (gPositive : 0 < g) (gBound : g ≤ M) (Bbound : B ≤ M)
    (width : 4 * H * M ≤ n) (Rpositive : 1 ≤ R) (Rbound : R ≤ B)
    (cover : (R : ℝ) * n * radius M ≤ H) :
    (∫ t in (0 : ℝ)..1, (wide n B H)ᶜ.indicator
        (fun x => shiftedPolynomial n a x * wwave c g l r x) t) =
      (∫ t in (0 : ℝ)..1, (wide n B H)ᶜ.indicator
        (fun x => shiftedPolynomial n a x * woffWave c (radius M) g l r x) t) +
      ∑ q ∈ g.divisors.filter (fun q => R < q), ∑ m ∈ range (n + 1), a m *
        ramanujan q ((m : ℤ) - n) *
        ∫ t in window n M B H q, phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) * wwave c g l r t := by
  classical
  let near := gridNear (radius M) g
  let outside := (wide n B H)ᶜ
  let f (t : ℝ) := shiftedPolynomial n a t * wwave c g l r t
  let off (t : ℝ) := shiftedPolynomial n a t * woffWave c (radius M) g l r t
  let v (m : ℕ) (t : ℝ) := phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) * wwave c g l r t
  have waveContinuous : Continuous (wwave c g l r) := continuous_wwave c g l r
  have fContinuous : Continuous f := (shiftedPolynomial_continuous n a).mul waveContinuous
  have nearMeasurable : MeasurableSet near := gridNear_measurable (radius M) g
  have outsideMeasurable : MeasurableSet outside := (wide_measurable n B H).compl
  have offEqual : outside.indicator off = (outside ∩ nearᶜ).indicator f := by
    funext t
    by_cases nearMem : t ∈ near <;> by_cases outsideMem : t ∈ outside <;>
      simp_all only [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_inter_iff,
        Set.mem_compl_iff, not_true_eq_false, not_false_eq_true, and_true, and_false,
        false_and, true_and, mul_zero, off, near, woffWave, f]
  have offInt : IntervalIntegrable (outside.indicator off) volume 0 1 := by
    rw [offEqual]
    exact indicator_intervalIntegrable fContinuous (outsideMeasurable.inter nearMeasurable.compl)
  have nearInt : IntervalIntegrable ((near ∩ outside).indicator f) volume 0 1 :=
    indicator_intervalIntegrable fContinuous (nearMeasurable.inter outsideMeasurable)
  have split (t : ℝ) : outside.indicator f t = outside.indicator off t + (near ∩ outside).indicator f t := by
    rw [offEqual]
    by_cases nearMem : t ∈ near <;> by_cases outsideMem : t ∈ outside <;> simp [nearMem, outsideMem]
  have expandNear (t : ℝ) : (near ∩ outside).indicator f t =
      ∑ m ∈ range (n + 1), a m * (near ∩ outside).indicator (v m) t := by
    by_cases membership : t ∈ near ∩ outside
    · simp only [Set.indicator_of_mem membership, f, shiftedPolynomial, sum_mul, v, mul_assoc]
    · simp [membership]
  have termInt (m : ℕ) : IntervalIntegrable (fun t => a m * (near ∩ outside).indicator (v m) t) volume 0 1 := by
    have continuousMode : Continuous (fun t : ℝ => phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) := by
      unfold phase
      fun_prop
    exact (indicator_intervalIntegrable (continuousMode.mul waveContinuous)
      (nearMeasurable.inter outsideMeasurable)).const_mul (a m)
  change (∫ t in (0 : ℝ)..1, outside.indicator f t) = (∫ t in (0 : ℝ)..1, outside.indicator off t) + _
  calc
    _ = ∫ t in (0 : ℝ)..1, outside.indicator off t + (near ∩ outside).indicator f t :=
      intervalIntegral.integral_congr fun t _ => split t
    _ = (∫ t in (0 : ℝ)..1, outside.indicator off t) +
          ∫ t in (0 : ℝ)..1, (near ∩ outside).indicator f t :=
      intervalIntegral.integral_add offInt nearInt
    _ = _ := by
      congr 1
      simp_rw [expandNear]
      rw [intervalIntegral.integral_finsetSum (fun m _ => termInt m)]
      simp_rw [intervalIntegral.integral_const_mul]
      have identify (m : ℕ) : (∫ t in (0 : ℝ)..1, (near ∩ outside).indicator (v m) t) =
          ∑ q ∈ g.divisors.filter (fun q => R < q), ramanujan q ((m : ℤ) - n) *
            ∫ t in window n M B H q, v m t :=
        centered_deep_wwave_integral n M B H R g l r c ((m : ℤ) - n)
          nPositive gPositive gBound Bbound width Rpositive Rbound cover
      simp_rw [identify, mul_sum]
      rw [sum_comm]
      simp only [v, mul_assoc]



/-! ### The `τ₁ × τ₁` deep-minor integral -/

/-- `atomWave` is the weighted progression `wwave` with weight `Λ`. -/
theorem atomWave_eq_wwave (a U R : ℕ) (t : ℝ) :
    atomWave a U R t = wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) a U R t := by
  unfold atomWave wwave
  congr 1
  ext h
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- The balanced-frontier coefficient as a complex sequence. -/
def tauCoeff (n : ℕ) : ℕ → ℂ :=
  fun m => (lowBandCoefficient (cutoffU n) (lowCut n) m : ℂ)

/-- The task's wide arcs in the `wide`-normal form of the verified module. -/
def wideSet (n : ℕ) : Set ℝ := wide n (cutoffB n) (cutoffH n)

/-- The deep-minor integral `Jdeep` in the port's normal form. -/
def deepIntegral (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, (wideSet n)ᶜ.indicator
    (fun x => plainPolynomial n (tauCoeff n) x * shiftedPolynomial n (tauCoeff n) x) t

/-- The port's `deepIntegral` is the task's `Jdeep` integrand. -/
theorem deepIntegral_eq_task (n : ℕ) :
    deepIntegral n = ∫ t in (0:ℝ)..1, (wideSet n)ᶜ.indicator
      (fun x => plainPolynomial n (tauCoeff n) x * plainPolynomial n (tauCoeff n) x *
        phase (-(n:ℝ)*x)) t := by
  unfold deepIntegral
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ (wideSet n)ᶜ
  · simp only [Set.indicator_of_mem ht, shiftedPolynomial_eq]
    ring
  · simp only [Set.indicator_of_notMem ht]

theorem lowCut_le_maximumStep (n : ℕ) (nPositive : 0 < n) : lowCut n ≤ maximumStep n := by
  have nReal : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast nPositive
  have h₁ : lowCut n ≤ cutoffB n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le nReal (by norm_num : (1/4:ℝ) ≤ 1/3))
  exact h₁.trans (cutoffs_ordered n nPositive).2.2.1

/-- The far (off-grid) part for one atom. -/
def farPart (n a : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, (wideSet n)ᶜ.indicator (fun x =>
    shiftedPolynomial n (tauCoeff n) x *
      woffWave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) (radius (maximumStep n))
        a (cutoffU n) (n / a) x) t

/-- The near (annulus) part for one atom, exact Ramanujan expansion. -/
def nearPart (n a : ℕ) : ℂ :=
  ∑ q ∈ a.divisors.filter (fun q => cutoffR n < q), ∑ m ∈ Finset.range (n + 1),
    tauCoeff n m * ramanujan q ((m : ℤ) - n) *
      ∫ t in window n (maximumStep n) (cutoffB n) (cutoffH n) q,
        phase (((((m : ℤ) - (n : ℤ) : ℤ) : ℝ)) * t) *
          wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) a (cutoffU n) (n / a) t

/-- **The exact decomposition of the b1-b1 deep-minor integral** into a far
(off-grid) and a near (annulus, Ramanujan) part, atom by atom.

This is the `τ₁ × τ₁` analogue of the verified `deepPairIntegral_split`, using
the weighted split because the progression carries the `Λ` weight. -/
theorem deepIntegral_split (n : ℕ) (nPositive : 0 < n)
    (width : 4 * cutoffH n * maximumStep n ≤ n) :
    deepIntegral n =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * (farPart n a + nearPart n a) := by
  classical
  have hfactor : ∀ t : ℝ, plainPolynomial n (tauCoeff n) t =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) *
          wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) a (cutoffU n) (n / a) t := by
    intro t
    unfold tauCoeff
    rw [plainPolynomial_tau1 n t]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [atomWave_eq_wwave]
  have hpoint : ∀ t : ℝ,
      (wideSet n)ᶜ.indicator
        (fun x => plainPolynomial n (tauCoeff n) x * shiftedPolynomial n (tauCoeff n) x) t =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) *
          (wideSet n)ᶜ.indicator
            (fun x => shiftedPolynomial n (tauCoeff n) x *
              wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) a (cutoffU n) (n / a) x) t := by
    intro t
    by_cases ht : t ∈ (wideSet n)ᶜ
    · simp only [Set.indicator_of_mem ht]
      rw [hfactor t, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp only [Set.indicator_of_notMem ht, mul_zero, Finset.sum_const_zero]
  unfold deepIntegral
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨haLower, haUpper⟩ := Finset.mem_Icc.mp ha
    have haPos : 0 < a := by omega
    have haBound : a ≤ maximumStep n := haUpper.trans (lowCut_le_maximumStep n nPositive)
    obtain ⟨rPos, rB, bM, _⟩ := cutoffs_ordered n nPositive
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact split_shifted_wwave n (maximumStep n) (cutoffB n) (cutoffH n) (cutoffR n) a
      (cutoffU n) (n / a) (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) (tauCoeff n)
      nPositive haPos haBound bM width rPos rB (cutoffR_covered n nPositive)
  · intro a _
    exact (indicator_intervalIntegrable
      ((shiftedPolynomial_continuous n (tauCoeff n)).mul
        (continuous_wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) a (cutoffU n) (n / a)))
      ((wide_measurable n (cutoffB n) (cutoffH n)).compl)).const_mul _


/-! ### The two ingredients of a weighted `waveBound`

`waveBound` in the verified module controls `wave u l r` by
`(2/u) * smoothKernel (1/(n+1)) (i/u)` and is built from two inputs:
`‖wave u l r t‖ ≤ n/u` (length) and `‖wave u l r t‖ · |t - i/u| ≤ 1/u`
(oscillation, via `wave_sin`).  Below is the weighted length bound.  The weighted
oscillation bound

  `‖wwave (Λ) u l r t‖ · |t - i/u| ≤ (something) / u`

is the remaining analytic input; it requires a weighted exponential-sum estimate
for `∑_{h} Λ(h) e(u h t)`.
-/

/-- Weighted length bound: a weighted progression is bounded by its total weight. -/
theorem wwave_cap (c : ℕ → ℂ) (u l r : ℕ) (t : ℝ) :
    ‖wwave c u l r t‖ ≤ ∑ h ∈ Finset.Ioc l r, ‖c h‖ := by
  unfold wwave
  calc ‖∑ h ∈ Finset.Ioc l r, c h * phase ((u*h : ℕ) * t)‖
      ≤ ∑ h ∈ Finset.Ioc l r, ‖c h * phase ((u*h : ℕ) * t)‖ := norm_sum_le _ _
    _ = ∑ h ∈ Finset.Ioc l r, ‖c h‖ := by simp

/-- The `Λ`-weighted length bound: at most the Chebyshev sum over the range. -/
theorem wwave_mangoldt_cap (u l r : ℕ) (t : ℝ) :
    ‖wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) u l r t‖
      ≤ ∑ h ∈ Finset.Ioc l r, ArithmeticFunction.vonMangoldt h := by
  refine (wwave_cap _ u l r t).trans_eq ?_
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]


/-! ### Bridge to the verified Vinogradov minor-arc saving

`Conjectures.Goldbach.VinogradovPolylogMinorSaving` (a verified catalogue module)
states: for every `A > 0` and all large `n`, every `t ∈ [0,1]` outside the
polylog-denominator arcs

  `arcsPoly B n = ⋃_{q ≤ (log₂(n+2))^B} ⋃_{a ≤ q, (a,q)=1} [a/q ± (log₂(n+2))^B/(q n)]`

satisfies `‖∑_{k ≤ n} Λ k · e(k t)‖ ≤ n · (log n)^(-A)`.

Those arcs are *contained* in the wide arcs, so `t ∉ wideArcs n` implies
`t ∉ arcsPoly B n` and the Vinogradov saving is available on the deep-minor set.
-/

/-- The polylog-denominator arcs of the verified Vinogradov saving are contained
in the wide arcs, provided the polylog cutoff and radius fit under the wide ones. -/
theorem arcsPoly_subset_wideSet {B n : ℕ}
    (hQ : (Nat.log 2 (n + 2)) ^ B ≤ cutoffB n)
    (hH : (((Nat.log 2 (n + 2)) ^ B : ℕ) : ℝ) ≤ (cutoffH n : ℝ)) :
    {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ (Nat.log 2 (n + 2)) ^ B ∧ a ≤ q ∧
        Nat.Coprime a q ∧
        |t - (a:ℝ)/(q:ℝ)| ≤ (((Nat.log 2 (n + 2)) ^ B : ℕ) : ℝ)/((q:ℝ)*(n:ℝ))}
      ⊆ wideSet n := by
  rintro t ⟨q, a, hq1, hqP, haq, hcop, hle⟩
  exact ⟨q, a, hq1, hqP.trans hQ, haq, hcop,
    hle.trans (div_le_div_of_nonneg_right hH (by positivity))⟩


/-! ### The structural identity behind `τ₁`: the Möbius weight is a *small-divisor* sum

`∑_{d | a} μ(d) = [a = 1]`, so for `a > 1`

```text
lowMoebiusWeight U a = ∑_{U < d | a} μ(d) = - ∑_{d | a, d ≤ U} μ(d) .
```

Thus `τ₁` is a Möbius sum over the **small** divisors `d ≤ U = n^(1/16)`, not over the
large ones.  (Numerically this is what makes `∑_a c(a)/a` of size `log log n` rather
than `o(1)`; see the README.)
-/

/-- Pointwise Möbius inversion over the divisors of `n`, real-valued form. -/
theorem sum_moebius_divisors_real (n : ℕ) :
    (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  rw [ArithmeticFunction.mul_apply] at h
  have hreindex : (∑ x ∈ n.divisorsAntidiagonal,
        ((μ x.1 : ℝ) * (ArithmeticFunction.zeta x.2 : ℝ)))
      = ∑ d ∈ n.divisors, (μ d : ℝ) := by
    refine Finset.sum_nbij' (fun x : ℕ × ℕ => x.1) (fun d : ℕ => (d, n / d)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      exact Nat.mem_divisors.mpr ⟨⟨x.2, hx'.1.symm⟩, hx'.2⟩
    · intro d hd
      have hd' := Nat.mem_divisors.mp hd
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd'.1, hd'.2⟩
    · intro x hx
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have hxpos : 0 < x.1 := by
        rcases Nat.eq_zero_or_pos x.1 with h0 | hpos
        · rw [h0, zero_mul] at hx'; omega
        · exact hpos
      have hdiv : n / x.1 = x.2 := by
        rw [← hx'.1, Nat.mul_comm x.1 x.2, Nat.mul_div_left x.2 hxpos]
      exact Prod.ext rfl hdiv
    · intro d _
      rfl
    · intro x hx
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have hx2 : x.2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hx'
        exact hx'.2 hx'.1.symm
      rw [ArithmeticFunction.zeta_apply, if_neg (by omega : ¬ x.2 = 0)]
      push_cast
      ring
  have h' : (∑ x ∈ n.divisorsAntidiagonal,
      ((μ x.1 : ℝ) * (ArithmeticFunction.zeta x.2 : ℝ)))
      = (1 : ArithmeticFunction ℝ) n := h
  rw [hreindex] at h'
  rw [ArithmeticFunction.one_apply] at h'
  exact h'

/-- For `a > 1` the low Möbius weight is minus the sum over the *small* divisors. -/
theorem lowMoebiusWeight_eq_neg_small (U a : ℕ) (ha : 1 < a) :
    lowMoebiusWeight U a
      = - ∑ d ∈ a.divisors.filter (fun d => d ≤ U), (μ d : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not a.divisors
    (fun d : ℕ => d ≤ U) (fun d => (μ d : ℝ))
  have hnot : a.divisors.filter (fun d => ¬ d ≤ U) = a.divisors.filter (fun d => U < d) := by
    refine Finset.filter_congr fun d _ => ?_
    omega
  rw [hnot] at hsplit
  have hzero : (∑ d ∈ a.divisors, (μ d : ℝ)) = 0 := by
    rw [sum_moebius_divisors_real, if_neg (by omega)]
  unfold lowMoebiusWeight
  linarith [hsplit, hzero]



/-! ### Fourier orthogonality on the unit interval

These are the two facts on which the weighted `L²` (`Parseval`) identity

```text
∫ |wwave c u l r|² = ∑_{h ∈ (l,r]} ‖c h‖²
```

rests; the identity itself is the next target.  It is the exact replacement for
the module's unweighted `∫ |wave u l r|² = r - l`.
-/

/-- Orthogonality of the Fourier modes `phase (k t)` on the unit interval. -/
theorem integral_phase_int (k : ℤ) :
    (∫ t in (0:ℝ)..1, phase ((k:ℝ)*t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [phase]
  · have hc : ((2*Real.pi*Complex.I) * (k:ℂ)) ≠ 0 := by
      apply mul_ne_zero
      · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
      · exact_mod_cast hk
    rw [if_neg hk]
    have hcongr : ∀ t : ℝ,
        phase ((k:ℝ)*t) = Complex.exp (((2*Real.pi*Complex.I) * (k:ℂ)) * (t:ℂ)) := by
      intro t
      unfold phase
      congr 1
      push_cast
      ring
    simp_rw [hcongr]
    rw [integral_exp_mul_complex hc]
    have htop : Complex.exp (((2*Real.pi*Complex.I) * (k:ℂ)) * ((1:ℝ):ℂ)) = 1 := by
      rw [show ((2*Real.pi*Complex.I) * (k:ℂ)) * ((1:ℝ):ℂ)
          = (k:ℂ) * (2*Real.pi*Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hbot : Complex.exp (((2*Real.pi*Complex.I) * (k:ℂ)) * ((0:ℝ):ℂ)) = 1 := by simp
    rw [htop, hbot, sub_self, zero_div]

/-- Distinct modes are orthogonal on the unit interval. -/
theorem integral_phase_sub (a b : ℕ) :
    (∫ t in (0:ℝ)..1, phase ((a:ℝ)*t) * (starRingEnd ℂ) (phase ((b:ℝ)*t)))
      = if a = b then 1 else 0 := by
  have hconj : ∀ t : ℝ, (starRingEnd ℂ) (phase ((b:ℝ)*t)) = phase (-((b:ℝ)*t)) := by
    intro t
    unfold phase
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, map_ofNat]
  simp_rw [hconj]
  have hcomb : ∀ t : ℝ, phase ((a:ℝ)*t) * phase (-((b:ℝ)*t))
      = phase ((((a:ℤ) - (b:ℤ) : ℤ) : ℝ) * t) := by
    intro t
    rw [← phase_add]
    congr 1
    push_cast
    ring
  simp_rw [hcomb]
  rw [integral_phase_int]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [if_neg hab]
    have hne : ((a:ℤ) - (b:ℤ) : ℤ) ≠ 0 := by
      intro h
      exact hab (by exact_mod_cast (sub_eq_zero.mp h))
    rw [if_neg hne]

/-- **Weighted Parseval.**  For a `Λ`-weighted progression the `L²` mass is the
sum of the squared weights, the exact replacement of `∫ |wave u l r|² = r - l`. -/
theorem integral_wwave_norm_sq (c : ℕ → ℂ) {u : ℕ} (hu : 0 < u) (l r : ℕ) :
    (∫ t in (0:ℝ)..1, ‖wwave c u l r t‖ ^ 2) = ∑ h ∈ Finset.Ioc l r, ‖c h‖ ^ 2 := by
  classical
  set N : ℕ := r * u with hN
  set b : ℕ → ℂ := fun m => ∑ h ∈ (Finset.Ioc l r).filter (fun h => h * u = m), c h with hb
  have hmaps : ∀ h ∈ Finset.Ioc l r, h * u ∈ Finset.range (N + 1) := by
    intro h hh
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    calc h * u ≤ r * u := Nat.mul_le_mul_right u (Finset.mem_Ioc.mp hh).2
      _ = N := hN
  have hfun : ∀ t : ℝ, wwave c u l r t =
      ∑ m ∈ Finset.range (N + 1), b m * phase ((m:ℝ) * t) := by
    intro t
    have hrewrite : wwave c u l r t =
        ∑ h ∈ Finset.Ioc l r, c h * phase (((h * u : ℕ) : ℝ) * t) := by
      unfold wwave
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Nat.mul_comm u h]
    rw [hrewrite, ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun h => c h * phase (((h * u : ℕ) : ℝ) * t))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [(Finset.mem_filter.mp hh).2]
  have hemode : ∀ (m : ℕ) (t : ℝ), phase ((m:ℝ)*t) = DyadicMixedB4Fourier.mode (m:ℤ) t := by
    intro m t
    rw [DyadicMixedB4Fourier.mode, DyadicMixedB4Fourier.frequency]
    unfold phase
    congr 1
    push_cast
    ring
  have hstep : (∫ t in (0:ℝ)..1, ‖wwave c u l r t‖ ^ 2)
      = ∫ t in (0:ℝ)..1, ‖∑ m ∈ Finset.range (N + 1), b m * phase ((m:ℝ)*t)‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t _
    exact congrArg (fun z => ‖z‖ ^ 2) (hfun t)
  rw [hstep]
  have hparse : (∫ t in (0:ℝ)..1, ‖∑ m ∈ Finset.range (N + 1), b m * phase ((m:ℝ)*t)‖ ^ 2)
      = ∑ m ∈ Finset.range (N + 1), ‖b m‖ ^ 2 := by
    simp only [hemode]
    exact DyadicMixedB4Fourier.parseval_real (N + 1) b
  rw [hparse]
  have hinj : ∀ h h' : ℕ, h * u = h' * u → h = h' := fun h h' he =>
    Nat.eq_of_mul_eq_mul_right hu he
  have hsingle : ∀ m : ℕ, ‖b m‖ ^ 2 =
      ∑ h ∈ (Finset.Ioc l r).filter (fun h => h * u = m), ‖c h‖ ^ 2 := by
    intro m
    rw [hb]
    simp only
    have hcard : ((Finset.Ioc l r).filter (fun h => h * u = m)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b' hbb
      exact hinj a b' (by rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hbb).2])
    rcases Nat.eq_zero_or_pos ((Finset.Ioc l r).filter (fun h => h * u = m)).card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0]
      simp
    · obtain ⟨h₀, hset⟩ := Finset.card_eq_one.mp (le_antisymm hcard hpos)
      rw [hset]
      simp
  simp_rw [hsingle]
  exact Finset.sum_fiberwise_of_maps_to hmaps (fun h => ‖c h‖ ^ 2)

/-! ### How close is a weighted progression to its total mass?

On the archimedean core `|t| ≲ 1/(u N)` the weighted progression is essentially
its total mass.  Off that core it is **not**: the correct error term carries a
factor `h`, not just `Λ h`:

```text
‖wwave Λ u l r t - ∑_{h} Λ h‖ ≤ 2π |t| ∑_{h} u h · Λ h ,
```

and `∑_{h ≤ N} h Λ h ≈ N²/2` against `∑_{h ≤ N} Λ h ≈ N`, so the relative error is
`≈ π u N |t|`.  Hence a constant approximation is only available on `|t| ≤ 1/(u N)`;
the rest of the annulus needs the oscillation/window-kernel analysis.
-/

/-- The weighted progression minus its total mass, with the honest error term. -/
theorem wwave_mangoldt_sub_total_norm_le (u l r : ℕ) (t : ℝ) :
    ‖wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) u l r t
        - ∑ h ∈ Finset.Ioc l r, (ArithmeticFunction.vonMangoldt h : ℂ)‖
      ≤ 2 * Real.pi * |t| *
          ∑ h ∈ Finset.Ioc l r, ((u:ℝ) * (h:ℝ)) * ArithmeticFunction.vonMangoldt h := by
  have hsplit : wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) u l r t
        - ∑ h ∈ Finset.Ioc l r, (ArithmeticFunction.vonMangoldt h : ℂ)
      = ∑ h ∈ Finset.Ioc l r,
          ((ArithmeticFunction.vonMangoldt h : ℂ) * (phase ((u*h:ℕ)*t) - 1)) := by
    unfold wwave
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ h ∈ Finset.Ioc l r,
      ‖(ArithmeticFunction.vonMangoldt h : ℂ) * (phase ((u*h:ℕ)*t) - 1)‖
        ≤ ((u:ℝ)*(h:ℝ)) * ArithmeticFunction.vonMangoldt h * (2 * Real.pi * |t|) := by
    intro h _
    have hcast : |(((u*h:ℕ):ℝ) * t)| = (u:ℝ) * (h:ℝ) * |t| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (u*h))]
      push_cast
      ring
    have hnorm : ‖phase ((u*h:ℕ)*t : ℝ) - 1‖ ≤ 2 * Real.pi * ((u:ℝ) * (h:ℝ) * |t|) := by
      have := DyadicMixedB4ProgressionApprox.norm_phase_sub_one_le (((u*h:ℕ):ℝ) * t)
      rwa [hcast] at this
    calc ‖(ArithmeticFunction.vonMangoldt h : ℂ) * (phase ((u*h:ℕ)*t) - 1)‖
        = ArithmeticFunction.vonMangoldt h * ‖phase ((u*h:ℕ)*t) - 1‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ ArithmeticFunction.vonMangoldt h * (2 * Real.pi * ((u:ℝ) * (h:ℝ) * |t|)) :=
          mul_le_mul_of_nonneg_left hnorm ArithmeticFunction.vonMangoldt_nonneg
      _ = ((u:ℝ)*(h:ℝ)) * ArithmeticFunction.vonMangoldt h * (2 * Real.pi * |t|) := by ring
  calc ∑ h ∈ Finset.Ioc l r,
        ‖(ArithmeticFunction.vonMangoldt h : ℂ) * (phase ((u*h:ℕ)*t) - 1)‖
      ≤ ∑ h ∈ Finset.Ioc l r,
          ((u:ℝ)*(h:ℝ)) * ArithmeticFunction.vonMangoldt h * (2 * Real.pi * |t|) :=
        Finset.sum_le_sum hterm
    _ = 2 * Real.pi * |t| *
          ∑ h ∈ Finset.Ioc l r, ((u:ℝ) * (h:ℝ)) * ArithmeticFunction.vonMangoldt h := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        ring

/-! ### Archimedean decay: the window transform of a single mode

The near-side annulus integral is `∫_{window q} phase (k t) · wwave`, and its
basic input is the decay of the transform of one mode,

```text
‖∫_{|x| ≤ ρ} e(k t) dt‖ ≤ 1/(π |k|) ,        (k ≠ 0)
```

so that an annulus (a difference of two balls) costs `2/(π|k|)`.
-/

/-- Oscillation bound for the Fourier integral over an interval. -/
theorem norm_integral_phase_osc (k : ℤ) (hk : k ≠ 0) {A B : ℝ} :
    ‖∫ t in A..B, phase ((k:ℝ)*t)‖ ≤ 1/(Real.pi * |(k:ℝ)|) := by
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hc : ((2*Real.pi*Complex.I) * (k:ℂ)) ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
    · exact_mod_cast hk
  have hcongr : ∀ t : ℝ,
      phase ((k:ℝ)*t) = Complex.exp (((2*Real.pi*Complex.I) * (k:ℂ)) * (t:ℂ)) := by
    intro t
    unfold phase
    congr 1
    push_cast
    ring
  simp_rw [hcongr]
  rw [integral_exp_mul_complex hc, norm_div]
  have hnum : ‖Complex.exp (((2*Real.pi*Complex.I) * (k:ℂ)) * (B:ℂ)) -
      Complex.exp (((2*Real.pi*Complex.I) * (k:ℂ)) * (A:ℂ))‖ ≤ 2 := by
    have hnorm : ∀ x : ℝ, ‖Complex.exp (((2*Real.pi*Complex.I) * (k:ℂ)) * (x:ℂ))‖ = 1 := by
      intro x
      rw [Complex.norm_exp]
      have : (((2*Real.pi*Complex.I) * (k:ℂ)) * (x:ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      rw [this, Real.exp_zero]
    calc ‖Complex.exp (((2*Real.pi*Complex.I) * (k:ℂ)) * (B:ℂ)) -
          Complex.exp (((2*Real.pi*Complex.I) * (k:ℂ)) * (A:ℂ))‖
        ≤ ‖Complex.exp (((2*Real.pi*Complex.I) * (k:ℂ)) * (B:ℂ))‖ +
          ‖Complex.exp (((2*Real.pi*Complex.I) * (k:ℂ)) * (A:ℂ))‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [hnorm B, hnorm A]
      _ = 2 := by norm_num
  have hden : ‖((2*Real.pi*Complex.I) * (k:ℂ))‖ = 2*Real.pi*|(k:ℝ)| := by
    rw [norm_mul, norm_mul]
    have h1 : ‖(2 * (Real.pi:ℂ))‖ = 2*Real.pi := by
      rw [show (2 * (Real.pi:ℂ)) = ((2*Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 : ‖(k:ℂ)‖ = |(k:ℝ)| := by
      rw [show (k:ℂ) = ((k:ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, h2, Complex.norm_I, mul_one]
  rw [hden]
  have hdenpos : (0:ℝ) < 2*Real.pi*|(k:ℝ)| := by positivity
  rw [div_le_iff₀ hdenpos]
  have hval : (1/(Real.pi * |(k:ℝ)|)) * (2*Real.pi*|(k:ℝ)|) = 2 := by
    field_simp
  rw [hval]
  exact hnum

/-- The closed ball `{|x| ≤ ρ}` is an interval. -/
theorem integral_ball_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (f : ℝ → ℂ) :
    (∫ t in {x : ℝ | |x| ≤ ρ}, f t) = ∫ t in (-ρ)..ρ, f t := by
  have hset : {x : ℝ | |x| ≤ ρ} = Set.Icc (-ρ) ρ := by
    ext x
    rw [Set.mem_setOf_eq, Set.mem_Icc, abs_le]
  rw [hset, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (a := -ρ) (b := ρ) (by linarith)]

/-- Archimedean decay of the ball transform. -/
theorem norm_integral_ball_phase_le (k : ℤ) (hk : k ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖∫ t in {x : ℝ | |x| ≤ ρ}, phase ((k:ℝ)*t)‖ ≤ 1/(Real.pi * |(k:ℝ)|) := by
  rw [integral_ball_eq hρ]
  exact norm_integral_phase_osc k hk

/-- An annulus (difference of two concentric balls) costs twice the ball decay. -/
theorem norm_integral_annulus_phase_le (k : ℤ) (hk : k ≠ 0) {ρ inner : ℝ}
    (h0 : 0 ≤ inner) (hρ : inner ≤ ρ) :
    ‖∫ t in ({x : ℝ | |x| ≤ ρ} \ {x : ℝ | |x| ≤ inner}), phase ((k:ℝ)*t)‖
      ≤ 2/(Real.pi * |(k:ℝ)|) := by
  have hsub : {x : ℝ | |x| ≤ inner} ⊆ {x : ℝ | |x| ≤ ρ} := by
    intro x hx
    exact le_trans hx hρ
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ inner} := by
    exact measurableSet_le continuous_abs.measurable measurable_const
  have hsubIcc : {x : ℝ | |x| ≤ ρ} ⊆ Set.Icc (-ρ) ρ := by
    intro x hx
    rw [Set.mem_setOf_eq] at hx
    exact Set.mem_Icc.mpr ⟨by linarith [neg_abs_le x, hx], by linarith [le_abs_self x, hx]⟩
  have hint : IntegrableOn (fun t : ℝ => phase ((k:ℝ)*t)) {x : ℝ | |x| ≤ ρ} := by
    have hc : Continuous fun t : ℝ => phase ((k:ℝ)*t) := by unfold phase; fun_prop
    exact (hc.integrableOn_Icc (a := -ρ) (b := ρ)).mono_set hsubIcc
  rw [MeasureTheory.setIntegral_sdiff hmeas hint hsub]
  refine (norm_sub_le _ _).trans ?_
  have h2 := norm_integral_ball_phase_le k hk h0
  have hρ0 : (0:ℝ) ≤ ρ := le_trans h0 hρ
  have h1' := norm_integral_ball_phase_le k hk hρ0
  have hden : (0:ℝ) < Real.pi * |(k:ℝ)| := by positivity
  have hval : 1/(Real.pi * |(k:ℝ)|) + 1/(Real.pi * |(k:ℝ)|) = 2/(Real.pi * |(k:ℝ)|) := by ring
  linarith [h1', h2]

/-! ### The exact reduction `Jdeep = D - W`

`Jdeep` is the deep-minor integral of `S_{τ₁}² e(-n·)`.  Splitting the circle at the
wide arcs gives

```text
Jdeep = D  -  W ,
D = ∑_{m + m' = n} τ₁(m) τ₁(m') ,        W = ∫_{wideArcs} S_{τ₁}² e(-n·) .
```

`D` is the *diagonal* (the full-circle Fourier coefficient) and `W` is the wide-arc
part.  Numerically `D = Θ(n log log² n)` (see `theta_numerics.py`), so `Jdeep = o(n)`
is a main-term *matching* statement, and this identity is its exact framework.
-/

/-- The diagonal sum `D = ∑_{m + m' = n} τ₁(m) τ₁(m')`. -/
def diagonalSum (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
    if m + m' = n then tauCoeff n m * tauCoeff n m' else 0

/-- The square of the polynomial, expanded on frequencies. -/
theorem plainPolynomial_sq_expand (n : ℕ) (t : ℝ) :
    plainPolynomial n (tauCoeff n) t ^ 2 * phase (-(n:ℝ)*t)
      = ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
          tauCoeff n m * tauCoeff n m' *
            phase (((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) : ℝ) * t) := by
  unfold plainPolynomial
  rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m' _ => ?_
  have hph : phase ((m:ℝ)*t) * phase ((m':ℝ)*t) * phase (-(n:ℝ)*t)
      = phase (((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) : ℝ) * t) := by
    rw [← phase_add, ← phase_add]
    congr 1
    push_cast
    ring
  calc (tauCoeff n m * phase ((m:ℝ)*t)) * (tauCoeff n m' * phase ((m':ℝ)*t)) * phase (-(n:ℝ)*t)
      = tauCoeff n m * tauCoeff n m' *
          (phase ((m:ℝ)*t) * phase ((m':ℝ)*t) * phase (-(n:ℝ)*t)) := by ring
    _ = _ := by rw [hph]

/-- The full-circle Fourier coefficient is the diagonal sum. -/
theorem integral_sq_phase_eq_diagonal (n : ℕ) :
    (∫ t in (0:ℝ)..1, plainPolynomial n (tauCoeff n) t ^ 2 * phase (-(n:ℝ)*t))
      = diagonalSum n := by
  classical
  have hpt : ∀ t : ℝ, plainPolynomial n (tauCoeff n) t ^ 2 * phase (-(n:ℝ)*t)
      = ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
          tauCoeff n m * tauCoeff n m' *
            phase (((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) : ℝ) * t) :=
    fun t => plainPolynomial_sq_expand n t
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro m _
    exact (by unfold phase; fun_prop : Continuous fun t : ℝ =>
      ∑ m' ∈ Finset.range (n + 1), tauCoeff n m * tauCoeff n m' *
        phase (((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) : ℝ) * t)).intervalIntegrable _ _
  unfold diagonalSum
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro m' _
    exact (by unfold phase; fun_prop : Continuous fun t : ℝ =>
      tauCoeff n m * tauCoeff n m' *
        phase (((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) : ℝ) * t)).intervalIntegrable _ _
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_phase_int]
  by_cases hmn : m + m' = n
  · have hk : ((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) = 0) := by
      have : (m:ℤ) + (m':ℤ) = (n:ℤ) := by exact_mod_cast hmn
      omega
    rw [if_pos hmn, if_pos hk, mul_one]
  · have hk : ((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) ≠ 0) := by
      intro h0
      apply hmn
      have : (m:ℤ) + (m':ℤ) - (n:ℤ) = 0 := h0
      have h2 : (m:ℤ) + (m':ℤ) = (n:ℤ) := by omega
      exact_mod_cast h2
    rw [if_neg hmn, if_neg hk, mul_zero]

/-- **The exact reduction**: the deep-minor integral is `D` minus the wide-arc part. -/
theorem deepIntegral_eq_diagonal_sub_wide (n : ℕ) :
    deepIntegral n = diagonalSum n
      - ∫ t in (0:ℝ)..1, (wideSet n).indicator
          (fun x => plainPolynomial n (tauCoeff n) x ^ 2 * phase (-(n:ℝ)*x)) t := by
  have hcont : Continuous fun x : ℝ =>
      plainPolynomial n (tauCoeff n) x ^ 2 * phase (-(n:ℝ)*x) := by
    unfold plainPolynomial phase
    fun_prop
  have hmeas : MeasurableSet (wideSet n) := wide_measurable n (cutoffB n) (cutoffH n)
  have hAc : IntervalIntegrable ((wideSet n)ᶜ.indicator
      (fun x => plainPolynomial n (tauCoeff n) x ^ 2 * phase (-(n:ℝ)*x))) MeasureTheory.volume 0 1 :=
    indicator_intervalIntegrable hcont hmeas.compl
  have hA : IntervalIntegrable ((wideSet n).indicator
      (fun x => plainPolynomial n (tauCoeff n) x ^ 2 * phase (-(n:ℝ)*x))) MeasureTheory.volume 0 1 :=
    indicator_intervalIntegrable hcont hmeas
  have hpt : ∀ t : ℝ, plainPolynomial n (tauCoeff n) t ^ 2 * phase (-(n:ℝ)*t)
      = (wideSet n).indicator (fun x => plainPolynomial n (tauCoeff n) x ^ 2 * phase (-(n:ℝ)*x)) t
        + (wideSet n)ᶜ.indicator (fun x => plainPolynomial n (tauCoeff n) x ^ 2 * phase (-(n:ℝ)*x)) t := by
    intro t
    by_cases ht : t ∈ wideSet n
    · rw [Set.indicator_of_mem ht, Set.indicator_of_notMem (by simpa using ht)]
      simp
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_mem (by simpa using ht)]
      simp
  have hsplit : (∫ t in (0:ℝ)..1, plainPolynomial n (tauCoeff n) t ^ 2 * phase (-(n:ℝ)*t))
      = (∫ t in (0:ℝ)..1, (wideSet n).indicator
            (fun x => plainPolynomial n (tauCoeff n) x ^ 2 * phase (-(n:ℝ)*x)) t)
        + ∫ t in (0:ℝ)..1, (wideSet n)ᶜ.indicator
            (fun x => plainPolynomial n (tauCoeff n) x ^ 2 * phase (-(n:ℝ)*x)) t := by
    rw [← intervalIntegral.integral_add hA hAc]
    exact intervalIntegral.integral_congr fun t _ => hpt t
  have hdeep : deepIntegral n = ∫ t in (0:ℝ)..1, (wideSet n)ᶜ.indicator
      (fun x => plainPolynomial n (tauCoeff n) x ^ 2 * phase (-(n:ℝ)*x)) t := by
    unfold deepIntegral
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t ∈ (wideSet n)ᶜ
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, shiftedPolynomial_eq]
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
  rw [hdeep, ← integral_sq_phase_eq_diagonal n, hsplit]
  ring

/-- The `Λ` case of weighted Parseval. -/
theorem integral_wwave_mangoldt_norm_sq (u l r : ℕ) (hu : 0 < u) :
    (∫ t in (0:ℝ)..1,
        ‖wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) u l r t‖ ^ 2)
      = ∑ h ∈ Finset.Ioc l r, (ArithmeticFunction.vonMangoldt h) ^ 2 := by
  rw [integral_wwave_norm_sq _ hu]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Parseval for the task coefficient `τ₁`: its `L²` mass is the sum of the
squares of its values. -/
theorem integral_tauCoeff_norm_sq (n : ℕ) :
    (∫ t in (0:ℝ)..1, ‖plainPolynomial n (tauCoeff n) t‖ ^ 2)
      = ∑ m ∈ Finset.range (n + 1), ‖tauCoeff n m‖ ^ 2 := by
  simp_rw [← norm_shiftedPolynomial_eq n (tauCoeff n)]
  exact shiftedPolynomial_parseval n (tauCoeff n)

/-! ### The `L²` size of `S_{τ₁}`

The far side consumes `‖S_{τ₁}‖₂² = ∫ |S_{τ₁}|² = ∑_m |τ₁(m)|²`.  Here is the
elementary bound needed for it: with `T` a bound for `|c(a)|`,

```text
|τ₁(m)| ≤ T · ∑_{a | m, U < a ≤ B₁} Λ(m/a) ≤ T · ∑_{a | m} Λ(m/a) = T · log m ,
```

hence `∑_{m ≤ n} |τ₁(m)|² ≤ T² n (log n)²`.
-/

/-- Reindexing: `∑_{a | m} Λ(m/a) = log m`. -/
theorem sum_vonMangoldt_div_divisors (m : ℕ) :
    (∑ a ∈ m.divisors, ArithmeticFunction.vonMangoldt (m / a)) = Real.log m := by
  rw [← ArithmeticFunction.vonMangoldt_sum (n := m)]
  refine Finset.sum_nbij' (fun a : ℕ => m / a) (fun d : ℕ => m / d) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine Nat.mem_divisors.mpr ⟨⟨a, ?_⟩, (Nat.mem_divisors.mp ha).2⟩
    rw [Nat.mul_comm]
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)).symm
  · intro d hd
    refine Nat.mem_divisors.mpr ⟨⟨d, ?_⟩, (Nat.mem_divisors.mp hd).2⟩
    rw [Nat.mul_comm]
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
  · intro a ha
    obtain ⟨⟨k, hk⟩, hm0⟩ := Nat.mem_divisors.mp ha
    have hapos : 0 < a := Nat.pos_of_mem_divisors ha
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h
      · rw [h0, mul_zero] at hk; omega
      · exact h
    have hm_eq : m = a * k := hk
    have h1 : m / a = k := by rw [hm_eq, Nat.mul_comm a k, Nat.mul_div_cancel k hapos]
    have h2 : m / k = a := by rw [hm_eq, Nat.mul_div_cancel a hkpos]
    rw [h1, h2]
  · intro d hd
    obtain ⟨⟨k, hk⟩, hm0⟩ := Nat.mem_divisors.mp hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h
      · rw [h0, mul_zero] at hk; omega
      · exact h
    have hm_eq : m = d * k := hk
    have h1 : m / d = k := by rw [hm_eq, Nat.mul_comm d k, Nat.mul_div_cancel k hdpos]
    have h2 : m / k = d := by rw [hm_eq, Nat.mul_div_cancel d hkpos]
    rw [h1, h2]
  · intro a _
    rfl

/-- Pointwise size of the task coefficient. -/
theorem tauCoeff_abs_le (n m : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) :
    ‖tauCoeff n m‖ ≤ T * Real.log m := by
  classical
  unfold tauCoeff lowBandCoefficient
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hstep : ∀ a ∈ (Nat.divisors m).filter
      (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a),
      |lowMoebiusWeight (cutoffU n) a * ArithmeticFunction.vonMangoldt (m / a)|
        ≤ T * ArithmeticFunction.vonMangoldt (m / a) := by
    intro a ha
    obtain ⟨_, hUa, haB, _⟩ := Finset.mem_filter.mp ha
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_mul_of_nonneg_right (hc a hUa haB) ArithmeticFunction.vonMangoldt_nonneg
  calc |∑ a ∈ (Nat.divisors m).filter
          (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a),
          lowMoebiusWeight (cutoffU n) a * ArithmeticFunction.vonMangoldt (m / a)|
      ≤ ∑ a ∈ (Nat.divisors m).filter
          (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a),
          |lowMoebiusWeight (cutoffU n) a * ArithmeticFunction.vonMangoldt (m / a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ (Nat.divisors m).filter
          (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a),
          T * ArithmeticFunction.vonMangoldt (m / a) := Finset.sum_le_sum hstep
    _ ≤ ∑ a ∈ Nat.divisors m, T * ArithmeticFunction.vonMangoldt (m / a) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro a _ _
        exact mul_nonneg hT ArithmeticFunction.vonMangoldt_nonneg
    _ = T * ∑ a ∈ Nat.divisors m, ArithmeticFunction.vonMangoldt (m / a) := by
        rw [Finset.mul_sum]
    _ = T * Real.log m := by rw [sum_vonMangoldt_div_divisors]

/-- `L²` bound for `S_{τ₁}`. -/
theorem integral_tauCoeff_norm_sq_le (n : ℕ) (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) :
    (∫ t in (0:ℝ)..1, ‖plainPolynomial n (tauCoeff n) t‖ ^ 2)
      ≤ T ^ 2 * ((n : ℝ) + 1) * (Real.log n) ^ 2 := by
  rw [integral_tauCoeff_norm_sq]
  have hlog : ∀ m ∈ Finset.range (n + 1), (Real.log (m:ℝ)) ^ 2 ≤ (Real.log (n:ℝ)) ^ 2 := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simpa using sq_nonneg (Real.log (n:ℝ))
    · have h1 : Real.log (m:ℝ) ≤ Real.log (n:ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hmn)
      have h2 : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
      nlinarith [h1, h2]
  have hsum : (∑ m ∈ Finset.range (n + 1), ‖tauCoeff n m‖ ^ 2)
      ≤ ∑ m ∈ Finset.range (n + 1), T ^ 2 * (Real.log (n:ℝ)) ^ 2 := by
    refine Finset.sum_le_sum fun m hm => ?_
    have h1 : ‖tauCoeff n m‖ ≤ T * Real.log (m:ℝ) := tauCoeff_abs_le n m hT hc
    have h2 : (Real.log (m:ℝ)) ^ 2 ≤ (Real.log (n:ℝ)) ^ 2 := hlog m hm
    have h3 : 0 ≤ Real.log (m:ℝ) := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; simp
      · exact Real.log_nonneg (by exact_mod_cast hpos)
    calc ‖tauCoeff n m‖ ^ 2 ≤ (T * Real.log (m:ℝ)) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = T ^ 2 * (Real.log (m:ℝ)) ^ 2 := by ring
      _ ≤ T ^ 2 * (Real.log (n:ℝ)) ^ 2 := by
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
  refine hsum.trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl


/-! ### The bridge to the prime-indicator major-arc model

`Λ` and the prime indicator `w k = if k is prime then log k else 0` agree on
primes and differ exactly on the prime powers `p^j` with `j ≥ 2`.  Splitting each
atom into its prime part and this correction is what lets the verified
major-arc model (`L_goldbach_frontier_medcore_bv_band`, stated for `S n w`)
be applied to `S_{τ₁}`.
-/

/-- The prime part of one atom. -/
def primeWave (a U N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (U+1) N,
    (if Nat.Prime k then (Real.log (k:ℝ) : ℂ) else 0) * phase ((a*k:ℕ)*t)

/-- The prime-power correction `Λ - w` of one atom. -/
def primePowerCorrection (a U N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (U+1) N,
    ((ArithmeticFunction.vonMangoldt k : ℂ) -
      (if Nat.Prime k then (Real.log (k:ℝ) : ℂ) else 0)) * phase ((a*k:ℕ)*t)

/-- An atom is its prime part plus the prime-power correction. -/
theorem atomWave_eq_primeWave_add_correction (a U N : ℕ) (t : ℝ) :
    atomWave a U N t = primeWave a U N t + primePowerCorrection a U N t := by
  unfold atomWave primeWave primePowerCorrection
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The prime-power correction is bounded by the total `Λ`-mass of the composite
prime powers in the range. -/
theorem primePowerCorrection_norm_le (a U N : ℕ) (t : ℝ) :
    ‖primePowerCorrection a U N t‖
      ≤ ∑ k ∈ Finset.Icc (U+1) N,
          if Nat.Prime k then 0 else ArithmeticFunction.vonMangoldt k := by
  unfold primePowerCorrection
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, show ‖phase ((a*k:ℕ)*t)‖ = 1 from by simp, mul_one]
  by_cases hp : Nat.Prime k
  · rw [if_pos hp]
    have hlam : ArithmeticFunction.vonMangoldt k = Real.log (k:ℝ) :=
      ArithmeticFunction.vonMangoldt_apply_prime hp
    rw [if_pos hp, hlam]
    simp
  · rw [if_neg hp, if_neg hp, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- **Prime/major-arc split of `S_{τ₁}`.** -/
theorem plainPolynomial_tauCoeff_prime_split (n : ℕ) (t : ℝ) :
    plainPolynomial n (tauCoeff n) t
      = (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (lowMoebiusWeight (cutoffU n) a : ℂ) * primeWave a (cutoffU n) (n / a) t)
        + ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (lowMoebiusWeight (cutoffU n) a : ℂ) *
            primePowerCorrection a (cutoffU n) (n / a) t := by
  unfold tauCoeff
  rw [plainPolynomial_tau1]
  simp_rw [atomWave_eq_primeWave_add_correction, mul_add]
  rw [Finset.sum_add_distrib]

/-- The prime-indicator exponential sum up to `N`, evaluated at `θ`. -/
def primeSum (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (N+1), (if Nat.Prime k then (Real.log (k:ℝ) : ℂ) else 0) * phase ((k:ℝ)*θ)

/-- **Dilation**: the prime part of an atom is the prime sum up to `n/a` evaluated
at the dilated point `a·t`, minus the short `k ≤ U` truncation. -/
theorem primeWave_eq_dilated (a U N : ℕ) (t : ℝ) (hU : U ≤ N) :
    primeWave a U N t = primeSum N ((a:ℝ)*t) - primeSum U ((a:ℝ)*t) := by
  classical
  set W : ℕ → ℂ := fun k => (if Nat.Prime k then (Real.log (k:ℝ) : ℂ) else 0) *
    phase ((k:ℝ) * ((a:ℝ)*t)) with hW
  have hprimeWave : primeWave a U N t
      = ∑ k ∈ (Finset.range (N+1)).filter (fun k => U < k), W k := by
    unfold primeWave
    refine Finset.sum_congr ?_ (fun k _ => ?_)
    · ext k
      simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_filter]
      omega
    · simp only [hW]
      congr 2
      push_cast
      ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (N+1)) (fun k => U < k) W
  have hnot : (Finset.range (N+1)).filter (fun k => ¬ U < k) = Finset.range (U+1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hnot] at hsplit
  rw [hprimeWave]
  unfold primeSum
  rw [← hsplit]
  ring

/-- **The full dilation bridge for `S_{τ₁}`.** -/
theorem plainPolynomial_tauCoeff_dilated (n : ℕ) (t : ℝ)
    (hUa : ∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a) :
    plainPolynomial n (tauCoeff n) t
      = (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (lowMoebiusWeight (cutoffU n) a : ℂ) * primeSum (n / a) ((a:ℝ)*t))
        - (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (lowMoebiusWeight (cutoffU n) a : ℂ) * primeSum (cutoffU n) ((a:ℝ)*t))
        + ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (lowMoebiusWeight (cutoffU n) a : ℂ) *
            primePowerCorrection a (cutoffU n) (n / a) t := by
  rw [plainPolynomial_tauCoeff_prime_split]
  have h1 : ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (lowMoebiusWeight (cutoffU n) a : ℂ) * primeWave a (cutoffU n) (n / a) t
        = (lowMoebiusWeight (cutoffU n) a : ℂ) * primeSum (n / a) ((a:ℝ)*t)
          - (lowMoebiusWeight (cutoffU n) a : ℂ) * primeSum (cutoffU n) ((a:ℝ)*t) := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
    rw [primeWave_eq_dilated a (cutoffU n) (n / a) t (hUa a h1 h2)]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]

/-- `primeSum` is literally the module's `S n w`, i.e. the prime indicator
times `log`, with the same exponential kernel.  This is the interface on which
the verified major-arc modules are stated. -/
theorem primeSum_eq_module (N : ℕ) (θ : ℝ) :
    primeSum N θ
      = ∑ k ∈ Finset.range (N+1),
          (((if Nat.Prime k then Real.log (k:ℝ) else 0) : ℝ) : ℂ) * phase ((k:ℝ)*θ) := by
  unfold primeSum
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : Nat.Prime k <;> simp [hk]

/-! ### Weighted phase-quadruple expansion

The weighted analogue of the verified `phase-quadruple-expansion`: the square of
`S_{τ₁}` times `e(-n·)` written as an explicit sum over the four atom indices and
the frequency `a j + a' k - n`.  This is the first step of the `exact_split`
port: after this, integrating over the arc complement collects the `sinc` kernel.
-/

/-- Pair expansion for two weighted progressions. -/
theorem wwave_pair_expand (c c' : ℕ → ℂ) (a a' U U' N N' n : ℕ) (t : ℝ) :
    wwave c a U N t * wwave c' a' U' N' t * phase (-(n:ℝ)*t)
      = ∑ j ∈ Finset.Ioc U N, ∑ k ∈ Finset.Ioc U' N',
          (c j * c' k) *
            phase (((((a*j:ℕ):ℝ) + ((a'*k:ℕ):ℝ) - (n:ℝ))) * t) := by
  unfold wwave
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (c j * phase ((a*j:ℕ)*t)) * (c' k * phase ((a'*k:ℕ)*t)) * phase (-(n:ℝ)*t)
      = (c j * c' k) * (phase ((a*j:ℕ)*t) * phase ((a'*k:ℕ)*t) * phase (-(n:ℝ)*t)) from by ring]
  rw [← phase_add, ← phase_add]
  congr 2
  push_cast
  ring

/-- **The weighted phase-quadruple expansion** for `S_{τ₁}`. -/
theorem plainPolynomial_sq_dilated_expand (n : ℕ) (t : ℝ) :
    plainPolynomial n (tauCoeff n) t ^ 2 * phase (-(n:ℝ)*t)
      = ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
            ((lowMoebiusWeight (cutoffU n) a : ℂ) * (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
              ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
                ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
                  ((ArithmeticFunction.vonMangoldt j : ℂ) *
                    (ArithmeticFunction.vonMangoldt k : ℂ)) *
                    phase (((((a*j:ℕ):ℝ) + ((a'*k:ℕ):ℝ) - (n:ℝ))) * t) := by
  unfold tauCoeff
  rw [plainPolynomial_tau1]
  simp_rw [atomWave_eq_wwave]
  rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [show ((lowMoebiusWeight (cutoffU n) a : ℂ) *
        wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) a (cutoffU n) (n / a) t) *
      ((lowMoebiusWeight (cutoffU n) a' : ℂ) *
        wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) a' (cutoffU n) (n / a') t) *
      phase (-(n:ℝ)*t)
      = ((lowMoebiusWeight (cutoffU n) a : ℂ) * (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
        (wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) a (cutoffU n) (n / a) t *
          wwave (fun h => (ArithmeticFunction.vonMangoldt h : ℂ)) a' (cutoffU n) (n / a') t *
          phase (-(n:ℝ)*t)) from by ring]
  rw [wwave_pair_expand]

/-! ### The archimedean sinc factor

The `spatial_exact_split` port collects, for each frequency `m`, the ball
transform

```text
∫_{|β| ≤ ρ} e(m β) dβ  =  sin (2π m ρ) / (π m) .
```

First in exponential form, then converted to `sin`.
-/

/-- Ball transform of one mode, exponential form. -/
theorem integral_phase_symmetric_exp (m : ℤ) (hm : m ≠ 0) (ρ : ℝ) :
    (∫ β in (-ρ)..ρ, phase ((m:ℝ)*β))
      = (Complex.exp (Complex.I * ((2*Real.pi*(m:ℝ)*ρ : ℝ):ℂ)) -
          Complex.exp (-(Complex.I * ((2*Real.pi*(m:ℝ)*ρ : ℝ):ℂ)))) /
          (2*Real.pi*((m:ℝ):ℂ)*Complex.I) := by
  have hc : ((2*Real.pi*Complex.I) * (m:ℂ)) ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
    · exact_mod_cast hm
  have hcongr : ∀ β : ℝ,
      phase ((m:ℝ)*β) = Complex.exp (((2*Real.pi*Complex.I) * (m:ℂ)) * (β:ℂ)) := by
    intro β
    unfold phase
    congr 1
    push_cast
    ring
  simp_rw [hcongr]
  rw [integral_exp_mul_complex hc]
  have hb : ((2*Real.pi*Complex.I) * (m:ℂ)) * ((ρ:ℝ):ℂ)
      = Complex.I * ((2*Real.pi*(m:ℝ)*ρ : ℝ):ℂ) := by push_cast; ring
  have ha : ((2*Real.pi*Complex.I) * (m:ℂ)) * (((-ρ):ℝ):ℂ)
      = -(Complex.I * ((2*Real.pi*(m:ℝ)*ρ : ℝ):ℂ)) := by push_cast; ring
  have hcval : ((2*Real.pi*Complex.I) * (m:ℂ)) = 2*Real.pi*((m:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [hb, ha, hcval]

/-- Ball transform of one mode, `sinc` form. -/
theorem integral_phase_symmetric (m : ℤ) (hm : m ≠ 0) (ρ : ℝ) :
    (∫ β in (-ρ)..ρ, phase ((m:ℝ)*β))
      = ((Real.sin (2*Real.pi*(m:ℝ)*ρ) : ℝ) : ℂ) / ((Real.pi*(m:ℝ) : ℝ) : ℂ) := by
  rw [integral_phase_symmetric_exp m hm ρ]
  set y : ℝ := 2*Real.pi*(m:ℝ)*ρ with hy
  have hsin : Complex.exp (Complex.I * (y:ℂ)) - Complex.exp (-(Complex.I * (y:ℂ)))
      = 2 * Complex.I * ((Real.sin y : ℝ) : ℂ) := by
    have e2 : -(Complex.I * (y:ℂ)) = ((-y:ℝ):ℂ) * Complex.I := by push_cast; ring
    have e1 : Complex.I * (y:ℂ) = (y:ℂ) * Complex.I := mul_comm _ _
    rw [e2, e1, Complex.exp_ofReal_mul_I y, Complex.exp_ofReal_mul_I (-y),
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hsin]
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have hpi : ((Real.pi*(m:ℝ) : ℝ) : ℂ) ≠ 0 := by
    have h : Real.pi*(m:ℝ) ≠ 0 := by positivity
    exact_mod_cast h
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hden : 2*Real.pi*((m:ℝ):ℂ)*Complex.I ≠ 0 := by
    have h2pi : (2*Real.pi : ℂ) ≠ 0 := by
      have h : (2*Real.pi : ℝ) ≠ 0 := by positivity
      exact_mod_cast h
    have hmC : ((m:ℝ):ℂ) ≠ 0 := by exact_mod_cast hmR
    exact mul_ne_zero (mul_ne_zero h2pi hmC) hI
  rw [div_eq_div_iff hden hpi]
  push_cast
  ring

/-- Ball transform of one mode in `sinc` form, as a set integral. -/
theorem integral_ball_phase_eq_sinc (m : ℤ) (hm : m ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ t in {x : ℝ | |x| ≤ ρ}, phase ((m:ℝ)*t))
      = ((Real.sin (2*Real.pi*(m:ℝ)*ρ) : ℝ) : ℂ) / ((Real.pi*(m:ℝ) : ℝ) : ℂ) := by
  rw [integral_ball_eq hρ, integral_phase_symmetric m hm ρ]


/-! ### The wide-arc integral split (ported from `arcsplit.lean`) -/

def logSq (n : ℕ) : ℕ := (Nat.log 2 (n+2))^2

/-- The individual arc of denominator `q` and numerator `a`. -/
def arcSet (n q a : ℕ) : Set ℝ :=
  {t : ℝ | |t - (a:ℝ)/(q:ℝ)| ≤ (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ))}

lemma arcSet_measurable (n q a : ℕ) : MeasurableSet (arcSet n q a) := by
  unfold arcSet
  exact measurableSet_le (by fun_prop) measurable_const

lemma intervalIntegrable_indicator {f : ℝ → ℂ} {s : Set ℝ} (hf : Continuous f)
    (hs : MeasurableSet s) :
    IntervalIntegrable (s.indicator f) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hs

/-- Membership in the wide arcs, in the arc-family form used by the integral
expansion. -/
lemma mem_wideSet_iff (n : ℕ) (t : ℝ) :
    t ∈ wideSet n ↔
      ∃ q ∈ Finset.Icc 1 (cutoffB n),
        ∃ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
          t ∈ arcSet n q a := by
  simp only [wideSet, wide, Set.mem_setOf_eq, arcSet, Finset.mem_Icc, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨q, a, hq1, hqQ, haq, hcop, hle⟩
    exact ⟨q, ⟨hq1, hqQ⟩, a, ⟨by omega, hcop⟩, hle⟩
  · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, hle⟩
    exact ⟨q, a, hq1, hqQ, by omega, hcop, hle⟩

/-- Reduced fractions are equal only if numerator and denominator agree. -/
lemma fraction_inj {q q' a a' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (hcop : Nat.Coprime a q) (hcop' : Nat.Coprime a' q')
    (h : (a:ℝ)/(q:ℝ) = (a':ℝ)/(q':ℝ)) : a = a' ∧ q = q' := by
  have hcross : (a:ℤ) * (q':ℤ) = (a':ℤ) * (q:ℤ) := by
    have h' : (a:ℝ) * (q':ℝ) = (a':ℝ) * (q:ℝ) := by
      rw [div_eq_div_iff (by positivity) (by positivity)] at h
      exact h
    exact_mod_cast h'
  have hqq' : q = q' := by
    have hdvd : (q:ℤ) ∣ (q':ℤ) := by
      have hq_dvd : (q:ℤ) ∣ (a:ℤ) * (q':ℤ) :=
        ⟨(a':ℤ), by rw [mul_comm (q:ℤ) (a':ℤ)]; exact hcross⟩
      have hcopZ : IsCoprime (q:ℤ) (a:ℤ) := hcop.symm.isCoprime
      have hq_dvd' : (q:ℤ) ∣ (q':ℤ) * (a:ℤ) := by rw [mul_comm]; exact hq_dvd
      exact hcopZ.dvd_of_dvd_mul_right hq_dvd'
    have hdvd' : q ∣ q' := by exact_mod_cast hdvd
    have hdvd2 : (q':ℤ) ∣ (q:ℤ) := by
      have hq'_dvd : (q':ℤ) ∣ (a':ℤ) * (q:ℤ) :=
        ⟨(a:ℤ), by rw [mul_comm (q':ℤ) (a:ℤ)]; exact hcross.symm⟩
      have hcopZ' : IsCoprime (q':ℤ) (a':ℤ) := hcop'.symm.isCoprime
      have hq'_dvd' : (q':ℤ) ∣ (q:ℤ) * (a':ℤ) := by rw [mul_comm]; exact hq'_dvd
      exact hcopZ'.dvd_of_dvd_mul_right hq'_dvd'
    have hdvd2' : q' ∣ q := by exact_mod_cast hdvd2
    exact Nat.le_antisymm (Nat.le_of_dvd hq' hdvd') (Nat.le_of_dvd hq hdvd2')
  have haa' : a = a' := by
    have hZ : (a:ℤ) * (q:ℤ) = (a':ℤ) * (q:ℤ) := by
      rw [hqq']
      have hc := hcross
      rw [hqq'] at hc
      exact hc
    have hqZ : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have h : (a:ℤ) = (a':ℤ) := mul_right_cancel₀ hqZ hZ
    exact_mod_cast h
  exact ⟨haa', hqq'⟩

/-- Radius-sum inequality: for `q, q' ≤ Q₁` the two semi-widths sum to less
than the Farey spacing, provided `512 Q₁² Q < n`. -/
lemma radius_sum_lt (n q q' : ℕ) (hn : 512 * (cutoffB n)^2 * logSq n < n)
    (hqQ : q ≤ cutoffB n) (hq'Q : q' ≤ cutoffB n) :
    (cutoffH n : ℝ) * ((q:ℝ) + (q':ℝ)) < (n:ℝ) := by
  have hH : (cutoffH n : ℝ) = 256 * (cutoffB n : ℝ) * (logSq n : ℝ) := by
    unfold cutoffH logSq
    push_cast
    ring
  have hsum : (q:ℝ) + (q':ℝ) ≤ 2 * (cutoffB n : ℝ) := by
    have h1 : (q:ℝ) ≤ (cutoffB n : ℝ) := by exact_mod_cast hqQ
    have h2 : (q':ℝ) ≤ (cutoffB n : ℝ) := by exact_mod_cast hq'Q
    linarith
  have hbound : (cutoffH n : ℝ) * ((q:ℝ) + (q':ℝ)) ≤
      256 * (cutoffB n : ℝ) * (logSq n : ℝ) * (2 * (cutoffB n : ℝ)) := by
    rw [hH]
    apply mul_le_mul_of_nonneg_left hsum
    positivity
  have hcast : (512 * (cutoffB n)^2 * logSq n : ℕ) < n := hn
  have hcastR : (256 * (cutoffB n : ℝ) * (logSq n : ℝ) * (2 * (cutoffB n : ℝ))) < (n:ℝ) := by
    have : (256 * (cutoffB n : ℝ) * (logSq n : ℝ) * (2 * (cutoffB n : ℝ))) =
        ((512 * (cutoffB n)^2 * logSq n : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact_mod_cast hcast
  linarith

/-- The individual wide arcs are pairwise disjoint for large `n`. -/
lemma arcs_disjoint (n : ℕ) (hn : 512 * (cutoffB n)^2 * logSq n < n)
    {q q' a a' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (hqQ : q ≤ cutoffB n) (hq'Q : q' ≤ cutoffB n)
    (hne : (a:ℝ)/(q:ℝ) ≠ (a':ℝ)/(q':ℝ)) :
    Disjoint (arcSet n q a) (arcSet n q' a') := by
  rw [Set.disjoint_left]
  intro t h1 h2
  have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hq'pos : (0:ℝ) < (q':ℝ) := by exact_mod_cast hq'
  have hnpos : (0:ℝ) < (n:ℝ) := by
    have : (0:ℕ) < n := by omega
    exact_mod_cast this
  have hspacing : (1:ℝ)/((q:ℝ)*(q':ℝ)) ≤ |(a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)| := by
    set z : ℤ := (a:ℤ) * (q':ℤ) - (a':ℤ) * (q:ℤ) with hz
    have hzne : z ≠ 0 := by
      intro h0
      apply hne
      have hcross : (a:ℤ) * (q':ℤ) - (a':ℤ) * (q:ℤ) = 0 := by rwa [← hz]
      have h1 : (a:ℤ) * (q':ℤ) = (a':ℤ) * (q:ℤ) := by omega
      have h2 : (a:ℝ) * (q':ℝ) = (a':ℝ) * (q:ℝ) := by exact_mod_cast h1
      rw [div_eq_div_iff (ne_of_gt hqpos) (ne_of_gt hq'pos)]
      exact h2
    have habs : (1:ℤ) ≤ |z| := Int.one_le_abs hzne
    have hkey : |(a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)| = ((|z| : ℤ) : ℝ)/((q:ℝ)*(q':ℝ)) := by
      have hnum : (a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ) = ((z:ℤ) : ℝ)/((q:ℝ)*(q':ℝ)) := by
        rw [hz]; push_cast; field_simp
      rw [hnum, abs_div, ← Int.cast_abs, abs_of_pos (by positivity : (0:ℝ) < (q:ℝ)*(q':ℝ))]
    rw [hkey]
    exact div_le_div_of_nonneg_right (by exact_mod_cast habs) (by positivity)
  have htri : |(a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)| ≤
      (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) + (cutoffH n:ℝ)/((q':ℝ)*(n:ℝ)) := by
    calc |(a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)|
        = |((a:ℝ)/(q:ℝ) - t) + (t - (a':ℝ)/(q':ℝ))| := by ring_nf
      _ ≤ |(a:ℝ)/(q:ℝ) - t| + |t - (a':ℝ)/(q':ℝ)| := abs_add_le _ _
      _ = |t - (a:ℝ)/(q:ℝ)| + |t - (a':ℝ)/(q':ℝ)| := by rw [abs_sub_comm]
      _ ≤ _ := add_le_add h1 h2
  have hlt : (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) + (cutoffH n:ℝ)/((q':ℝ)*(n:ℝ)) <
      (1:ℝ)/((q:ℝ)*(q':ℝ)) := by
    have hsum := radius_sum_lt n q q' hn hqQ hq'Q
    have hden : (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) + (cutoffH n:ℝ)/((q':ℝ)*(n:ℝ)) =
        (cutoffH n:ℝ) * ((q:ℝ) + (q':ℝ)) / ((q:ℝ)*(q':ℝ)*(n:ℝ)) := by
      field_simp
      ring
    rw [hden]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpos : (0:ℝ) < (q:ℝ)*(q':ℝ) := by positivity
    have hsum' := mul_lt_mul_of_pos_right hsum hpos
    nlinarith [hsum']
  exact absurd (lt_of_le_of_lt hspacing (lt_of_le_of_lt htri hlt)) (lt_irrefl _)

/-- Arc indices are unique: a point of the circle lies in at most one wide arc. -/
lemma arcSet_unique (n : ℕ) (hn : 512 * (cutoffB n)^2 * logSq n < n)
    {q q' a a' : ℕ}
    (hq : q ∈ Finset.Icc 1 (cutoffB n)) (hq' : q' ∈ Finset.Icc 1 (cutoffB n))
    (ha : a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q))
    (ha' : a' ∈ (Finset.range (q'+1)).filter (fun a => Nat.Coprime a q'))
    {t : ℝ} (ht : t ∈ arcSet n q a) (ht' : t ∈ arcSet n q' a') :
    q = q' ∧ a = a' := by
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp hq').1
  have hqpos : 0 < q := by omega
  have hq'pos : 0 < q' := by omega
  have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
  have hcop' : Nat.Coprime a' q' := (Finset.mem_filter.mp ha').2
  by_cases hfrac : (a:ℝ)/(q:ℝ) = (a':ℝ)/(q':ℝ)
  · obtain ⟨haa, hqq⟩ := fraction_inj hqpos hq'pos hcop hcop' hfrac
    exact ⟨hqq, haa⟩
  · exfalso
    exact Set.disjoint_left.mp
      (arcs_disjoint n hn hqpos hq'pos (Finset.mem_Icc.mp hq).2
        (Finset.mem_Icc.mp hq').2 hfrac) ht ht'

/-- Pointwise: the indicator of the wide arcs is the sum of the indicators of
the individual arcs. -/
lemma wideSet_indicator_eq_sum (n : ℕ) (hn : 512 * (cutoffB n)^2 * logSq n < n)
    (f : ℝ → ℂ) (t : ℝ) :
    (wideSet n).indicator f t =
      ∑ q ∈ Finset.Icc 1 (cutoffB n),
        ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
          (arcSet n q a).indicator f t := by
  classical
  by_cases ht : t ∈ wideSet n
  · obtain ⟨q0, hq0, a0, ha0, ht0⟩ := (mem_wideSet_iff n t).mp ht
    have collapse : (∑ q ∈ Finset.Icc 1 (cutoffB n),
        ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
          (arcSet n q a).indicator f t) = f t := by
      rw [Finset.sum_eq_single q0]
      · rw [Finset.sum_eq_single a0]
        · exact Set.indicator_of_mem ht0 f
        · intro a ha hane
          exact Set.indicator_of_notMem
            (fun hta => hane (arcSet_unique n hn hq0 hq0 ha0 ha ht0 hta).2.symm) f
        · intro ha0notin
          exact absurd ha0 ha0notin
      · intro q hq hqne
        apply Finset.sum_eq_zero
        intro a ha
        exact Set.indicator_of_notMem
          (fun hta => hqne (arcSet_unique n hn hq hq0 ha ha0 hta ht0).1) f
      · intro hq0notin
        exact absurd hq0 hq0notin
    rw [Set.indicator_of_mem ht f, collapse]
  · have : ∀ q ∈ Finset.Icc 1 (cutoffB n),
        (∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
          (arcSet n q a).indicator f t) = 0 := by
      intro q hq
      apply Finset.sum_eq_zero
      intro a ha
      exact Set.indicator_of_notMem
        (fun hta => ht ((mem_wideSet_iff n t).mpr ⟨q, hq, a, ha, hta⟩)) f
    rw [Set.indicator_of_notMem ht f]
    rw [Finset.sum_congr rfl this]
    simp

/-- The integral over the wide arcs is the sum of the integrals over the
individual arcs. -/
lemma integral_wideSet_eq_sum (n : ℕ) (hn : 512 * (cutoffB n)^2 * logSq n < n)
    (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, (wideSet n).indicator f t)
      = ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
            ∫ t in (0:ℝ)..1, (arcSet n q a).indicator f t := by
  have hpt : ∀ t : ℝ, (wideSet n).indicator f t =
      ∑ q ∈ Finset.Icc 1 (cutoffB n),
        ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
          (arcSet n q a).indicator f t := fun t => wideSet_indicator_eq_sum n hn f t
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro q hq
    rw [intervalIntegral.integral_finsetSum]
    intro a ha
    exact indicator_intervalIntegrable hf (arcSet_measurable n q a)
  · intro q hq
    convert IntervalIntegrable.sum ((Finset.range (q+1)).filter (fun a => Nat.Coprime a q))
      (fun a ha => indicator_intervalIntegrable hf (arcSet_measurable n q a)) using 1
    ext t
    rw [Finset.sum_apply]


/-- The arc is the closed interval centred at `a/q`. -/
theorem arcSet_eq_Icc (n q a : ℕ) :
    arcSet n q a = Set.Icc ((a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)))
      ((a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ))) := by
  ext t
  simp only [arcSet, Set.mem_setOf_eq, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- **The sinc factor of one arc**: the full arc integral of one mode. -/
theorem integral_arcSet_phase (n q a : ℕ) (m : ℤ) (hm : m ≠ 0) :
    (∫ t in arcSet n q a, phase ((m:ℝ)*t))
      = phase ((m:ℝ)*((a:ℝ)/(q:ℝ))) *
          (((Real.sin (2*Real.pi*(m:ℝ)*((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)))) : ℝ) : ℂ) /
            ((Real.pi*(m:ℝ) : ℝ) : ℂ)) := by
  set c : ℝ := (a:ℝ)/(q:ℝ) with hc
  set ρ : ℝ := (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) with hρ
  have hρnn : 0 ≤ ρ := by rw [hρ]; positivity
  rw [show arcSet n q a = Set.Icc (c - ρ) (c + ρ) from by
    rw [hc, hρ]; exact arcSet_eq_Icc n q a]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (a := c - ρ) (b := c + ρ) (by linarith)]
  rw [show c - ρ = c + (-ρ) from by ring]
  rw [← intervalIntegral.integral_comp_add_left (f := fun t : ℝ => phase ((m:ℝ)*t))
    (a := -ρ) (b := ρ) (d := c)]
  have hfact : ∀ β : ℝ, phase ((m:ℝ)*(c+β)) = phase ((m:ℝ)*c) * phase ((m:ℝ)*β) := by
    intro β
    rw [show (m:ℝ)*(c+β) = (m:ℝ)*c + (m:ℝ)*β by ring, ← phase_add]
  simp_rw [hfact]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  exact integral_phase_symmetric m hm ρ

/-- For an arc strictly inside `(0,1)`, the clipped indicator integral is the full
arc integral. -/
theorem integral_arcSet_indicator_phase_of_inside (n q a : ℕ) (m : ℤ)
    (hleft : 0 < (a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)))
    (hright : (a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) < 1) :
    (∫ t in (0:ℝ)..1, (arcSet n q a).indicator (fun y => phase ((m:ℝ)*y)) t)
      = ∫ t in arcSet n q a, phase ((m:ℝ)*t) := by
  have hsub : arcSet n q a ⊆ Set.Ioc (0:ℝ) 1 := by
    intro t ht
    rw [arcSet_eq_Icc] at ht
    obtain ⟨h1, h2⟩ := ht
    exact ⟨by linarith, by linarith⟩
  have hmeas : MeasurableSet (arcSet n q a) := arcSet_measurable n q a
  have hsupp : ∀ x ∉ Set.Ioc (0:ℝ) 1,
      (arcSet n q a).indicator (fun y => phase ((m:ℝ)*y)) x = 0 := by
    intro x hx
    exact Set.indicator_of_notMem (fun hc => hx (hsub hc)) (fun y => phase ((m:ℝ)*y))
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    MeasureTheory.integral_indicator hmeas]

/-- The sinc sum over the arc family (the `sincKernel` sum). -/
theorem sum_arcSet_phase (n : ℕ) (m : ℤ) (hm : m ≠ 0) :
    (∑ q ∈ Finset.Icc 1 (cutoffB n),
        ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
          ∫ t in arcSet n q a, phase ((m:ℝ)*t))
      = ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
            phase ((m:ℝ)*((a:ℝ)/(q:ℝ))) *
              (((Real.sin (2*Real.pi*(m:ℝ)*((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)))) : ℝ) : ℂ) /
                ((Real.pi*(m:ℝ) : ℝ) : ℂ)) := by
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  exact integral_arcSet_phase n q a m hm

/-- The phase at an integer is `1`. -/
theorem phase_int (k : ℤ) : phase ((k:ℝ)) = 1 := by
  unfold phase
  rw [show (((2 * Real.pi * (k:ℝ) : ℝ) : ℂ) * Complex.I)
      = (k:ℂ) * (2*Real.pi*Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- **Boundary arcs**: by `1`-periodicity of `e(m·)`, the two clipped boundary
pieces at `0` and `1` combine to the full ball at `0`. -/
theorem integral_boundary_arcs (m : ℤ) (ρ : ℝ) :
    (∫ t in (0:ℝ)..ρ, phase ((m:ℝ)*t)) + (∫ t in (1-ρ)..1, phase ((m:ℝ)*t))
      = ∫ t in (-ρ)..ρ, phase ((m:ℝ)*t) := by
  have hcont : Continuous fun t : ℝ => phase ((m:ℝ)*t) := by unfold phase; fun_prop
  have hone : ∀ u : ℝ, phase ((m:ℝ)*(u+1)) = phase ((m:ℝ)*u) := by
    intro u
    rw [show (m:ℝ)*(u+1) = (m:ℝ)*u + (m:ℝ) by ring, phase_add, phase_int, mul_one]
  have hshift : (∫ t in (1-ρ)..1, phase ((m:ℝ)*t))
      = ∫ u in (-ρ)..0, phase ((m:ℝ)*u) := by
    have h := intervalIntegral.integral_comp_add_right
      (f := fun t : ℝ => phase ((m:ℝ)*t)) (a := -ρ) (b := 0) (1:ℝ)
    simp only [neg_add_cancel, zero_add] at h
    rw [show (-ρ + 1 : ℝ) = 1 - ρ by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun u _ => hone u
  rw [hshift, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]

/-- Splitting the circle at the wide arcs: `∫_{Aᶜ} = ∫₀¹ - ∫_A`. -/
theorem integral_compl_indicator_phase (n : ℕ) (m : ℤ) :
    (∫ t in (0:ℝ)..1, (wideSet n)ᶜ.indicator (fun y => phase ((m:ℝ)*y)) t)
      = (∫ t in (0:ℝ)..1, phase ((m:ℝ)*t))
        - ∫ t in (0:ℝ)..1, (wideSet n).indicator (fun y => phase ((m:ℝ)*y)) t := by
  have hcont : Continuous fun t : ℝ => phase ((m:ℝ)*t) := by unfold phase; fun_prop
  have hmeas : MeasurableSet (wideSet n) := wide_measurable n (cutoffB n) (cutoffH n)
  have hA : IntervalIntegrable ((wideSet n).indicator (fun y => phase ((m:ℝ)*y)))
      MeasureTheory.volume 0 1 := indicator_intervalIntegrable hcont hmeas
  have hAc : IntervalIntegrable ((wideSet n)ᶜ.indicator (fun y => phase ((m:ℝ)*y)))
      MeasureTheory.volume 0 1 := indicator_intervalIntegrable hcont hmeas.compl
  have hpt : ∀ t : ℝ, phase ((m:ℝ)*t)
      = (wideSet n).indicator (fun y => phase ((m:ℝ)*y)) t
        + (wideSet n)ᶜ.indicator (fun y => phase ((m:ℝ)*y)) t := by
    intro t
    by_cases ht : t ∈ wideSet n
    · rw [Set.indicator_of_mem ht, Set.indicator_of_notMem (by simpa using ht)]
      simp
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_mem (by simpa using ht)]
      simp
  have hsplit : (∫ t in (0:ℝ)..1, phase ((m:ℝ)*t))
      = (∫ t in (0:ℝ)..1, (wideSet n).indicator (fun y => phase ((m:ℝ)*y)) t)
        + ∫ t in (0:ℝ)..1, (wideSet n)ᶜ.indicator (fun y => phase ((m:ℝ)*y)) t := by
    rw [← intervalIntegral.integral_add hA hAc]
    exact intervalIntegral.integral_congr fun t _ => hpt t
  rw [hsplit]
  ring

/-- For nonzero frequency the full circle contributes nothing, so the complement
integral is minus the wide-arc integral. -/
theorem integral_compl_indicator_phase_eq (n : ℕ) (m : ℤ) (hm : m ≠ 0) :
    (∫ t in (0:ℝ)..1, (wideSet n)ᶜ.indicator (fun y => phase ((m:ℝ)*y)) t)
      = - ∫ t in (0:ℝ)..1, (wideSet n).indicator (fun y => phase ((m:ℝ)*y)) t := by
  rw [integral_compl_indicator_phase, integral_phase_int, if_neg hm, zero_sub]

/-! ### The two boundary arcs at `q = 1` -/

/-- The arc at `0/1` clipped to `[0,1]` is `[0, ρ]`. -/
theorem integral_arcSet_one_zero (n : ℕ) (m : ℤ)
    (hρ0 : 0 ≤ (cutoffH n : ℝ)/(n:ℝ)) (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1) :
    (∫ t in (0:ℝ)..1, (arcSet n 1 0).indicator (fun y => phase ((m:ℝ)*y)) t)
      = ∫ t in (0:ℝ)..((cutoffH n : ℝ)/(n:ℝ)), phase ((m:ℝ)*t) := by
  have hset : arcSet n 1 0 = Set.Icc (-((cutoffH n : ℝ)/(n:ℝ))) ((cutoffH n : ℝ)/(n:ℝ)) := by
    rw [arcSet_eq_Icc]
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_div, zero_sub, zero_add]
  have hI : Set.Ioc (0:ℝ) 1 ∩ Set.Icc (-((cutoffH n : ℝ)/(n:ℝ))) ((cutoffH n : ℝ)/(n:ℝ))
      = Set.Ioc 0 ((cutoffH n : ℝ)/(n:ℝ)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h0, _⟩, _, hle⟩
      exact ⟨h0, hle⟩
    · rintro ⟨h0, hle⟩
      exact ⟨⟨h0, le_trans hle (le_of_lt hρ1)⟩, by linarith, hle⟩
  rw [hset, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_indicator measurableSet_Icc, hI,
    ← intervalIntegral.integral_of_le hρ0]

/-- The arc at `1/1` clipped to `[0,1]` is `[1-ρ, 1]`. -/
theorem integral_arcSet_one_one (n : ℕ) (m : ℤ)
    (hρ0 : 0 ≤ (cutoffH n : ℝ)/(n:ℝ)) (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1) :
    (∫ t in (0:ℝ)..1, (arcSet n 1 1).indicator (fun y => phase ((m:ℝ)*y)) t)
      = ∫ t in (1 - (cutoffH n : ℝ)/(n:ℝ))..1, phase ((m:ℝ)*t) := by
  have hset : arcSet n 1 1 = Set.Icc (1 - (cutoffH n : ℝ)/(n:ℝ)) (1 + (cutoffH n : ℝ)/(n:ℝ)) := by
    rw [arcSet_eq_Icc]
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, div_one]
  have hI : Set.Ioc (0:ℝ) 1 ∩ Set.Icc (1 - (cutoffH n : ℝ)/(n:ℝ)) (1 + (cutoffH n : ℝ)/(n:ℝ))
      = Set.Icc (1 - (cutoffH n : ℝ)/(n:ℝ)) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, h1⟩, hlo, _⟩
      exact ⟨hlo, h1⟩
    · rintro ⟨hlo, h1⟩
      exact ⟨⟨by linarith, h1⟩, hlo, by linarith⟩
  rw [hset, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_indicator measurableSet_Icc, hI,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (1:ℝ) - (cutoffH n : ℝ)/(n:ℝ) ≤ 1)]

/-- **The `q = 1` contribution** is the full sinc term. -/
theorem sum_arcSet_one (n : ℕ) (m : ℤ) (hm : m ≠ 0)
    (hρ0 : 0 ≤ (cutoffH n : ℝ)/(n:ℝ)) (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1) :
    (∑ a ∈ (Finset.range 2).filter (fun a => Nat.Coprime a 1),
        ∫ t in (0:ℝ)..1, (arcSet n 1 a).indicator (fun y => phase ((m:ℝ)*y)) t)
      = (((Real.sin (2*Real.pi*(m:ℝ)*((cutoffH n : ℝ)/(n:ℝ))) : ℝ) : ℂ) /
          ((Real.pi*(m:ℝ) : ℝ) : ℂ)) := by
  have hmem : (0:ℕ) ∈ (Finset.range 2).filter (fun a => Nat.Coprime a 1) := by
    simp
  have hmem1 : (1:ℕ) ∈ (Finset.range 2).filter (fun a => Nat.Coprime a 1) := by
    simp
  have hfilter : (Finset.range 2).filter (fun a => Nat.Coprime a 1) = {0, 1} := by
    decide
  rw [hfilter, Finset.sum_insert (by simp), Finset.sum_singleton,
    integral_arcSet_one_zero n m hρ0 hρ1, integral_arcSet_one_one n m hρ0 hρ1]
  have hsin := integral_boundary_arcs m ((cutoffH n : ℝ)/(n:ℝ))
  rw [hsin]
  exact integral_phase_symmetric m hm ((cutoffH n : ℝ)/(n:ℝ))

/-- **Interior arcs contribute their sinc term.** -/
theorem integral_arcSet_clipped_eq_sinc (n q a : ℕ) (m : ℤ) (hm : m ≠ 0)
    (hleft : 0 < (a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)))
    (hright : (a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) < 1) :
    (∫ t in (0:ℝ)..1, (arcSet n q a).indicator (fun y => phase ((m:ℝ)*y)) t)
      = phase ((m:ℝ)*((a:ℝ)/(q:ℝ))) *
          (((Real.sin (2*Real.pi*(m:ℝ)*((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)))) : ℝ) : ℂ) /
            ((Real.pi*(m:ℝ) : ℝ) : ℂ)) := by
  rw [integral_arcSet_indicator_phase_of_inside n q a m hleft hright,
    integral_arcSet_phase n q a m hm]

/-- The sinc sum over the *interior* arcs (`q ≥ 2`). -/
theorem sum_arcSet_phase_interior (n : ℕ) (m : ℤ) (hm : m ≠ 0)
    (hint : ∀ q ∈ Finset.Icc 2 (cutoffB n),
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
        0 < (a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) ∧
          (a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) < 1) :
    (∑ q ∈ Finset.Icc 2 (cutoffB n),
        ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
          ∫ t in (0:ℝ)..1, (arcSet n q a).indicator (fun y => phase ((m:ℝ)*y)) t)
      = ∑ q ∈ Finset.Icc 2 (cutoffB n),
          ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
            phase ((m:ℝ)*((a:ℝ)/(q:ℝ))) *
              (((Real.sin (2*Real.pi*(m:ℝ)*((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)))) : ℝ) : ℂ) /
                ((Real.pi*(m:ℝ) : ℝ) : ℂ)) := by
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun a ha => ?_
  exact integral_arcSet_clipped_eq_sinc n q a m hm (hint q hq a ha).1 (hint q hq a ha).2

/-- The deep-minor arc kernel in frequency form: `∫_{wideArcsᶜ} e(m t) dt`. -/
def arcKernel (n : ℕ) (m : ℤ) : ℂ :=
  ∫ t in (0:ℝ)..1, (wideSet n)ᶜ.indicator (fun x => phase ((m:ℝ)*x)) t

/-- **The weighted quadruple expansion with the arc indicator distributed.**
Pointwise form of the `τ₁` `exact_split` expansion: the deep-minor integrand is a
nested sum over the four atom indices with the arc indicator applied to each
frequency separately. -/
theorem deepIntegrand_eq_quadruple_sum (n : ℕ) (t : ℝ) :
    (wideSet n)ᶜ.indicator
      (fun x => plainPolynomial n (tauCoeff n) x * plainPolynomial n (tauCoeff n) x *
        phase (-(n:ℝ)*x)) t
    = ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ((lowMoebiusWeight (cutoffU n) a : ℂ) * (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
            ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
              ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
                ((ArithmeticFunction.vonMangoldt j : ℂ) *
                  (ArithmeticFunction.vonMangoldt k : ℂ)) *
                  (wideSet n)ᶜ.indicator (fun x =>
                    phase (((((a*j:ℕ):ℝ) + ((a'*k:ℕ):ℝ) - (n:ℝ))) * x)) t := by
  classical
  by_cases ht : t ∈ (wideSet n)ᶜ
  · rw [Set.indicator_of_mem ht]
    rw [show plainPolynomial n (tauCoeff n) t * plainPolynomial n (tauCoeff n) t *
          phase (-(n:ℝ)*t)
        = plainPolynomial n (tauCoeff n) t ^ 2 * phase (-(n:ℝ)*t) from by ring]
    rw [plainPolynomial_sq_dilated_expand n t]
    simp only [Set.indicator_of_mem ht]
  · have hz : ∀ a a' j k, (wideSet n)ᶜ.indicator (fun x =>
        phase (((((a*j:ℕ):ℝ) + ((a'*k:ℕ):ℝ) - (n:ℝ))) * x)) t = 0 := by
      intro a a' j k
      exact Set.indicator_of_notMem ht _
    rw [Set.indicator_of_notMem ht]
    simp only [hz, mul_zero, Finset.sum_const_zero]

/-- `Jdeep` is the integral of the expanded quadruple sum (the pointwise expansion
integrated; the finite-sum interchange is the remaining formal step). -/
theorem deepIntegral_eq_integral_quadruple (n : ℕ) :
    deepIntegral n =
      ∫ t in (0:ℝ)..1,
        ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
            ((lowMoebiusWeight (cutoffU n) a : ℂ) * (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
              ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
                ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
                  ((ArithmeticFunction.vonMangoldt j : ℂ) *
                    (ArithmeticFunction.vonMangoldt k : ℂ)) *
                    (wideSet n)ᶜ.indicator (fun x =>
                      phase (((((a*j:ℕ):ℝ) + ((a'*k:ℕ):ℝ) - (n:ℝ))) * x)) t := by
  have hstep : deepIntegral n =
      ∫ t in (0:ℝ)..1, (wideSet n)ᶜ.indicator
        (fun x => plainPolynomial n (tauCoeff n) x * plainPolynomial n (tauCoeff n) x *
          phase (-(n:ℝ)*x)) t := by
    unfold deepIntegral
    apply intervalIntegral.integral_congr
    intro t _
    congr 1
    funext x
    rw [shiftedPolynomial_eq]
    ring
  rw [hstep]
  apply intervalIntegral.integral_congr
  intro t _
  exact deepIntegrand_eq_quadruple_sum n t

/-- Interval integrability of a finite sum, in the `fun t => ∑ i, f i t` form. -/
theorem intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume 0 1 := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  ext x
  simp only [Finset.sum_apply]

/-- **The quadruple-sum form of `Jdeep`.** -/
theorem deepIntegral_eq_quadruple_sum (n : ℕ) :
    deepIntegral n =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ((lowMoebiusWeight (cutoffU n) a : ℂ) * (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
            ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
              ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
                ((ArithmeticFunction.vonMangoldt j : ℂ) *
                  (ArithmeticFunction.vonMangoldt k : ℂ)) *
                  arcKernel n (((a*j : ℕ) : ℤ) + ((a'*k : ℕ) : ℤ) - (n : ℤ)) := by
  classical
  have hmeas : MeasurableSet (wideSet n) := wide_measurable n (cutoffB n) (cutoffH n)
  rw [deepIntegral_eq_integral_quadruple]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro a _
    exact intervalIntegrable_finset_sum' _ (fun a' _ =>
      IntervalIntegrable.const_mul (intervalIntegrable_finset_sum' _ (fun j _ =>
        intervalIntegrable_finset_sum' _ (fun k _ =>
          IntervalIntegrable.const_mul
            (indicator_intervalIntegrable (by unfold phase; fun_prop) hmeas.compl) _))) _)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro a' _
    exact IntervalIntegrable.const_mul (intervalIntegrable_finset_sum' _ (fun j _ =>
      intervalIntegrable_finset_sum' _ (fun k _ =>
        IntervalIntegrable.const_mul
          (indicator_intervalIntegrable (by unfold phase; fun_prop) hmeas.compl) _))) _
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro j _
    exact intervalIntegrable_finset_sum' _ (fun k _ =>
      IntervalIntegrable.const_mul
        (indicator_intervalIntegrable (by unfold phase; fun_prop) hmeas.compl) _)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro k _
    exact IntervalIntegrable.const_mul
      (indicator_intervalIntegrable (by unfold phase; fun_prop) hmeas.compl) _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  unfold arcKernel
  congr 1
  ext x
  congr 2
  push_cast
  ring

/-- The `q = 1` term of the sinc sum with the `range 1` index set. -/
theorem sum_range_one_rhs (n : ℕ) (m : ℤ) :
    (∑ a ∈ (Finset.range 1).filter (fun a => Nat.Coprime a 1),
        phase ((m:ℝ)*((a:ℝ)/(((1:ℕ):ℝ)))) *
          (((Real.sin (2*Real.pi*(m:ℝ)*((cutoffH n:ℝ)/((((1:ℕ):ℝ))*((n:ℕ):ℝ)))) : ℝ) : ℂ) /
            ((Real.pi*(m:ℝ) : ℝ) : ℂ)))
      = (((Real.sin (2*Real.pi*(m:ℝ)*((cutoffH n : ℝ)/(n:ℝ))) : ℝ) : ℂ) /
          ((Real.pi*(m:ℝ) : ℝ) : ℂ)) := by
  have hfil : (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} := by decide
  rw [hfil, Finset.sum_singleton]
  norm_num
  simp [phase]

/-- **The sinc collection with the `range q` index set.** -/
theorem integral_wideSet_phase_eq_sinc_range (n : ℕ) (m : ℤ) (hm : m ≠ 0)
    (hn : 512 * (cutoffB n)^2 * logSq n < n) (hQ : 1 ≤ cutoffB n)
    (hρ0 : (0:ℝ) ≤ (cutoffH n : ℝ)/(n:ℝ))
    (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1)
    (hint : ∀ q ∈ Finset.Icc 2 (cutoffB n),
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
        0 < (a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) ∧
          (a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) < 1) :
    (∫ t in (0:ℝ)..1, (wideSet n).indicator (fun y => phase ((m:ℝ)*y)) t)
      = ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            phase ((m:ℝ)*((a:ℝ)/(q:ℝ))) *
              (((Real.sin (2*Real.pi*(m:ℝ)*((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)))) : ℝ) : ℂ) /
                ((Real.pi*(m:ℝ) : ℝ) : ℂ)) := by
  classical
  have hcont : Continuous fun t : ℝ => phase ((m:ℝ)*t) := by unfold phase; fun_prop
  have hsplit : Finset.Icc 1 (cutoffB n) = insert 1 (Finset.Icc 2 (cutoffB n)) := by
    clear hn hρ0 hρ1
    ext q
    simp only [Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_eq_of_le h1 with h | h
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl h.symm
    · rintro (rfl | ⟨h2, h3⟩)
      · exact ⟨le_rfl, hQ⟩
      · exact ⟨Nat.le_trans (by norm_num) h2, h3⟩
  have hnot1 : (1:ℕ) ∉ Finset.Icc 2 (cutoffB n) := by
    intro h
    exact absurd (Finset.mem_Icc.mp h).1 (Nat.not_succ_le_self 1)
  have hfilter : ∀ q : ℕ, 2 ≤ q →
      (Finset.range (q+1)).filter (fun a => Nat.Coprime a q)
        = (Finset.range q).filter (fun a => Nat.Coprime a q) := by
    intro q hq
    clear hn hρ0 hρ1
    have hins : Finset.range (q+1) = insert q (Finset.range q) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    rw [hins, Finset.filter_insert, if_neg]
    intro hcop
    have := (Nat.coprime_self q).mp hcop
    omega
  rw [integral_wideSet_eq_sum n hn _ hcont, hsplit, Finset.sum_insert hnot1]
  rw [Finset.sum_insert hnot1]
  rw [sum_arcSet_one n m hm hρ0 hρ1, sum_range_one_rhs n m]
  congr 1
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
  rw [hfilter q hq2]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hsub : a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      omega), (Finset.mem_filter.mp ha).2⟩
  exact integral_arcSet_clipped_eq_sinc n q a m hm
    (hint q hq a hsub).1 (hint q hq a hsub).2

/-- **The arc kernel in closed form.** -/
theorem arcKernel_eq_sinc (n : ℕ) (m : ℤ) (hm : m ≠ 0)
    (hn : 512 * (cutoffB n)^2 * logSq n < n) (hQ : 1 ≤ cutoffB n)
    (hρ0 : (0:ℝ) ≤ (cutoffH n : ℝ)/(n:ℝ))
    (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1)
    (hint : ∀ q ∈ Finset.Icc 2 (cutoffB n),
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
        0 < (a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) ∧
          (a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) < 1) :
    arcKernel n m
      = - ∑ q ∈ Finset.Icc 1 (cutoffB n),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              phase ((m:ℝ)*((a:ℝ)/(q:ℝ))) *
                (((Real.sin (2*Real.pi*(m:ℝ)*((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)))) : ℝ) : ℂ) /
                  ((Real.pi*(m:ℝ) : ℝ) : ℂ)) := by
  unfold arcKernel
  rw [integral_compl_indicator_phase_eq n m hm,
    integral_wideSet_phase_eq_sinc_range n m hm hn hQ hρ0 hρ1 hint]

/-- The kernel at zero frequency is the complement measure. -/
theorem arcKernel_zero (n : ℕ) :
    arcKernel n 0
      = ((MeasureTheory.volume.real ((wideSet n)ᶜ ∩ Set.Ioc (0:ℝ) 1) : ℝ) : ℂ) := by
  have hmeas : MeasurableSet (wideSet n) := wide_measurable n (cutoffB n) (cutoffH n)
  have hpt : ∀ t : ℝ, (wideSet n)ᶜ.indicator (fun y => phase (((0:ℤ):ℝ)*y)) t
      = (wideSet n)ᶜ.indicator (fun _ => (1:ℂ)) t := by
    intro t
    congr 1
    funext y
    simp [phase]
  unfold arcKernel
  simp_rw [hpt]
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_indicator hmeas.compl]
  rw [Set.inter_comm, MeasureTheory.setIntegral_const]
  simp

/-- One term of the sinc sum. -/
def sineFactor (n : ℕ) (m : ℤ) (q a : ℕ) : ℂ :=
  phase ((m:ℝ)*((a:ℝ)/(q:ℝ))) *
    (((Real.sin (2*Real.pi*(m:ℝ)*((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)))) : ℝ) : ℂ) /
      ((Real.pi*(m:ℝ) : ℝ) : ℂ))

/-- The sinc sum over the arc family (the closed form of `-arcKernel`). -/
def sincSum (n : ℕ) (m : ℤ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 (cutoffB n),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), sineFactor n m q a

/-- The arc kernel is minus the sinc sum at nonzero frequency. -/
theorem arcKernel_eq_neg_sincSum (n : ℕ) (m : ℤ) (hm : m ≠ 0)
    (hn : 512 * (cutoffB n)^2 * logSq n < n) (hQ : 1 ≤ cutoffB n)
    (hρ0 : (0:ℝ) ≤ (cutoffH n : ℝ)/(n:ℝ))
    (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1)
    (hint : ∀ q ∈ Finset.Icc 2 (cutoffB n),
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
        0 < (a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) ∧
          (a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) < 1) :
    arcKernel n m = - sincSum n m := by
  rw [arcKernel_eq_sinc n m hm hn hQ hρ0 hρ1 hint]
  simp only [sincSum, sineFactor]

/-- **The full `τ₁` `exact_split`**: `Jdeep` as a quadruple sum with the kernel in
closed form (diagonal at `m = 0`, sinc sum otherwise). -/
theorem deepIntegral_eq_diagonal_sub_sinc (n : ℕ)
    (hn : 512 * (cutoffB n)^2 * logSq n < n) (hQ : 1 ≤ cutoffB n)
    (hρ0 : (0:ℝ) ≤ (cutoffH n : ℝ)/(n:ℝ))
    (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1)
    (hint : ∀ q ∈ Finset.Icc 2 (cutoffB n),
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
        0 < (a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) ∧
          (a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) < 1) :
    deepIntegral n =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ((lowMoebiusWeight (cutoffU n) a : ℂ) * (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
            ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
              ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
                ((ArithmeticFunction.vonMangoldt j : ℂ) *
                  (ArithmeticFunction.vonMangoldt k : ℂ)) *
                  (if (((a*j : ℕ) : ℤ) + ((a'*k : ℕ) : ℤ) - (n : ℤ)) = 0
                   then arcKernel n 0
                   else - sincSum n (((a*j : ℕ) : ℤ) + ((a'*k : ℕ) : ℤ) - (n : ℤ))) := by
  rw [deepIntegral_eq_quadruple_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hm : (((a*j : ℕ) : ℤ) + ((a'*k : ℕ) : ℤ) - (n : ℤ)) = 0
  · rw [if_pos hm, hm]
  · rw [if_neg hm, arcKernel_eq_neg_sincSum n _ hm hn hQ hρ0 hρ1 hint]

/-- **The quadruple expansion summed over a finite set of sample points.** -/
theorem sum_plainPolynomial_sq_phase_eq_quad (n : ℕ) (T : Finset ℝ) :
    (∑ x ∈ T, plainPolynomial n (tauCoeff n) x ^ 2 * phase (-(n:ℝ)*x))
      = ∑ x ∈ T,
          ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
            ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
              ((lowMoebiusWeight (cutoffU n) a : ℂ) * (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
                ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
                  ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
                    ((ArithmeticFunction.vonMangoldt j : ℂ) *
                      (ArithmeticFunction.vonMangoldt k : ℂ)) *
                      phase (((((a*j:ℕ):ℝ) + ((a'*k:ℕ):ℝ) - (n:ℝ))) * x) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  exact plainPolynomial_sq_dilated_expand n x

/-! ### Stage 2, step 1: the sinc factor as an arc integral

The amplitude `sin(2π m ρ)/(π m)` depends on `m`, so it **cannot** be pulled out of
the quadruple sum as a constant.  The correct reading is `sineFactor = ∫_{arc} e(m·)`,
which lets the whole `m`-dependence stay inside the integral. -/

/-- The sinc factor of one arc is the arc integral of its mode. -/
theorem sineFactor_eq_arcIntegral (n q a : ℕ) (m : ℤ) (hm : m ≠ 0) :
    sineFactor n m q a = ∫ t in arcSet n q a, phase ((m:ℝ)*t) := by
  unfold sineFactor
  exact (integral_arcSet_phase n q a m hm).symm

/-- **The sinc sum is a sum of arc integrals.** -/
theorem sincSum_eq_sum_arcIntegral (n : ℕ) (m : ℤ) (hm : m ≠ 0) :
    sincSum n m
      = ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ t in arcSet n q a, phase ((m:ℝ)*t) := by
  unfold sincSum
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  exact sineFactor_eq_arcIntegral n q a m hm

/-- **`Jdeep` as `D` minus the sum of arc integrals.** -/
theorem deepIntegral_eq_diagonal_sub_arc_sum (n : ℕ)
    (hn : 512 * (cutoffB n)^2 * logSq n < n) :
    deepIntegral n = diagonalSum n
      - ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
            ∫ t in (0:ℝ)..1, (arcSet n q a).indicator
              (fun x => plainPolynomial n (tauCoeff n) x ^ 2 * phase (-(n:ℝ)*x)) t := by
  rw [deepIntegral_eq_diagonal_sub_wide]
  congr 1
  exact integral_wideSet_eq_sum n hn _
    (by unfold plainPolynomial phase; fun_prop)

/-! ### Stage 2, step 2: unclipping the arcs at `q = 1`

The `q = 1` arcs `0/1` and `1/1` stick out of `(0,1]`; for a `1`-periodic
integrand the two clipped pieces recombine into the single full ball at `0/1`,
which is exactly `arcSet n 1 0`.  This turns the clipped sum over
`range (q+1)` into the unclipped sum over `range q` used by `sincSum`. -/

/-- The plain polynomial is `1`-periodic. -/
theorem plainPolynomial_add_one (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    plainPolynomial n c (t + 1) = plainPolynomial n c t := by
  unfold plainPolynomial
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : phase ((m:ℝ)) = 1 := by
    simpa using phase_int (m : ℤ)
  rw [show (m:ℝ)*(t+1) = (m:ℝ)*t + (m:ℝ) by ring, phase_add, h1, mul_one]

/-- The deep integrand `S²·e(-n·)` is `1`-periodic. -/
theorem periodic_deepIntegrand (n : ℕ) (t : ℝ) :
    plainPolynomial n (tauCoeff n) (t + 1) ^ 2 * phase (-(n:ℝ)*(t+1))
      = plainPolynomial n (tauCoeff n) t ^ 2 * phase (-(n:ℝ)*t) := by
  rw [plainPolynomial_add_one]
  have h1 : phase (-(n:ℝ)) = 1 := by
    simpa using phase_int (-(n : ℤ))
  rw [show -(n:ℝ)*(t+1) = -(n:ℝ)*t + (-(n:ℝ)) by ring, phase_add, h1, mul_one]

/-- **Boundary arcs for a `1`-periodic integrand** (generalises
`integral_boundary_arcs` beyond single modes). -/
theorem integral_boundary_arcs_periodic {f : ℝ → ℂ} (hf : Continuous f)
    (hper : ∀ u : ℝ, f (u+1) = f u) (ρ : ℝ) :
    (∫ t in (0:ℝ)..ρ, f t) + (∫ t in (1-ρ)..1, f t) = ∫ t in (-ρ)..ρ, f t := by
  have hshift : (∫ t in (1-ρ)..1, f t) = ∫ u in (-ρ)..0, f u := by
    have h := intervalIntegral.integral_comp_add_right (f := f) (a := -ρ) (b := 0) (1:ℝ)
    simp only [neg_add_cancel, zero_add] at h
    rw [show (-ρ + 1 : ℝ) = 1 - ρ by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun u _ => hper u
  rw [hshift, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

/-- `arcSet n 1 0` is the full ball at `0/1`. -/
theorem arcSet_one_zero_eq_Icc (n : ℕ) :
    arcSet n 1 0 = Set.Icc (-((cutoffH n : ℝ)/(n:ℝ))) ((cutoffH n : ℝ)/(n:ℝ)) := by
  rw [arcSet_eq_Icc]
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_div, zero_sub, zero_add]

/-- The arc at `0/1` clipped to `[0,1]` is `[0,ρ]` (any integrand). -/
theorem integral_arcSet_one_zero_gen (n : ℕ) (f : ℝ → ℂ)
    (hρ0 : 0 ≤ (cutoffH n : ℝ)/(n:ℝ)) (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1) :
    (∫ t in (0:ℝ)..1, (arcSet n 1 0).indicator f t)
      = ∫ t in (0:ℝ)..((cutoffH n : ℝ)/(n:ℝ)), f t := by
  have hset := arcSet_one_zero_eq_Icc n
  have hI : Set.Ioc (0:ℝ) 1 ∩ Set.Icc (-((cutoffH n : ℝ)/(n:ℝ))) ((cutoffH n : ℝ)/(n:ℝ))
      = Set.Ioc 0 ((cutoffH n : ℝ)/(n:ℝ)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h0, _⟩, _, hle⟩
      exact ⟨h0, hle⟩
    · rintro ⟨h0, hle⟩
      exact ⟨⟨h0, le_trans hle (le_of_lt hρ1)⟩, by linarith, hle⟩
  rw [hset, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_indicator measurableSet_Icc, hI,
    ← intervalIntegral.integral_of_le hρ0]

/-- The arc at `1/1` clipped to `[0,1]` is `[1-ρ,1]` (any integrand). -/
theorem integral_arcSet_one_one_gen (n : ℕ) (f : ℝ → ℂ)
    (hρ0 : 0 ≤ (cutoffH n : ℝ)/(n:ℝ)) (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1) :
    (∫ t in (0:ℝ)..1, (arcSet n 1 1).indicator f t)
      = ∫ t in (1 - (cutoffH n : ℝ)/(n:ℝ))..1, f t := by
  have hset : arcSet n 1 1 = Set.Icc (1 - (cutoffH n : ℝ)/(n:ℝ)) (1 + (cutoffH n : ℝ)/(n:ℝ)) := by
    rw [arcSet_eq_Icc]
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, div_one]
  have hI : Set.Ioc (0:ℝ) 1 ∩ Set.Icc (1 - (cutoffH n : ℝ)/(n:ℝ)) (1 + (cutoffH n : ℝ)/(n:ℝ))
      = Set.Icc (1 - (cutoffH n : ℝ)/(n:ℝ)) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, h1⟩, hlo, _⟩
      exact ⟨hlo, h1⟩
    · rintro ⟨hlo, h1⟩
      exact ⟨⟨by linarith, h1⟩, hlo, by linarith⟩
  rw [hset, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_indicator measurableSet_Icc, hI,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (1:ℝ) - (cutoffH n : ℝ)/(n:ℝ) ≤ 1)]

/-- The `q = 1` pair of clipped arcs is the full ball at `0/1`. -/
theorem sum_arcSet_one_gen (n : ℕ) (f : ℝ → ℂ) (hf : Continuous f)
    (hper : ∀ u : ℝ, f (u+1) = f u)
    (hρ0 : 0 ≤ (cutoffH n : ℝ)/(n:ℝ)) (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1) :
    (∑ a ∈ (Finset.range (1+1)).filter (fun a => Nat.Coprime a 1),
        ∫ t in (0:ℝ)..1, (arcSet n 1 a).indicator f t)
      = ∫ t in (-((cutoffH n : ℝ)/(n:ℝ)))..((cutoffH n : ℝ)/(n:ℝ)), f t := by
  have hfilter : (Finset.range (1+1)).filter (fun a => Nat.Coprime a 1) = {0, 1} := by decide
  rw [hfilter, Finset.sum_insert (by simp), Finset.sum_singleton,
    integral_arcSet_one_zero_gen n f hρ0 hρ1, integral_arcSet_one_one_gen n f hρ0 hρ1]
  exact integral_boundary_arcs_periodic hf hper ((cutoffH n : ℝ)/(n:ℝ))

/-- For an arc strictly inside `(0,1)`, the clipped indicator integral is the full
arc integral (any integrand). -/
theorem integral_arcSet_indicator_of_inside_gen (n q a : ℕ) (f : ℝ → ℂ)
    (hleft : 0 < (a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)))
    (hright : (a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) < 1) :
    (∫ t in (0:ℝ)..1, (arcSet n q a).indicator f t) = ∫ t in arcSet n q a, f t := by
  have hsub : arcSet n q a ⊆ Set.Ioc (0:ℝ) 1 := by
    intro t ht
    rw [arcSet_eq_Icc] at ht
    obtain ⟨h1, h2⟩ := ht
    exact ⟨by linarith, by linarith⟩
  have hmeas : MeasurableSet (arcSet n q a) := arcSet_measurable n q a
  have hsupp : ∀ x ∉ Set.Ioc (0:ℝ) 1, (arcSet n q a).indicator f x = 0 := by
    intro x hx
    exact Set.indicator_of_notMem (fun hc => hx (hsub hc)) f
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    MeasureTheory.integral_indicator hmeas]

/-- For `q ≥ 2` the coprime numerators in `range (q+1)` are exactly those in `range q`. -/
theorem filter_range_succ_coprime {q : ℕ} (hq : 2 ≤ q) :
    (Finset.range (q+1)).filter (fun a => Nat.Coprime a q)
      = (Finset.range q).filter (fun a => Nat.Coprime a q) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  have hq' : ¬ Nat.Coprime q q := by
    intro h
    have h1 : q = 1 := by simpa [Nat.Coprime] using h
    omega
  rw [if_neg hq']

/-- **The clipped arc sum is the unclipped arc sum.**  This is the precise sense in
which the `sincSum` index family `(range q) ∩ coprime` is the right one: the
missing numerators at `q = 1` (`a = 1`) are absorbed by the periodicity of the
integrand, and for `q ≥ 2` they are not coprime anyway. -/
theorem sum_arcSet_clipped_eq_sum_arcSet (n : ℕ) (hQ : 1 ≤ cutoffB n)
    {f : ℝ → ℂ} (hf : Continuous f) (hper : ∀ u : ℝ, f (u+1) = f u)
    (hint : ∀ q ∈ Finset.Icc 2 (cutoffB n),
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
        0 < (a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) ∧
          (a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) < 1)
    (hρ0 : 0 ≤ (cutoffH n : ℝ)/(n:ℝ)) (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1) :
    (∑ q ∈ Finset.Icc 1 (cutoffB n),
        ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
          ∫ t in (0:ℝ)..1, (arcSet n q a).indicator f t)
      = ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ t in arcSet n q a, f t := by
  classical
  have hsplit : Finset.Icc 1 (cutoffB n) = insert 1 (Finset.Icc 2 (cutoffB n)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : (1:ℕ) ∉ Finset.Icc 2 (cutoffB n) := by simp
  have h1 : (∑ a ∈ (Finset.range (1+1)).filter (fun a => Nat.Coprime a 1),
      ∫ t in (0:ℝ)..1, (arcSet n 1 a).indicator f t)
      = ∑ a ∈ (Finset.range 1).filter (fun a => Nat.Coprime a 1),
          ∫ t in arcSet n 1 a, f t := by
    rw [sum_arcSet_one_gen n f hf hper hρ0 hρ1]
    rw [show (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} from by decide,
      Finset.sum_singleton, arcSet_one_zero_eq_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le
        (by linarith : -((cutoffH n : ℝ)/(n:ℝ)) ≤ (cutoffH n : ℝ)/(n:ℝ))]
  have h2 : (∑ q ∈ Finset.Icc 2 (cutoffB n),
        ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
          ∫ t in (0:ℝ)..1, (arcSet n q a).indicator f t)
      = ∑ q ∈ Finset.Icc 2 (cutoffB n),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ t in arcSet n q a, f t := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
    rw [filter_range_succ_coprime hq2]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q) := by
      rw [filter_range_succ_coprime hq2]
      exact ha
    exact integral_arcSet_indicator_of_inside_gen n q a f (hint q hq a ha').1 (hint q hq a ha').2
  rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot1, h1, h2]

/-- **The arc decomposition of `Jdeep` in the `sincSum` index family.**

`Jdeep = D - ∑_{q ≤ Q₁} ∑_{a<q, (a,q)=1} ∫_{arc(a/q)} S(t)² e(-n t) dt`,
i.e. `Jdeep = D - W` with `W` the integral over the wide arcs.  This is the
`τ₁`-analogue of `spatial_exact_split`, and the form in which the major-arc
approximation of `S` applies arc by arc. -/
theorem deepIntegral_eq_diagonal_sub_periodic_arc_sum (n : ℕ)
    (hn : 512 * (cutoffB n)^2 * logSq n < n) (hQ : 1 ≤ cutoffB n)
    (hρ0 : 0 ≤ (cutoffH n : ℝ)/(n:ℝ))
    (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1)
    (hint : ∀ q ∈ Finset.Icc 2 (cutoffB n),
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
        0 < (a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) ∧
          (a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) < 1) :
    deepIntegral n = diagonalSum n
      - ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ t in arcSet n q a,
              plainPolynomial n (tauCoeff n) t ^ 2 * phase (-(n:ℝ)*t) := by
  rw [deepIntegral_eq_diagonal_sub_arc_sum n hn]
  congr 1
  exact sum_arcSet_clipped_eq_sum_arcSet n hQ
    (by unfold plainPolynomial phase; fun_prop)
    (fun u => periodic_deepIntegrand n u) hint hρ0 hρ1

/-! ### Stage 2, step 3: shifting to local coordinates on one arc

On the arc of `a/q` write `t = a/q + β`.  The arithmetic information (`S` sampled
at the rational point) separates from the archimedean integral over
`|β| ≤ ρ_q = H/(q n)`.  This is the form in which the major-arc model of `S` is
inserted. -/

/-- **Arc-shift identity.**  On `arcSet n q a`, with `ρ = H/(q n)`,
`∫_{arc} S²e(-n t) dt = e(-n a/q) · ∫_{-ρ}^{ρ} S(a/q+β)² e(-n β) dβ`. -/
theorem integral_arcSet_shift (n q a : ℕ) :
    (∫ t in arcSet n q a,
        plainPolynomial n (tauCoeff n) t ^ 2 * phase (-(n:ℝ)*t))
      = phase (-(n:ℝ)*((a:ℝ)/(q:ℝ))) *
          ∫ β in (-((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ))))..((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ))),
            plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2 * phase (-(n:ℝ)*β) := by
  set c : ℝ := (a:ℝ)/(q:ℝ) with hc
  set ρ : ℝ := (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) with hρ
  have hρnn : 0 ≤ ρ := by rw [hρ]; positivity
  rw [show arcSet n q a = Set.Icc (c - ρ) (c + ρ) from by
    rw [hc, hρ]; exact arcSet_eq_Icc n q a]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (a := c - ρ) (b := c + ρ) (by linarith)]
  rw [show c - ρ = c + (-ρ) from by ring]
  rw [← intervalIntegral.integral_comp_add_left
    (f := fun t : ℝ => plainPolynomial n (tauCoeff n) t ^ 2 * phase (-(n:ℝ)*t))
    (a := -ρ) (b := ρ) (d := c)]
  have hpt : ∀ β : ℝ,
      plainPolynomial n (tauCoeff n) (c+β) ^ 2 * phase (-(n:ℝ)*(c+β))
        = phase (-(n:ℝ)*c) *
            (plainPolynomial n (tauCoeff n) (c+β) ^ 2 * phase (-(n:ℝ)*β)) := by
    intro β
    rw [show -(n:ℝ)*(c+β) = -(n:ℝ)*c + (-(n:ℝ)*β) by ring, phase_add]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]

/-- **The shifted arc decomposition.**  `Jdeep = D - W` with

`W = ∑_{q ≤ Q₁} ∑_{a<q, (a,q)=1} e(-n a/q) ∫_{-ρ_q}^{ρ_q} S(a/q+β)² e(-nβ) dβ`

— the correct form of the requested `W = ∑_q ∑_{a₀} e(-n a₀/q) S(a₀/q)² sinc`.
The `sinc` is the archimedean integral, so `S` must be evaluated at `a/q + β`
inside it, not at `a/q`. -/
theorem deepIntegral_eq_diagonal_sub_shifted_arc_sum (n : ℕ)
    (hn : 512 * (cutoffB n)^2 * logSq n < n) (hQ : 1 ≤ cutoffB n)
    (hρ0 : 0 ≤ (cutoffH n : ℝ)/(n:ℝ))
    (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1)
    (hint : ∀ q ∈ Finset.Icc 2 (cutoffB n),
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
        0 < (a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) ∧
          (a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) < 1) :
    deepIntegral n = diagonalSum n
      - ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            phase (-(n:ℝ)*((a:ℝ)/(q:ℝ))) *
              ∫ β in (-((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ))))..((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ))),
                plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2 *
                  phase (-(n:ℝ)*β) := by
  rw [deepIntegral_eq_diagonal_sub_periodic_arc_sum n hn hQ hρ0 hρ1 hint]
  congr 1
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  exact integral_arcSet_shift n q a

/-! ### The local-count identity: `q = ∞` versus finite modulus `q` -/

/-- The Ramanujan sum at a real frequency: `c_q(m) = ∑_{(a₀,q)=1} e(m a₀/q)`.
Stated with a **real** frequency so that it matches the phase argument produced by
`plainPolynomial_sq_dilated_expand` without cast rewriting. -/
def ramanujanPhase (q : ℕ) (m : ℝ) : ℂ :=
  ∑ a₀ ∈ (Finset.range q).filter (fun a₀ => Nat.Coprime a₀ q),
    phase (m * ((a₀:ℝ)/(q:ℝ)))

/-- The outer sum of a five-fold nested sum commutes all the way in.  The fourth and
fifth index sets may depend on the second and third variables respectively. -/
theorem sum_comm_outer5 {α : Type*} [AddCommMonoid α]
    {β γ δ ε ζ : Type*}
    (s : Finset β) (t : Finset γ) (t' : Finset δ)
    (u : γ → Finset ε) (v : δ → Finset ζ)
    (f : β → γ → δ → ε → ζ → α) :
    (∑ x ∈ s, ∑ y ∈ t, ∑ y' ∈ t', ∑ z ∈ u y, ∑ w ∈ v y', f x y y' z w)
      = ∑ y ∈ t, ∑ y' ∈ t', ∑ z ∈ u y, ∑ w ∈ v y', ∑ x ∈ s, f x y y' z w := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]

/-- **The local-count identity.**  The `q`-local weighted count of the diagonal
condition equals the sum of `S(a₀/q)² e(-n a₀/q)` over the reduced numerators:

```text
∑_{quads} c(a)c(a')Λ(j)Λ(k) · c_q(a j + a' k - n)
  = ∑_{a₀ ∈ (range q), (a₀,q)=1} S_{τ₁}(a₀/q)² · e(-n a₀/q)
```

This is the precise statement that `D` is the `q = ∞` count and that the `q`-th term
of `W` is the finite-modulus count. -/
theorem quad_sum_ramanujan (n q : ℕ) :
    (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ((lowMoebiusWeight (cutoffU n) a : ℂ) * (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
          ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
            ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
              ((ArithmeticFunction.vonMangoldt j : ℂ) *
                (ArithmeticFunction.vonMangoldt k : ℂ)) *
                ramanujanPhase q ((((a*j:ℕ):ℝ) + ((a'*k:ℕ):ℝ) - (n:ℝ))))
      = ∑ a₀ ∈ (Finset.range q).filter (fun a₀ => Nat.Coprime a₀ q),
          plainPolynomial n (tauCoeff n) ((a₀:ℝ)/(q:ℝ)) ^ 2 *
            phase (-(n:ℝ)*((a₀:ℝ)/(q:ℝ))) := by
  have h1 : ∀ a₀ ∈ (Finset.range q).filter (fun a₀ => Nat.Coprime a₀ q),
      plainPolynomial n (tauCoeff n) ((a₀:ℝ)/(q:ℝ)) ^ 2 * phase (-(n:ℝ)*((a₀:ℝ)/(q:ℝ)))
        = ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
            ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
              ((lowMoebiusWeight (cutoffU n) a : ℂ) * (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
                ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
                  ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
                    ((ArithmeticFunction.vonMangoldt j : ℂ) *
                      (ArithmeticFunction.vonMangoldt k : ℂ)) *
                      phase (((((a*j:ℕ):ℝ) + ((a'*k:ℕ):ℝ) - (n:ℝ))) * ((a₀:ℝ)/(q:ℝ))) :=
    fun a₀ _ => plainPolynomial_sq_dilated_expand n _
  rw [Finset.sum_congr rfl h1]
  simp only [ramanujanPhase, Finset.mul_sum]
  exact (sum_comm_outer5
    (s := (Finset.range q).filter (fun a₀ => Nat.Coprime a₀ q))
    (t := Finset.Icc (cutoffU n + 1) (lowCut n))
    (t' := Finset.Icc (cutoffU n + 1) (lowCut n))
    (u := fun a => Finset.Ioc (cutoffU n) (n / a))
    (v := fun a' => Finset.Ioc (cutoffU n) (n / a'))
    (f := fun a₀ a a' j k =>
      ((lowMoebiusWeight (cutoffU n) a : ℂ) * (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
        (((ArithmeticFunction.vonMangoldt j : ℂ) *
          (ArithmeticFunction.vonMangoldt k : ℂ)) *
          phase (((((a*j:ℕ):ℝ) + ((a'*k:ℕ):ℝ) - (n:ℝ))) * ((a₀:ℝ)/(q:ℝ)))))).symm

/-! ### Milestone 39 (step 1): the cutoff budget for a general divisor cutoff

The verified engine converts a block bound carrying `(X/q + X/U + X/V + q)` into
`X/√q + X/√U + X/√V + √(Xq)`.  In `optimizedCutoff_squared_budget` the two cutoffs are
tied to `⌊X^(2/5)⌋`, which is exactly the exponent that matches `X/U` against the
envelope's middle term `X^(4/5)`:  `X · (X/U) ≤ (X^(4/5))²` ⟺ `U ≥ X^(2/5)`.

Below we keep the two cutoffs free.  For `U = X^(1/16)` the resulting scale is
`X/√U = X^(31/32)`, hence `X^(31/32) log⁴ = o(X)` — the budget still closes, the loss
against the `2/5` form being `X^(27/80)`. -/

/-- **General cutoff budget.**  No relation between `U`, `V` and `X^(2/5)` is assumed. -/
theorem cutoff_squared_budget_general (X q C U V R : ℝ)
    (hX : 1 ≤ X) (hq : 0 < q) (hC : 0 ≤ C) (hU : 0 < U) (hV : 0 < V)
    (hbound : R ^ 2 ≤ C * X * (1 + Real.log (2 * X)) ^ 6 *
      (X / q + X / U + X / V + q)) :
    R ≤ Real.sqrt C * (1 + Real.log (2 * X)) ^ 3 *
      (X / Real.sqrt q + X / Real.sqrt U + X / Real.sqrt V + Real.sqrt (X * q)) := by
  have hL : 0 ≤ 1 + Real.log (2 * X) := by
    have h2X : (1 : ℝ) ≤ 2 * X := by linarith
    have := Real.log_nonneg h2X
    linarith
  set S : ℝ := X / Real.sqrt q + X / Real.sqrt U + X / Real.sqrt V + Real.sqrt (X * q) with hS
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hsq : X * (X / q + X / U + X / V + q) ≤ S ^ 2 := by
    have hq' : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (le_of_lt hq)
    have hU' : (Real.sqrt U) ^ 2 = U := Real.sq_sqrt (le_of_lt hU)
    have hV' : (Real.sqrt V) ^ 2 = V := Real.sq_sqrt (le_of_lt hV)
    have hXq' : (Real.sqrt (X * q)) ^ 2 = X * q := Real.sq_sqrt (by positivity)
    have hsqsum : X * (X / q + X / U + X / V + q)
        = (X / Real.sqrt q) ^ 2 + (X / Real.sqrt U) ^ 2 + (X / Real.sqrt V) ^ 2
          + (Real.sqrt (X * q)) ^ 2 := by
      rw [div_pow, div_pow, div_pow, hq', hU', hV', hXq']
      field_simp
    have e : S ^ 2 = (X / Real.sqrt q) ^ 2 + (X / Real.sqrt U) ^ 2 + (X / Real.sqrt V) ^ 2
        + (Real.sqrt (X * q)) ^ 2
        + 2 * ((X / Real.sqrt q) * (X / Real.sqrt U) + (X / Real.sqrt q) * (X / Real.sqrt V)
            + (X / Real.sqrt q) * Real.sqrt (X * q) + (X / Real.sqrt U) * (X / Real.sqrt V)
            + (X / Real.sqrt U) * Real.sqrt (X * q)
            + (X / Real.sqrt V) * Real.sqrt (X * q)) := by
      rw [hS]; ring
    have hcross : 0 ≤ 2 * ((X / Real.sqrt q) * (X / Real.sqrt U)
        + (X / Real.sqrt q) * (X / Real.sqrt V)
        + (X / Real.sqrt q) * Real.sqrt (X * q) + (X / Real.sqrt U) * (X / Real.sqrt V)
        + (X / Real.sqrt U) * Real.sqrt (X * q)
        + (X / Real.sqrt V) * Real.sqrt (X * q)) := by positivity
    rw [hsqsum, e]
    linarith
  have h3 : 0 ≤ C * (1 + Real.log (2 * X)) ^ 6 := by positivity
  have hmain : R ^ 2 ≤ (C * (1 + Real.log (2 * X)) ^ 6) * S ^ 2 := by
    calc R ^ 2 ≤ C * X * (1 + Real.log (2 * X)) ^ 6 * (X / q + X / U + X / V + q) := hbound
      _ = (C * (1 + Real.log (2 * X)) ^ 6) * (X * (X / q + X / U + X / V + q)) := by ring
      _ ≤ (C * (1 + Real.log (2 * X)) ^ 6) * S ^ 2 :=
          mul_le_mul_of_nonneg_left hsq h3
  have hK : Real.sqrt (C * (1 + Real.log (2 * X)) ^ 6)
      = Real.sqrt C * (1 + Real.log (2 * X)) ^ 3 := by
    rw [Real.sqrt_mul hC]
    congr 1
    rw [show (1 + Real.log (2 * X)) ^ 6 = ((1 + Real.log (2 * X)) ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  calc R ≤ |R| := le_abs_self R
    _ = Real.sqrt (R ^ 2) := (Real.sqrt_sq_eq_abs R).symm
    _ ≤ Real.sqrt ((C * (1 + Real.log (2 * X)) ^ 6) * S ^ 2) := Real.sqrt_le_sqrt hmain
    _ = Real.sqrt (C * (1 + Real.log (2 * X)) ^ 6) * S := by
        rw [Real.sqrt_mul h3, Real.sqrt_sq hS0]
    _ = Real.sqrt C * (1 + Real.log (2 * X)) ^ 3
          * (X / Real.sqrt q + X / Real.sqrt U + X / Real.sqrt V + Real.sqrt (X * q)) := by
        rw [hK, hS]

/-! ### Milestone 39 (step 2): the divisor window

`τ₃` restricts the divisor `a` to a **window** `(B₂, B₃]`, while the verified Type-II
coefficient `typeIICoefficient U` has no upper bound on `a` at all (its Möbius cutoff
and its divisor lower bound are the same number).  Below we split the window off as a
difference of two half-lines, which is the only way the existing interface can see it. -/

/-- The third band cut `B₃ = ⌊n^(2/3)⌋` (the second, `B₂ = ⌊n^(1/3)⌋`, is `cutoffB`). -/
def cutoffB3 (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/3:ℝ)⌋₊

/-- The Type-II half-line coefficient: Möbius cutoff `U`, cofactor cutoff `V`, and the
divisor `a` restricted only by `a > L`.  This is `typeIICoefficient U * longPart V`
restricted to `a > L`. -/
def halfLineTypeII (U V L : ℕ) : ℕ → ℝ :=
  fun m => ∑ a ∈ (Nat.divisors m).filter (fun a => L < a ∧ V < m / a),
    (lowMoebiusWeight U a) * (ArithmeticFunction.vonMangoldt (m / a) : ℝ)

/-- The windowed Type-II coefficient: additionally `a ≤ H`. -/
def windowTypeII (U V L H : ℕ) : ℕ → ℝ :=
  fun m => ∑ a ∈ (Nat.divisors m).filter (fun a => L < a ∧ a ≤ H ∧ V < m / a),
    (lowMoebiusWeight U a) * (ArithmeticFunction.vonMangoldt (m / a) : ℝ)

/-- **The window is the difference of the two half-lines.** -/
theorem windowTypeII_eq_sub (U V L H m : ℕ) (hLH : L ≤ H) :
    windowTypeII U V L H m = halfLineTypeII U V L m - halfLineTypeII U V H m := by
  classical
  unfold windowTypeII halfLineTypeII
  simp only [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : L < a
  · by_cases h2 : V < m / a
    · by_cases h3 : a ≤ H
      · rw [if_pos (show L < a ∧ a ≤ H ∧ V < m / a from ⟨h1, h3, h2⟩),
          if_pos (show L < a ∧ V < m / a from ⟨h1, h2⟩),
          if_neg (by omega : ¬ (H < a ∧ V < m / a))]
        ring
      · rw [if_neg (by omega : ¬ (L < a ∧ a ≤ H ∧ V < m / a)),
          if_pos (show L < a ∧ V < m / a from ⟨h1, h2⟩),
          if_pos (show H < a ∧ V < m / a from ⟨by omega, h2⟩)]
        ring
    · rw [if_neg (by omega : ¬ (L < a ∧ a ≤ H ∧ V < m / a)),
        if_neg (by omega : ¬ (L < a ∧ V < m / a)),
        if_neg (by omega : ¬ (H < a ∧ V < m / a))]
      ring
  · rw [if_neg (by omega : ¬ (L < a ∧ a ≤ H ∧ V < m / a)),
      if_neg (by omega : ¬ (L < a ∧ V < m / a)),
      if_neg (by omega : ¬ (H < a ∧ V < m / a))]
    ring

/-- The catalogue's `τ₃`, in the window form. -/
def tauThree (n : ℕ) : ℕ → ℝ := windowTypeII (cutoffU n) (cutoffU n) (cutoffB n) (cutoffB3 n)

/-- The window form displayed exactly as the catalogue's `τ₃`. -/
theorem tauThree_apply (n m : ℕ) :
    tauThree n m = ∑ a ∈ (Nat.divisors m).filter
        (fun a => cutoffB n < a ∧ a ≤ cutoffB3 n ∧ cutoffU n < m / a),
      (lowMoebiusWeight (cutoffU n) a) * (ArithmeticFunction.vonMangoldt (m / a) : ℝ) := rfl

/-- **`τ₃` as a difference of two half-line coefficients.** -/
theorem tauThree_eq_sub (n m : ℕ) (h : cutoffB n ≤ cutoffB3 n) :
    tauThree n m = halfLineTypeII (cutoffU n) (cutoffU n) (cutoffB n) m
      - halfLineTypeII (cutoffU n) (cutoffU n) (cutoffB3 n) m :=
  windowTypeII_eq_sub _ _ _ _ _ h

/-- **Support of the small-cofactor region.**  If the cofactor is at most `V₀` then the
argument is at most `H · V₀`.  With `H = n^(2/3)` and `V₀ = n^(2/5)` this puts the
small-cofactor part of `τ₃` on `m ≤ n^(13/15)`. -/
theorem le_mul_of_cofactor_le (m a H V₀ : ℕ) (ha : a ∣ m) (haH : a ≤ H)
    (hcof : m / a ≤ V₀) : m ≤ H * V₀ := by
  have hm : m = a * (m / a) := (Nat.mul_div_cancel' ha).symm
  rw [hm]
  exact Nat.mul_le_mul haH hcof

/-- **The general-cutoff Type-II block bound.**  `typeIIBlock_sq_le_uniform` fed
through `cutoff_squared_budget_general`: no relation between `U`, `V` and `N^(2/5)`.

With `U = N^(1/16)` this gives `N/√U = N^(31/32)`, so the block scale is
`N^(31/32) log³` and the summed scale `N^(31/32) log⁴ = o(N)` — the budget still
closes, the loss against the `2/5` form being `N^(27/80)`. -/
theorem typeIIBlock_norm_le_general (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ)) (happrox : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (N U V j : ℕ) (hqN : q ≤ N) (hU : 0 < U) (hV : 0 < V) (hN : 1 ≤ N) :
    ‖OAI.Problem337.Vaughan.typeIIBlock N U V j
        (fun k => OAI.Problem337.VaughanBilinear.phase (θ * (k : ℝ)))‖
      ≤ Real.sqrt 32 * (1 + Real.log (2 * (N : ℝ))) ^ 3 *
        ((N : ℝ) / Real.sqrt q + (N : ℝ) / Real.sqrt U
          + (N : ℝ) / Real.sqrt V + Real.sqrt ((N : ℝ) * q)) := by
  have hb := OAI.Problem337.Vaughan.typeIIBlock_sq_le_uniform θ a q hq hcop happrox
    N U V j hqN hU hV
  have hlog : OAI.Problem337.Vaughan.typeIILogScale N = 1 + Real.log (2 * (N : ℝ)) := rfl
  rw [hlog] at hb
  exact cutoff_squared_budget_general (X := (N : ℝ)) (q := (q : ℝ)) (C := 32)
    (U := (U : ℝ)) (V := (V : ℝ))
    (R := ‖OAI.Problem337.Vaughan.typeIIBlock N U V j
        (fun k => OAI.Problem337.VaughanBilinear.phase (θ * (k : ℝ)))‖)
    (by exact_mod_cast hN) (by exact_mod_cast hq) (by norm_num)
    (by exact_mod_cast hU) (by exact_mod_cast hV) hb

/-! ### Milestone 40: Cauchy–Schwarz for the deep-minor pair integral

Both residual estimates of the `τ₃` reduction need the same inequality: the deep-minor
*bilinear* integral is bounded by the product of the two `L²` masses,

```text
|Jdeep(u,v)| ≤ ‖S_u‖₂ · ‖S_v‖₂ ,      |Jdeep(u,u)| ≤ ‖S_u‖₂² .
```

This is what lets a residual coefficient supported on a short range `m ≤ n^(13/15)`
be discarded: its `L²` mass is `o(n)`. -/

/-- The complex exponential of a real has norm one. -/
theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

/-- **Cauchy–Schwarz for the integral of a product**, on a set inside `(0,1]` and with
globally bounded factors. -/
theorem norm_setIntegral_mul_le_sqrt {E : Set ℝ} (hE : MeasurableSet E)
    (hEsub : E ⊆ Set.Ioc (0:ℝ) 1)
    {f g : ℝ → ℂ} (Cf Cg : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfb : ∀ t, ‖f t‖ ≤ Cf) (hgb : ∀ t, ‖g t‖ ≤ Cg) :
    ‖∫ t in E, f t * g t‖
      ≤ Real.sqrt (∫ t in E, ‖f t‖ ^ 2) * Real.sqrt (∫ t in E, ‖g t‖ ^ 2) := by
  have hIoc : volume (Set.Ioc (0:ℝ) 1) < ⊤ := by
    rw [Real.volume_Ioc]
    simp
  have hfin : volume E < ⊤ := (measure_mono hEsub).trans_lt hIoc
  have hfin' : (volume.restrict E) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact hfin
  haveI : IsFiniteMeasure (volume.restrict E) := ⟨hfin'⟩
  have hfM : MemLp f (ENNReal.ofReal 2) (volume.restrict E) := by
    simpa using MemLp.of_bound hf.aestronglyMeasurable Cf
      (Filter.Eventually.of_forall hfb)
  have hgM : MemLp g (ENNReal.ofReal 2) (volume.restrict E) := by
    simpa using MemLp.of_bound hg.aestronglyMeasurable Cg
      (Filter.Eventually.of_forall hgb)
  have hpq : (2:ℝ).HolderConjugate 2 :=
    { inv_add_inv_eq_inv := by norm_num, left_pos := by norm_num, right_pos := by norm_num }
  have h := integral_mul_norm_le_Lp_mul_Lq (f := f) (g := g) (p := 2) (q := 2) hpq hfM hgM
  calc ‖∫ t in E, f t * g t‖
      ≤ ∫ t in E, ‖f t * g t‖ := norm_integral_le_integral_norm _
    _ = ∫ t in E, ‖f t‖ * ‖g t‖ := by simp only [norm_mul]
    _ ≤ Real.sqrt (∫ t in E, ‖f t‖ ^ 2) * Real.sqrt (∫ t in E, ‖g t‖ ^ 2) := by
        refine h.trans (le_of_eq ?_)
        simp only [Real.rpow_two]
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- **Cross term.**  `|Jdeep(u,v)| ≤ ‖S_u‖₂ ‖S_v‖₂`. -/
theorem norm_deepCross_le_sqrt {E : Set ℝ} (hE : MeasurableSet E)
    (hEsub : E ⊆ Set.Ioc (0:ℝ) 1) (n : ℕ) (u v : ℕ → ℂ) (Cu Cv : ℝ)
    (hu : ∀ t, ‖plainPolynomial n u t‖ ≤ Cu)
    (hv : ∀ t, ‖plainPolynomial n v t‖ ≤ Cv) :
    ‖∫ t in E, plainPolynomial n u t * plainPolynomial n v t * phase (-(n:ℝ)*t)‖
      ≤ Real.sqrt (∫ t in E, ‖plainPolynomial n u t‖ ^ 2)
        * Real.sqrt (∫ t in E, ‖plainPolynomial n v t‖ ^ 2) := by
  have hnorm : ∀ t : ℝ,
      ‖plainPolynomial n v t * phase (-(n:ℝ)*t)‖ = ‖plainPolynomial n v t‖ := by
    intro t
    rw [norm_mul, norm_phase (x := -(n:ℝ)*t), mul_one]
  have hgb : ∀ t : ℝ, ‖plainPolynomial n v t * phase (-(n:ℝ)*t)‖ ≤ Cv := by
    intro t
    rw [hnorm t]
    exact hv t
  have h := norm_setIntegral_mul_le_sqrt (E := E)
    (f := plainPolynomial n u)
    (g := fun t : ℝ => plainPolynomial n v t * phase (-(n:ℝ)*t)) hE hEsub Cu Cv
    (by unfold plainPolynomial phase; fun_prop)
    ((by unfold plainPolynomial phase; fun_prop : Continuous (plainPolynomial n v)).mul
      (by unfold phase; fun_prop))
    hu hgb
  have hint : (∫ t in E, ‖plainPolynomial n v t * phase (-(n:ℝ)*t)‖ ^ 2)
      = ∫ t in E, ‖plainPolynomial n v t‖ ^ 2 :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall (fun t => by simp only [hnorm t]))
  rw [hint] at h
  have hassoc : (∫ t in E, plainPolynomial n u t
        * (plainPolynomial n v t * phase (-(n:ℝ)*t)))
      = ∫ t in E, plainPolynomial n u t * plainPolynomial n v t * phase (-(n:ℝ)*t) :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall (fun t => by simp only [mul_assoc]))
  rw [hassoc] at h
  exact h

/-- **Self term.**  `|Jdeep(u,u)| ≤ ‖S_u‖₂²`. -/
theorem norm_deepSelf_le {E : Set ℝ} (hE : MeasurableSet E)
    (hEsub : E ⊆ Set.Ioc (0:ℝ) 1) (n : ℕ) (u : ℕ → ℂ) (Cu : ℝ)
    (hu : ∀ t, ‖plainPolynomial n u t‖ ≤ Cu) :
    ‖∫ t in E, plainPolynomial n u t * plainPolynomial n u t * phase (-(n:ℝ)*t)‖
      ≤ ∫ t in E, ‖plainPolynomial n u t‖ ^ 2 := by
  have hA : 0 ≤ ∫ t in E, ‖plainPolynomial n u t‖ ^ 2 := by positivity
  have h := norm_deepCross_le_sqrt hE hEsub n u u Cu Cu hu hu
  calc ‖∫ t in E, plainPolynomial n u t * plainPolynomial n u t * phase (-(n:ℝ)*t)‖
      ≤ Real.sqrt (∫ t in E, ‖plainPolynomial n u t‖ ^ 2)
          * Real.sqrt (∫ t in E, ‖plainPolynomial n u t‖ ^ 2) := h
    _ = Real.sqrt ((∫ t in E, ‖plainPolynomial n u t‖ ^ 2) ^ 2) := by
        rw [← Real.sqrt_mul hA]; ring_nf
    _ = ∫ t in E, ‖plainPolynomial n u t‖ ^ 2 := Real.sqrt_sq hA

/-! ### Milestone 41: the cofactor peeling for `τ₁`, with correct exponents

**Correction.**  `B₃ · n^(2/5) = n^(2/3 + 2/5) = n^(16/15)`, *not* `n^(13/15)`.
Since `16/15 > 1`, the support bound used in M36.5 / M40 for `τ₃` is **vacuous**, and
the conclusions drawn there (`‖S_res‖₂² = o(n)`, `Jdeep(τ₃,τ₃) = Jdeep(main,main) + o(n)`)
are **not established**.

The support trick does work for `τ₁` and `τ₂`, because their divisor upper bounds are
small:

| cell | `H_i` | support `H_i · V` with `V = n^(2/5)` | short? |
|---|---|---|---|
| τ₁ | `n^(1/4)` | `n^(13/20)` | yes |
| τ₂ | `n^(1/3)` | `n^(11/15)` | yes |
| τ₃ | `n^(2/3)` | `n^(16/15)` | no |
| τ₄ | `n^(15/16)` | `n^(107/80)` | no |

Below is the peeling for `τ₁`: split the cofactor at an arbitrary threshold `V`, show the
low part is supported on `m ≤ B₁ · V`, and bound its `L²` mass by an explicit quantity. -/

/-- `τ₁` with the cofactor restricted to `m / a ≤ V`. -/
def lowBandCoefficientBot (n V : ℕ) : ℕ → ℝ :=
  fun m => ∑ a ∈ (Nat.divisors m).filter
      (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ m / a ≤ V),
    lowMoebiusWeight (cutoffU n) a * ArithmeticFunction.vonMangoldt (m / a)

/-- `τ₁` with the cofactor restricted to `V < m / a`. -/
def lowBandCoefficientTop (n V : ℕ) : ℕ → ℝ :=
  fun m => ∑ a ∈ (Nat.divisors m).filter
      (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ V < m / a),
    lowMoebiusWeight (cutoffU n) a * ArithmeticFunction.vonMangoldt (m / a)

/-- **Exact cofactor split.** -/
theorem lowBandCoefficient_eq_bot_add_top (n V m : ℕ) :
    lowBandCoefficient (cutoffU n) (lowCut n) m
      = lowBandCoefficientBot n V m + lowBandCoefficientTop n V m := by
  classical
  have hbot : (Nat.divisors m).filter
      (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ m / a ≤ V)
      = ((Nat.divisors m).filter
          (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a)).filter
          (fun a => m / a ≤ V) := by
    ext a
    simp only [Finset.mem_filter]
    tauto
  have htop : (Nat.divisors m).filter
      (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ V < m / a)
      = ((Nat.divisors m).filter
          (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a)).filter
          (fun a => ¬ m / a ≤ V) := by
    ext a
    simp only [Finset.mem_filter, not_le]
    tauto
  unfold lowBandCoefficient lowBandCoefficientBot lowBandCoefficientTop
  rw [hbot, htop]
  exact (Finset.sum_filter_add_sum_filter_not _ (fun a => m / a ≤ V) _).symm

/-- **Support of the low part**: it vanishes above `B₁ · V`. -/
theorem lowBandCoefficientBot_eq_zero (n V m : ℕ) (hm : lowCut n * V < m) :
    lowBandCoefficientBot n V m = 0 := by
  classical
  unfold lowBandCoefficientBot
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨had, hUa, haB, hcofU, hcofV⟩ := Finset.mem_filter.mp ha
  obtain ⟨hadvd, _⟩ := Nat.mem_divisors.mp had
  exact absurd (le_mul_of_cofactor_le m a (lowCut n) V hadvd haB hcofV) (by omega)

/-- Pointwise size of the low part (same bound as `tauCoeff_abs_le`). -/
theorem lowBandCoefficientBot_abs_le (n V m : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) :
    ‖(lowBandCoefficientBot n V m : ℂ)‖ ≤ T * Real.log m := by
  classical
  unfold lowBandCoefficientBot
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc |∑ a ∈ (Nat.divisors m).filter
        (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ m / a ≤ V),
        lowMoebiusWeight (cutoffU n) a * ArithmeticFunction.vonMangoldt (m / a)|
      ≤ ∑ a ∈ (Nat.divisors m).filter
        (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ m / a ≤ V),
        |lowMoebiusWeight (cutoffU n) a * ArithmeticFunction.vonMangoldt (m / a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ (Nat.divisors m).filter
        (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ m / a ≤ V),
        T * ArithmeticFunction.vonMangoldt (m / a) := by
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨_, hUa, haB, _, _⟩ := Finset.mem_filter.mp ha
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul_of_nonneg_right (hc a hUa haB) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ a ∈ Nat.divisors m, T * ArithmeticFunction.vonMangoldt (m / a) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro a _ _
        exact mul_nonneg hT ArithmeticFunction.vonMangoldt_nonneg
    _ = T * Real.log m := by rw [← Finset.mul_sum, sum_vonMangoldt_div_divisors]

/-- Parseval for an arbitrary coefficient sequence. -/
theorem integral_plainPolynomial_norm_sq (n : ℕ) (a : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, ‖plainPolynomial n a t‖ ^ 2)
      = ∑ m ∈ Finset.range (n + 1), ‖a m‖ ^ 2 := by
  simp_rw [← norm_shiftedPolynomial_eq n a]
  exact shiftedPolynomial_parseval n a

/-- **Localisation of the low part's `L²` mass**: only `m ≤ B₁ · V` contributes. -/
theorem sum_bot_norm_sq_localize (n V : ℕ) (hV : lowCut n * V ≤ n) :
    (∑ m ∈ Finset.range (n + 1), ‖(lowBandCoefficientBot n V m : ℂ)‖ ^ 2)
      = ∑ m ∈ Finset.range (lowCut n * V + 1), ‖(lowBandCoefficientBot n V m : ℂ)‖ ^ 2 := by
  classical
  refine (Finset.sum_subset ?_ ?_).symm
  · intro m hm
    simp only [Finset.mem_range] at hm ⊢
    omega
  · intro m hm hmn
    simp only [Finset.mem_range] at hm hmn
    have hlt : lowCut n * V < m := by omega
    rw [lowBandCoefficientBot_eq_zero n V m hlt]
    simp

/-- **The peeling bound.**  The low-cofactor part of `τ₁` has `L²` mass at most
`T² · (B₁ · V + 1) · log²n`.  With the crude `T ≤ B₁` this is `o(n)` as soon as
`B₁³ · V = o(n)`, i.e. `V = n^(1/4 − δ)`; with the divisor bound `T = n^o(1)` it is `o(n)`
as soon as `B₁ · V = o(n)`, i.e. `V = n^(3/4 − δ)`. -/
theorem integral_bot_norm_sq_le (n V : ℕ) (hV : lowCut n * V ≤ n)
    {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) :
    (∫ t in (0:ℝ)..1,
        ‖plainPolynomial n (fun m => (lowBandCoefficientBot n V m : ℂ)) t‖ ^ 2)
      ≤ T ^ 2 * ((lowCut n * V : ℕ) + 1 : ℝ) * (Real.log n) ^ 2 := by
  rw [integral_plainPolynomial_norm_sq, sum_bot_norm_sq_localize n V hV]
  have hlog : ∀ m ∈ Finset.range (lowCut n * V + 1),
      (Real.log (m:ℝ)) ^ 2 ≤ (Real.log (n:ℝ)) ^ 2 := by
    intro m hm
    have hmn : m ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hV
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simpa using sq_nonneg (Real.log (n:ℝ))
    · have h1 : Real.log (m:ℝ) ≤ Real.log (n:ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hmn)
      have h2 : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
      nlinarith [h1, h2]
  have hsum : (∑ m ∈ Finset.range (lowCut n * V + 1),
        ‖(lowBandCoefficientBot n V m : ℂ)‖ ^ 2)
      ≤ ∑ m ∈ Finset.range (lowCut n * V + 1), T ^ 2 * (Real.log (n:ℝ)) ^ 2 := by
    refine Finset.sum_le_sum fun m hm => ?_
    have h1 : ‖(lowBandCoefficientBot n V m : ℂ)‖ ≤ T * Real.log (m:ℝ) :=
      lowBandCoefficientBot_abs_le n V m hT hc
    have h3 : 0 ≤ Real.log (m:ℝ) := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; simp
      · exact Real.log_nonneg (by exact_mod_cast hpos)
    calc ‖(lowBandCoefficientBot n V m : ℂ)‖ ^ 2 ≤ (T * Real.log (m:ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = T ^ 2 * (Real.log (m:ℝ)) ^ 2 := by ring
      _ ≤ T ^ 2 * (Real.log (n:ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (hlog m hm) (by positivity)
  refine hsum.trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl

/-! ### Milestone 42 (step 1): the crude coefficient bound `T = B₁`, instantiated -/

/-- `|c_U(a)| ≤ a.divisors.card ≤ a ≤ B₁`. -/
theorem lowMoebiusWeight_abs_le_lowCut (n a : ℕ) (ha : a ≤ lowCut n) :
    |lowMoebiusWeight (cutoffU n) a| ≤ (lowCut n : ℝ) := by
  calc |lowMoebiusWeight (cutoffU n) a|
      ≤ (a.divisors.card : ℝ) := abs_lowMoebiusWeight_le (cutoffU n) a
    _ ≤ (a : ℝ) := by exact_mod_cast Nat.card_divisors_le_self a
    _ ≤ (lowCut n : ℝ) := by exact_mod_cast ha

/-- **The peeling bound with the crude coefficient bound `T = B₁`.**
No prime-distribution input: `|c(a)| ≤ a.divisors.card ≤ a ≤ B₁`. -/
theorem integral_bot_norm_sq_le_lowCut (n V : ℕ) (hV : lowCut n * V ≤ n) :
    (∫ t in (0:ℝ)..1,
        ‖plainPolynomial n (fun m => (lowBandCoefficientBot n V m : ℂ)) t‖ ^ 2)
      ≤ (lowCut n : ℝ) ^ 2 * (((lowCut n * V : ℕ) : ℝ) + 1) * (Real.log n) ^ 2 :=
  integral_bot_norm_sq_le n V hV (by positivity)
    (fun a _ ha => lowMoebiusWeight_abs_le_lowCut n a ha)

/-! ### Milestone 42 (step 2): the free coefficient bound `T = U` from Möbius cancellation

`T` in `integral_bot_norm_sq_le` bounds the **coefficient** `c_U(a) = ∑_{U<d|a} μ(d)`,
not a divisor count of `m`.  Since `∑_{d|a} μ(d) = 0` for `a > 1`, the weight equals the
negative of the sum over the *small* divisors `d ≤ U`, so

```text
|c_U(a)|  =  |∑_{d | a, d ≤ U} μ(d)|  ≤  #{d | a : d ≤ U}  ≤  U .
```

This needs no divisor bound at all.  -/

/-- **Trivial Möbius-cancellation bound**: `|c_U(a)| ≤ U` for `a > 1`. -/
theorem lowMoebiusWeight_abs_le_cutoffU (U a : ℕ) (ha : 1 < a) :
    |lowMoebiusWeight U a| ≤ (U : ℝ) := by
  classical
  have hcard : (a.divisors.filter (fun d => d ≤ U)).card ≤ U := by
    have hsub : a.divisors.filter (fun d => d ≤ U) ⊆ Finset.Icc 1 U := by
      intro d hd
      obtain ⟨hda, hdU⟩ := Finset.mem_filter.mp hd
      have hpos : 0 < d := Nat.pos_of_mem_divisors hda
      exact Finset.mem_Icc.mpr ⟨hpos, hdU⟩
    calc (a.divisors.filter (fun d => d ≤ U)).card
        ≤ (Finset.Icc 1 U).card := Finset.card_le_card hsub
      _ = U := by simp
  rw [lowMoebiusWeight_eq_neg_small U a ha, abs_neg]
  calc |∑ d ∈ a.divisors.filter (fun d => d ≤ U), (μ d : ℝ)|
      ≤ ∑ d ∈ a.divisors.filter (fun d => d ≤ U), |(μ d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ a.divisors.filter (fun d => d ≤ U), (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        have h : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 :=
          ArithmeticFunction.abs_moebius_le_one
        have h' : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by exact_mod_cast h
        simpa using h'
    _ = ((a.divisors.filter (fun d => d ≤ U)).card : ℝ) := by simp
    _ ≤ (U : ℝ) := by exact_mod_cast hcard

/-- **The peeling bound with the free coefficient bound `T = U`.**
With `V = n^(5/8 − δ)` this is `o(n)`: `U² · B₁ · V = n^(1/8) · n^(1/4) · n^(5/8−δ) = n^(1−δ)`. -/
theorem integral_bot_norm_sq_le_cutoffU (n V : ℕ) (hV : lowCut n * V ≤ n)
    (hU : 1 ≤ cutoffU n) :
    (∫ t in (0:ℝ)..1,
        ‖plainPolynomial n (fun m => (lowBandCoefficientBot n V m : ℂ)) t‖ ^ 2)
      ≤ (cutoffU n : ℝ) ^ 2 * (((lowCut n * V : ℕ) : ℝ) + 1) * (Real.log n) ^ 2 :=
  integral_bot_norm_sq_le n V hV (by positivity)
    (fun a hUa _ => lowMoebiusWeight_abs_le_cutoffU (cutoffU n) a (by omega))

/-! ### Milestone 43 (step 1): the exponent-versus-prime-power estimate

The core of `d(n) = n^o(1)`: every factor `e + 1` of the divisor count is dominated by
`p^(δ e)` times a constant depending only on `δ`:

```text
e + 1  ≤  (2 / (δ log 2)) · p^(δ e)          (p ≥ 2, e ≥ 1)
```

Proof: `2^δ = exp(δ log 2) ≥ 1 + δ log 2`, so `(p^δ)^e ≥ (1 + δ log 2)^e ≥ 1 + e δ log 2`
by Bernoulli, and `(2 / (δ log 2))·(1 + e δ log 2) = 2/(δ log 2) + 2e ≥ 2e ≥ e + 1`. -/

/-- **The core estimate**: `e + 1 ≤ C_δ · p^(δ e)`, uniformly in `p ≥ 2` and `e ≥ 1`. -/
theorem add_one_le_rpow_mul (δ : ℝ) (hδ : 0 < δ) (p : ℕ) (hp : 2 ≤ p) (e : ℕ) (he : 1 ≤ e) :
    (e : ℝ) + 1 ≤ (2 / (δ * Real.log 2)) * (p : ℝ) ^ (δ * (e : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < δ * Real.log 2 := mul_pos hδ hlog2
  have hppos : (0 : ℝ) < (p : ℝ) := by
    have : (0:ℕ) < p := by omega
    exact_mod_cast this
  -- `2^δ ≥ 1 + δ log 2`
  have h2d : 1 + δ * Real.log 2 ≤ (2 : ℝ) ^ δ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [show Real.log 2 * δ = δ * Real.log 2 by ring]
    linarith [Real.add_one_le_exp (δ * Real.log 2)]
  -- `p^δ ≥ 2^δ`
  have hpd : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hδ.le
  have hbase : 1 + δ * Real.log 2 ≤ (p : ℝ) ^ δ := h2d.trans hpd
  -- rewrite `p^(δ e) = (p^δ)^e`
  have hrpow : (p : ℝ) ^ (δ * (e : ℝ)) = ((p : ℝ) ^ δ) ^ e := by
    rw [Real.rpow_mul hppos.le, Real.rpow_natCast]
  rw [hrpow]
  -- Bernoulli
  have hbern : 1 + (e : ℝ) * (δ * Real.log 2) ≤ ((p : ℝ) ^ δ) ^ e := by
    refine (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ δ * Real.log 2) e).trans ?_
    exact pow_le_pow_left₀ (by linarith) hbase e
  -- `e + 1 ≤ C · (1 + e (δ log 2))`
  have hCe : (e : ℝ) + 1 ≤ (2 / (δ * Real.log 2)) * (1 + (e : ℝ) * (δ * Real.log 2)) := by
    have hne : δ * Real.log 2 ≠ 0 := ne_of_gt hc
    have he1 : (1:ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    have hval : (2 / (δ * Real.log 2)) * (1 + (e : ℝ) * (δ * Real.log 2))
        = 2 / (δ * Real.log 2) + 2 * (e : ℝ) := by
      field_simp
    rw [hval]
    have hnn : 0 ≤ 2 / (δ * Real.log 2) := by positivity
    linarith
  exact hCe.trans (mul_le_mul_of_nonneg_left hbern (by positivity))

/-! ### Milestone 43 (step 2): the product assembly `d(n) ≤ C_δ^(ω n) · n^δ` -/

/-- `∏ (x i)^δ = (∏ x i)^δ` for nonnegative factors. -/
theorem prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (δ : ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∏ i ∈ s, (x i) ^ δ) = (∏ i ∈ s, x i) ^ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hx a (by simp)) (Finset.prod_nonneg fun i hi => hx i (by simp [hi])),
        ih (fun i hi => hx i (by simp [hi]))]

/-- Product monotonicity for nonnegative real factors (`MulLeftMono ℝ` does not hold). -/
theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (h a (by simp))
        (ih (fun i hi => hf i (by simp [hi])) (fun i hi => hg i (by simp [hi]))
          (fun i hi => h i (by simp [hi])))
        (Finset.prod_nonneg fun i hi => hf i (by simp [hi])) (hg a (by simp))

/-- **`d(n) ≤ C_δ^(ω n) · n^δ`** with `C_δ = 2/(δ log 2)`. -/
theorem card_divisors_le_pow_mul_rpow (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (hn : 0 < n) :
    (n.divisors.card : ℝ) ≤ (2 / (δ * Real.log 2)) ^ n.primeFactors.card * (n : ℝ) ^ δ := by
  classical
  set C : ℝ := 2 / (δ * Real.log 2) with hC
  have hCpos : 0 < C := by rw [hC]; positivity
  have hn0 : n ≠ 0 := by omega
  -- `∏ p ∈ primeFactors, p^(e_p) = n`
  have hfact : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) = (n : ℝ) := by
    have hnat : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hcast : ((∏ p ∈ n.primeFactors, p ^ (n.factorization p) : ℕ) : ℝ) = (n : ℝ) := by
      rw [hnat]
    push_cast at hcast
    exact hcast
  -- `∏ p, p^(δ e_p) = n^δ`
  have hrpow : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (δ * (n.factorization p : ℝ)))
      = (n : ℝ) ^ δ := by
    have h1 : ∀ p ∈ n.primeFactors,
        (p : ℝ) ^ (δ * (n.factorization p : ℝ))
          = ((p : ℝ) ^ (n.factorization p)) ^ δ := by
      intro p _
      rw [show δ * (n.factorization p : ℝ) = (n.factorization p : ℝ) * δ by ring,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [Finset.prod_congr rfl (fun p hp => h1 p hp),
      prod_rpow_eq_rpow_prod (s := n.primeFactors)
        (x := fun p => (p : ℝ) ^ (n.factorization p)) (δ := δ)
        (fun p _ => by positivity),
      hfact]
  calc (n.divisors.card : ℝ)
      = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
          rw [Nat.card_divisors hn0]
          push_cast
          rfl
    _ ≤ ∏ p ∈ n.primeFactors, C * (p : ℝ) ^ (δ * (n.factorization p : ℝ)) := by
          refine prod_le_prod_nonneg _ _ _
            (fun p _ => by positivity)
            (fun p _ => mul_nonneg (le_of_lt hCpos) (by positivity))
            ?_
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
          have he1 : 1 ≤ n.factorization p :=
            (Nat.Prime.dvd_iff_one_le_factorization hpp hn0).mp hdvd
          push_cast
          exact add_one_le_rpow_mul δ hδ p hpp.two_le (n.factorization p) he1
    _ = C ^ n.primeFactors.card * (n : ℝ) ^ δ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hrpow]

/-! ### Milestone 45: `d(n) ≤ B_δ · n^(2δ)` — the divisor bound with no `ω` asymptotics

For a prime `p ≥ 2^(1/δ)`, `e + 1 ≤ 2^e ≤ p^(δ e)` with **no constant**, so only the primes
`< 2^(1/δ)` — at most `⌈2^(1/δ)⌉` of them — carry the constant `C_δ`.  Hence

```text
d(n) ≤ C_δ^(⌈2^(1/δ)⌉) · n^(2δ)          for every n ≥ 1.
```

This bypasses `ω(n) = o(log n)` completely. -/

/-- `e + 1 ≤ 2^e`. -/
theorem add_one_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e :=
  Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := e))

/-- `1 ≤ ∏ f` for real factors `f ≥ 1` (`Finset.one_le_prod` needs `MulLeftMono ℝ`). -/
theorem one_le_prod_of_one_le' {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha' : 1 ≤ f a := h a (by simp)
      have hb : 1 ≤ ∏ i ∈ s, f i := ih (fun i hi => h i (by simp [hi]))
      calc (1:ℝ) = 1 * 1 := by ring
        _ ≤ f a * ∏ i ∈ s, f i :=
            mul_le_mul ha' hb zero_le_one (le_trans zero_le_one ha')

/-- **Large primes need no constant**: `p ≥ 2^(1/δ) ⟹ e + 1 ≤ p^(δ e)`. -/
theorem add_one_le_rpow_of_large (δ : ℝ) (hδ : 0 < δ) (p : ℕ)
    (hp : (2:ℝ) ^ (1/δ) ≤ (p:ℝ)) (e : ℕ) :
    (e : ℝ) + 1 ≤ (p : ℝ) ^ (δ * (e:ℝ)) := by
  have hp0 : (0:ℝ) ≤ (p:ℝ) := le_trans (by positivity) hp
  have hpow : ((2:ℝ)^(1/δ))^δ = (2:ℝ) := by
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one]
  have h2p : (2:ℝ) ≤ (p:ℝ)^δ := by
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) hp hδ.le
  have h1 : (e : ℝ) + 1 ≤ (2:ℝ)^e := by
    exact_mod_cast add_one_le_two_pow e
  have h2 : (2:ℝ)^e ≤ ((p:ℝ)^δ)^e := pow_le_pow_left₀ (by norm_num) h2p e
  rw [Real.rpow_mul hp0, Real.rpow_natCast]
  exact h1.trans h2

/-- **The divisor bound with an explicit constant**: `d(n) ≤ B_δ · n^(2δ)`, where
`B_δ = (max C_δ 1)^(⌈2^(1/δ)⌉)` and `C_δ = 2/(δ log 2)`. -/
theorem card_divisors_le_const_mul_rpow (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (hn : 0 < n) :
    (n.divisors.card : ℝ) ≤
      (max (2 / (δ * Real.log 2)) 1) ^ (Nat.ceil ((2:ℝ) ^ (1/δ)))
        * (n : ℝ) ^ (2 * δ) := by
  classical
  have hn0 : n ≠ 0 := by omega
  set C : ℝ := max (2 / (δ * Real.log 2)) 1 with hC
  have hC1 : 1 ≤ C := le_max_right _ _
  set P : ℕ := Nat.ceil ((2:ℝ) ^ (1/δ)) with hP
  have hPle : ((2:ℝ) ^ (1/δ)) ≤ (P : ℝ) := Nat.le_ceil _
  have hfact : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) = (n : ℝ) := by
    have hnat : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hcast : ((∏ p ∈ n.primeFactors, p ^ (n.factorization p) : ℕ) : ℝ) = (n : ℝ) := by
      rw [hnat]
    push_cast at hcast
    exact hcast
  set small := n.primeFactors.filter (fun p => p < P) with hsmall
  set large := n.primeFactors.filter (fun p => ¬ p < P) with hlarge
  have hsplitA : (∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ))
      = (∏ p ∈ small, ((n.factorization p + 1 : ℕ) : ℝ))
        * (∏ p ∈ large, ((n.factorization p + 1 : ℕ) : ℝ)) := by
    rw [hsmall, hlarge, ← Finset.prod_filter_mul_prod_filter_not (s := n.primeFactors)
      (p := fun p => p < P) (f := fun p => ((n.factorization p + 1 : ℕ) : ℝ))]
  have hsplitB : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p))
      = (∏ p ∈ small, (p : ℝ) ^ (n.factorization p))
        * (∏ p ∈ large, (p : ℝ) ^ (n.factorization p)) := by
    rw [hsmall, hlarge, ← Finset.prod_filter_mul_prod_filter_not (s := n.primeFactors)
      (p := fun p => p < P) (f := fun p => (p : ℝ) ^ (n.factorization p))]
  have hsmallNN : 0 ≤ (∏ p ∈ small, (p : ℝ) ^ (n.factorization p)) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hlargeNN : 0 ≤ (∏ p ∈ large, (p : ℝ) ^ (n.factorization p)) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hp_one : ∀ p ∈ n.primeFactors, (1:ℝ) ≤ (p:ℝ) := fun p hp =>
    by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hlarge1 : 1 ≤ (∏ p ∈ large, (p : ℝ) ^ (n.factorization p)) :=
    one_le_prod_of_one_le' _ _ (fun p hp =>
      one_le_pow₀ (hp_one p (Finset.mem_filter.mp hp).1))
  have hsmall1 : 1 ≤ (∏ p ∈ small, (p : ℝ) ^ (n.factorization p)) :=
    one_le_prod_of_one_le' _ _ (fun p hp =>
      one_le_pow₀ (hp_one p (Finset.mem_filter.mp hp).1))
  have hsmall_len : (∏ p ∈ small, (p : ℝ) ^ (n.factorization p)) ≤ (n : ℝ) := by
    calc (∏ p ∈ small, (p : ℝ) ^ (n.factorization p))
        = (∏ p ∈ small, (p : ℝ) ^ (n.factorization p)) * 1 := by ring
      _ ≤ (∏ p ∈ small, (p : ℝ) ^ (n.factorization p))
            * (∏ p ∈ large, (p : ℝ) ^ (n.factorization p)) :=
          mul_le_mul_of_nonneg_left hlarge1 hsmallNN
      _ = (n : ℝ) := by rw [← hsplitB]; exact hfact
  have hlarge_len : (∏ p ∈ large, (p : ℝ) ^ (n.factorization p)) ≤ (n : ℝ) := by
    calc (∏ p ∈ large, (p : ℝ) ^ (n.factorization p))
        = 1 * (∏ p ∈ large, (p : ℝ) ^ (n.factorization p)) := by ring
      _ ≤ (∏ p ∈ small, (p : ℝ) ^ (n.factorization p))
            * (∏ p ∈ large, (p : ℝ) ^ (n.factorization p)) :=
          mul_le_mul_of_nonneg_right hsmall1 hlargeNN
      _ = (n : ℝ) := by rw [← hsplitB]; exact hfact
  have hsmallbound : (∏ p ∈ small, ((n.factorization p + 1 : ℕ) : ℝ))
      ≤ C ^ P * (n : ℝ) ^ δ := by
    have hpt : ∀ p ∈ small,
        ((n.factorization p + 1 : ℕ) : ℝ) ≤ C * (p : ℝ) ^ (δ * (n.factorization p : ℝ)) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hp'.1
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp'.1
      have he1 : 1 ≤ n.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hpp hn0).mp hdvd
      have hCge : (2 / (δ * Real.log 2)) ≤ C := le_max_left _ _
      calc ((n.factorization p + 1 : ℕ) : ℝ)
          ≤ (2 / (δ * Real.log 2)) * (p : ℝ) ^ (δ * (n.factorization p : ℝ)) := by
            push_cast
            exact add_one_le_rpow_mul δ hδ p hpp.two_le (n.factorization p) he1
        _ ≤ C * (p : ℝ) ^ (δ * (n.factorization p : ℝ)) :=
            mul_le_mul_of_nonneg_right hCge (by positivity)
    calc (∏ p ∈ small, ((n.factorization p + 1 : ℕ) : ℝ))
        ≤ ∏ p ∈ small, C * (p : ℝ) ^ (δ * (n.factorization p : ℝ)) :=
          prod_le_prod_nonneg _ _ _ (fun p _ => by positivity)
            (fun p _ => by positivity) hpt
      _ = C ^ small.card * (∏ p ∈ small, (p : ℝ) ^ (δ * (n.factorization p : ℝ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ C ^ P * (n : ℝ) ^ δ := by
          have hcard : small.card ≤ P := by
            have hsub : small ⊆ Finset.range P :=
              fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            calc small.card ≤ (Finset.range P).card := Finset.card_le_card hsub
              _ = P := Finset.card_range P
          have hprod : (∏ p ∈ small, (p : ℝ) ^ (δ * (n.factorization p : ℝ))) ≤ (n : ℝ) ^ δ := by
            have h1 : ∀ p ∈ small,
                (p : ℝ) ^ (δ * (n.factorization p : ℝ))
                  = ((p : ℝ) ^ (n.factorization p)) ^ δ := by
              intro p _
              rw [show δ * (n.factorization p : ℝ) = (n.factorization p : ℝ) * δ by ring,
                Real.rpow_mul (by positivity), Real.rpow_natCast]
            rw [Finset.prod_congr rfl (fun p hp => h1 p hp),
              prod_rpow_eq_rpow_prod (s := small)
                (x := fun p => (p : ℝ) ^ (n.factorization p)) (δ := δ)
                (fun p _ => by positivity)]
            exact Real.rpow_le_rpow (by positivity) hsmall_len hδ.le
          exact mul_le_mul (pow_le_pow_right₀ hC1 hcard) hprod (by positivity) (by positivity)
  have hlargebound : (∏ p ∈ large, ((n.factorization p + 1 : ℕ) : ℝ)) ≤ (n : ℝ) ^ δ := by
    have hpt : ∀ p ∈ large,
        ((n.factorization p + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (δ * (n.factorization p : ℝ)) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hge : P ≤ p := by omega
      have hple : ((2:ℝ) ^ (1/δ)) ≤ (p : ℝ) := le_trans hPle (by exact_mod_cast hge)
      push_cast
      exact add_one_le_rpow_of_large δ hδ p hple (n.factorization p)
    have hstep : (∏ p ∈ large, ((n.factorization p + 1 : ℕ) : ℝ))
        ≤ ∏ p ∈ large, (p : ℝ) ^ (δ * (n.factorization p : ℝ)) :=
      prod_le_prod_nonneg _ _ _ (fun p _ => by positivity)
        (fun p _ => by positivity) hpt
    have hpow : (∏ p ∈ large, (p : ℝ) ^ (δ * (n.factorization p : ℝ)))
        = (∏ p ∈ large, (p : ℝ) ^ (n.factorization p)) ^ δ := by
      have h1 : ∀ p ∈ large,
          (p : ℝ) ^ (δ * (n.factorization p : ℝ))
            = ((p : ℝ) ^ (n.factorization p)) ^ δ := by
        intro p _
        rw [show δ * (n.factorization p : ℝ) = (n.factorization p : ℝ) * δ by ring,
          Real.rpow_mul (by positivity), Real.rpow_natCast]
      rw [Finset.prod_congr rfl (fun p hp => h1 p hp),
        prod_rpow_eq_rpow_prod (s := large)
          (x := fun p => (p : ℝ) ^ (n.factorization p)) (δ := δ)
          (fun p _ => by positivity)]
    calc (∏ p ∈ large, ((n.factorization p + 1 : ℕ) : ℝ))
        ≤ ∏ p ∈ large, (p : ℝ) ^ (δ * (n.factorization p : ℝ)) := hstep
      _ = (∏ p ∈ large, (p : ℝ) ^ (n.factorization p)) ^ δ := hpow
      _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hlarge_len hδ.le
  have h1 : (n.divisors.card : ℝ)
      = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0]
    push_cast
    rfl
  have h3 : (∏ p ∈ small, ((n.factorization p + 1 : ℕ) : ℝ))
        * (∏ p ∈ large, ((n.factorization p + 1 : ℕ) : ℝ))
      ≤ (C ^ P * (n : ℝ) ^ δ) * (n : ℝ) ^ δ :=
    mul_le_mul hsmallbound hlargebound (by positivity) (by positivity)
  have h4 : (C ^ P * (n : ℝ) ^ δ) * (n : ℝ) ^ δ = C ^ P * (n : ℝ) ^ (2 * δ) := by
    rw [mul_assoc, ← Real.rpow_add (by positivity : (0:ℝ) < (n:ℝ))]
    congr 2
    ring
  rw [h1, hsplitA]
  exact h3.trans (le_of_eq h4)

/-- **`d(n) = n^o(1)`**: for every `ε > 0` and all `n` large enough,
`#n.divisors ≤ n^ε`.  This is the third peeling regime's input. -/
theorem card_divisors_le_rpow_eventually (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n.divisors.card : ℝ) ≤ (n : ℝ) ^ ε := by
  set δ : ℝ := ε / 4 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set B : ℝ := (max (2 / (δ * Real.log 2)) 1) ^ (Nat.ceil ((2:ℝ) ^ (1/δ))) with hB
  have hBone : (1:ℝ) ≤ max (2 / (δ * Real.log 2)) 1 := le_max_right _ _
  have hBpos : 0 < B := by
    rw [hB]
    exact pow_pos (lt_of_lt_of_le zero_lt_one hBone) _
  refine ⟨Nat.ceil (B ^ (2 / ε)) + 1, ?_⟩
  intro n hn
  have hn1 : 0 < n := by omega
  have hmain := card_divisors_le_const_mul_rpow n δ hδ hn1
  have h2δ : 2 * δ = ε / 2 := by rw [hδdef]; ring
  rw [h2δ] at hmain
  have hnB : B ≤ (n : ℝ) ^ (ε/2) := by
    have hceil : B ^ (2/ε) ≤ (n : ℝ) := by
      have h1 : B ^ (2/ε) ≤ ((Nat.ceil (B ^ (2/ε)) : ℕ) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (B ^ (2/ε)) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (B ^ (2/ε)) ≤ n)
      exact h1.trans h2
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ B ^ (2/ε)) hceil
      (by linarith : (0:ℝ) ≤ ε/2)
    rwa [← Real.rpow_mul (le_of_lt hBpos),
      show (2/ε) * (ε/2) = 1 by field_simp, Real.rpow_one] at h
  calc (n.divisors.card : ℝ) ≤ B * (n : ℝ) ^ (ε/2) := hmain
    _ ≤ (n : ℝ) ^ (ε/2) * (n : ℝ) ^ (ε/2) :=
        mul_le_mul_of_nonneg_right hnB (by positivity)
    _ = (n : ℝ) ^ (ε/2 + ε/2) := by rw [Real.rpow_add (by positivity)]
    _ = (n : ℝ) ^ ε := by rw [show ε/2 + ε/2 = ε by ring]

/-! ### Milestone 46: the third peeling regime, with the divisor bound plugged in -/

/-- **The peeling bound with a divisor-bound coefficient estimate.**
`hc` of `integral_bot_norm_sq_le` is discharged: for `a ≥ N` use
`|c_U(a)| ≤ a.divisors.card ≤ a^ε ≤ (lowCut n)^ε`, and for `a < N` use
`|c_U(a)| ≤ a.divisors.card ≤ a < N`. -/
theorem integral_bot_norm_sq_le_divisor (n V : ℕ) (hV : lowCut n * V ≤ n)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hdiv : ∀ m : ℕ, N ≤ m → (m.divisors.card : ℝ) ≤ (m : ℝ) ^ ε) :
    (∫ t in (0:ℝ)..1,
        ‖plainPolynomial n (fun m => (lowBandCoefficientBot n V m : ℂ)) t‖ ^ 2)
      ≤ (max (N:ℝ) ((lowCut n : ℝ) ^ ε)) ^ 2
          * (((lowCut n * V : ℕ) : ℝ) + 1) * (Real.log n) ^ 2 := by
  refine integral_bot_norm_sq_le n V hV
    (le_trans (Nat.cast_nonneg N) (le_max_left _ _)) ?_
  intro a _ haB
  have h1 : |lowMoebiusWeight (cutoffU n) a| ≤ (a.divisors.card : ℝ) :=
    abs_lowMoebiusWeight_le (cutoffU n) a
  by_cases ha : N ≤ a
  · have h2 : (a.divisors.card : ℝ) ≤ (a : ℝ) ^ ε := hdiv a ha
    have h3 : (a : ℝ) ^ ε ≤ ((lowCut n : ℝ)) ^ ε :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast haB) hε.le
    exact h1.trans (h2.trans (h3.trans (le_max_right _ _)))
  · have h2 : (a.divisors.card : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast Nat.card_divisors_le_self a
    have h3 : (a : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : a ≤ N)
    exact h1.trans (h2.trans (h3.trans (le_max_left _ _)))

/-- **The third peeling regime.**  No extra hypothesis: the divisor bound supplies `N`. -/
theorem integral_bot_norm_sq_le_divisor_bound (n V : ℕ) (hV : lowCut n * V ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (∫ t in (0:ℝ)..1,
        ‖plainPolynomial n (fun m => (lowBandCoefficientBot n V m : ℂ)) t‖ ^ 2)
      ≤ (max (N:ℝ) ((lowCut n : ℝ) ^ ε)) ^ 2
          * (((lowCut n * V : ℕ) : ℝ) + 1) * (Real.log n) ^ 2 := by
  obtain ⟨N, hN⟩ := card_divisors_le_rpow_eventually ε hε
  exact ⟨N, integral_bot_norm_sq_le_divisor n V hV hε hN⟩

/-! ### Milestone 47: the exponent `n^(2δ)` improves to `n^δ`

M45 bounded the two half-products separately by `n^δ`, losing a factor `n^δ`.  But

```text
∏_{small} p^(δ e) · ∏_{large} p^(δ e) = ∏_{all} p^(δ e) = n^δ      (exactly),
```

so keeping the products until the end gives `d(n) ≤ C_δ^(⌈2^(1/δ)⌉) · n^δ`.  Then `δ = ε/2`
suffices for `d(n) = n^o(1)` (instead of `ε/4`), and the threshold shrinks accordingly. -/

/-- **The sharpened divisor bound**: `d(n) ≤ B_δ · n^δ` with `B_δ = (max C_δ 1)^⌈2^(1/δ)⌉`. -/
theorem card_divisors_le_const_mul_rpow_pow (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (hn : 0 < n) :
    (n.divisors.card : ℝ) ≤
      (max (2 / (δ * Real.log 2)) 1) ^ (Nat.ceil ((2:ℝ) ^ (1/δ))) * (n : ℝ) ^ δ := by
  classical
  have hn0 : n ≠ 0 := by omega
  set C : ℝ := max (2 / (δ * Real.log 2)) 1 with hC
  have hC1 : 1 ≤ C := le_max_right _ _
  set P : ℕ := Nat.ceil ((2:ℝ) ^ (1/δ)) with hP
  have hPle : ((2:ℝ) ^ (1/δ)) ≤ (P : ℝ) := Nat.le_ceil _
  have hfact : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) = (n : ℝ) := by
    have hnat : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hcast : ((∏ p ∈ n.primeFactors, p ^ (n.factorization p) : ℕ) : ℝ) = (n : ℝ) := by
      rw [hnat]
    push_cast at hcast
    exact hcast
  set small := n.primeFactors.filter (fun p => p < P) with hsmall
  set large := n.primeFactors.filter (fun p => ¬ p < P) with hlarge
  have hsplitA : (∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ))
      = (∏ p ∈ small, ((n.factorization p + 1 : ℕ) : ℝ))
        * (∏ p ∈ large, ((n.factorization p + 1 : ℕ) : ℝ)) := by
    rw [hsmall, hlarge, ← Finset.prod_filter_mul_prod_filter_not (s := n.primeFactors)
      (p := fun p => p < P) (f := fun p => ((n.factorization p + 1 : ℕ) : ℝ))]
  -- exact splitting of the `p^(δ e)` product
  have hsplitC : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (δ * (n.factorization p : ℝ)))
      = (∏ p ∈ small, (p : ℝ) ^ (δ * (n.factorization p : ℝ)))
        * (∏ p ∈ large, (p : ℝ) ^ (δ * (n.factorization p : ℝ))) := by
    rw [hsmall, hlarge, ← Finset.prod_filter_mul_prod_filter_not (s := n.primeFactors)
      (p := fun p => p < P) (f := fun p => (p : ℝ) ^ (δ * (n.factorization p : ℝ)))]
  -- `∏_{all} p^(δ e) = n^δ`
  have hrpowAll : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (δ * (n.factorization p : ℝ)))
      = (n : ℝ) ^ δ := by
    have h1 : ∀ p ∈ n.primeFactors,
        (p : ℝ) ^ (δ * (n.factorization p : ℝ))
          = ((p : ℝ) ^ (n.factorization p)) ^ δ := by
      intro p _
      rw [show δ * (n.factorization p : ℝ) = (n.factorization p : ℝ) * δ by ring,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [Finset.prod_congr rfl (fun p hp => h1 p hp),
      prod_rpow_eq_rpow_prod (s := n.primeFactors)
        (x := fun p => (p : ℝ) ^ (n.factorization p)) (δ := δ)
        (fun p _ => by positivity),
      hfact]
  -- small primes: constant times the *kept* product
  have hsmallbound : (∏ p ∈ small, ((n.factorization p + 1 : ℕ) : ℝ))
      ≤ C ^ P * (∏ p ∈ small, (p : ℝ) ^ (δ * (n.factorization p : ℝ))) := by
    have hpt : ∀ p ∈ small,
        ((n.factorization p + 1 : ℕ) : ℝ) ≤ C * (p : ℝ) ^ (δ * (n.factorization p : ℝ)) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hp'.1
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp'.1
      have he1 : 1 ≤ n.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hpp hn0).mp hdvd
      have hCge : (2 / (δ * Real.log 2)) ≤ C := le_max_left _ _
      calc ((n.factorization p + 1 : ℕ) : ℝ)
          ≤ (2 / (δ * Real.log 2)) * (p : ℝ) ^ (δ * (n.factorization p : ℝ)) := by
            push_cast
            exact add_one_le_rpow_mul δ hδ p hpp.two_le (n.factorization p) he1
        _ ≤ C * (p : ℝ) ^ (δ * (n.factorization p : ℝ)) :=
            mul_le_mul_of_nonneg_right hCge (by positivity)
    calc (∏ p ∈ small, ((n.factorization p + 1 : ℕ) : ℝ))
        ≤ ∏ p ∈ small, C * (p : ℝ) ^ (δ * (n.factorization p : ℝ)) :=
          prod_le_prod_nonneg _ _ _ (fun p _ => by positivity)
            (fun p _ => by positivity) hpt
      _ = C ^ small.card * (∏ p ∈ small, (p : ℝ) ^ (δ * (n.factorization p : ℝ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ C ^ P * (∏ p ∈ small, (p : ℝ) ^ (δ * (n.factorization p : ℝ))) := by
          have hcard : small.card ≤ P := by
            have hsub : small ⊆ Finset.range P :=
              fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            calc small.card ≤ (Finset.range P).card := Finset.card_le_card hsub
              _ = P := Finset.card_range P
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hcard) (by positivity)
  -- large primes: no constant
  have hlargebound : (∏ p ∈ large, ((n.factorization p + 1 : ℕ) : ℝ))
      ≤ ∏ p ∈ large, (p : ℝ) ^ (δ * (n.factorization p : ℝ)) := by
    have hpt : ∀ p ∈ large,
        ((n.factorization p + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (δ * (n.factorization p : ℝ)) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hge : P ≤ p := by omega
      have hple : ((2:ℝ) ^ (1/δ)) ≤ (p : ℝ) := le_trans hPle (by exact_mod_cast hge)
      push_cast
      exact add_one_le_rpow_of_large δ hδ p hple (n.factorization p)
    exact prod_le_prod_nonneg _ _ _ (fun p _ => by positivity)
      (fun p _ => by positivity) hpt
  have h1 : (n.divisors.card : ℝ)
      = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0]
    push_cast
    rfl
  rw [h1, hsplitA]
  calc (∏ p ∈ small, ((n.factorization p + 1 : ℕ) : ℝ))
        * (∏ p ∈ large, ((n.factorization p + 1 : ℕ) : ℝ))
      ≤ (C ^ P * (∏ p ∈ small, (p : ℝ) ^ (δ * (n.factorization p : ℝ))))
          * (∏ p ∈ large, (p : ℝ) ^ (δ * (n.factorization p : ℝ))) :=
        mul_le_mul hsmallbound hlargebound (by positivity) (by positivity)
    _ = C ^ P * ((∏ p ∈ small, (p : ℝ) ^ (δ * (n.factorization p : ℝ)))
          * (∏ p ∈ large, (p : ℝ) ^ (δ * (n.factorization p : ℝ)))) := by ring
    _ = C ^ P * (n : ℝ) ^ δ := by rw [← hsplitC, hrpowAll]

/-- **`d(n) = n^o(1)` with the sharpened constant** (`δ = ε/2`, M47). -/
theorem card_divisors_le_rpow_eventually_pow (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n.divisors.card : ℝ) ≤ (n : ℝ) ^ ε := by
  set δ : ℝ := ε / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set B : ℝ := (max (2 / (δ * Real.log 2)) 1) ^ (Nat.ceil ((2:ℝ) ^ (1/δ))) with hB
  have hBone : (1:ℝ) ≤ max (2 / (δ * Real.log 2)) 1 := le_max_right _ _
  have hBpos : 0 < B := pow_pos (lt_of_lt_of_le zero_lt_one hBone) _
  refine ⟨Nat.ceil (B ^ (2 / ε)) + 1, ?_⟩
  intro n hn
  have hn1 : 0 < n := by omega
  have hmain := card_divisors_le_const_mul_rpow_pow n δ hδ hn1
  rw [hδdef] at hmain
  have hnB : B ≤ (n : ℝ) ^ (ε/2) := by
    have hceil : B ^ (2/ε) ≤ (n : ℝ) := by
      have h1 : B ^ (2/ε) ≤ ((Nat.ceil (B ^ (2/ε)) : ℕ) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (B ^ (2/ε)) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (B ^ (2/ε)) ≤ n)
      exact h1.trans h2
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ B ^ (2/ε)) hceil
      (by linarith : (0:ℝ) ≤ ε/2)
    rwa [← Real.rpow_mul (le_of_lt hBpos),
      show (2/ε) * (ε/2) = 1 by field_simp, Real.rpow_one] at h
  calc (n.divisors.card : ℝ) ≤ B * (n : ℝ) ^ (ε/2) := hmain
    _ ≤ (n : ℝ) ^ (ε/2) * (n : ℝ) ^ (ε/2) :=
        mul_le_mul_of_nonneg_right hnB (by positivity)
    _ = (n : ℝ) ^ (ε/2 + ε/2) := by rw [Real.rpow_add (by positivity)]
    _ = (n : ℝ) ^ ε := by rw [show ε/2 + ε/2 = ε by ring]

/-! ### Milestone 48: prime-power sparsity

The number of perfect powers `p^k ≤ X` with `k ≥ 2` is `O(√X · log X)`.  This is
**independent of** the divisor bound `d(n) = n^o(1)` (M45): it is a counting statement.

```text
#{p^k ≤ X : p prime, k ≥ 2}  ≤  (log₂ X + 1) · (√X + 1)
```

Proof: every such `p^k` has `p ≤ √X` and `k ≤ log₂ X`, so the set is contained in
`⋃_{k ∈ [2, log₂X]} {p^k : p ≤ √X}`; each inner image has at most `√X + 1` elements. -/

/-- **Every higher power lies in the `biUnion` of the `k`-th power images.** -/
theorem higherPower_mem_biUnion (X m : ℕ) (hmX : m ≤ X)
    (hm : ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ m = p ^ k) :
    m ∈ (Finset.Icc 2 (Nat.log 2 X)).biUnion
      (fun k => (Finset.range (Nat.sqrt X + 1)).image (fun p => p ^ k)) := by
  classical
  obtain ⟨p, k, hpp, hk2, rfl⟩ := hm
  have hp2 : 2 ≤ p := hpp.two_le
  have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
  have hk_le : k ≤ Nat.log 2 X :=
    Nat.le_log_of_pow_le (by norm_num) (h2k.trans hmX)
  have hp2k : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega : 1 ≤ p) hk2
  have hpsqrt : p ≤ Nat.sqrt X := by
    refine Nat.le_sqrt.mpr ?_
    simpa [Nat.pow_two] using hp2k.trans hmX
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩,
    Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (by omega), rfl⟩⟩

/-- **Prime-power sparsity**: at most `(log₂ X + 1)·(√X + 1)` higher powers below `X`. -/
theorem card_biUnion_powers_le (X : ℕ) :
    ((Finset.Icc 2 (Nat.log 2 X)).biUnion
      (fun k => (Finset.range (Nat.sqrt X + 1)).image (fun p => p ^ k))).card
      ≤ (Nat.log 2 X + 1) * (Nat.sqrt X + 1) := by
  classical
  set K := Nat.log 2 X with hK
  set S := (Finset.Icc 2 K).biUnion
    (fun k => (Finset.range (Nat.sqrt X + 1)).image (fun p => p ^ k)) with hS
  calc S.card
      ≤ ∑ k ∈ Finset.Icc 2 K,
          ((Finset.range (Nat.sqrt X + 1)).image (fun p => p ^ k)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.Icc 2 K, (Nat.sqrt X + 1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc ((Finset.range (Nat.sqrt X + 1)).image (fun p => p ^ k)).card
            ≤ (Finset.range (Nat.sqrt X + 1)).card := Finset.card_image_le
          _ = Nat.sqrt X + 1 := Finset.card_range _
    _ = (Finset.Icc 2 K).card * (Nat.sqrt X + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (K + 1) * (Nat.sqrt X + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsub : Finset.Icc 2 K ⊆ Finset.range (K + 1) := by
          intro x hx
          simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢
          omega
        calc (Finset.Icc 2 K).card ≤ (Finset.range (K + 1)).card := Finset.card_le_card hsub
          _ = K + 1 := Finset.card_range _

/-! ### Milestone 49: support size of `a · p^k` with `k ≥ 2`

The `τ₁^Top` cofactor `m/a` ranges over `(n^(3/4−δ), n/U]`; its **higher prime power** part
is `m/a = p^k` with `k ≥ 2`, and then `m = a·p^k` with `a ≤ B₁` and `p^k ≤ n/U = n^(15/16)`.
Here we bound how many such `m` there are. -/

/-- The finite cover of all products `a·p^k` with `a ≤ B` and `p^k ≤ X`. -/
def higherPowerProducts (B X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (Nat.log 2 X)).biUnion (fun k =>
    (Finset.range (B + 1)).biUnion (fun a =>
      (Finset.range (Nat.sqrt X + 1)).image (fun p => a * p ^ k)))

/-- **Membership**: `a·p^k` (with `a ≤ B`, `p` prime, `2 ≤ k`, `p^k ≤ X`) lies in the
finite `biUnion` of the `k`-th power images. -/
theorem higherPower_product_mem (B X m a p k : ℕ) (ha : a ≤ B) (hpp : Nat.Prime p)
    (hk2 : 2 ≤ k) (hpk : p ^ k ≤ X) (hm : m = a * p ^ k) :
    m ∈ higherPowerProducts B X := by
  classical
  unfold higherPowerProducts
  have hp2 : 2 ≤ p := hpp.two_le
  have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
  have hk_le : k ≤ Nat.log 2 X :=
    Nat.le_log_of_pow_le (by norm_num) (h2k.trans hpk)
  have hp2k : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega : 1 ≤ p) hk2
  have hpsqrt : p ≤ Nat.sqrt X := by
    refine Nat.le_sqrt.mpr ?_
    simpa [Nat.pow_two] using hp2k.trans hpk
  rw [hm]
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩,
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (by omega), rfl⟩⟩⟩

/-- **Support size.**  At most `(log₂X + 1)(B + 1)(√X + 1)` integers are of the form
`a·p^k` with `a ≤ B`, `p` prime, `2 ≤ k`, `p^k ≤ X`. -/
theorem card_higherPower_products_le (B X : ℕ) :
    (higherPowerProducts B X).card ≤ (Nat.log 2 X + 1) * (B + 1) * (Nat.sqrt X + 1) := by
  classical
  unfold higherPowerProducts
  set K := Nat.log 2 X with hK
  set S := (Finset.Icc 2 K).biUnion (fun k =>
      (Finset.range (B + 1)).biUnion (fun a =>
        (Finset.range (Nat.sqrt X + 1)).image (fun p => a * p ^ k))) with hS
  have hstep1 : S.card ≤ ∑ k ∈ Finset.Icc 2 K,
      ((Finset.range (B + 1)).biUnion (fun a =>
        (Finset.range (Nat.sqrt X + 1)).image (fun p => a * p ^ k))).card :=
    Finset.card_biUnion_le
  have hstep2 : ∀ k ∈ Finset.Icc 2 K,
      ((Finset.range (B + 1)).biUnion (fun a =>
        (Finset.range (Nat.sqrt X + 1)).image (fun p => a * p ^ k))).card
        ≤ ∑ _a ∈ Finset.range (B + 1), (Nat.sqrt X + 1) := by
    intro k _
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun a _ => ?_)
    calc ((Finset.range (Nat.sqrt X + 1)).image (fun p => a * p ^ k)).card
        ≤ (Finset.range (Nat.sqrt X + 1)).card := Finset.card_image_le
      _ = Nat.sqrt X + 1 := Finset.card_range _
  calc S.card
      ≤ ∑ k ∈ Finset.Icc 2 K,
          ((Finset.range (B + 1)).biUnion (fun a =>
            (Finset.range (Nat.sqrt X + 1)).image (fun p => a * p ^ k))).card := hstep1
    _ ≤ ∑ _k ∈ Finset.Icc 2 K, ∑ _a ∈ Finset.range (B + 1), (Nat.sqrt X + 1) :=
        Finset.sum_le_sum hstep2
    _ = (Finset.Icc 2 K).card * (B + 1) * (Nat.sqrt X + 1) := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring
    _ ≤ (K + 1) * (B + 1) * (Nat.sqrt X + 1) := by
        have hsub : Finset.Icc 2 K ⊆ Finset.range (K + 1) := by
          intro x hx
          simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢
          omega
        have hcard : (Finset.Icc 2 K).card ≤ K + 1 := by
          calc (Finset.Icc 2 K).card ≤ (Finset.range (K + 1)).card :=
                Finset.card_le_card hsub
            _ = K + 1 := Finset.card_range _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)

/-! ### Milestone 50: the `h33` (`b3-b3-parity`) reduction

The parity cell's one-sided floor `Re Jdeep ≥ −εn` can be reduced to the `L²` mass of the
**imaginary part** of a half-shifted polynomial.  Write `S = ∑ τ₃(m) e(mt)` and
`T = S · e(−(n/2)t)`; then `T² = S² e(−nt)` (the deep integrand), so

```text
Re(T²) = (Re T)² − (Im T)²  ≥  −(Im T)² ,
```

and since `(Im T)² = (‖T‖² − Re T²)/2`,

```text
∫₀¹ (Im T)²  =  ½ ( ∫₀¹‖S‖² − Re ∫₀¹ T² )  =  ½ ( ∑ τ₃(m)² − D₃ ) .
```

Everything below is Parseval plus the diagonal identity — no trigonometry. -/

/-- The `τ₃` polynomial as a complex coefficient sequence. -/
def tauThreeC (n : ℕ) : ℕ → ℂ := fun m => (tauThree n m : ℂ)

/-- General frequency expansion of `S²·e(−nt)`. -/
theorem plainPolynomial_sq_phase_expand_gen (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    plainPolynomial n c t ^ 2 * phase (-(n:ℝ)*t)
      = ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
          c m * c m' * phase (((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) : ℝ) * t) := by
  unfold plainPolynomial
  rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m' _ => ?_
  have hph : phase ((m:ℝ)*t) * phase ((m':ℝ)*t) * phase (-(n:ℝ)*t)
      = phase (((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) : ℝ) * t) := by
    rw [← phase_add, ← phase_add]
    congr 1
    push_cast
    ring
  calc (c m * phase ((m:ℝ)*t)) * (c m' * phase ((m':ℝ)*t)) * phase (-(n:ℝ)*t)
      = c m * c m' * (phase ((m:ℝ)*t) * phase ((m':ℝ)*t) * phase (-(n:ℝ)*t)) := by ring
    _ = _ := by rw [hph]

/-- The diagonal sum for a general coefficient sequence. -/
def diagonalSumOf (n : ℕ) (c : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
    if m + m' = n then c m * c m' else 0

/-- The full-circle Fourier coefficient equals the diagonal sum, for any coefficients. -/
theorem integral_sq_phase_eq_diagonalOf (n : ℕ) (c : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, plainPolynomial n c t ^ 2 * phase (-(n:ℝ)*t))
      = diagonalSumOf n c := by
  classical
  have hpt : ∀ t : ℝ, plainPolynomial n c t ^ 2 * phase (-(n:ℝ)*t)
      = ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
          c m * c m' * phase (((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) : ℝ) * t) :=
    fun t => plainPolynomial_sq_phase_expand_gen n c t
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro m _
    exact (by unfold phase; fun_prop : Continuous fun t : ℝ =>
      ∑ m' ∈ Finset.range (n + 1), c m * c m' *
        phase (((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) : ℝ) * t)).intervalIntegrable _ _
  unfold diagonalSumOf
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro m' _
    exact (by unfold phase; fun_prop : Continuous fun t : ℝ =>
      c m * c m' *
        phase (((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) : ℝ) * t)).intervalIntegrable _ _
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_phase_int]
  by_cases hmn : m + m' = n
  · have hk : ((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) = 0) := by
      have : (m:ℤ) + (m':ℤ) = (n:ℤ) := by exact_mod_cast hmn
      omega
    rw [if_pos hmn, if_pos hk, mul_one]
  · have hk : ((((m:ℤ) + (m':ℤ) - (n:ℤ) : ℤ)) ≠ 0) := by
      intro h0
      apply hmn
      have h2 : (m:ℤ) + (m':ℤ) = (n:ℤ) := by omega
      exact_mod_cast h2
    rw [if_neg hmn, if_neg hk, mul_zero]

/-- The half shift `e(−(n/2)t)`. -/
def halfShift (n : ℕ) (t : ℝ) : ℂ := phase (-((n:ℝ)/2) * t)

theorem norm_halfShift (n : ℕ) (t : ℝ) : ‖halfShift n t‖ = 1 := by
  unfold halfShift
  exact norm_phase _

theorem halfShift_sq (n : ℕ) (t : ℝ) : halfShift n t ^ 2 = phase (-(n:ℝ)*t) := by
  unfold halfShift
  rw [pow_two, ← phase_add]
  congr 1
  ring

/-- `T = S · e(−(n/2)t)` squares to the deep integrand. -/
theorem T_sq (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    (plainPolynomial n c t * halfShift n t) ^ 2
      = plainPolynomial n c t ^ 2 * phase (-(n:ℝ)*t) := by
  rw [mul_pow, halfShift_sq]

/-- Interval integrability of a real-valued indicator (`indicator_intervalIntegrable` is
`ℂ`-valued, which coerces and breaks the match). -/
theorem intervalIntegrable_indicator_real {f : ℝ → ℝ} {s : Set ℝ} (hf : Continuous f)
    (hs : MeasurableSet s) : IntervalIntegrable (s.indicator f) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hs

/-- `(Im z)² = (‖z‖² − Re z²)/2`. -/
theorem im_sq_eq (z : ℂ) : z.im ^ 2 = (‖z‖ ^ 2 - (z ^ 2).re) / 2 := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    try ring
  have h2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [pow_two, Complex.mul_re]
    try ring
  rw [h1, h2]
  ring

/-- **`∫₀¹ (Im T)² = ½(∑‖c‖² − ∫₀¹ Re T²)`.** -/
theorem integral_imT_sq_eq (n : ℕ) (c : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, ((plainPolynomial n c t * halfShift n t).im) ^ 2)
      = ((∑ m ∈ Finset.range (n + 1), ‖c m‖ ^ 2)
          - (∫ t in (0:ℝ)..1, (plainPolynomial n c t ^ 2 * phase (-(n:ℝ)*t)).re)) / 2 := by
  have hpt : ∀ t : ℝ, ((plainPolynomial n c t * halfShift n t).im) ^ 2
      = (‖plainPolynomial n c t * halfShift n t‖ ^ 2
          - ((plainPolynomial n c t * halfShift n t) ^ 2).re) / 2 :=
    fun t => im_sq_eq _
  simp_rw [hpt]
  have hnorm : ∀ t : ℝ, ‖plainPolynomial n c t * halfShift n t‖ ^ 2
      = ‖plainPolynomial n c t‖ ^ 2 := by
    intro t
    rw [norm_mul, norm_halfShift, mul_one]
  have hsq : ∀ t : ℝ, ((plainPolynomial n c t * halfShift n t) ^ 2).re
      = (plainPolynomial n c t ^ 2 * phase (-(n:ℝ)*t)).re := by
    intro t
    rw [T_sq]
  simp_rw [hnorm, hsq]
  have hcont1 : Continuous fun t : ℝ => ‖plainPolynomial n c t‖ ^ 2 :=
    (by unfold plainPolynomial phase; fun_prop : Continuous (plainPolynomial n c)).norm.pow 2
  have hcont2 : Continuous fun t : ℝ =>
      (plainPolynomial n c t ^ 2 * phase (-(n:ℝ)*t)).re :=
    Complex.continuous_re.comp
      (((by unfold plainPolynomial phase; fun_prop : Continuous (plainPolynomial n c)).pow 2).mul
        (by unfold phase; fun_prop))
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
    integral_plainPolynomial_norm_sq]

/-- **The `h33` reduction** (`b3-b3-parity`):

```text
−(∫_{Aᶜ} (Im T)²)  ≤  ∫_{Aᶜ} Re(S² e(−n·))  =  Re Jdeep .
```

The right-hand side is `Re Jdeep` (the `Re ∫ = ∫ Re` conversion is `MeasureTheory.integral_re`). -/
theorem re_deepIntegral3_ge_neg_im_sq (n : ℕ) :
    -(∫ t in (0:ℝ)..1, (wideSet n)ᶜ.indicator
        (fun x => ((plainPolynomial n (tauThreeC n) x * halfShift n x).im) ^ 2) t)
      ≤ ∫ t in (0:ℝ)..1, (wideSet n)ᶜ.indicator
          (fun x => (plainPolynomial n (tauThreeC n) x ^ 2 * phase (-(n:ℝ)*x)).re) t := by
  have hS : Continuous fun x : ℝ => plainPolynomial n (tauThreeC n) x := by
    unfold plainPolynomial phase; fun_prop
  have hT : Continuous fun x : ℝ => plainPolynomial n (tauThreeC n) x * halfShift n x :=
    hS.mul (by unfold halfShift phase; fun_prop)
  have hbase : Continuous fun x : ℝ =>
      plainPolynomial n (tauThreeC n) x ^ 2 * phase (-(n:ℝ)*x) :=
    (hS.pow 2).mul (by unfold phase; fun_prop)
  have him : Continuous fun x : ℝ => ((plainPolynomial n (tauThreeC n) x * halfShift n x).im) ^ 2 :=
    Complex.continuous_im.comp hT |>.pow 2
  have hre : Continuous fun x : ℝ =>
      (plainPolynomial n (tauThreeC n) x ^ 2 * phase (-(n:ℝ)*x)).re :=
    Complex.continuous_re.comp hbase
  have hmeas : MeasurableSet (wideSet n)ᶜ :=
    (wide_measurable n (cutoffB n) (cutoffH n)).compl
  have hg : IntervalIntegrable
      (fun x => (wideSet n)ᶜ.indicator
        (fun y => ((plainPolynomial n (tauThreeC n) y * halfShift n y).im) ^ 2) x)
      volume 0 1 := intervalIntegrable_indicator_real him hmeas
  have hh : IntervalIntegrable
      (fun x => (wideSet n)ᶜ.indicator
        (fun y => (plainPolynomial n (tauThreeC n) y ^ 2 * phase (-(n:ℝ)*y)).re) x)
      volume 0 1 := intervalIntegrable_indicator_real hre hmeas
  have hpt : ∀ x : ℝ,
      -((wideSet n)ᶜ.indicator
          (fun y => ((plainPolynomial n (tauThreeC n) y * halfShift n y).im) ^ 2) x)
        ≤ (wideSet n)ᶜ.indicator
            (fun y => (plainPolynomial n (tauThreeC n) y ^ 2 * phase (-(n:ℝ)*y)).re) x := by
    intro x
    by_cases hx : x ∈ (wideSet n)ᶜ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hsq := T_sq n (tauThreeC n) x
      have h2 : (plainPolynomial n (tauThreeC n) x ^ 2 * phase (-(n:ℝ)*x)).re
          = (plainPolynomial n (tauThreeC n) x * halfShift n x).re ^ 2
            - ((plainPolynomial n (tauThreeC n) x * halfShift n x).im) ^ 2 := by
        rw [← hsq]
        simp only [pow_two, Complex.mul_re]
        try ring
      rw [h2]
      nlinarith [sq_nonneg (plainPolynomial n (tauThreeC n) x * halfShift n x).re]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  have hnn : 0 ≤ ∫ t in (0:ℝ)..1,
      ((wideSet n)ᶜ.indicator
          (fun y => (plainPolynomial n (tauThreeC n) y ^ 2 * phase (-(n:ℝ)*y)).re) t
        + (wideSet n)ᶜ.indicator
            (fun y => ((plainPolynomial n (tauThreeC n) y * halfShift n y).im) ^ 2) t) := by
    refine intervalIntegral.integral_nonneg (by norm_num) ?_
    intro x _
    have := hpt x
    linarith
  rw [intervalIntegral.integral_add hh hg] at hnn
  linarith

/-- The imaginary part of `phase θ`. -/
theorem im_phase (θ : ℝ) : (phase θ).im = Real.sin (2 * Real.pi * θ) := by
  unfold phase
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
  ring

/-- `Im T` as a plain sine sum over `m ∈ [0, n]`. -/
theorem imT_eq_sin_sum (n : ℕ) (c : ℕ → ℂ) (hc : ∀ m, (c m).im = 0) (t : ℝ) :
    (plainPolynomial n c t * halfShift n t).im
      = ∑ m ∈ Finset.range (n + 1),
          (c m).re * Real.sin (2 * Real.pi * ((m:ℝ) - (n:ℝ)/2) * t) := by
  rw [plainPolynomial, Finset.sum_mul, Complex.im_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hph : phase ((m:ℝ)*t) * halfShift n t = phase (((m:ℝ) - (n:ℝ)/2) * t) := by
    unfold halfShift
    rw [← phase_add]
    congr 1
    ring
  rw [mul_assoc, hph, Complex.mul_im, hc m, zero_mul, add_zero, im_phase]
  congr 2
  ring

/-- `∫₀¹ (f t).re dt = (∫₀¹ f t dt).re` for continuous `f`. -/
theorem intervalIntegral_re_eq (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, (f t).re) = (∫ t in (0:ℝ)..1, f t).re := by
  have hint : IntegrableOn f (Set.Ioc (0:ℝ) 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hf.intervalIntegrable _ _
  have hbridge : (∫ x, (f x).re ∂(volume.restrict (Set.Ioc (0:ℝ) 1)))
      = ∫ x, RCLike.re (f x) ∂(volume.restrict (Set.Ioc (0:ℝ) 1)) := rfl
  rw [intervalIntegral.integral_of_le zero_le_one, hbridge, integral_re hint,
    intervalIntegral.integral_of_le zero_le_one]
  try rfl

/-- **`∫₀¹ (Im T)² = ½(∑ c(m)² − D)`** for real coefficients. -/
theorem integral_imT_sq_eq_diagonal (n : ℕ) (c : ℕ → ℂ) (hc : ∀ m, (c m).im = 0) :
    (∫ t in (0:ℝ)..1, ((plainPolynomial n c t * halfShift n t).im) ^ 2)
      = ((∑ m ∈ Finset.range (n + 1), (c m).re ^ 2) - (diagonalSumOf n c).re) / 2 := by
  rw [integral_imT_sq_eq]
  have hsum : (∑ m ∈ Finset.range (n + 1), ‖c m‖ ^ 2)
      = ∑ m ∈ Finset.range (n + 1), (c m).re ^ 2 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hc m]
    try ring
  have hbase : Continuous fun t : ℝ => plainPolynomial n c t ^ 2 * phase (-(n:ℝ)*t) :=
    ((by unfold plainPolynomial phase; fun_prop : Continuous (plainPolynomial n c)).pow 2).mul
      (by unfold phase; fun_prop)
  have hI : (∫ t in (0:ℝ)..1, (plainPolynomial n c t ^ 2 * phase (-(n:ℝ)*t)).re)
      = (diagonalSumOf n c).re := by
    rw [intervalIntegral_re_eq _ hbase, integral_sq_phase_eq_diagonalOf]
  rw [hsum, hI]

/-- **The doubling identity.**  Reflecting `m ↦ n − m` gives
`∑ c(m).re·sin(2π(m−n/2)t) = −∑ c(n−m).re·sin(2π(m−n/2)t)`, hence

```text
2·Im T = ∑_{m ≤ n} ((c m).re − (c (n−m)).re) · sin(2π (m − n/2) t) .
```

For even `n` the summand is symmetric about `m = n/2`, so this is `2` times the sum over
`k = 1..n/2` of the antisymmetric differences `(c(n/2+k) − c(n/2−k))`. -/
theorem imT_two_mul_eq (n : ℕ) (c : ℕ → ℂ) (hc : ∀ m, (c m).im = 0) (t : ℝ) :
    2 * (plainPolynomial n c t * halfShift n t).im
      = ∑ m ∈ Finset.range (n + 1),
          ((c m).re - (c (n - m)).re) * Real.sin (2 * Real.pi * ((m:ℝ) - (n:ℝ)/2) * t) := by
  rw [imT_eq_sin_sum n c hc t]
  have hstep : (∑ m ∈ Finset.range (n+1),
        (c m).re * Real.sin (2*Real.pi*((m:ℝ) - (n:ℝ)/2)*t))
      = -∑ m ∈ Finset.range (n+1),
        (c (n-m)).re * Real.sin (2*Real.pi*((m:ℝ) - (n:ℝ)/2)*t) := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hidx : n + 1 - 1 - m = n - m := by omega
    rw [hidx]
    have hcast : ((n - m : ℕ) : ℝ) = (n:ℝ) - (m:ℝ) := by
      rw [Nat.cast_sub hmn]
    rw [hcast]
    have harg : (n:ℝ) - (m:ℝ) - (n:ℝ)/2 = -((m:ℝ) - (n:ℝ)/2) := by ring
    rw [harg]
    have hsin : Real.sin (2*Real.pi*(-((m:ℝ) - (n:ℝ)/2))*t)
        = -Real.sin (2*Real.pi*((m:ℝ) - (n:ℝ)/2)*t) := by
      have harg2 : 2*Real.pi*(-((m:ℝ) - (n:ℝ)/2))*t
          = -(2*Real.pi*((m:ℝ) - (n:ℝ)/2)*t) := by ring
      rw [harg2, Real.sin_neg]
    rw [hsin]
    ring
  have h2 : 2 * (∑ m ∈ Finset.range (n+1),
        (c m).re * Real.sin (2*Real.pi*((m:ℝ) - (n:ℝ)/2)*t))
      = (∑ m ∈ Finset.range (n+1), (c m).re * Real.sin (2*Real.pi*((m:ℝ) - (n:ℝ)/2)*t))
        - ∑ m ∈ Finset.range (n+1),
            (c (n-m)).re * Real.sin (2*Real.pi*((m:ℝ) - (n:ℝ)/2)*t) := by
    linarith [hstep]
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-! ### Milestone 51: the actual `τ₁^Top` prime/proper-power split

M49 counted the possible products `a · p^k`, but did not yet attach that count to a
coefficient sequence.  The following definitions split the surviving high-cofactor part
into a genuine prime-cofactor part and a proper-prime-power correction.  Every nonzero
correction coefficient lies in the M49 cover.  Taking the cruder cover parameter `X = n`
is already enough for an `o(n)` application: its cardinality is `O(n^(3/4) log n)`. -/

/-- The high-cofactor part of `τ₁`, keeping only prime cofactors. -/
def lowBandCoefficientTopPrime (n V : ℕ) : ℕ → ℝ :=
  fun m => ∑ a ∈ (Nat.divisors m).filter
      (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ V < m / a),
    lowMoebiusWeight (cutoffU n) a *
      if (m / a).Prime then Real.log ((m / a : ℕ) : ℝ) else 0

/-- The high-cofactor part of `τ₁`, keeping only proper prime powers. -/
def lowBandCoefficientTopProper (n V : ℕ) : ℕ → ℝ :=
  fun m => ∑ a ∈ (Nat.divisors m).filter
      (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ V < m / a),
    lowMoebiusWeight (cutoffU n) a *
      if (m / a).Prime then 0 else ArithmeticFunction.vonMangoldt (m / a)

/-- **Exact split**: after peeling, `τ₁^Top` is a prime-cofactor term plus a
proper-prime-power correction. -/
theorem lowBandCoefficientTop_eq_prime_add_proper (n V m : ℕ) :
    lowBandCoefficientTop n V m = lowBandCoefficientTopPrime n V m +
      lowBandCoefficientTopProper n V m := by
  classical
  unfold lowBandCoefficientTop lowBandCoefficientTopPrime lowBandCoefficientTopProper
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : (m / a).Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [hp]

/-- Pointwise bound for the proper-prime-power correction. -/
theorem lowBandCoefficientTopProper_abs_le (n V m : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) :
    ‖(lowBandCoefficientTopProper n V m : ℂ)‖ ≤ T * Real.log m := by
  classical
  unfold lowBandCoefficientTopProper
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc |∑ a ∈ (Nat.divisors m).filter
        (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ V < m / a),
        lowMoebiusWeight (cutoffU n) a *
          if (m / a).Prime then 0 else ArithmeticFunction.vonMangoldt (m / a)|
      ≤ ∑ a ∈ (Nat.divisors m).filter
        (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ V < m / a),
        |lowMoebiusWeight (cutoffU n) a *
          if (m / a).Prime then 0 else ArithmeticFunction.vonMangoldt (m / a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ (Nat.divisors m).filter
        (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ V < m / a),
        T * ArithmeticFunction.vonMangoldt (m / a) := by
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨_, hUa, haB, _, _⟩ := Finset.mem_filter.mp ha
        rw [abs_mul]
        have hw : |(if (m / a).Prime then 0 else ArithmeticFunction.vonMangoldt (m / a))|
            ≤ ArithmeticFunction.vonMangoldt (m / a) := by
          by_cases hp : (m / a).Prime
          · simp [hp, ArithmeticFunction.vonMangoldt_nonneg]
          · simp [hp, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul (hc a hUa haB) hw (abs_nonneg _) hT
    _ ≤ ∑ a ∈ Nat.divisors m, T * ArithmeticFunction.vonMangoldt (m / a) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro a _ _
        exact mul_nonneg hT ArithmeticFunction.vonMangoldt_nonneg
    _ = T * Real.log m := by rw [← Finset.mul_sum, sum_vonMangoldt_div_divisors]

/-- **Support of the correction.**  A nonzero coefficient supplies a divisor `a ≤ B₁`
and a proper prime power `m/a = p^k`.  The bound `p^k ≤ n` suffices here. -/
theorem lowBandCoefficientTopProper_mem_cover (n V m : ℕ) (hmn : m ≤ n)
    (hm : lowBandCoefficientTopProper n V m ≠ 0) :
    m ∈ higherPowerProducts (lowCut n) n := by
  classical
  unfold lowBandCoefficientTopProper at hm
  obtain ⟨a, ha, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨had, hUa, haB, hcofU, hcofV⟩ := Finset.mem_filter.mp ha
  have hweight : (if (m / a).Prime then 0 else ArithmeticFunction.vonMangoldt (m / a)) ≠ 0 := by
    intro hw
    apply hterm
    rw [hw, mul_zero]
  have hlambda : ArithmeticFunction.vonMangoldt (m / a) ≠ 0 := by
    intro hzero
    simp [hzero] at hweight
  have hnotprime : ¬(m / a).Prime := by
    intro hp
    simp [hp] at hweight
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff (m / a)).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hlambda)
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst k
    apply hnotprime
    have hpa : p = m / a := by simpa only [pow_one] using hpk
    rw [← hpa]
    exact hp
  apply higherPower_product_mem (lowCut n) n m a p k haB hp hk2
  · calc p ^ k = m / a := hpk
      _ ≤ m := Nat.div_le_self _ _
      _ ≤ n := hmn
  · calc m = a * (m / a) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors had)).symm
      _ = a * p ^ k := by rw [hpk]

/-- **Finite `L²` estimate for the proper-prime-power correction.**  The sum localises to
the M49 product cover; every coefficient is at most `T log n`. -/
theorem sum_topProper_norm_sq_le (n V : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) :
    (∑ m ∈ Finset.range (n + 1), ‖(lowBandCoefficientTopProper n V m : ℂ)‖ ^ 2) ≤
      T ^ 2 * (Real.log n) ^ 2 * ((higherPowerProducts (lowCut n) n).card : ℝ) := by
  classical
  let cover := higherPowerProducts (lowCut n) n
  let kept := (Finset.range (n + 1)).filter (fun m => m ∈ cover)
  let C := T ^ 2 * (Real.log n) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrestrict :
      (∑ m ∈ Finset.range (n + 1), ‖(lowBandCoefficientTopProper n V m : ℂ)‖ ^ 2) =
        ∑ m ∈ kept, ‖(lowBandCoefficientTopProper n V m : ℂ)‖ ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hmrange hnot
    have hmzero : lowBandCoefficientTopProper n V m = 0 := by
      by_contra hmne
      apply hnot
      apply Finset.mem_filter.mpr
      refine ⟨hmrange, ?_⟩
      exact lowBandCoefficientTopProper_mem_cover n V m
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmrange)) hmne
    simp [hmzero]
  have hpoint : ∀ m ∈ kept, ‖(lowBandCoefficientTopProper n V m : ℂ)‖ ^ 2 ≤ C := by
    intro m hm
    have hmrange := (Finset.mem_filter.mp hm).1
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmrange)
    have hlog : (Real.log (m:ℝ)) ^ 2 ≤ (Real.log (n:ℝ)) ^ 2 := by
      rcases Nat.eq_zero_or_pos m with hzero | hpos
      · subst m
        simpa using sq_nonneg (Real.log (n:ℝ))
      · have h1 : Real.log (m:ℝ) ≤ Real.log (n:ℝ) :=
          Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hmn)
        have h2 : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
        nlinarith
    have habs := lowBandCoefficientTopProper_abs_le n V m hT hc
    calc ‖(lowBandCoefficientTopProper n V m : ℂ)‖ ^ 2
        ≤ (T * Real.log (m:ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) habs 2
      _ = T ^ 2 * (Real.log (m:ℝ)) ^ 2 := by ring
      _ ≤ C := by dsimp [C]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
  rw [hrestrict]
  calc (∑ m ∈ kept, ‖(lowBandCoefficientTopProper n V m : ℂ)‖ ^ 2)
      ≤ ∑ _m ∈ kept, C := Finset.sum_le_sum hpoint
    _ = (kept.card : ℝ) * C := by simp
    _ ≤ (cover.card : ℝ) * C := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast Finset.card_le_card (show kept ⊆ cover from fun _ hm =>
        (Finset.mem_filter.mp hm).2)
    _ = T ^ 2 * (Real.log n) ^ 2 * (cover.card : ℝ) := by dsimp [C]; ring

/-- **The correction's `L²` mass with the divisor bound plugged in.** -/
theorem integral_topProper_norm_sq_le_divisor_bound (n V : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (∫ t in (0:ℝ)..1,
        ‖plainPolynomial n (fun m => (lowBandCoefficientTopProper n V m : ℂ)) t‖ ^ 2) ≤
      (max (N:ℝ) ((lowCut n : ℝ) ^ ε)) ^ 2 * (Real.log n) ^ 2 *
        ((higherPowerProducts (lowCut n) n).card : ℝ) := by
  obtain ⟨N, hN⟩ := card_divisors_le_rpow_eventually_pow ε hε
  refine ⟨N, ?_⟩
  let T := max (N:ℝ) ((lowCut n : ℝ) ^ ε)
  have hT : 0 ≤ T := le_trans (Nat.cast_nonneg N) (le_max_left _ _)
  have hcoef : ∀ a, cutoffU n < a → a ≤ lowCut n →
      |lowMoebiusWeight (cutoffU n) a| ≤ T := by
    intro a _ haB
    have h1 : |lowMoebiusWeight (cutoffU n) a| ≤ (a.divisors.card : ℝ) :=
      abs_lowMoebiusWeight_le (cutoffU n) a
    by_cases ha : N ≤ a
    · have h2 : (a.divisors.card : ℝ) ≤ (a : ℝ) ^ ε := hN a ha
      have h3 : (a : ℝ) ^ ε ≤ (lowCut n : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast haB) hε.le
      exact h1.trans (h2.trans (h3.trans (le_max_right _ _)))
    · have h2 : (a.divisors.card : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast Nat.card_divisors_le_self a
      have h3 : (a : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : a ≤ N)
      exact h1.trans (h2.trans (h3.trans (le_max_left _ _)))
  have hsum := sum_topProper_norm_sq_le (n := n) (V := V) (T := T) hT hcoef
  rw [integral_plainPolynomial_norm_sq]
  exact hsum

/-- **Explicit support-count form.**  Once `N ≤ (B₁ n)^ε`, the right-hand side has scale
`n^(3/4 + ε/2) (log n)^3`, hence is `o(n)` for `ε < 1/2`. -/
theorem integral_topProper_norm_sq_le_divisor_explicit (n V : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (∫ t in (0:ℝ)..1,
        ‖plainPolynomial n (fun m => (lowBandCoefficientTopProper n V m : ℂ)) t‖ ^ 2) ≤
      (max (N:ℝ) ((lowCut n : ℝ) ^ ε)) ^ 2 * (Real.log n) ^ 2 *
        (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ) := by
  obtain ⟨N, hbound⟩ := integral_topProper_norm_sq_le_divisor_bound n V hε
  refine ⟨N, hbound.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast card_higherPower_products_le (lowCut n) n

/-! ### Milestone 52: the prime-cofactor part as dilated prime sums

The remaining coefficient is now expanded without changing `V`.  Each small divisor
`a` contributes the prime logarithm sum on `V < p ≤ n/a`, dilated by `a`.  This is the
exact object to which any subsequent Type-I or fixed-target argument must apply. -/

/-- **Dilated-prime expansion of `τ₁^TopPrime`.** -/
theorem plainPolynomial_topPrime (n V : ℕ) (hUV : cutoffU n ≤ V) (t : ℝ) :
    plainPolynomial n (fun m => (lowBandCoefficientTopPrime n V m : ℂ)) t =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * primeWave a V (n / a) t := by
  classical
  let A : ℕ → Finset ℕ := fun m => (Nat.divisors m).filter
    (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ V < m / a)
  let R : ℕ → Finset ℕ := fun a => Finset.Icc (V + 1) (n / a)
  let w : ℕ → ℝ := fun r => if r.Prime then Real.log r else 0
  let fL : ℕ → ℕ → ℂ := fun m a =>
    (lowMoebiusWeight (cutoffU n) a : ℂ) * (w (m / a) : ℂ) * phase ((m:ℝ) * t)
  let fR : ℕ → ℕ → ℂ := fun a r =>
    (lowMoebiusWeight (cutoffU n) a : ℂ) * (w r : ℂ) * phase (((a*r:ℕ):ℝ) * t)
  have hsL0 : plainPolynomial n (fun m => (lowBandCoefficientTopPrime n V m : ℂ)) t =
      ∑ m ∈ Finset.range (n+1), ∑ a ∈ A m, fL m a := by
    dsimp only [plainPolynomial, lowBandCoefficientTopPrime, A, fL]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun a _ => ?_
    rw [Complex.ofReal_mul]
  have hsR0 : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * primeWave a V (n / a) t) =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), ∑ r ∈ R a, fR a r := by
    dsimp only [R, fR]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold primeWave
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hp : r.Prime <;> simp [w, hp, mul_assoc]
  have hsL : (∑ m ∈ Finset.range (n+1), ∑ a ∈ A m, fL m a) =
      ∑ x ∈ (Finset.range (n+1)).sigma A, fL x.1 x.2 := by
    rw [Finset.sum_sigma']
  have hsR : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), ∑ r ∈ R a, fR a r) =
      ∑ y ∈ (Finset.Icc (cutoffU n + 1) (lowCut n)).sigma R, fR y.1 y.2 := by
    rw [Finset.sum_sigma']
  have key : (∑ x ∈ (Finset.range (n+1)).sigma A, fL x.1 x.2) =
      ∑ y ∈ (Finset.Icc (cutoffU n + 1) (lowCut n)).sigma R, fR y.1 y.2 := by
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 / p.2⟩)
      (fun q _ => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨m, a⟩ := p
      dsimp only at *
      obtain ⟨hmrange, hmA⟩ := Finset.mem_sigma.mp hp
      obtain ⟨had, hUa, haB, hUcof, hVcof⟩ := Finset.mem_filter.mp hmA
      dsimp only at *
      have haI : a ∈ Finset.Icc (cutoffU n + 1) (lowCut n) :=
        Finset.mem_Icc.mpr ⟨by omega, haB⟩
      have hrI : m / a ∈ Finset.Icc (V + 1) (n / a) := by
        apply Finset.mem_Icc.mpr
        exact ⟨by omega,
          Nat.div_le_div_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmrange))⟩
      exact Finset.mem_sigma.mpr ⟨haI, hrI⟩
    · intro q hq
      obtain ⟨a, r⟩ := q
      dsimp only at *
      obtain ⟨haIcc, hrR⟩ := Finset.mem_sigma.mp hq
      obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp haIcc
      obtain ⟨hrV, hrN⟩ := Finset.mem_Icc.mp hrR
      dsimp only at *
      have ha0 : 0 < a := by omega
      have hr0 : 0 < r := by omega
      have hmul : a * r ≤ n := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le ha0).mp hrN
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hmul), ?_⟩
      apply Finset.mem_filter.mpr
      have hm0 : a * r ≠ 0 := (Nat.mul_pos ha0 hr0).ne'
      refine ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right a r, hm0⟩, ?_⟩
      dsimp only [A]
      have hdiv : (a * r) / a = r := by
        rw [Nat.mul_comm a r, Nat.mul_div_left r ha0]
      change cutoffU n < a ∧ a ≤ lowCut n ∧
        cutoffU n < (a * r) / a ∧ V < (a * r) / a
      rw [hdiv]
      exact ⟨by omega, haB, by omega, by omega⟩
    · intro p hp
      obtain ⟨m, a⟩ := p
      dsimp only at *
      obtain ⟨_, hmA⟩ := Finset.mem_sigma.mp hp
      dsimp only at *
      have had := (Nat.mem_divisors.mp (Finset.mem_filter.mp hmA).1).1
      simp only [Sigma.mk.injEq, heq_eq_eq]
      exact ⟨Nat.mul_div_cancel' had, trivial⟩
    · intro q hq
      obtain ⟨a, r⟩ := q
      dsimp only at *
      obtain ⟨haIcc, _⟩ := Finset.mem_sigma.mp hq
      dsimp only at *
      have ha0 : 0 < a := by
        have haU := (Finset.mem_Icc.mp haIcc).1
        omega
      simp only [Sigma.mk.injEq, heq_eq_eq]
      refine ⟨trivial, ?_⟩
      rw [Nat.mul_comm a r, Nat.mul_div_left r ha0]
    · intro p hp
      obtain ⟨m, a⟩ := p
      dsimp only at *
      obtain ⟨_, hmA⟩ := Finset.mem_sigma.mp hp
      dsimp only at *
      have had := (Nat.mem_divisors.mp (Finset.mem_filter.mp hmA).1).1
      dsimp only [fL, fR]
      rw [Nat.mul_div_cancel' had]
  rw [hsL0, hsR0, hsL, key, ← hsR]

/-- **Type-I normal form**: every atom is a difference of two dilated prime sums. -/
theorem plainPolynomial_topPrime_dilated (n V : ℕ) (hUV : cutoffU n ≤ V)
    (hV : ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), V ≤ n / a) (t : ℝ) :
    plainPolynomial n (fun m => (lowBandCoefficientTopPrime n V m : ℂ)) t =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) *
          (primeSum (n / a) ((a:ℝ) * t) - primeSum V ((a:ℝ) * t)) := by
  rw [plainPolynomial_topPrime n V hUV]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [primeWave_eq_dilated a V (n / a) t (hV a ha)]

/-! ### Milestone 61: the two-input major-arc bridge

The analytic input is kept parametric.  A model is not required to have any particular
form here; the small-modulus computation can later instantiate it with dilated Dirichlet
kernels.  Both error sums remain signed, in particular no absolute value is taken over
the arc denominators. -/

/-- `o(n)` along sufficiently large even targets. -/
def EvenSmall (f : ℕ → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖f n‖ ≤ e * (n : ℝ)

/-- A sum over shifted arcs for an arbitrary local integrand. -/
def shiftedArcSum (n : ℕ) (F : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 (cutoffB n),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      phase (-(n:ℝ)*((a:ℝ)/(q:ℝ))) *
        ∫ β in (-((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ))))..((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ))),
          F q a β * phase (-(n:ℝ)*β)

/-- The actual shifted wide-arc sum in M33. -/
def actualShiftedArcSum (n : ℕ) : ℂ :=
  shiftedArcSum n (fun q a β =>
    plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2)

/-- The shifted-arc sum obtained by replacing `S` with a local model. -/
def modeledShiftedArcSum (n : ℕ) (model : ℕ → ℕ → ℕ → ℝ → ℂ) : ℂ :=
  shiftedArcSum n (fun q a β => model n q a β ^ 2)

/-- First analytic input: replacement of the actual arcs by their model is `o(n)`.
The subtraction is inside the `EvenSmall` predicate, so the denominator sum stays signed. -/
def MajorArcDiscrepancy (model : ℕ → ℕ → ℕ → ℝ → ℂ) : Prop :=
  EvenSmall (fun n => actualShiftedArcSum n - modeledShiftedArcSum n model)

/-- Second analytic input: the modeled wide arcs recover the full-circle diagonal. -/
def ModelMainTerm (model : ℕ → ℕ → ℕ → ℝ → ℂ) : Prop :=
  EvenSmall (fun n => diagonalSum n - modeledShiftedArcSum n model)

/-- The existing exact arc decomposition, packaged as an eventual identity. -/
def HasShiftedArcDecomposition : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    deepIntegral n = diagonalSum n - actualShiftedArcSum n

/-- M33's shifted arc decomposition in the new notation. -/
theorem deepIntegral_eq_diagonal_sub_actualShiftedArcSum (n : ℕ)
    (hn : 512 * (cutoffB n)^2 * logSq n < n) (hQ : 1 ≤ cutoffB n)
    (hρ0 : 0 ≤ (cutoffH n : ℝ)/(n:ℝ))
    (hρ1 : (cutoffH n : ℝ)/(n:ℝ) < 1)
    (hint : ∀ q ∈ Finset.Icc 2 (cutoffB n),
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
        0 < (a:ℝ)/(q:ℝ) - (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) ∧
          (a:ℝ)/(q:ℝ) + (cutoffH n:ℝ)/((q:ℝ)*(n:ℝ)) < 1) :
    deepIntegral n = diagonalSum n - actualShiftedArcSum n := by
  exact deepIntegral_eq_diagonal_sub_shifted_arc_sum n hn hQ hρ0 hρ1 hint

/-- Pointwise algebra: the deep integral is the main-term error minus the arc-model error. -/
theorem deepIntegral_eq_main_error_sub_arc_error (n : ℕ)
    (model : ℕ → ℕ → ℕ → ℝ → ℂ)
    (hdecomp : deepIntegral n = diagonalSum n - actualShiftedArcSum n) :
    deepIntegral n = (diagonalSum n - modeledShiftedArcSum n model) -
      (actualShiftedArcSum n - modeledShiftedArcSum n model) := by
  rw [hdecomp]
  ring

/-- **Two-input bridge.**  Signed major-arc discrepancy plus signed model-main-term
accuracy imply the b1-b1 estimate in the port's normal form. -/
theorem evenSmall_deepIntegral_of_majorArc_model
    (model : ℕ → ℕ → ℕ → ℝ → ℂ)
    (hdecomp : HasShiftedArcDecomposition)
    (herr : MajorArcDiscrepancy model) (hmain : ModelMainTerm model) :
    EvenSmall deepIntegral := by
  intro e he
  obtain ⟨N₁, h₁⟩ := herr (e/2) (half_pos he)
  obtain ⟨N₂, h₂⟩ := hmain (e/2) (half_pos he)
  obtain ⟨N₀, h₀⟩ := Filter.eventually_atTop.mp hdecomp
  refine ⟨max N₀ (max N₁ N₂), fun n hn heven => ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left ..).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  rw [deepIntegral_eq_main_error_sub_arc_error n model (h₀ n hn₀)]
  calc
    _ ≤ ‖diagonalSum n - modeledShiftedArcSum n model‖ +
        ‖actualShiftedArcSum n - modeledShiftedArcSum n model‖ := norm_sub_le ..
    _ ≤ (e/2) * (n : ℝ) + (e/2) * (n : ℝ) :=
      add_le_add (h₂ n hn₂ heven) (h₁ n hn₁ heven)
    _ = e * (n : ℝ) := by ring

/-! ### Milestone 62: the concrete dilated prime model -/

/-- Reduced modulus after dilating an arc by `a`. -/
def dilatedModulus (q a : ℕ) : ℕ := q / Nat.gcd a q

/-- Numerator of the dilated center before reduction modulo the new modulus. -/
def dilatedNumerator (q a h : ℕ) : ℕ := (a / Nat.gcd a q) * h

/-- Local mean of the prime sum at the reduced dilated center. -/
def dilatedLocalMean (q a h : ℕ) : ℂ :=
  GoldbachMajorArc.unitMean (dilatedModulus q a) (dilatedNumerator q a h)

/-- The candidate major-arc model obtained by applying the prime model to every atom. -/
def dilatedPrimeModel (n q h : ℕ) (β : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (lowMoebiusWeight (cutoffU n) a : ℂ) *
      (dilatedLocalMean q a h *
          GoldbachMajorArc.kernel (n / a) ((a:ℝ) * β) -
        dilatedLocalMean q a h *
          GoldbachMajorArc.kernel (cutoffU n) ((a:ℝ) * β))

/-- The reduced modulus is positive and divides the original modulus. -/
theorem dilatedModulus_pos_dvd {q : ℕ} (hq : 0 < q) (a : ℕ) :
    0 < dilatedModulus q a ∧ dilatedModulus q a ∣ q := by
  have hg : 0 < Nat.gcd a q := Nat.gcd_pos_of_pos_right a hq
  exact ⟨Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right a q)) hg,
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a q)⟩

/-- The reduced dilated numerator is coprime to its modulus when the arc numerator was coprime. -/
theorem coprime_dilatedNumerator {q h : ℕ} (hq : 0 < q) (hh : h.Coprime q) (a : ℕ) :
    (dilatedNumerator q a h).Coprime (dilatedModulus q a) := by
  have hg : 0 < Nat.gcd a q := Nat.gcd_pos_of_pos_right a hq
  have ha : (a / Nat.gcd a q).Coprime (dilatedModulus q a) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hr : h.Coprime (dilatedModulus q a) :=
    hh.of_dvd_right (dilatedModulus_pos_dvd hq a).2
  exact ha.mul_left hr

/-- Exact center identity: dilation and reduction commute with the local archimedean shift. -/
theorem dilated_center (q a h : ℕ) (ha : 0 < a) (hq : 0 < q) (β : ℝ) :
    (a:ℝ) * ((h:ℝ)/(q:ℝ) + β) =
      ((dilatedNumerator q a h : ℕ) : ℝ) / (dilatedModulus q a : ℝ) + (a:ℝ) * β := by
  have hg : 0 < Nat.gcd a q := Nat.gcd_pos_of_pos_right a hq
  have hgR : (Nat.gcd a q : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hga : ((a / Nat.gcd a q : ℕ) : ℝ) = (a:ℝ) / (Nat.gcd a q : ℝ) :=
    Nat.cast_div (Nat.gcd_dvd_left a q) hgR
  have hgq : ((q / Nat.gcd a q : ℕ) : ℝ) = (q:ℝ) / (Nat.gcd a q : ℝ) :=
    Nat.cast_div (Nat.gcd_dvd_right a q) hgR
  unfold dilatedNumerator dilatedModulus
  rw [Nat.cast_mul, hga, hgq, mul_add]
  congr 1
  field_simp

/-- The port's prime sum is definitionally the major-arc library's prime sum. -/
theorem primeSum_eq_goldbachMajorArc (N : ℕ) (θ : ℝ) :
    primeSum N θ = GoldbachMajorArc.primeSum N θ := by
  unfold primeSum GoldbachMajorArc.primeSum GoldbachMajorArc.primeWeight
  apply sum_congr rfl
  intro k _hk
  by_cases hk : k.Prime <;>
    simp [hk, phase, GoldbachMajorArc.phase]

/-- **Atom-level major-arc approximation.**  Abel summation applies after reducing the
dilated center; no Siegel–Walfisz hypothesis is needed for this exact interface. -/
theorem dilated_primeSum_model_error (N q a h : ℕ) (ha : 0 < a) (hq : 0 < q) (β : ℝ) :
    ‖primeSum N ((a:ℝ) * ((h:ℝ)/(q:ℝ) + β)) -
      dilatedLocalMean q a h * GoldbachMajorArc.kernel N ((a:ℝ) * β)‖ ≤
        GoldbachMajorArc.prefixError N
          (((dilatedNumerator q a h : ℕ) : ℝ) / (dilatedModulus q a : ℝ))
          (dilatedLocalMean q a h) *
          (1 + 2 * Real.pi * (N : ℝ) * |(a:ℝ) * β|) := by
  rw [dilated_center q a h ha hq β, primeSum_eq_goldbachMajorArc]
  exact GoldbachMajorArc.shifted_sum_error N _ _ _

/-- At the zero arc the local mean is exactly one. -/
theorem dilatedLocalMean_one (a h : ℕ) : dilatedLocalMean 1 a h = 1 := by
  unfold dilatedLocalMean dilatedModulus
  simp only [Nat.gcd_one_right, Nat.div_one]
  rw [GoldbachMajorArc.unitMean_eq_ram (by simp), GoldbachMajorArc.ram_one]
  simp

/-! ### Milestone 62: exact small/large-modulus discrepancy split -/

/-- Shifted arc sum restricted by a predicate on the denominator. -/
def shiftedArcSumFilter (n : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (F : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter p,
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      phase (-(n:ℝ)*((a:ℝ)/(q:ℝ))) *
        ∫ β in (-((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ))))..((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ))),
          F q a β * phase (-(n:ℝ)*β)

/-- The initial segment `q ≤ R` of a shifted arc sum. -/
def smallShiftedArcSum (n R : ℕ) (F : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  shiftedArcSumFilter n (fun q => q ≤ R) F

/-- The complementary segment `R < q` of a shifted arc sum. -/
def largeShiftedArcSum (n R : ℕ) (F : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  shiftedArcSumFilter n (fun q => R < q) F

/-- Exact partition of the signed arc sum at any cutoff. -/
theorem shiftedArcSum_eq_small_add_large (n R : ℕ) (F : ℕ → ℕ → ℝ → ℂ) :
    shiftedArcSum n F = smallShiftedArcSum n R F + largeShiftedArcSum n R F := by
  classical
  unfold shiftedArcSum smallShiftedArcSum largeShiftedArcSum shiftedArcSumFilter
  symm
  simpa only [not_le] using
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (cutoffB n)) (fun q => q ≤ R)
      (fun q => ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        phase (-(n:ℝ)*((a:ℝ)/(q:ℝ))) *
          ∫ β in (-((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ))))..((cutoffH n:ℝ)/((q:ℝ)*(n:ℝ))),
            F q a β * phase (-(n:ℝ)*β)))

/-- Actual and modeled initial arc segments. -/
def smallActualShiftedArcSum (n R : ℕ) : ℂ :=
  smallShiftedArcSum n R (fun q a β =>
    plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2)

def smallModeledShiftedArcSum (n R : ℕ) (model : ℕ → ℕ → ℕ → ℝ → ℂ) : ℂ :=
  smallShiftedArcSum n R (fun q a β => model n q a β ^ 2)

/-- Actual and modeled complementary arc segments. -/
def largeActualShiftedArcSum (n R : ℕ) : ℂ :=
  largeShiftedArcSum n R (fun q a β =>
    plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2)

def largeModeledShiftedArcSum (n R : ℕ) (model : ℕ → ℕ → ℕ → ℝ → ℂ) : ℂ :=
  largeShiftedArcSum n R (fun q a β => model n q a β ^ 2)

/-- Signed small-modulus replacement error, with a possibly moving cutoff. -/
def SmallMajorArcDiscrepancy (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R : ℕ → ℕ) : Prop :=
  EvenSmall (fun n => smallActualShiftedArcSum n (R n) -
    smallModeledShiftedArcSum n (R n) model)

/-- Signed large-modulus replacement error. -/
def LargeMajorArcDiscrepancy (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R : ℕ → ℕ) : Prop :=
  EvenSmall (fun n => largeActualShiftedArcSum n (R n) -
    largeModeledShiftedArcSum n (R n) model)

/-- The full discrepancy is exactly the sum of its small and large segments. -/
theorem actual_sub_modeled_eq_small_add_large (n : ℕ)
    (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R : ℕ) :
    actualShiftedArcSum n - modeledShiftedArcSum n model =
      (smallActualShiftedArcSum n R - smallModeledShiftedArcSum n R model) +
      (largeActualShiftedArcSum n R - largeModeledShiftedArcSum n R model) := by
  unfold actualShiftedArcSum modeledShiftedArcSum smallActualShiftedArcSum
    smallModeledShiftedArcSum largeActualShiftedArcSum largeModeledShiftedArcSum
  rw [shiftedArcSum_eq_small_add_large n R, shiftedArcSum_eq_small_add_large n R]
  ring

/-- Small and large signed estimates assemble without a triangle inequality over moduli. -/
theorem majorArcDiscrepancy_of_small_large
    (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R : ℕ → ℕ)
    (hsmall : SmallMajorArcDiscrepancy model R)
    (hlarge : LargeMajorArcDiscrepancy model R) :
    MajorArcDiscrepancy model := by
  intro e he
  obtain ⟨N₁, h₁⟩ := hsmall (e/2) (half_pos he)
  obtain ⟨N₂, h₂⟩ := hlarge (e/2) (half_pos he)
  refine ⟨max N₁ N₂, fun n hn heven => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left ..).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right ..).trans hn
  change ‖actualShiftedArcSum n - modeledShiftedArcSum n model‖ ≤ e * (n : ℝ)
  rw [actual_sub_modeled_eq_small_add_large n model (R n)]
  calc
    _ ≤ ‖smallActualShiftedArcSum n (R n) - smallModeledShiftedArcSum n (R n) model‖ +
        ‖largeActualShiftedArcSum n (R n) - largeModeledShiftedArcSum n (R n) model‖ :=
      norm_add_le ..
    _ ≤ (e/2) * (n : ℝ) + (e/2) * (n : ℝ) :=
      add_le_add (h₁ n hn₁ heven) (h₂ n hn₂ heven)
    _ = e * (n : ℝ) := by ring

/-- Three-input form of the bridge, exposing the large-modulus core separately. -/
theorem evenSmall_deepIntegral_of_small_large_model
    (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R : ℕ → ℕ)
    (hdecomp : HasShiftedArcDecomposition)
    (hsmall : SmallMajorArcDiscrepancy model R)
    (hlarge : LargeMajorArcDiscrepancy model R)
    (hmain : ModelMainTerm model) :
    EvenSmall deepIntegral :=
  evenSmall_deepIntegral_of_majorArc_model model hdecomp
    (majorArcDiscrepancy_of_small_large model R hsmall hlarge) hmain

/-! ### Milestone 63: Siegel–Walfisz at every dilated atom center -/

/-- Polylogarithmic initial modulus cutoff. -/
def smallModulusCutoff (n : ℕ) : ℕ := GoldbachMajorArc.Polylog.cutoff 1 n

/-- **Uniform reduced-center prefix estimate.**  Monotonicity in the endpoint lets the
endpoint-`n` Siegel–Walfisz envelope dominate every atom length `n/a`. -/
theorem dilated_prefixError_uniform (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ q a h : ℕ, 0 < q → q ≤ smallModulusCutoff n →
        GoldbachMajorArc.prefixError (n / a)
          (((dilatedNumerator q a h : ℕ) : ℝ) / (dilatedModulus q a : ℝ))
          (dilatedLocalMean q a h) ≤
            (dilatedModulus q a : ℝ) *
              GoldbachMajorArc.Polylog.errorEnvelope 1 K M n := by
  obtain ⟨M, hM, hbound⟩ := GoldbachMajorArc.Polylog.uniform_prefix_error 1 K (by decide)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound] with n hn
  intro q a h hq hqR
  have hr : 0 < dilatedModulus q a := (dilatedModulus_pos_dvd hq a).1
  have hrR : dilatedModulus q a ≤ smallModulusCutoff n :=
    (Nat.div_le_self q (Nat.gcd a q)).trans hqR
  have hN : n / a ≤ n := Nat.div_le_self n a
  exact (BulkCircle.pref_mono hN _ _).trans
    (hn (dilatedModulus q a) (dilatedNumerator q a h) hr hrR)

/-- The atom approximation with a uniform polylogarithmic Siegel–Walfisz envelope. -/
theorem dilated_primeSum_model_error_uniform (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ q a h : ℕ, 0 < q → q ≤ smallModulusCutoff n → 0 < a → ∀ β : ℝ,
        ‖primeSum (n / a) ((a:ℝ) * ((h:ℝ)/(q:ℝ) + β)) -
          dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a:ℝ) * β)‖ ≤
            ((dilatedModulus q a : ℝ) *
              GoldbachMajorArc.Polylog.errorEnvelope 1 K M n) *
              (1 + 2 * Real.pi * ((n / a : ℕ) : ℝ) * |(a:ℝ) * β|) := by
  obtain ⟨M, hM, hbound⟩ := dilated_prefixError_uniform K
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound] with n hn
  intro q a h hq hqR ha β
  exact (dilated_primeSum_model_error (n / a) q a h ha hq β).trans
    (mul_le_mul_of_nonneg_right (hn q a h hq hqR) (by positivity))

/-! ### Milestone 64: exact inner/skirt radius split -/

/-- Inner arc radius, always clipped to the original wide-arc radius. -/
def innerArcRadius (n q H₀ : ℕ) : ℝ :=
  min ((H₀ : ℝ)/((q:ℝ)*(n:ℝ))) ((cutoffH n : ℝ)/((q:ℝ)*(n:ℝ)))

/-- The inner radius is nonnegative and bounded by the wide radius. -/
theorem innerArcRadius_nonneg_le (n q H₀ : ℕ) :
    0 ≤ innerArcRadius n q H₀ ∧
      innerArcRadius n q H₀ ≤ (cutoffH n : ℝ)/((q:ℝ)*(n:ℝ)) := by
  exact ⟨le_min (by positivity) (by positivity), min_le_right _ _⟩

/-- Adjacent-interval algebra for one inner interval and the two skirt intervals. -/
theorem intervalIntegral_eq_inner_add_skirt (f : ℝ → ℂ) (hf : Continuous f) (ρ ρ₀ : ℝ) :
    (∫ β in -ρ..ρ, f β) = (∫ β in -ρ₀..ρ₀, f β) +
      ((∫ β in -ρ..-ρ₀, f β) + (∫ β in ρ₀..ρ, f β)) := by
  have h₁ : (∫ β in -ρ..-ρ₀, f β) + (∫ β in -ρ₀..0, f β) =
      ∫ β in -ρ..0, f β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have h₂ : (∫ β in 0..ρ₀, f β) + (∫ β in ρ₀..ρ, f β) =
      ∫ β in 0..ρ, f β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have h₃ : (∫ β in -ρ..0, f β) + (∫ β in 0..ρ, f β) =
      ∫ β in -ρ..ρ, f β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have h₄ : (∫ β in -ρ₀..0, f β) + (∫ β in 0..ρ₀, f β) =
      ∫ β in -ρ₀..ρ₀, f β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  calc
    _ = (∫ β in -ρ..0, f β) + (∫ β in 0..ρ, f β) := h₃.symm
    _ = ((∫ β in -ρ..-ρ₀, f β) + (∫ β in -ρ₀..0, f β)) +
        ((∫ β in 0..ρ₀, f β) + (∫ β in ρ₀..ρ, f β)) := by rw [h₁, h₂]
    _ = ((∫ β in -ρ₀..0, f β) + (∫ β in 0..ρ₀, f β)) +
        ((∫ β in -ρ..-ρ₀, f β) + (∫ β in ρ₀..ρ, f β)) := by ring
    _ = _ := by rw [h₄]

/-- Inner part of the small-modulus arc sum. -/
def innerSmallShiftedArcSum (n R H₀ : ℕ) (F : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      phase (-(n:ℝ)*((a:ℝ)/(q:ℝ))) *
        ∫ β in (-innerArcRadius n q H₀)..innerArcRadius n q H₀,
          F q a β * phase (-(n:ℝ)*β)

/-- Two-sided skirt part of the small-modulus arc sum. -/
def skirtSmallShiftedArcSum (n R H₀ : ℕ) (F : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      phase (-(n:ℝ)*((a:ℝ)/(q:ℝ))) *
        ((∫ β in (-((cutoffH n : ℝ)/((q:ℝ)*(n:ℝ))))..(-innerArcRadius n q H₀),
            F q a β * phase (-(n:ℝ)*β)) +
          (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ)/((q:ℝ)*(n:ℝ))),
            F q a β * phase (-(n:ℝ)*β)))

/-- Exact small-arc decomposition for a continuous local integrand. -/
theorem smallShiftedArcSum_eq_inner_add_skirt (n R H₀ : ℕ) (F : ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ q a : ℕ, Continuous (F q a)) :
    smallShiftedArcSum n R F = innerSmallShiftedArcSum n R H₀ F +
      skirtSmallShiftedArcSum n R H₀ F := by
  classical
  unfold smallShiftedArcSum shiftedArcSumFilter innerSmallShiftedArcSum skirtSmallShiftedArcSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [← mul_add]
  congr 1
  exact intervalIntegral_eq_inner_add_skirt _ ((hF q a).mul (by unfold phase; fun_prop)) _ _

/-- Actual local integrand is continuous on every shifted arc. -/
theorem continuous_actualArcIntegrand (n q a : ℕ) :
    Continuous (fun β : ℝ => plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2) := by
  unfold plainPolynomial phase
  fun_prop

/-- The concrete dilated prime model satisfies the continuity side condition. -/
theorem continuous_dilatedPrimeModel (n q h : ℕ) : Continuous (dilatedPrimeModel n q h) := by
  unfold dilatedPrimeModel GoldbachMajorArc.kernel GoldbachMajorArc.phase
  fun_prop

/-- Signed inner-arc replacement error. -/
def InnerMajorArcDiscrepancy (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R H₀ : ℕ → ℕ) : Prop :=
  EvenSmall (fun n =>
    innerSmallShiftedArcSum n (R n) (H₀ n) (fun q a β =>
      plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2) -
    innerSmallShiftedArcSum n (R n) (H₀ n) (fun q a β => model n q a β ^ 2))

/-- Signed two-sided skirt replacement error. -/
def SkirtMajorArcDiscrepancy (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R H₀ : ℕ → ℕ) : Prop :=
  EvenSmall (fun n =>
    skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β =>
      plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2) -
    skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β => model n q a β ^ 2))

/-- Inner and skirt errors assemble to the full small-modulus discrepancy. -/
theorem smallMajorArcDiscrepancy_of_inner_skirt
    (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R H₀ : ℕ → ℕ)
    (hmodel : ∀ n q h : ℕ, Continuous (model n q h))
    (hinner : InnerMajorArcDiscrepancy model R H₀)
    (hskirt : SkirtMajorArcDiscrepancy model R H₀) :
    SmallMajorArcDiscrepancy model R := by
  intro e he
  obtain ⟨N₁, h₁⟩ := hinner (e/2) (half_pos he)
  obtain ⟨N₂, h₂⟩ := hskirt (e/2) (half_pos he)
  refine ⟨max N₁ N₂, fun n hn heven => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left ..).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right ..).trans hn
  have hactual := smallShiftedArcSum_eq_inner_add_skirt n (R n) (H₀ n)
    (fun q a β => plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2)
    (fun q a => continuous_actualArcIntegrand n q a)
  have hmodeled := smallShiftedArcSum_eq_inner_add_skirt n (R n) (H₀ n)
    (fun q a β => model n q a β ^ 2) (fun q a => (hmodel n q a).pow 2)
  change ‖smallActualShiftedArcSum n (R n) - smallModeledShiftedArcSum n (R n) model‖ ≤
    e * (n : ℝ)
  unfold smallActualShiftedArcSum smallModeledShiftedArcSum
  rw [hactual, hmodeled]
  have heq :
      (innerSmallShiftedArcSum n (R n) (H₀ n) (fun q a β =>
          plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2) +
        skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β =>
          plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2)) -
      (innerSmallShiftedArcSum n (R n) (H₀ n) (fun q a β => model n q a β ^ 2) +
        skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β => model n q a β ^ 2)) =
      (innerSmallShiftedArcSum n (R n) (H₀ n) (fun q a β =>
          plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2) -
        innerSmallShiftedArcSum n (R n) (H₀ n) (fun q a β => model n q a β ^ 2)) +
      (skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β =>
          plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2) -
        skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β => model n q a β ^ 2)) := by ring
  rw [heq]
  calc
    _ ≤ ‖innerSmallShiftedArcSum n (R n) (H₀ n) (fun q a β =>
          plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2) -
        innerSmallShiftedArcSum n (R n) (H₀ n) (fun q a β => model n q a β ^ 2)‖ +
      ‖skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β =>
          plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2) -
        skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β => model n q a β ^ 2)‖ := norm_add_le ..
    _ ≤ (e/2) * (n : ℝ) + (e/2) * (n : ℝ) :=
      add_le_add (h₁ n hn₁ heven) (h₂ n hn₂ heven)
    _ = e * (n : ℝ) := by ring

/-- Four-input bridge: inner arcs, skirt, large moduli, and the model main term. -/
theorem evenSmall_deepIntegral_of_inner_skirt_large_model
    (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R H₀ : ℕ → ℕ)
    (hdecomp : HasShiftedArcDecomposition)
    (hmodel : ∀ n q h : ℕ, Continuous (model n q h))
    (hinner : InnerMajorArcDiscrepancy model R H₀)
    (hskirt : SkirtMajorArcDiscrepancy model R H₀)
    (hlarge : LargeMajorArcDiscrepancy model R)
    (hmain : ModelMainTerm model) :
    EvenSmall deepIntegral :=
  evenSmall_deepIntegral_of_small_large_model model R hdecomp
    (smallMajorArcDiscrepancy_of_inner_skirt model R H₀ hmodel hinner hskirt) hlarge hmain

/-- The four-input bridge specialized to the concrete dilated prime model. -/
theorem evenSmall_deepIntegral_of_inner_skirt_large_dilatedPrimeModel
    (R H₀ : ℕ → ℕ) (hdecomp : HasShiftedArcDecomposition)
    (hinner : InnerMajorArcDiscrepancy dilatedPrimeModel R H₀)
    (hskirt : SkirtMajorArcDiscrepancy dilatedPrimeModel R H₀)
    (hlarge : LargeMajorArcDiscrepancy dilatedPrimeModel R)
    (hmain : ModelMainTerm dilatedPrimeModel) :
    EvenSmall deepIntegral :=
  evenSmall_deepIntegral_of_inner_skirt_large_model dilatedPrimeModel R H₀ hdecomp
    continuous_dilatedPrimeModel hinner hskirt hlarge hmain

/-! ### Milestone 65: generic inner square-error and arc-length bounds -/

/-- Inner arc error written directly as a sum of integrals of squared differences. -/
def innerSmallShiftedArcDifference (n R H₀ : ℕ) (F G : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      phase (-(n:ℝ)*((a:ℝ)/(q:ℝ))) *
        ∫ β in (-innerArcRadius n q H₀)..innerArcRadius n q H₀,
          (F q a β ^ 2 - G q a β ^ 2) * phase (-(n:ℝ)*β)

/-- Total length of the inner arcs, counted with arc multiplicity. -/
def totalInnerArcLength (n R H₀ : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      2 * innerArcRadius n q H₀

/-- The direct squared difference is the difference of the two inner arc sums. -/
theorem innerSmallShiftedArcDifference_eq_sub (n R H₀ : ℕ) (F G : ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ q a : ℕ, Continuous (F q a)) (hG : ∀ q a : ℕ, Continuous (G q a)) :
    innerSmallShiftedArcDifference n R H₀ F G =
      innerSmallShiftedArcSum n R H₀ (fun q a β => F q a β ^ 2) -
        innerSmallShiftedArcSum n R H₀ (fun q a β => G q a β ^ 2) := by
  classical
  unfold innerSmallShiftedArcDifference innerSmallShiftedArcSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [← mul_sub]
  congr 1
  have hphase : Continuous (fun β : ℝ => phase (-(n:ℝ)*β)) := by unfold phase; fun_prop
  have hiF : IntervalIntegrable (fun β => F q a β ^ 2 * phase (-(n:ℝ)*β))
      MeasureTheory.volume (-innerArcRadius n q H₀) (innerArcRadius n q H₀) :=
    (((hF q a).pow 2).mul hphase).intervalIntegrable _ _
  have hiG : IntervalIntegrable (fun β => G q a β ^ 2 * phase (-(n:ℝ)*β))
      MeasureTheory.volume (-innerArcRadius n q H₀) (innerArcRadius n q H₀) :=
    (((hG q a).pow 2).mul hphase).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hiF hiG]
  apply intervalIntegral.integral_congr
  intro β _hβ
  ring

/-- **Generic inner square-error bound.**  A linear error `E` and an amplitude-sum cap `C`
give an integrated squared error at most `C*E` times total inner arc length. -/
theorem innerSmallShiftedArcDifference_norm_le (n R H₀ : ℕ) (F G : ℕ → ℕ → ℝ → ℂ)
    (C E : ℝ) (_hC0 : 0 ≤ C) (hE0 : 0 ≤ E)
    (hC : ∀ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
      ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
        ‖F q a β‖ + ‖G q a β‖ ≤ C)
    (hE : ∀ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
      ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
        ‖F q a β - G q a β‖ ≤ E) :
    ‖innerSmallShiftedArcDifference n R H₀ F G‖ ≤
      C * E * totalInnerArcLength n R H₀ := by
  classical
  have harc (q a : ℕ)
      (hq : q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R))
      (ha : a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q)) :
      ‖phase (-(n:ℝ)*((a:ℝ)/(q:ℝ))) *
        ∫ β in (-innerArcRadius n q H₀)..innerArcRadius n q H₀,
          (F q a β ^ 2 - G q a β ^ 2) * phase (-(n:ℝ)*β)‖ ≤
            C * E * (2 * innerArcRadius n q H₀) := by
    have hρ : 0 ≤ innerArcRadius n q H₀ := (innerArcRadius_nonneg_le n q H₀).1
    have hpoint : ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
        ‖(F q a β ^ 2 - G q a β ^ 2) * phase (-(n:ℝ)*β)‖ ≤ C * E := by
      intro β hβ
      rw [norm_mul, show ‖phase (-(n:ℝ)*β)‖ = 1 by simp, mul_one]
      calc
        ‖F q a β ^ 2 - G q a β ^ 2‖ = ‖(F q a β - G q a β) * (F q a β + G q a β)‖ := by
          congr 1
          ring
        _ = ‖F q a β - G q a β‖ * ‖F q a β + G q a β‖ := norm_mul ..
        _ ≤ E * C := by
          apply mul_le_mul (hE q hq a ha β hβ) _ (norm_nonneg _) hE0
          exact (norm_add_le _ _).trans (hC q hq a ha β hβ)
        _ = C * E := by ring
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    rw [norm_mul, show ‖phase (-(n:ℝ)*((a:ℝ)/(q:ℝ)))‖ = 1 by simp, one_mul]
    calc
      _ ≤ C * E * |innerArcRadius n q H₀ - (-innerArcRadius n q H₀)| := hi
      _ = C * E * (2 * innerArcRadius n q H₀) := by
        rw [show innerArcRadius n q H₀ - (-innerArcRadius n q H₀) =
          2 * innerArcRadius n q H₀ by ring, abs_of_nonneg (by linarith)]
  unfold innerSmallShiftedArcDifference
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          phase (-(n:ℝ)*((a:ℝ)/(q:ℝ))) *
            ∫ β in (-innerArcRadius n q H₀)..innerArcRadius n q H₀,
              (F q a β ^ 2 - G q a β ^ 2) * phase (-(n:ℝ)*β)‖ := norm_sum_le ..
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖phase (-(n:ℝ)*((a:ℝ)/(q:ℝ))) *
            ∫ β in (-innerArcRadius n q H₀)..innerArcRadius n q H₀,
              (F q a β ^ 2 - G q a β ^ 2) * phase (-(n:ℝ)*β)‖ := by
      apply sum_le_sum
      intro q _hq
      exact norm_sum_le ..
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          C * E * (2 * innerArcRadius n q H₀) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro a ha
      exact harc q a hq ha
    _ = C * E * totalInnerArcLength n R H₀ := by
      simp only [totalInnerArcLength, Finset.mul_sum, mul_assoc]

/-- Difference-of-sums form of the generic inner square-error bound. -/
theorem innerSmallShiftedArcSum_sub_norm_le (n R H₀ : ℕ) (F G : ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ q a : ℕ, Continuous (F q a)) (hG : ∀ q a : ℕ, Continuous (G q a))
    (C E : ℝ) (hC0 : 0 ≤ C) (hE0 : 0 ≤ E)
    (hC : ∀ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
      ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
        ‖F q a β‖ + ‖G q a β‖ ≤ C)
    (hE : ∀ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
      ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
        ‖F q a β - G q a β‖ ≤ E) :
    ‖innerSmallShiftedArcSum n R H₀ (fun q a β => F q a β ^ 2) -
      innerSmallShiftedArcSum n R H₀ (fun q a β => G q a β ^ 2)‖ ≤
      C * E * totalInnerArcLength n R H₀ := by
  rw [← innerSmallShiftedArcDifference_eq_sub n R H₀ F G hF hG]
  exact innerSmallShiftedArcDifference_norm_le n R H₀ F G C E hC0 hE0 hC hE

/-- **Total inner length bound:** at most `2*H₀*R/n`. -/
theorem totalInnerArcLength_le (n R H₀ : ℕ) (hn : 0 < n) :
    totalInnerArcLength n R H₀ ≤ 2 * (H₀ : ℝ) * (R : ℝ) / (n : ℝ) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrow (q : ℕ) (hq : q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R)) :
      ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        2 * innerArcRadius n q H₀ ≤ 2 * (H₀ : ℝ) / (n : ℝ) := by
    have hq0 : 0 < q := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    have hcard : (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤ q := by
      exact_mod_cast ((Finset.card_filter_le (Finset.range q) _).trans_eq (Finset.card_range q))
    calc
      _ ≤ ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          2 * ((H₀ : ℝ)/((q:ℝ)*(n:ℝ))) := by
        apply sum_le_sum
        intro a _ha
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) *
          (2 * ((H₀ : ℝ)/((q:ℝ)*(n:ℝ)))) := by simp
      _ ≤ (q : ℝ) * (2 * ((H₀ : ℝ)/((q:ℝ)*(n:ℝ)))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (H₀ : ℝ) / (n : ℝ) := by field_simp
  have hsubset : (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R) ⊆ Finset.Icc 1 R := by
    intro q hq
    obtain ⟨hqq, hqR⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqq).1, hqR⟩
  have hcard : (((Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R)).card : ℝ) ≤ R := by
    have h := (Finset.card_le_card hsubset).trans_eq (Nat.card_Icc 1 R)
    exact_mod_cast h
  unfold totalInnerArcLength
  calc
    _ ≤ ∑ _q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        2 * (H₀ : ℝ) / (n : ℝ) := sum_le_sum hrow
    _ = (((Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R)).card : ℝ) *
        (2 * (H₀ : ℝ) / (n : ℝ)) := by simp
    _ ≤ (R : ℝ) * (2 * (H₀ : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * (H₀ : ℝ) * (R : ℝ) / (n : ℝ) := by ring

/-- Generic square-error bound with the explicit polylogarithmic arc-length budget. -/
theorem innerSmallShiftedArcSum_sub_norm_le_budget (n R H₀ : ℕ) (hn : 0 < n)
    (F G : ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ q a : ℕ, Continuous (F q a)) (hG : ∀ q a : ℕ, Continuous (G q a))
    (C E : ℝ) (hC0 : 0 ≤ C) (hE0 : 0 ≤ E)
    (hC : ∀ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
      ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
        ‖F q a β‖ + ‖G q a β‖ ≤ C)
    (hE : ∀ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
      ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
        ‖F q a β - G q a β‖ ≤ E) :
    ‖innerSmallShiftedArcSum n R H₀ (fun q a β => F q a β ^ 2) -
      innerSmallShiftedArcSum n R H₀ (fun q a β => G q a β ^ 2)‖ ≤
        C * E * (2 * (H₀ : ℝ) * (R : ℝ) / (n : ℝ)) := by
  exact (innerSmallShiftedArcSum_sub_norm_le n R H₀ F G hF hG C E hC0 hE0 hC hE).trans
    (mul_le_mul_of_nonneg_left (totalInnerArcLength_le n R H₀ hn) (mul_nonneg hC0 hE0))

/-- Continuity of the actual amplitude before squaring. -/
theorem continuous_actualArcAmplitude (n q a : ℕ) :
    Continuous (fun β : ℝ => plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β)) := by
  unfold plainPolynomial phase
  fun_prop

/-- **Concrete cap interface.**  The inner error for `dilatedPrimeModel` is bounded once an
amplitude cap `C` and a linear error `E` are supplied on the inner intervals. -/
theorem dilatedPrimeModel_inner_error_le_budget (n R H₀ : ℕ) (hn : 0 < n)
    (C E : ℝ) (hC0 : 0 ≤ C) (hE0 : 0 ≤ E)
    (hC : ∀ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
      ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
        ‖plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β)‖ +
          ‖dilatedPrimeModel n q a β‖ ≤ C)
    (hE : ∀ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
      ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
        ‖plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) -
          dilatedPrimeModel n q a β‖ ≤ E) :
    ‖innerSmallShiftedArcSum n R H₀ (fun q a β =>
        plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β) ^ 2) -
      innerSmallShiftedArcSum n R H₀ (fun q a β => dilatedPrimeModel n q a β ^ 2)‖ ≤
        C * E * (2 * (H₀ : ℝ) * (R : ℝ) / (n : ℝ)) := by
  exact innerSmallShiftedArcSum_sub_norm_le_budget n R H₀ hn
    (fun q a β => plainPolynomial n (tauCoeff n) ((a:ℝ)/(q:ℝ) + β))
    (fun q a β => dilatedPrimeModel n q a β)
    (fun q a => continuous_actualArcAmplitude n q a)
    (fun q a => continuous_dilatedPrimeModel n q a) C E hC0 hE0 hC hE

/-! ### Milestone 66: amplitude caps -/

/-- Pointwise amplitude of the actual `τ₁` polynomial. -/
theorem plainPolynomial_tauCoeff_norm_le (n : ℕ) (hn : 0 < n) (t : ℝ)
    {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) :
    ‖plainPolynomial n (tauCoeff n) t‖ ≤
      ((n + 1 : ℕ) : ℝ) * T * Real.log n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hnR
  unfold plainPolynomial
  calc
    _ ≤ ∑ m ∈ Finset.range (n + 1), ‖tauCoeff n m * phase ((m:ℝ)*t)‖ := norm_sum_le ..
    _ = ∑ m ∈ Finset.range (n + 1), ‖tauCoeff n m‖ := by simp
    _ ≤ ∑ _m ∈ Finset.range (n + 1), T * Real.log n := by
      apply sum_le_sum
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h₁ := tauCoeff_abs_le n m hT hc
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · subst m
        have hzero : tauCoeff n 0 = 0 := by simp [tauCoeff, lowBandCoefficient]
        rw [hzero, norm_zero]
        exact mul_nonneg hT hlog0
      · exact h₁.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast hmpos) (by exact_mod_cast hmn)) hT)
    _ = ((n + 1 : ℕ) : ℝ) * T * Real.log n := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring

/-- The major-arc Dirichlet kernel has norm at most its number of terms. -/
theorem goldbachMajorArc_kernel_norm_le (N : ℕ) (β : ℝ) :
    ‖GoldbachMajorArc.kernel N β‖ ≤ ((N + 1 : ℕ) : ℝ) := by
  unfold GoldbachMajorArc.kernel
  calc
    _ ≤ ∑ k ∈ Finset.range (N + 1),
        ‖GoldbachMajorArc.phase ((k:ℝ)*β)‖ := norm_sum_le ..
    _ = ((N + 1 : ℕ) : ℝ) := by
      simp only [GoldbachMajorArc.phase, Complex.norm_exp_ofReal_mul_I, sum_const,
        card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

/-- Weighted amplitude cap for the concrete model. -/
def dilatedModelAmplitudeCap (n : ℕ) (T : ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    T * (((n / a + 1 : ℕ) : ℝ) + ((cutoffU n + 1 : ℕ) : ℝ))

/-- Pointwise model bound from `unitMean` and the two Dirichlet kernels. -/
theorem dilatedPrimeModel_norm_le_cap (n q h : ℕ) (hq : 0 < q) (β : ℝ)
    {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) :
    ‖dilatedPrimeModel n q h β‖ ≤ dilatedModelAmplitudeCap n T := by
  unfold dilatedPrimeModel dilatedModelAmplitudeCap
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro a ha
  obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
  have hmean : ‖dilatedLocalMean q a h‖ ≤ 1 := by
    unfold dilatedLocalMean
    exact BulkCircle.unitMean_norm _ _ (dilatedModulus_pos_dvd hq a).1
  have hmain : ‖dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a:ℝ)*β)‖ ≤
      ((n / a + 1 : ℕ) : ℝ) := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ((n / a + 1 : ℕ) : ℝ) :=
        mul_le_mul hmean (goldbachMajorArc_kernel_norm_le _ _) (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hshort : ‖dilatedLocalMean q a h * GoldbachMajorArc.kernel (cutoffU n) ((a:ℝ)*β)‖ ≤
      ((cutoffU n + 1 : ℕ) : ℝ) := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ((cutoffU n + 1 : ℕ) : ℝ) :=
        mul_le_mul hmean (goldbachMajorArc_kernel_norm_le _ _) (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul (hc a (by omega) haB) _ (norm_nonneg _) hT
  exact (norm_sub_le _ _).trans (add_le_add hmain hshort)

/-- Total amplitude cap for the actual and modeled sums. -/
def dilatedInnerAmplitudeCap (n : ℕ) (T : ℝ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * T * Real.log n + dilatedModelAmplitudeCap n T

/-- The concrete amplitude-sum cap required by M65. -/
theorem dilatedPrimeModel_amplitude_sum_le_cap (n q h : ℕ) (hn : 0 < n) (hq : 0 < q) (β : ℝ)
    {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) :
    ‖plainPolynomial n (tauCoeff n) ((h:ℝ)/(q:ℝ) + β)‖ +
      ‖dilatedPrimeModel n q h β‖ ≤ dilatedInnerAmplitudeCap n T := by
  exact add_le_add (plainPolynomial_tauCoeff_norm_le n hn _ hT hc)
    (dilatedPrimeModel_norm_le_cap n q h hq β hT hc)

/-- The amplitude cap is nonnegative. -/
theorem dilatedInnerAmplitudeCap_nonneg (n : ℕ) (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ dilatedInnerAmplitudeCap n T := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnR
  unfold dilatedInnerAmplitudeCap dilatedModelAmplitudeCap
  positivity

/-! ### Milestone 66: linear-error decomposition -/

/-- Uniform reduced-center estimate for any atom length `N ≤ n`, including the short cutoff. -/
theorem dilated_primeSum_model_error_uniform_of_le (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ N q a h : ℕ, N ≤ n → 0 < q → q ≤ smallModulusCutoff n → 0 < a → ∀ β : ℝ,
        ‖primeSum N ((a:ℝ) * ((h:ℝ)/(q:ℝ) + β)) -
          dilatedLocalMean q a h * GoldbachMajorArc.kernel N ((a:ℝ) * β)‖ ≤
            ((dilatedModulus q a : ℝ) *
              GoldbachMajorArc.Polylog.errorEnvelope 1 K M n) *
              (1 + 2 * Real.pi * (N : ℝ) * |(a:ℝ) * β|) := by
  obtain ⟨M, hM, hbound⟩ := GoldbachMajorArc.Polylog.uniform_prefix_error 1 K (by decide)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound] with n hn
  intro N q a h hN hq hqR ha β
  have hr : 0 < dilatedModulus q a := (dilatedModulus_pos_dvd hq a).1
  have hrR : dilatedModulus q a ≤ smallModulusCutoff n :=
    (Nat.div_le_self q (Nat.gcd a q)).trans hqR
  have hpre : GoldbachMajorArc.prefixError N
      (((dilatedNumerator q a h : ℕ) : ℝ) / (dilatedModulus q a : ℝ))
      (dilatedLocalMean q a h) ≤
        (dilatedModulus q a : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope 1 K M n :=
    (BulkCircle.pref_mono hN _ _).trans
      (hn (dilatedModulus q a) (dilatedNumerator q a h) hr hrR)
  exact (dilated_primeSum_model_error N q a h ha hq β).trans
    (mul_le_mul_of_nonneg_right hpre (by positivity))

/-- The actual sum of the two prime-indicator atom sums. -/
def dilatedPrimePart (n : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (lowMoebiusWeight (cutoffU n) a : ℂ) *
      (primeSum (n / a) ((a:ℝ)*t) - primeSum (cutoffU n) ((a:ℝ)*t))

/-- The prime-power part omitted by the prime-indicator model. -/
def dilatedPrimePowerPart (n : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (lowMoebiusWeight (cutoffU n) a : ℂ) *
      primePowerCorrection a (cutoffU n) (n / a) t

/-- Exact separation of the prime and prime-power linear errors. -/
theorem plainPolynomial_tauCoeff_eq_primePart_add_power (n : ℕ) (t : ℝ)
    (hUa : ∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a) :
    plainPolynomial n (tauCoeff n) t = dilatedPrimePart n t + dilatedPrimePowerPart n t := by
  rw [plainPolynomial_tauCoeff_dilated n t hUa]
  unfold dilatedPrimePart dilatedPrimePowerPart
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

/-- Norm split for the actual-minus-model linear error. -/
theorem actual_sub_dilatedPrimeModel_norm_le (n q h : ℕ) (β : ℝ)
    (hUa : ∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a) :
    ‖plainPolynomial n (tauCoeff n) ((h:ℝ)/(q:ℝ) + β) - dilatedPrimeModel n q h β‖ ≤
      ‖dilatedPrimePart n ((h:ℝ)/(q:ℝ) + β) - dilatedPrimeModel n q h β‖ +
        ‖dilatedPrimePowerPart n ((h:ℝ)/(q:ℝ) + β)‖ := by
  rw [plainPolynomial_tauCoeff_eq_primePart_add_power n _ hUa]
  have heq : dilatedPrimePart n ((h:ℝ)/(q:ℝ) + β) +
      dilatedPrimePowerPart n ((h:ℝ)/(q:ℝ) + β) - dilatedPrimeModel n q h β =
    (dilatedPrimePart n ((h:ℝ)/(q:ℝ) + β) - dilatedPrimeModel n q h β) +
      dilatedPrimePowerPart n ((h:ℝ)/(q:ℝ) + β) := by ring
  rw [heq]
  exact norm_add_le ..

/-- Weighted cap for the prime-power correction. -/
def dilatedPrimePowerCap (n : ℕ) (T : ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    T * ∑ k ∈ Finset.Icc (cutoffU n + 1) (n / a),
      if k.Prime then 0 else ArithmeticFunction.vonMangoldt k

/-- The prime-power part is bounded by its weighted proper-power mass. -/
theorem dilatedPrimePowerPart_norm_le_cap (n : ℕ) (t : ℝ)
    {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) :
    ‖dilatedPrimePowerPart n t‖ ≤ dilatedPrimePowerCap n T := by
  unfold dilatedPrimePowerPart dilatedPrimePowerCap
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro a ha
  obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hc a (by omega) haB) (primePowerCorrection_norm_le _ _ _ _)
    (norm_nonneg _) hT

/-- The prime-power cap is nonnegative. -/
theorem dilatedPrimePowerCap_nonneg (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ dilatedPrimePowerCap n T := by
  unfold dilatedPrimePowerCap
  apply sum_nonneg
  intro a _ha
  apply mul_nonneg hT
  apply sum_nonneg
  intro k _hk
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

/-- On an inner arc, the Abel amplification is uniformly bounded by the inner height. -/
theorem inner_atom_amplification_le (n q H₀ N a : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hNa : N * a ≤ n) (β : ℝ) (hβ : |β| ≤ innerArcRadius n q H₀) :
    1 + 2 * Real.pi * (N : ℝ) * |(a:ℝ) * β| ≤ 1 + 2 * Real.pi * (H₀ : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hβle : |β| ≤ (H₀ : ℝ)/((q:ℝ)*(n:ℝ)) :=
    hβ.trans (min_le_left _ _)
  have hmul : (N : ℝ) * |(a:ℝ) * β| ≤ (H₀ : ℝ) := by
    calc
      _ = ((N * a : ℕ) : ℝ) * |β| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a)]
        push_cast
        ring
      _ ≤ ((N * a : ℕ) : ℝ) * ((H₀ : ℝ)/((q:ℝ)*(n:ℝ))) :=
        mul_le_mul_of_nonneg_left hβle (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) * ((H₀ : ℝ)/((q:ℝ)*(n:ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hNa) (by positivity)
      _ = (H₀ : ℝ) / (q : ℝ) := by field_simp
      _ ≤ (H₀ : ℝ) := div_le_self (Nat.cast_nonneg _) hqR
  have h := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * Real.pi by positivity)
  nlinarith

/-! ### Milestone 68: long-atom endpoint threshold -/

/-- Any fixed threshold is eventually below `n / lowCut n`. -/
theorem eventually_n_div_lowCut_ge (N₀ : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, N₀ ≤ n / lowCut n := by
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Filter.eventually_ge_atTop 1, hlim.eventually_ge_atTop (N₀ : ℝ)] with n hn hlarge
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB0 : 0 < lowCut n :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hnR (by norm_num))
  have hB0R : (0 : ℝ) < lowCut n := by exact_mod_cast hB0
  have hB : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hpow : (n : ℝ) ^ (3 / 4 : ℝ) * (lowCut n : ℝ) ≤ n := by
    calc
      _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ = n := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
        norm_num
  have hdiv : (N₀ : ℝ) ≤ (n : ℝ) / (lowCut n : ℝ) := by
    change (N₀ : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) at hlarge
    apply (le_div_iff₀ hB0R).mpr
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hlarge) hB0R.le).trans hpow
  have hprod : (N₀ : ℝ) * (lowCut n : ℝ) ≤ n := (le_div_iff₀ hB0R).mp hdiv
  have hnat : N₀ * lowCut n ≤ n := by exact_mod_cast hprod
  exact (Nat.le_div_iff_mul_le hB0).mpr hnat

/-- Modulus cutoff valid at every long-atom endpoint `n/a`. -/
def longModulusCutoff (n : ℕ) : ℕ := Nat.log 2 (n / lowCut n)

/-- Siegel–Walfisz at the actual long-atom length `n/a`, preserving the `1/a` scale. -/
theorem dilated_primeSum_long_model_error_uniform (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ q a h : ℕ, 0 < q → q ≤ longModulusCutoff n → 0 < a → a ≤ lowCut n → ∀ β : ℝ,
        ‖primeSum (n / a) ((a:ℝ) * ((h:ℝ)/(q:ℝ) + β)) -
          dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a:ℝ) * β)‖ ≤
            ((dilatedModulus q a : ℝ) *
              GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a)) *
              (1 + 2 * Real.pi * ((n / a : ℕ) : ℝ) * |(a:ℝ) * β|) := by
  obtain ⟨M, hM, hbound⟩ := GoldbachMajorArc.Polylog.uniform_prefix_error 1 K (by decide)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hbound
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_n_div_lowCut_ge (max N₀ 2)] with n hn
  intro q a h hq hqR ha0 haB β
  have hr : 0 < dilatedModulus q a := (dilatedModulus_pos_dvd hq a).1
  have hNA : n / lowCut n ≤ n / a := Nat.div_le_div_left haB ha0
  have hN : N₀ ≤ n / a := (le_max_left N₀ 2).trans (hn.trans hNA)
  have hN2 : 2 ≤ n / a := (le_max_right N₀ 2).trans (hn.trans hNA)
  have hrN : dilatedModulus q a ≤ GoldbachMajorArc.Polylog.cutoff 1 (n / a) := by
    calc
      dilatedModulus q a ≤ q := Nat.div_le_self q (Nat.gcd a q)
      _ ≤ Nat.log 2 (n / lowCut n) := hqR
      _ ≤ Nat.log 2 (n / a) := Nat.log_mono_right hNA
      _ ≤ GoldbachMajorArc.Polylog.cutoff 1 (n / a) := by
        unfold GoldbachMajorArc.Polylog.cutoff
        simp only [pow_one]
        exact Nat.log_mono_right (Nat.le_add_right _ _)
  have hpre := hN₀ (n / a) hN (dilatedModulus q a) (dilatedNumerator q a h) hr hrN
  have hlogN : 0 ≤ Real.log ((n / a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n / a by omega))
  exact (dilated_primeSum_model_error (n / a) q a h ha0 hq β).trans
    (mul_le_mul_of_nonneg_right hpre (by positivity))

/-- Long prime part and its model. -/
def dilatedLongPrimePart (n : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (lowMoebiusWeight (cutoffU n) a : ℂ) * primeSum (n / a) ((a:ℝ)*t)

def dilatedLongPrimeModel (n q h : ℕ) (β : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (lowMoebiusWeight (cutoffU n) a : ℂ) *
      (dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a:ℝ)*β))

/-- Short prime part and its model. -/
def dilatedShortPrimePart (n : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (lowMoebiusWeight (cutoffU n) a : ℂ) * primeSum (cutoffU n) ((a:ℝ)*t)

def dilatedShortPrimeModel (n q h : ℕ) (β : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (lowMoebiusWeight (cutoffU n) a : ℂ) *
      (dilatedLocalMean q a h * GoldbachMajorArc.kernel (cutoffU n) ((a:ℝ)*β))

/-- Long/short decomposition of the prime-part model error. -/
theorem dilatedPrimePart_sub_model_eq_long_sub_short (n q h : ℕ) (β : ℝ) :
    dilatedPrimePart n ((h:ℝ)/(q:ℝ) + β) - dilatedPrimeModel n q h β =
      (dilatedLongPrimePart n ((h:ℝ)/(q:ℝ) + β) -
        dilatedLongPrimeModel n q h β) -
      (dilatedShortPrimePart n ((h:ℝ)/(q:ℝ) + β) -
        dilatedShortPrimeModel n q h β) := by
  unfold dilatedPrimePart dilatedPrimeModel dilatedLongPrimePart dilatedLongPrimeModel
    dilatedShortPrimePart dilatedShortPrimeModel
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Norm split into separate long and short model errors. -/
theorem dilatedPrimePart_sub_model_norm_le_long_short (n q h : ℕ) (β : ℝ) :
    ‖dilatedPrimePart n ((h:ℝ)/(q:ℝ) + β) - dilatedPrimeModel n q h β‖ ≤
      ‖dilatedLongPrimePart n ((h:ℝ)/(q:ℝ) + β) -
        dilatedLongPrimeModel n q h β‖ +
      ‖dilatedShortPrimePart n ((h:ℝ)/(q:ℝ) + β) -
        dilatedShortPrimeModel n q h β‖ := by
  rw [dilatedPrimePart_sub_model_eq_long_sub_short]
  exact norm_sub_le ..

/-- Weighted long-atom error cap, preserving `errorEnvelope (n/a)`. -/
def dilatedLongModelErrorCap (n R H₀ K : ℕ) (M T : ℝ) : ℝ :=
  T * (R : ℝ) * (1 + 2 * Real.pi * (H₀ : ℝ)) *
    ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a)

/-- The long model error is bounded by the weighted long-atom cap. -/
theorem dilatedLongPrimePart_sub_model_norm_le_cap (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ q h R : ℕ, 0 < q → q ≤ longModulusCutoff n → q ≤ R →
        ∀ H₀ : ℕ, ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
        ∀ T : ℝ, 0 ≤ T →
        (∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) →
          ‖dilatedLongPrimePart n ((h:ℝ)/(q:ℝ) + β) -
            dilatedLongPrimeModel n q h β‖ ≤ dilatedLongModelErrorCap n R H₀ K M T := by
  obtain ⟨M, hM, hbound⟩ := dilated_primeSum_long_model_error_uniform K
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound, Filter.eventually_ge_atTop 2, eventually_n_div_lowCut_ge 2] with n hn hn2 hN2
  intro q h R hq hqsmall hqRR H₀ β hβ T hT hc
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < n := by exact_mod_cast hnR
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hA0 : 0 ≤ 1 + 2 * Real.pi * (H₀ : ℝ) := by positivity
  have hρ : 0 ≤ innerArcRadius n q H₀ := (innerArcRadius_nonneg_le n q H₀).1
  have hβabs : |β| ≤ innerArcRadius n q H₀ := by
    rw [Set.uIoc_of_le (by linarith : -innerArcRadius n q H₀ ≤ innerArcRadius n q H₀)] at hβ
    exact abs_le.mpr ⟨by linarith [hβ.1], hβ.2⟩
  unfold dilatedLongPrimePart dilatedLongPrimeModel dilatedLongModelErrorCap
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hterm (a : ℕ) (ha : a ∈ Finset.Icc (cutoffU n + 1) (lowCut n)) :
      ‖(lowMoebiusWeight (cutoffU n) a : ℂ) *
        (primeSum (n / a) ((a:ℝ)*((h:ℝ)/(q:ℝ) + β)) -
          dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a:ℝ)*β))‖ ≤
        T * ((R : ℝ) * (1 + 2 * Real.pi * (H₀ : ℝ)) *
          GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a)) := by
    obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
    have ha0 : 0 < a := by omega
    have hNa : (n / a) * a ≤ n := Nat.div_mul_le_self n a
    have hlong := hn q a h hq hqsmall ha0 haB β
    have hA := inner_atom_amplification_le n q H₀ (n / a) a hn0 hq hNa β hβabs
    have hrE0 : 0 ≤ (dilatedModulus q a : ℝ) *
        GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) := by
      have hN2a : 2 ≤ n / a := hN2.trans (Nat.div_le_div_left haB ha0)
      have hlogN : 0 ≤ Real.log ((n / a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n / a by omega))
      have hE0 : 0 ≤ GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) := by
        unfold GoldbachMajorArc.Polylog.errorEnvelope
        positivity
      positivity
    have hrR : (dilatedModulus q a : ℝ) ≤ R := by
      exact_mod_cast (Nat.div_le_self q (Nat.gcd a q)).trans hqRR
    have hrE_le : (dilatedModulus q a : ℝ) *
        GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) *
          (1 + 2 * Real.pi * (H₀ : ℝ)) ≤
            (R : ℝ) * (1 + 2 * Real.pi * (H₀ : ℝ)) *
              GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) := by
      have hEnv0 : 0 ≤ GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) := by
        have hN2a : 2 ≤ n / a := hN2.trans (Nat.div_le_div_left haB ha0)
        have hlogN : 0 ≤ Real.log ((n / a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n / a by omega))
        unfold GoldbachMajorArc.Polylog.errorEnvelope
        positivity
      have h := mul_le_mul_of_nonneg_right hrR (mul_nonneg hA0 hEnv0)
      convert h using 1 <;> ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hc a (by omega) haB)
      ((hlong.trans (mul_le_mul_of_nonneg_left hA hrE0)).trans hrE_le)
      (norm_nonneg _) hT
  calc
    _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ‖(lowMoebiusWeight (cutoffU n) a : ℂ) *
          (primeSum (n / a) ((a:ℝ)*((h:ℝ)/(q:ℝ) + β)) -
            dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a:ℝ)*β))‖ :=
      norm_sum_le ..
    _ ≤ _ := sum_le_sum hterm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _ha
      ring

/-- The prime sum is bounded by Chebyshev's `θ`. -/
theorem primeSum_norm_le_theta (N : ℕ) (t : ℝ) :
    ‖primeSum N t‖ ≤ (Chebyshev.theta N : ℝ) := by
  rw [primeSum_eq_goldbachMajorArc]
  unfold GoldbachMajorArc.primeSum
  calc
    _ ≤ ∑ k ∈ Finset.range (N + 1),
        ‖(GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k:ℝ)*t)‖ :=
      norm_sum_le ..
    _ = ∑ k ∈ Finset.range (N + 1), GoldbachMajorArc.primeWeight k := by
      apply Finset.sum_congr rfl
      intro k _hk
      rw [norm_mul, GoldbachMajorArc.phase, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      by_cases hk : k.Prime
      · have hlog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk.one_le)
        simp [GoldbachMajorArc.primeWeight, hk, abs_of_nonneg hlog]
      · simp [GoldbachMajorArc.primeWeight, hk]
    _ = (Chebyshev.theta N : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, sum_filter]
      rfl

/-- Scalar cap for the short model error. -/
def dilatedShortModelErrorCap (n : ℕ) (T : ℝ) : ℝ :=
  ((lowCut n + 1 : ℕ) : ℝ) * T * ((Real.log 4 + 1) * ((cutoffU n + 1 : ℕ) : ℝ))

/-- The short model error is bounded directly, without Siegel–Walfisz. -/
theorem dilatedShortPrimePart_sub_model_norm_le_cap (n q h : ℕ)
    (hq : 0 < q) (β : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) :
    ‖dilatedShortPrimePart n ((h:ℝ)/(q:ℝ) + β) -
      dilatedShortPrimeModel n q h β‖ ≤ dilatedShortModelErrorCap n T := by
  unfold dilatedShortPrimePart dilatedShortPrimeModel dilatedShortModelErrorCap
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hterm (a : ℕ) (ha : a ∈ Finset.Icc (cutoffU n + 1) (lowCut n)) :
      ‖(lowMoebiusWeight (cutoffU n) a : ℂ) *
        (primeSum (cutoffU n) ((a:ℝ)*((h:ℝ)/(q:ℝ) + β)) -
          dilatedLocalMean q a h * GoldbachMajorArc.kernel (cutoffU n) ((a:ℝ)*β))‖ ≤
        T * ((Real.log 4 + 1) * ((cutoffU n + 1 : ℕ) : ℝ)) := by
    obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
    have hmean : ‖dilatedLocalMean q a h‖ ≤ 1 := by
      unfold dilatedLocalMean
      exact BulkCircle.unitMean_norm _ _ (dilatedModulus_pos_dvd hq a).1
    have hmodel : ‖dilatedLocalMean q a h * GoldbachMajorArc.kernel (cutoffU n) ((a:ℝ)*β)‖ ≤
        ((cutoffU n + 1 : ℕ) : ℝ) := by
      rw [norm_mul]
      calc
        _ ≤ 1 * ((cutoffU n + 1 : ℕ) : ℝ) :=
          mul_le_mul hmean (goldbachMajorArc_kernel_norm_le _ _) (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
    have hprime := primeSum_norm_le_theta (cutoffU n) ((a:ℝ)*((h:ℝ)/(q:ℝ) + β))
    have htheta : (Chebyshev.theta (cutoffU n) : ℝ) ≤ Real.log 4 * (cutoffU n : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul (hc a (by omega) haB) _ (norm_nonneg _) hT
    have herr := (norm_sub_le _ _).trans (add_le_add hprime hmodel)
    have herr' : ‖primeSum (cutoffU n) ((a:ℝ)*((h:ℝ)/(q:ℝ) + β)) -
        dilatedLocalMean q a h * GoldbachMajorArc.kernel (cutoffU n) ((a:ℝ)*β)‖ ≤
          (Real.log 4 + 1) * ((cutoffU n + 1 : ℕ) : ℝ) := by
      calc
        _ ≤ (Chebyshev.theta (cutoffU n) : ℝ) + ((cutoffU n + 1 : ℕ) : ℝ) := herr
        _ ≤ Real.log 4 * (cutoffU n : ℝ) + ((cutoffU n + 1 : ℕ) : ℝ) :=
          add_le_add htheta (le_refl _)
        _ ≤ (Real.log 4 + 1) * ((cutoffU n + 1 : ℕ) : ℝ) := by
          have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          push_cast
          nlinarith
    exact herr'
  calc
    _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ‖(lowMoebiusWeight (cutoffU n) a : ℂ) *
          (primeSum (cutoffU n) ((a:ℝ)*((h:ℝ)/(q:ℝ) + β)) -
            dilatedLocalMean q a h * GoldbachMajorArc.kernel (cutoffU n) ((a:ℝ)*β))‖ :=
      norm_sum_le ..
    _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        T * ((Real.log 4 + 1) * ((cutoffU n + 1 : ℕ) : ℝ)) := sum_le_sum hterm
    _ ≤ ∑ _a ∈ Finset.Icc 1 (lowCut n + 1),
        T * ((Real.log 4 + 1) * ((cutoffU n + 1 : ℕ) : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ha _hnot
        have hlog4 : 0 ≤ Real.log 4 + 1 := by positivity
        positivity
    _ = _ := by
      simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
      push_cast
      ring

/-- Sharper linear-error cap separating long, short, and proper-power contributions. -/
def dilatedSharpLinearErrorCap (n R H₀ K : ℕ) (M T : ℝ) : ℝ :=
  dilatedLongModelErrorCap n R H₀ K M T + dilatedShortModelErrorCap n T +
    dilatedPrimePowerCap n T

/-- The prime-part error is bounded by the sharper long/short cap. -/
theorem dilatedPrimePart_sub_model_norm_le_sharp_cap (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ q h R : ℕ, 0 < q → q ≤ longModulusCutoff n → q ≤ R →
        ∀ H₀ : ℕ, ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
        ∀ T : ℝ, 0 ≤ T →
        (∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) →
          ‖dilatedPrimePart n ((h:ℝ)/(q:ℝ) + β) - dilatedPrimeModel n q h β‖ ≤
            dilatedLongModelErrorCap n R H₀ K M T + dilatedShortModelErrorCap n T := by
  obtain ⟨M, hM, hbound⟩ := dilatedLongPrimePart_sub_model_norm_le_cap K
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound] with n hn
  intro q h R hq hqsmall hqRR H₀ β hβ T hT hc
  exact (dilatedPrimePart_sub_model_norm_le_long_short n q h β).trans
    (add_le_add (hn q h R hq hqsmall hqRR H₀ β hβ T hT hc)
      (dilatedShortPrimePart_sub_model_norm_le_cap n q h hq β hT hc))

/-- The full linear error is bounded by the sharper long/short/proper-power cap. -/
theorem actual_sub_dilatedPrimeModel_norm_le_sharp_cap (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ q h R : ℕ, 0 < q → q ≤ longModulusCutoff n → q ≤ R →
        (∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a) →
        ∀ H₀ : ℕ, ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
        ∀ T : ℝ, 0 ≤ T →
        (∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T) →
          ‖plainPolynomial n (tauCoeff n) ((h:ℝ)/(q:ℝ) + β) -
            dilatedPrimeModel n q h β‖ ≤ dilatedSharpLinearErrorCap n R H₀ K M T := by
  obtain ⟨M, hM, hbound⟩ := dilatedPrimePart_sub_model_norm_le_sharp_cap K
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound] with n hn
  intro q h R hq hqsmall hqRR hUa H₀ β hβ T hT hc
  exact (actual_sub_dilatedPrimeModel_norm_le n q h β hUa).trans
    (add_le_add (hn q h R hq hqsmall hqRR H₀ β hβ T hT hc)
      (dilatedPrimePowerPart_norm_le_cap n _ hT hc))

/-- Eventually all three components of the sharper linear-error cap are nonnegative. -/
theorem dilatedSharpLinearErrorCap_eventually_nonneg (K : ℕ) {M T : ℝ}
    (hM : 0 < M) (hT : 0 ≤ T) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ dilatedSharpLinearErrorCap n (Nat.log 2 (n / lowCut n))
      (Nat.log 2 (n / lowCut n)) K M T := by
  filter_upwards [eventually_n_div_lowCut_ge 2, Filter.eventually_ge_atTop 2] with n hN hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hN2a : ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), 2 ≤ n / a := by
    intro a ha
    have ha0 : 0 < a := by have := (Finset.mem_Icc.mp ha).1; omega
    have hB0 : 0 < lowCut n :=
      (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hnR (by norm_num))
    have hprod : 2 * lowCut n ≤ n := (Nat.le_div_iff_mul_le hB0).mp hN
    apply (Nat.le_div_iff_mul_le ha0).mpr
    calc
      2 * a ≤ 2 * lowCut n := Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp ha).2
      _ ≤ n := hprod
  have hE (a : ℕ) (ha : a ∈ Finset.Icc (cutoffU n + 1) (lowCut n)) :
      0 ≤ GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) := by
    have hNpos : 1 ≤ n / a := by have := hN2a a ha; omega
    have hlogN : 0 ≤ Real.log ((n / a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hNpos)
    unfold GoldbachMajorArc.Polylog.errorEnvelope
    positivity
  unfold dilatedSharpLinearErrorCap dilatedLongModelErrorCap dilatedShortModelErrorCap
  have hlong : 0 ≤ T * (Nat.log 2 (n / lowCut n) : ℝ) * (1 + 2 * Real.pi * (Nat.log 2 (n / lowCut n) : ℝ)) *
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) := by
    have hR0 : 0 ≤ (Nat.log 2 (n / lowCut n) : ℝ) := Nat.cast_nonneg _
    have hA0 : 0 ≤ 1 + 2 * Real.pi * (Nat.log 2 (n / lowCut n) : ℝ) := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hT hR0) hA0) (sum_nonneg fun a ha => hE a ha)
  have hshort : 0 ≤ ((lowCut n + 1 : ℕ) : ℝ) * T *
      ((Real.log 4 + 1) * ((cutoffU n + 1 : ℕ) : ℝ)) := by positivity
  exact add_nonneg (add_nonneg hlong hshort) (dilatedPrimePowerCap_nonneg n hT)

/-! ### Milestone 69: proper-prime-power mass -/

/-- Nonprime von Mangoldt weight. -/
def properPrimePowerWeight (b : ℕ) : ℝ :=
  if b.Prime then 0 else ArithmeticFunction.vonMangoldt b

theorem properPrimePowerWeight_nonneg (b : ℕ) : 0 ≤ properPrimePowerWeight b := by
  unfold properPrimePowerWeight
  split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

/-- Proper-prime-power mass is at most `2√N log N`. -/
theorem sum_properPrimePowerWeight_le (N : ℕ) (hn : 1 ≤ N) :
    ∑ b ∈ Finset.Icc 1 N, properPrimePowerWeight b ≤ 2 * Real.sqrt N * Real.log N := by
  have eqn : ∑ b ∈ Finset.Icc 0 N, properPrimePowerWeight b =
      Chebyshev.psi N - Chebyshev.theta N := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : b.Prime
    · simp [properPrimePowerWeight, h, ArithmeticFunction.vonMangoldt_apply_prime h]
    · simp [properPrimePowerWeight, h]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 0 N)
    (fun b hb => Finset.mem_Icc.mpr ⟨Nat.zero_le b, (Finset.mem_Icc.mp hb).2⟩)
    (fun _ _ _ => properPrimePowerWeight_nonneg _)) ?_
  rw [eqn]
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

/-- Coarse scalar cap for all proper-prime-power contributions. -/
def dilatedPrimePowerCoarseCap (n : ℕ) (T : ℝ) : ℝ :=
  2 * T * ((lowCut n + 1 : ℕ) : ℝ) * Real.sqrt n * Real.log n

/-- The weighted proper-power mass has a `√n` logarithmic cap. -/
theorem dilatedPrimePowerCap_le_coarse (n : ℕ) (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T) :
    dilatedPrimePowerCap n T ≤ dilatedPrimePowerCoarseCap n T := by
  unfold dilatedPrimePowerCap dilatedPrimePowerCoarseCap
  calc
    _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        T * (2 * Real.sqrt ((n / a : ℕ) : ℝ) * Real.log ((n / a : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
      have ha0 : 0 < a := by omega
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hBn : lowCut n ≤ n :=
        Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hnR (by norm_num))
      have haN : a ≤ n := haB.trans hBn
      by_cases hzero : n / a = 0
      · simp [hzero, properPrimePowerWeight]
      · have hN : 1 ≤ n / a := Nat.one_le_iff_ne_zero.mpr hzero
        have hproper : (∑ k ∈ Finset.Icc (cutoffU n + 1) (n / a),
            if k.Prime then 0 else ArithmeticFunction.vonMangoldt k) ≤
              2 * Real.sqrt ((n / a : ℕ) : ℝ) * Real.log ((n / a : ℕ) : ℝ) := by
          calc
            _ ≤ ∑ k ∈ Finset.Icc 1 (n / a), properPrimePowerWeight k := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro k hk
                obtain ⟨hkU, hkN⟩ := Finset.mem_Icc.mp hk
                exact Finset.mem_Icc.mpr ⟨by omega, hkN⟩
              · intro k _hk _hnot
                exact properPrimePowerWeight_nonneg k
            _ ≤ _ := sum_properPrimePowerWeight_le _ hN
        exact mul_le_mul_of_nonneg_left hproper hT
    _ ≤ ∑ _a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        T * (2 * Real.sqrt n * Real.log n) := by
      apply sum_le_sum
      intro a _ha
      apply mul_le_mul_of_nonneg_left _ hT
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hN : n / a ≤ n := Nat.div_le_self n a
      have hlog : Real.log ((n / a : ℕ) : ℝ) ≤ Real.log n := by
        by_cases hzero : n / a = 0
        · rw [hzero]
          simp [Real.log_nonneg hnR]
        · exact Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hzero)) (by exact_mod_cast hN)
      have hs : Real.sqrt ((n / a : ℕ) : ℝ) ≤ Real.sqrt n :=
        Real.sqrt_le_sqrt (by exact_mod_cast hN)
      have hs2 : 2 * Real.sqrt ((n / a : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by gcongr
      exact mul_le_mul_of_nonneg hs2 hlog (by positivity) (Real.log_nonneg hnR)
    _ ≤ ∑ _a ∈ Finset.Icc 1 (lowCut n + 1),
        T * (2 * Real.sqrt n * Real.log n) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ha _hnot
        have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
        positivity
    _ = _ := by
      simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
      push_cast
      ring

/-! ### Milestone 70: logarithmic amplitude and long-envelope bounds -/

/-- Reciprocal sum over the short-divisor band is at most the harmonic sum. -/
theorem sum_band_inv_le_harmonic (n : ℕ) :
    ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), (a : ℝ)⁻¹ ≤ (harmonic (lowCut n) : ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ha _hnot
    exact inv_nonneg.mpr (Nat.cast_nonneg a)

/-- The model amplitude has a logarithmic cap, without an extra `B₁` power. -/
theorem dilatedModelAmplitudeCap_le_six (n : ℕ) (hn : 3 ≤ n) {T : ℝ} (hT : 0 ≤ T) :
    dilatedModelAmplitudeCap n T ≤ 6 * T * (n : ℝ) * Real.log n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0R : (0 : ℝ) < n := by positivity
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hBn : lowCut n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hnR (by norm_num))
  have hUB : cutoffU n ≤ lowCut n := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hB0 : 0 < lowCut n := by
    have hn2 : 1 < n := by omega
    apply (Nat.one_le_floor_iff _).mpr
    have h := Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1 / 4)
    exact h
  have hB2 : (lowCut n) ^ 2 ≤ n := by
    have hB : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      (Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ))).trans
        (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (lowCut n)) hB 2
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg n)] at h
    exact_mod_cast h
  have hlong : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      T * (((n / a + 1 : ℕ) : ℝ))) ≤ 2 * T * (n : ℝ) * (harmonic (lowCut n) : ℝ) := by
    calc
      _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          2 * T * (n : ℝ) * (a : ℝ)⁻¹ := by
        apply sum_le_sum
        intro a ha
        obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
        have ha0 : 0 < a := by omega
        have hNa : 1 ≤ n / a := by
          have haN : a ≤ n := haB.trans hBn
          exact Nat.div_pos haN ha0
        have hNaR : (1 : ℝ) ≤ ((n / a : ℕ) : ℝ) := by exact_mod_cast hNa
        calc
          T * (((n / a + 1 : ℕ) : ℝ)) = T * (((n / a : ℕ) : ℝ) + 1) := by push_cast; ring
          _ ≤ T * (2 * ((n / a : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hT
            push_cast
            nlinarith
          _ = 2 * T * ((n / a : ℕ) : ℝ) := by ring
          _ ≤ 2 * T * ((n : ℝ) / (a : ℝ)) := by
            exact mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)
          _ = 2 * T * (n : ℝ) * (a : ℝ)⁻¹ := by push_cast; ring
      _ = 2 * T * (n : ℝ) * ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (a : ℝ)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 2 * T * (n : ℝ) * (harmonic (lowCut n) : ℝ) := by
        exact mul_le_mul_of_nonneg_left (sum_band_inv_le_harmonic n) (by positivity)
  have hshort : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      T * ((cutoffU n + 1 : ℕ) : ℝ)) ≤ 2 * T * (n : ℝ) := by
    calc
      _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          2 * T * (lowCut n : ℝ) := by
        apply sum_le_sum
        intro a _ha
        have hU : ((cutoffU n + 1 : ℕ) : ℝ) ≤ 2 * (lowCut n : ℝ) := by
          push_cast
          have hB : (1 : ℝ) ≤ lowCut n := by exact_mod_cast hB0
          exact_mod_cast (show cutoffU n + 1 ≤ 2 * lowCut n by omega)
        convert mul_le_mul_of_nonneg_left hU hT using 1 <;> ring
      _ ≤ (lowCut n : ℝ) * (2 * T * (lowCut n : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard : (Finset.Icc (cutoffU n + 1) (lowCut n)).card ≤ lowCut n := by
          rw [Nat.card_Icc]
          omega
        exact_mod_cast hcard
      _ = 2 * T * (((lowCut n) ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 * T * (n : ℝ) := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB2) (by positivity)
  unfold dilatedModelAmplitudeCap
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hH : (harmonic (lowCut n) : ℝ) ≤ 2 * Real.log n := by
    have hlogB : Real.log (lowCut n) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hB0) (by exact_mod_cast hBn)
    have hlog2 : 1 < Real.log n := by
      have hlog3 : 1 < Real.log 3 := by
        simpa only [Real.log_exp] using
          (Real.log_lt_log_iff (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3)).mpr Real.exp_one_lt_three
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hmono : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) h3
      exact hlog3.trans_le hmono
    calc
      _ ≤ 1 + Real.log (lowCut n) := harmonic_le_one_add_log _
      _ ≤ 1 + Real.log n := add_le_add (le_refl 1) hlogB
      _ ≤ 2 * Real.log n := by nlinarith
  have hlog2 : 1 < Real.log n := by
    have hlog3 : 1 < Real.log 3 := by
      simpa only [Real.log_exp] using
        (Real.log_lt_log_iff (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3)).mpr Real.exp_one_lt_three
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hmono : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) h3
    exact hlog3.trans_le hmono
  calc
    _ ≤ 2 * T * (n : ℝ) * (harmonic (lowCut n) : ℝ) + 2 * T * (n : ℝ) := add_le_add hlong hshort
    _ ≤ 2 * T * (n : ℝ) * (2 * Real.log n) + 2 * T * (n : ℝ) := by gcongr
    _ ≤ 6 * T * (n : ℝ) * Real.log n := by
      have hTn : 0 ≤ T * (n : ℝ) := mul_nonneg hT (Nat.cast_nonneg n)
      nlinarith

/-- Main and secondary bounds for the long-envelope sum. -/
def longEnvelopeCap (n K : ℕ) (M : ℝ) : ℝ :=
  M * 2 ^ (K+1) * (n : ℝ) * (harmonic (lowCut n) : ℝ) *
      (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) +
    (lowCut n : ℝ) *
      (8 * (Real.log n)^2 + 2 * Real.sqrt n * Real.log n + 1 +
        (Real.log 4 + 1) * (Real.sqrt n + 1))

/-- The long-envelope sum has a main harmonic term and a coarse secondary term. -/
theorem longEnvelopeSum_le (K : ℕ) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) ≤ longEnvelopeCap n K M := by
  filter_upwards [eventually_n_div_lowCut_ge 2, Filter.eventually_ge_atTop 3] with n hN hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hB0 : 0 < lowCut n := by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_rpow hnR (by norm_num)
  have hBn : lowCut n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hnR (by norm_num))
  have hUB : cutoffU n ≤ lowCut n := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hlogBpos : 0 < Real.log ((n / lowCut n : ℕ) : ℝ) := by
    have hpos : 1 < ((n / lowCut n : ℕ) : ℝ) := by exact_mod_cast (show 1 < n / lowCut n by omega)
    exact Real.log_pos hpos
  have hN2a : ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), 2 ≤ n / a := by
    intro a ha
    have ha0 : 0 < a := by have := (Finset.mem_Icc.mp ha).1; omega
    have hNA : n / lowCut n ≤ n / a := Nat.div_le_div_left (Finset.mem_Icc.mp ha).2 ha0
    exact hN.trans hNA
  have hmain : ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      M * 2 ^ (K+1) * ((n / a : ℕ) : ℝ) / (Real.log ((n / a : ℕ) : ℝ)) ^ (K+1) ≤
        M * 2 ^ (K+1) * (n : ℝ) * (harmonic (lowCut n) : ℝ) *
          (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) := by
    calc
      _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          M * 2 ^ (K+1) * ((n : ℝ) / (a : ℝ)) *
            (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
        have ha0 : 0 < a := by omega
        have hlogle : Real.log ((n / lowCut n : ℕ) : ℝ) ≤ Real.log ((n / a : ℕ) : ℝ) := by
          apply Real.log_le_log (by exact_mod_cast (show 0 < n / lowCut n by omega))
          exact_mod_cast (Nat.div_le_div_left haB ha0)
        have hpow : (Real.log ((n / a : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) ≤
            (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hlogBpos hlogle (neg_nonpos.mpr (by positivity))
        have hNcast : ((n / a : ℕ) : ℝ) ≤ (n : ℝ) / (a : ℝ) := Nat.cast_div_le
        have hnon : 0 ≤ M * 2 ^ (K+1) := by positivity
        have hprod := mul_le_mul hNcast hpow (by positivity) (by positivity)
        rw [Real.rpow_neg (by positivity) (K+1 : ℝ)] at hprod
        have hpowNat : (Real.log ((n / a : ℕ) : ℝ)) ^ (K+1 : ℝ) =
            (Real.log ((n / a : ℕ) : ℝ)) ^ (K+1) := by
          rw [show (K+1 : ℝ) = (((K+1 : ℕ)) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hpowNat] at hprod
        simpa only [mul_assoc, div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hprod hnon
      _ = M * 2 ^ (K+1) * (n : ℝ) *
          (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) *
          ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), (a : ℝ)⁻¹ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _ha
        push_cast
        ring
      _ ≤ _ := by
        have hc : 0 ≤ M * 2 ^ (K+1) * (n : ℝ) *
            (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) := by positivity
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left (sum_band_inv_le_harmonic n) hc
  have hsecondary : ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      ((2 * (4 : ℝ)) * (Real.log ((n / a : ℕ) : ℝ))^2 +
        2 * Real.sqrt ((n / a : ℕ) : ℝ) * Real.log ((n / a : ℕ) : ℝ) + 1 +
          (Real.log 4 + 1) * (Real.sqrt ((n / a : ℕ) : ℝ) + 1)) ≤
      (lowCut n : ℝ) *
        (8 * (Real.log n)^2 + 2 * Real.sqrt n * Real.log n + 1 +
          (Real.log 4 + 1) * (Real.sqrt n + 1)) := by
    calc
      _ ≤ ∑ _a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (8 * (Real.log n)^2 + 2 * Real.sqrt n * Real.log n + 1 +
            (Real.log 4 + 1) * (Real.sqrt n + 1)) := by
        apply sum_le_sum
        intro a ha
        have hN2 := hN2a a ha
        have hNle : n / a ≤ n := Nat.div_le_self n a
        have hlogN : Real.log ((n / a : ℕ) : ℝ) ≤ Real.log n :=
          Real.log_le_log (by exact_mod_cast (show 0 < n / a by omega)) (by exact_mod_cast hNle)
        have hsqrt : Real.sqrt ((n / a : ℕ) : ℝ) ≤ Real.sqrt n :=
          Real.sqrt_le_sqrt (by exact_mod_cast hNle)
        have hlogN0 : 0 ≤ Real.log ((n / a : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ n / a by omega))
        have hlog2 : (Real.log ((n / a : ℕ) : ℝ))^2 ≤ (Real.log n)^2 :=
          pow_le_pow_left₀ hlogN0 hlogN 2
        have hmul : 2 * Real.sqrt ((n / a : ℕ) : ℝ) * Real.log ((n / a : ℕ) : ℝ) ≤
            2 * Real.sqrt n * Real.log n := by
          have h2sqrt : 2 * Real.sqrt ((n / a : ℕ) : ℝ) ≤ 2 * Real.sqrt n :=
            mul_le_mul_of_nonneg_left hsqrt (by norm_num)
          exact mul_le_mul_of_nonneg h2sqrt hlogN (by positivity) hlog
        have hsqrt1 : Real.sqrt ((n / a : ℕ) : ℝ) + 1 ≤ Real.sqrt n + 1 :=
          add_le_add hsqrt (le_refl 1)
        have hleft : (2 * (4 : ℝ)) * (Real.log ((n / a : ℕ) : ℝ))^2 ≤
            8 * (Real.log n)^2 := by
          calc
            _ = 8 * (Real.log ((n / a : ℕ) : ℝ))^2 := by norm_num
            _ ≤ _ := by gcongr
        have hlast : (Real.log 4 + 1) * (Real.sqrt ((n / a : ℕ) : ℝ) + 1) ≤
            (Real.log 4 + 1) * (Real.sqrt n + 1) := by gcongr
        gcongr
      _ = ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) *
          (8 * (Real.log n)^2 + 2 * Real.sqrt n * Real.log n + 1 +
            (Real.log 4 + 1) * (Real.sqrt n + 1)) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        have hcard : (Finset.Icc (cutoffU n + 1) (lowCut n)).card ≤ lowCut n := by
          rw [Nat.card_Icc]
          omega
        have hcardR : ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) ≤
            (lowCut n : ℝ) := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardR (by positivity)
  unfold longEnvelopeCap
  calc
    _ = (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          M * 2 ^ (K+1) * ((n / a : ℕ) : ℝ) /
            (Real.log ((n / a : ℕ) : ℝ)) ^ (K+1)) +
        ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ((2 * (4 : ℝ)) * (Real.log ((n / a : ℕ) : ℝ))^2 +
            2 * Real.sqrt ((n / a : ℕ) : ℝ) * Real.log ((n / a : ℕ) : ℝ) + 1 +
              (Real.log 4 + 1) * (Real.sqrt ((n / a : ℕ) : ℝ) + 1)) := by
      simp only [GoldbachMajorArc.Polylog.errorEnvelope, add_assoc]
      rw [Finset.sum_add_distrib]
      norm_num
    _ ≤ _ := add_le_add hmain hsecondary

/-- Total actual-plus-model amplitude is at most `8Tn log n`. -/
theorem dilatedInnerAmplitudeCap_le_eight (n : ℕ) (hn : 3 ≤ n) {T : ℝ} (hT : 0 ≤ T) :
    dilatedInnerAmplitudeCap n T ≤ 8 * T * (n : ℝ) * Real.log n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnR
  unfold dilatedInnerAmplitudeCap
  calc
    _ ≤ 2 * (n : ℝ) * T * Real.log n + 6 * T * (n : ℝ) * Real.log n := by
      apply add_le_add
      · calc
          ((n + 1 : ℕ) : ℝ) * T * Real.log n ≤ (2 * (n : ℕ) : ℝ) * T * Real.log n := by
            gcongr
            norm_cast
            omega
          _ = 2 * (n : ℝ) * T * Real.log n := by push_cast; ring
      · exact dilatedModelAmplitudeCap_le_six n hn hT
    _ = 8 * T * (n : ℝ) * Real.log n := by ring

/-! ### Milestone 71: divisor-weighted caps -/

/-- The divisor reciprocal sum is bounded by the square of the real harmonic sum. -/
theorem sum_card_divisors_div_le_harmonic_sq (B : ℕ) :
    (∑ q ∈ Finset.Icc 1 B, (q.divisors.card : ℝ) / (q : ℝ)) ≤
      (∑ q ∈ Finset.Icc 1 B, (q : ℝ)⁻¹) ^ 2 := by
  classical
  let F (p : ℕ × ℕ) : ℝ := (1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ))
  let S := Finset.Icc 1 B
  have heq (q : ℕ) (hq : q ∈ S) :
      (q.divisors.card : ℝ) / q = ∑ p ∈ q.divisorsAntidiagonal, F p := by
    change _ = ∑ p ∈ q.divisorsAntidiagonal, 1 / (p.1 : ℝ) * (1 / (p.2 : ℝ))
    rw [Nat.sum_divisorsAntidiagonal (fun x y => 1 / (x : ℝ) * (1 / (y : ℝ)))]
    calc
      _ = ∑ _d ∈ q.divisors, 1 / (q : ℝ) := by simp [div_eq_mul_inv, nsmul_eq_mul]
      _ = _ := by
        apply sum_congr rfl
        intro d hd
        have hprod : (d : ℝ) * ((q / d : ℕ) : ℝ) = q := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
        rw [one_div_mul_one_div, hprod]
  have hdisj : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro q _ r _ hqr
    apply disjoint_left.mpr
    intro p hp hp'
    exact hqr ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hp').1)
  have hsub : S.biUnion Nat.divisorsAntidiagonal ⊆ S ×ˢ S := by
    intro p hp
    obtain ⟨q, hq, hp⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2⟩ := mem_Icc.mp hq
    obtain ⟨he, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hpos : 0 < p.1 * p.2 := he ▸ h1
    have ha : 0 < p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos.ne')
    have hb : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hpos.ne')
    have ha' : p.1 ≤ q := by rw [← he]; exact Nat.le_mul_of_pos_right _ hb
    have hb' : p.2 ≤ q := by rw [← he, mul_comm]; exact Nat.le_mul_of_pos_right _ ha
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha, ha'.trans h2⟩, mem_Icc.mpr ⟨hb, hb'.trans h2⟩⟩
  calc
    _ = ∑ q ∈ S, ∑ p ∈ q.divisorsAntidiagonal, F p := sum_congr rfl heq
    _ = ∑ p ∈ S.biUnion Nat.divisorsAntidiagonal, F p := (sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ S ×ˢ S, F p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [F]; positivity)
    _ = _ := by
      simp [F, S, sq, sum_product, sum_mul, mul_sum, div_eq_mul_inv]
      rw [sum_comm]

/-- A coarse linear-weight bound for the summatory divisor function. -/
theorem sum_card_divisors_le_sq (B : ℕ) :
    (∑ a ∈ Finset.Icc 1 B, (a.divisors.card : ℝ)) ≤ (B : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _a ∈ Finset.Icc 1 B, (B : ℝ) := by
      apply sum_le_sum
      intro a ha
      have h₁ : (a.divisors.card : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast Nat.card_divisors_le_self a
      exact h₁.trans (by exact_mod_cast (Finset.mem_Icc.mp ha).2)
    _ = (B : ℝ) ^ 2 := by simp [sq]

/-- The band divisor reciprocal sum is at most the full harmonic square. -/
theorem sum_band_card_divisors_div_le_harmonic_sq (n : ℕ) :
    (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (a.divisors.card : ℝ) / (a : ℝ)) ≤
        (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 (lowCut n), (a.divisors.card : ℝ) / (a : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
        exact Finset.mem_Icc.mpr ⟨by omega, haB⟩
      · intro a _ _
        positivity
    _ ≤ _ := sum_card_divisors_div_le_harmonic_sq _

/-- The band summatory divisor weight is at most `B₁²`. -/
theorem sum_band_card_divisors_le_lowCut_sq (n : ℕ) :
    (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), (a.divisors.card : ℝ)) ≤
      (lowCut n : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 (lowCut n), (a.divisors.card : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
        exact Finset.mem_Icc.mpr ⟨by omega, haB⟩
      · intro a _ _
        positivity
    _ ≤ _ := sum_card_divisors_le_sq _

/-- The square-root reciprocal divisor sum has a coarse `B√B` bound. -/
theorem sum_card_divisors_div_sqrt_le (B : ℕ) :
    (∑ a ∈ Finset.Icc 1 B, (a.divisors.card : ℝ) / Real.sqrt a) ≤
      (B : ℝ) * Real.sqrt B := by
  calc
    _ ≤ ∑ _a ∈ Finset.Icc 1 B, Real.sqrt B := by
      apply sum_le_sum
      intro a ha
      obtain ⟨ha0, haB⟩ := Finset.mem_Icc.mp ha
      have hspos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ha0)
      have hd : (a.divisors.card : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast Nat.card_divisors_le_self a
      have hsquare : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg a)
      have hdiv : (a.divisors.card : ℝ) / Real.sqrt a ≤ Real.sqrt a := by
        apply (div_le_iff₀ hspos).mpr
        exact hd.trans_eq hsquare.symm
      exact hdiv.trans (Real.sqrt_le_sqrt (by exact_mod_cast haB))
    _ = _ := by simp

/-- Band version of the square-root reciprocal divisor bound. -/
theorem sum_band_card_divisors_div_sqrt_le (n : ℕ) :
    (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (a.divisors.card : ℝ) / Real.sqrt a) ≤ (lowCut n : ℝ) * Real.sqrt (lowCut n) := by
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 (lowCut n), (a.divisors.card : ℝ) / Real.sqrt a := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
        exact Finset.mem_Icc.mpr ⟨by omega, haB⟩
      · intro a _ _
        positivity
    _ ≤ _ := sum_card_divisors_div_sqrt_le _

/-- Moving a square-root atom length onto the divisor reciprocal weight. -/
theorem card_divisors_mul_sqrt_div_le (n a : ℕ) (ha : 0 < a) :
    (a.divisors.card : ℝ) * Real.sqrt ((n / a : ℕ) : ℝ) ≤
      Real.sqrt n * ((a.divisors.card : ℝ) / Real.sqrt a) := by
  have hsa : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ha)
  have hprod : a * (n / a) ≤ n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self n a
  have hmul : Real.sqrt (a : ℝ) * Real.sqrt ((n / a : ℕ) : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg a)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hprod)
  calc
    (a.divisors.card : ℝ) * Real.sqrt ((n / a : ℕ) : ℝ) =
        ((a.divisors.card : ℝ) / Real.sqrt a) *
          (Real.sqrt a * Real.sqrt ((n / a : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hsa]
    _ ≤ ((a.divisors.card : ℝ) / Real.sqrt a) * Real.sqrt n :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = _ := by ring

/-- Model amplitude with the divisor weight kept inside the band sum. -/
def dilatedDivisorModelAmplitudeCap (n : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (a.divisors.card : ℝ) * (((n / a + 1 : ℕ) : ℝ) + ((cutoffU n + 1 : ℕ) : ℝ))

/-- Pointwise model bound using `|c_U(a)| ≤ d(a)`. -/
theorem dilatedPrimeModel_norm_le_divisorCap (n q h : ℕ) (hq : 0 < q) (β : ℝ) :
    ‖dilatedPrimeModel n q h β‖ ≤ dilatedDivisorModelAmplitudeCap n := by
  unfold dilatedPrimeModel dilatedDivisorModelAmplitudeCap
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro a ha
  obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
  have hmean : ‖dilatedLocalMean q a h‖ ≤ 1 := by
    unfold dilatedLocalMean
    exact BulkCircle.unitMean_norm _ _ (dilatedModulus_pos_dvd hq a).1
  have hmain : ‖dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β)‖ ≤
      ((n / a + 1 : ℕ) : ℝ) := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ((n / a + 1 : ℕ) : ℝ) :=
        mul_le_mul hmean (goldbachMajorArc_kernel_norm_le _ _) (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hshort : ‖dilatedLocalMean q a h * GoldbachMajorArc.kernel (cutoffU n) ((a : ℝ) * β)‖ ≤
      ((cutoffU n + 1 : ℕ) : ℝ) := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ((cutoffU n + 1 : ℕ) : ℝ) :=
        mul_le_mul hmean (goldbachMajorArc_kernel_norm_le _ _) (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul (abs_lowMoebiusWeight_le (cutoffU n) a) _
    (norm_nonneg _) (Nat.cast_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add hmain hshort)

/-- The weighted model amplitude is `O(n log² n)` up to a smaller short term. -/
theorem dilatedDivisorModelAmplitudeCap_le (n : ℕ) (hn : 3 ≤ n) :
    dilatedDivisorModelAmplitudeCap n ≤
      2 * (n : ℝ) * (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2 +
        (lowCut n : ℝ) ^ 2 * ((cutoffU n + 1 : ℕ) : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hBn : lowCut n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hnR (by norm_num))
  have hlong : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (a.divisors.card : ℝ) * (((n / a + 1 : ℕ) : ℝ))) ≤
        2 * (n : ℝ) * (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (a.divisors.card : ℝ) / (a : ℝ)) := by
    calc
      _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          2 * (n : ℝ) * ((a.divisors.card : ℝ) / (a : ℝ)) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
        have ha0 : 0 < a := by omega
        have hNa : 1 ≤ n / a := Nat.div_pos (haB.trans hBn) ha0
        have hNaR : (1 : ℝ) ≤ ((n / a : ℕ) : ℝ) := by exact_mod_cast hNa
        have hNcast : ((n / a : ℕ) : ℝ) ≤ (n : ℝ) / (a : ℝ) := Nat.cast_div_le
        calc
          (a.divisors.card : ℝ) * (((n / a + 1 : ℕ) : ℝ)) =
              (a.divisors.card : ℝ) * (((n / a : ℕ) : ℝ) + 1) := by push_cast; ring
          _ ≤ (a.divisors.card : ℝ) * (2 * ((n / a : ℕ) : ℝ)) := by gcongr; nlinarith
          _ ≤ (a.divisors.card : ℝ) * (2 * ((n : ℝ) / (a : ℝ))) := by gcongr
          _ = 2 * (n : ℝ) * ((a.divisors.card : ℝ) / (a : ℝ)) := by
            field_simp
      _ = _ := by rw [Finset.mul_sum]
  have hshort : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (a.divisors.card : ℝ) * ((cutoffU n + 1 : ℕ) : ℝ)) ≤
        (lowCut n : ℝ) ^ 2 * ((cutoffU n + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_band_card_divisors_le_lowCut_sq n) (by positivity)
  unfold dilatedDivisorModelAmplitudeCap
  simp_rw [mul_add, Finset.sum_add_distrib]
  exact add_le_add
    (hlong.trans (mul_le_mul_of_nonneg_left
      (sum_band_card_divisors_div_le_harmonic_sq n) (by positivity))) hshort

/-- Long model error with divisor weights retained in the envelope sum. -/
def dilatedDivisorLongModelErrorCap (n R H₀ K : ℕ) (M : ℝ) : ℝ :=
  (R : ℝ) * (1 + 2 * Real.pi * (H₀ : ℝ)) *
    ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (a.divisors.card : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a)

/-- Divisor-weighted version of the long-atom model error bound. -/
theorem dilatedLongPrimePart_sub_model_norm_le_divisorCap (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ q h R : ℕ, 0 < q → q ≤ longModulusCutoff n → q ≤ R →
        ∀ H₀ : ℕ, ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
          ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
            dilatedLongPrimeModel n q h β‖ ≤ dilatedDivisorLongModelErrorCap n R H₀ K M := by
  obtain ⟨M, hM, hbound⟩ := dilated_primeSum_long_model_error_uniform K
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound, Filter.eventually_ge_atTop 2, eventually_n_div_lowCut_ge 2] with n hn hn2 hN2
  intro q h R hq hqsmall hqRR H₀ β hβ
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < n := by exact_mod_cast hnR
  have hA0 : 0 ≤ 1 + 2 * Real.pi * (H₀ : ℝ) := by positivity
  have hρ : 0 ≤ innerArcRadius n q H₀ := (innerArcRadius_nonneg_le n q H₀).1
  have hβabs : |β| ≤ innerArcRadius n q H₀ := by
    rw [Set.uIoc_of_le (by linarith : -innerArcRadius n q H₀ ≤ innerArcRadius n q H₀)] at hβ
    exact abs_le.mpr ⟨by linarith [hβ.1], hβ.2⟩
  unfold dilatedLongPrimePart dilatedLongPrimeModel dilatedDivisorLongModelErrorCap
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hterm (a : ℕ) (ha : a ∈ Finset.Icc (cutoffU n + 1) (lowCut n)) :
      ‖(lowMoebiusWeight (cutoffU n) a : ℂ) *
        (primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
          dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β))‖ ≤
        (a.divisors.card : ℝ) * ((R : ℝ) * (1 + 2 * Real.pi * (H₀ : ℝ)) *
          GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a)) := by
    obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
    have ha0 : 0 < a := by omega
    have hNa : (n / a) * a ≤ n := Nat.div_mul_le_self n a
    have hlong := hn q a h hq hqsmall ha0 haB β
    have hA := inner_atom_amplification_le n q H₀ (n / a) a hn0 hq hNa β hβabs
    have hN2a : 2 ≤ n / a := hN2.trans (Nat.div_le_div_left haB ha0)
    have hlogN : 0 ≤ Real.log ((n / a : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n / a by omega))
    have hEnv0 : 0 ≤ GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) := by
      unfold GoldbachMajorArc.Polylog.errorEnvelope
      positivity
    have hrE0 : 0 ≤ (dilatedModulus q a : ℝ) *
        GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) := by positivity
    have hrR : (dilatedModulus q a : ℝ) ≤ R := by
      exact_mod_cast (Nat.div_le_self q (Nat.gcd a q)).trans hqRR
    have hrE_le : (dilatedModulus q a : ℝ) *
        GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) *
          (1 + 2 * Real.pi * (H₀ : ℝ)) ≤
            (R : ℝ) * (1 + 2 * Real.pi * (H₀ : ℝ)) *
              GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) := by
      have h := mul_le_mul_of_nonneg_right hrR (mul_nonneg hA0 hEnv0)
      convert h using 1 <;> ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (abs_lowMoebiusWeight_le (cutoffU n) a)
      ((hlong.trans (mul_le_mul_of_nonneg_left hA hrE0)).trans hrE_le)
      (norm_nonneg _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ‖(lowMoebiusWeight (cutoffU n) a : ℂ) *
          (primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
            dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β))‖ :=
      norm_sum_le ..
    _ ≤ _ := sum_le_sum hterm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _ha
      ring

/-- Main term of the divisor-weighted long envelope. -/
def divisorLongEnvelopeMain (n K : ℕ) (M : ℝ) : ℝ :=
  M * 2 ^ (K+1) * (n : ℝ) * (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2 *
    (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(K+1 : ℝ))

/-- Non-root secondary term of the divisor-weighted long envelope. -/
def divisorLongEnvelopeNonroot (n : ℕ) : ℝ :=
  (lowCut n : ℝ) ^ 2 * (8 * (Real.log n)^2 + 1 + (Real.log 4 + 1))

/-- Root secondary term of the divisor-weighted long envelope. -/
def divisorLongEnvelopeRoot (n : ℕ) : ℝ :=
  ((lowCut n : ℝ) * Real.sqrt (lowCut n)) *
    (2 * Real.sqrt n * Real.log n + (Real.log 4 + 1) * Real.sqrt n)

/-- Explicit cap for the divisor-weighted long-envelope sum. -/
def divisorLongEnvelopeCap (n K : ℕ) (M : ℝ) : ℝ :=
  divisorLongEnvelopeMain n K M + divisorLongEnvelopeNonroot n + divisorLongEnvelopeRoot n

/-- The divisor-weighted envelope has harmonic-square main term and `O(n^(7/8+o(1)))` secondary term. -/
theorem divisorLongEnvelopeSum_le (K : ℕ) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (a.divisors.card : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope 1 K M (n / a) ≤
          divisorLongEnvelopeCap n K M := by
  filter_upwards [eventually_n_div_lowCut_ge 2, Filter.eventually_ge_atTop 3] with n hN hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hB0 : 0 < lowCut n := by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_rpow hnR (by norm_num)
  have hBn : lowCut n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hnR (by norm_num))
  have hlogBpos : 0 < Real.log ((n / lowCut n : ℕ) : ℝ) := by
    have hpos : 1 < ((n / lowCut n : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < n / lowCut n by omega)
    exact Real.log_pos hpos
  have hN2a : ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), 2 ≤ n / a := by
    intro a ha
    have ha0 : 0 < a := by have := (Finset.mem_Icc.mp ha).1; omega
    exact hN.trans (Nat.div_le_div_left (Finset.mem_Icc.mp ha).2 ha0)
  have hmain : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (a.divisors.card : ℝ) * (M * 2 ^ (K+1) * ((n / a : ℕ) : ℝ) /
        (Real.log ((n / a : ℕ) : ℝ)) ^ (K+1))) ≤
      M * 2 ^ (K+1) * (n : ℝ) * (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2 *
        (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) := by
    calc
      _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          M * 2 ^ (K+1) * (n : ℝ) * ((a.divisors.card : ℝ) / (a : ℝ)) *
            (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
        have ha0 : 0 < a := by omega
        have hlogle : Real.log ((n / lowCut n : ℕ) : ℝ) ≤ Real.log ((n / a : ℕ) : ℝ) := by
          apply Real.log_le_log (by exact_mod_cast (show 0 < n / lowCut n by omega))
          exact_mod_cast (Nat.div_le_div_left haB ha0)
        have hpow : (Real.log ((n / a : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) ≤
            (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hlogBpos hlogle (neg_nonpos.mpr (by positivity))
        have hNcast : ((n / a : ℕ) : ℝ) ≤ (n : ℝ) / (a : ℝ) := Nat.cast_div_le
        have hnon : 0 ≤ M * 2 ^ (K+1) := by positivity
        have hprod := mul_le_mul hNcast hpow (by positivity) (by positivity)
        rw [Real.rpow_neg (by positivity) (K+1 : ℝ)] at hprod
        have hpowNat : (Real.log ((n / a : ℕ) : ℝ)) ^ (K+1 : ℝ) =
            (Real.log ((n / a : ℕ) : ℝ)) ^ (K+1) := by
          rw [show (K+1 : ℝ) = (((K+1 : ℕ)) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hpowNat] at hprod
        have hweighted := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hprod hnon) (Nat.cast_nonneg a.divisors.card)
        simpa only [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hweighted
      _ = M * 2 ^ (K+1) * (n : ℝ) *
          (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) *
          ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
            (a.divisors.card : ℝ) / (a : ℝ) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _ha
        ring
      _ ≤ _ := by
        have hc : 0 ≤ M * 2 ^ (K+1) * (n : ℝ) *
            (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(K+1 : ℝ)) := by positivity
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left (sum_band_card_divisors_div_le_harmonic_sq n) hc
  have hsecondary : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (a.divisors.card : ℝ) * ((2 * (4 : ℝ)) * (Real.log ((n / a : ℕ) : ℝ))^2 +
        2 * Real.sqrt ((n / a : ℕ) : ℝ) * Real.log ((n / a : ℕ) : ℝ) + 1 +
          (Real.log 4 + 1) * (Real.sqrt ((n / a : ℕ) : ℝ) + 1))) ≤
      (lowCut n : ℝ) ^ 2 * (8 * (Real.log n)^2 + 1 + (Real.log 4 + 1)) +
        ((lowCut n : ℝ) * Real.sqrt (lowCut n)) *
          (2 * Real.sqrt n * Real.log n + (Real.log 4 + 1) * Real.sqrt n) := by
    have hnon : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (a.divisors.card : ℝ) * (8 * (Real.log ((n / a : ℕ) : ℝ))^2 + 1 +
          (Real.log 4 + 1))) ≤
        (lowCut n : ℝ) ^ 2 * (8 * (Real.log n)^2 + 1 + (Real.log 4 + 1)) := by
      calc
        _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
            (a.divisors.card : ℝ) * (8 * (Real.log n)^2 + 1 + (Real.log 4 + 1)) := by
          apply sum_le_sum
          intro a ha
          have hN2 := hN2a a ha
          have hNle : n / a ≤ n := Nat.div_le_self n a
          have hlogN : Real.log ((n / a : ℕ) : ℝ) ≤ Real.log n :=
            Real.log_le_log (by exact_mod_cast (show 0 < n / a by omega)) (by exact_mod_cast hNle)
          have hlogN0 : 0 ≤ Real.log ((n / a : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ n / a by omega))
          have hlog2 : (Real.log ((n / a : ℕ) : ℝ))^2 ≤ (Real.log n)^2 :=
            pow_le_pow_left₀ hlogN0 hlogN 2
          gcongr
        _ = (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), (a.divisors.card : ℝ)) *
            (8 * (Real.log n)^2 + 1 + (Real.log 4 + 1)) := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (sum_band_card_divisors_le_lowCut_sq n) (by positivity)
    have hroot : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (a.divisors.card : ℝ) * (2 * Real.sqrt ((n / a : ℕ) : ℝ) *
            Real.log ((n / a : ℕ) : ℝ) +
          (Real.log 4 + 1) * Real.sqrt ((n / a : ℕ) : ℝ))) ≤
        ((lowCut n : ℝ) * Real.sqrt (lowCut n)) *
          (2 * Real.sqrt n * Real.log n + (Real.log 4 + 1) * Real.sqrt n) := by
      calc
        _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
            ((a.divisors.card : ℝ) / Real.sqrt a) *
              (2 * Real.sqrt n * Real.log n + (Real.log 4 + 1) * Real.sqrt n) := by
          apply sum_le_sum
          intro a ha
          have ha0 : 0 < a := by have := (Finset.mem_Icc.mp ha).1; omega
          have hN2 := hN2a a ha
          have hNle : n / a ≤ n := Nat.div_le_self n a
          have hlogN : Real.log ((n / a : ℕ) : ℝ) ≤ Real.log n :=
            Real.log_le_log (by exact_mod_cast (show 0 < n / a by omega)) (by exact_mod_cast hNle)
          have hlogN0 : 0 ≤ Real.log ((n / a : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ n / a by omega))
          have hroot := card_divisors_mul_sqrt_div_le n a ha0
          have h2 := mul_le_mul hroot hlogN hlogN0 (by positivity)
          have hlogpart : (a.divisors.card : ℝ) *
              (2 * Real.sqrt ((n / a : ℕ) : ℝ) * Real.log ((n / a : ℕ) : ℝ)) ≤
              ((a.divisors.card : ℝ) / Real.sqrt a) * (2 * Real.sqrt n * Real.log n) := by
            convert mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 by norm_num) using 1 <;> ring
          have hconst : (a.divisors.card : ℝ) *
              ((Real.log 4 + 1) * Real.sqrt ((n / a : ℕ) : ℝ)) ≤
              ((a.divisors.card : ℝ) / Real.sqrt a) * ((Real.log 4 + 1) * Real.sqrt n) := by
            convert mul_le_mul_of_nonneg_left hroot (show (0 : ℝ) ≤ Real.log 4 + 1 by positivity) using 1 <;> ring
          simpa only [mul_add] using add_le_add hlogpart hconst
        _ = (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
            (a.divisors.card : ℝ) / Real.sqrt a) *
              (2 * Real.sqrt n * Real.log n + (Real.log 4 + 1) * Real.sqrt n) := by
          rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (sum_band_card_divisors_div_sqrt_le n) (by positivity)
    calc
      _ = (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (a.divisors.card : ℝ) * (8 * (Real.log ((n / a : ℕ) : ℝ))^2 + 1 +
            (Real.log 4 + 1))) +
        ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (a.divisors.card : ℝ) * (2 * Real.sqrt ((n / a : ℕ) : ℝ) *
              Real.log ((n / a : ℕ) : ℝ) +
            (Real.log 4 + 1) * Real.sqrt ((n / a : ℕ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _ha
        ring
      _ ≤ _ := add_le_add hnon hroot
  unfold divisorLongEnvelopeCap divisorLongEnvelopeMain divisorLongEnvelopeNonroot
    divisorLongEnvelopeRoot
  calc
    _ = (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (a.divisors.card : ℝ) * (M * 2 ^ (K+1) * ((n / a : ℕ) : ℝ) /
            (Real.log ((n / a : ℕ) : ℝ)) ^ (K+1))) +
        ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (a.divisors.card : ℝ) * ((2 * (4 : ℝ)) * (Real.log ((n / a : ℕ) : ℝ))^2 +
            2 * Real.sqrt ((n / a : ℕ) : ℝ) * Real.log ((n / a : ℕ) : ℝ) + 1 +
              (Real.log 4 + 1) * (Real.sqrt ((n / a : ℕ) : ℝ) + 1)) := by
      simp only [GoldbachMajorArc.Polylog.errorEnvelope, mul_add, Finset.sum_add_distrib, add_assoc]
      norm_num
    _ ≤ _ := by simpa only [add_assoc] using add_le_add hmain hsecondary

/-- Short model error with divisor weights. -/
def dilatedDivisorShortModelErrorCap (n : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (a.divisors.card : ℝ) * ((Real.log 4 + 1) * ((cutoffU n + 1 : ℕ) : ℝ))

/-- The divisor-weighted short error needs no progression estimate. -/
theorem dilatedShortPrimePart_sub_model_norm_le_divisorCap (n q h : ℕ)
    (hq : 0 < q) (β : ℝ) :
    ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
      dilatedShortPrimeModel n q h β‖ ≤ dilatedDivisorShortModelErrorCap n := by
  unfold dilatedShortPrimePart dilatedShortPrimeModel dilatedDivisorShortModelErrorCap
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hterm (a : ℕ) (ha : a ∈ Finset.Icc (cutoffU n + 1) (lowCut n)) :
      ‖(lowMoebiusWeight (cutoffU n) a : ℂ) *
        (primeSum (cutoffU n) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
          dilatedLocalMean q a h * GoldbachMajorArc.kernel (cutoffU n) ((a : ℝ) * β))‖ ≤
        (a.divisors.card : ℝ) * ((Real.log 4 + 1) * ((cutoffU n + 1 : ℕ) : ℝ)) := by
    obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
    have hmean : ‖dilatedLocalMean q a h‖ ≤ 1 := by
      unfold dilatedLocalMean
      exact BulkCircle.unitMean_norm _ _ (dilatedModulus_pos_dvd hq a).1
    have hmodel : ‖dilatedLocalMean q a h * GoldbachMajorArc.kernel (cutoffU n) ((a : ℝ) * β)‖ ≤
        ((cutoffU n + 1 : ℕ) : ℝ) := by
      rw [norm_mul]
      calc
        _ ≤ 1 * ((cutoffU n + 1 : ℕ) : ℝ) :=
          mul_le_mul hmean (goldbachMajorArc_kernel_norm_le _ _) (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
    have hprime := primeSum_norm_le_theta (cutoffU n) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β))
    have htheta : (Chebyshev.theta (cutoffU n) : ℝ) ≤ Real.log 4 * (cutoffU n : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul (abs_lowMoebiusWeight_le (cutoffU n) a) _
      (norm_nonneg _) (Nat.cast_nonneg _)
    calc
      _ ≤ (Chebyshev.theta (cutoffU n) : ℝ) + ((cutoffU n + 1 : ℕ) : ℝ) :=
        (norm_sub_le _ _).trans (add_le_add hprime hmodel)
      _ ≤ Real.log 4 * (cutoffU n : ℝ) + ((cutoffU n + 1 : ℕ) : ℝ) :=
        add_le_add htheta (le_refl _)
      _ ≤ (Real.log 4 + 1) * ((cutoffU n + 1 : ℕ) : ℝ) := by
        have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        push_cast
        nlinarith
  exact (norm_sum_le ..).trans (sum_le_sum hterm)

/-- Explicit small bound for the divisor-weighted short error. -/
theorem dilatedDivisorShortModelErrorCap_le (n : ℕ) :
    dilatedDivisorShortModelErrorCap n ≤
      (lowCut n : ℝ) ^ 2 * ((Real.log 4 + 1) * ((cutoffU n + 1 : ℕ) : ℝ)) := by
  unfold dilatedDivisorShortModelErrorCap
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_band_card_divisors_le_lowCut_sq n) (by positivity)

/-- Proper-prime-power correction with divisor weights. -/
def dilatedDivisorPrimePowerCap (n : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (a.divisors.card : ℝ) * ∑ k ∈ Finset.Icc (cutoffU n + 1) (n / a),
      if k.Prime then 0 else ArithmeticFunction.vonMangoldt k

/-- The proper-prime-power part is bounded by its divisor-weighted mass. -/
theorem dilatedPrimePowerPart_norm_le_divisorCap (n : ℕ) (t : ℝ) :
    ‖dilatedPrimePowerPart n t‖ ≤ dilatedDivisorPrimePowerCap n := by
  unfold dilatedPrimePowerPart dilatedDivisorPrimePowerCap
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro a ha
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (abs_lowMoebiusWeight_le (cutoffU n) a)
    (primePowerCorrection_norm_le _ _ _ _) (norm_nonneg _) (Nat.cast_nonneg _)

/-- Divisor-weighted proper-power mass is at most `2B₁²√n log n`. -/
theorem dilatedDivisorPrimePowerCap_le (n : ℕ) (hn : 0 < n) :
    dilatedDivisorPrimePowerCap n ≤
      (lowCut n : ℝ) ^ 2 * (2 * Real.sqrt n * Real.log n) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hBn : lowCut n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hnR (by norm_num))
  unfold dilatedDivisorPrimePowerCap
  calc
    _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (a.divisors.card : ℝ) *
          (2 * Real.sqrt ((n / a : ℕ) : ℝ) * Real.log ((n / a : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
      have ha0 : 0 < a := by omega
      by_cases hzero : n / a = 0
      · simp [hzero, properPrimePowerWeight]
      · have hN : 1 ≤ n / a := Nat.one_le_iff_ne_zero.mpr hzero
        have hproper : (∑ k ∈ Finset.Icc (cutoffU n + 1) (n / a),
            if k.Prime then 0 else ArithmeticFunction.vonMangoldt k) ≤
              2 * Real.sqrt ((n / a : ℕ) : ℝ) * Real.log ((n / a : ℕ) : ℝ) := by
          calc
            _ ≤ ∑ k ∈ Finset.Icc 1 (n / a), properPrimePowerWeight k := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro k hk
                obtain ⟨hkU, hkN⟩ := Finset.mem_Icc.mp hk
                exact Finset.mem_Icc.mpr ⟨by omega, hkN⟩
              · intro k _hk _hnot
                exact properPrimePowerWeight_nonneg k
            _ ≤ _ := sum_properPrimePowerWeight_le _ hN
        exact mul_le_mul_of_nonneg_left hproper (Nat.cast_nonneg _)
    _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (a.divisors.card : ℝ) * (2 * Real.sqrt n * Real.log n) := by
      apply sum_le_sum
      intro a _ha
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hN : n / a ≤ n := Nat.div_le_self n a
      have hlog : Real.log ((n / a : ℕ) : ℝ) ≤ Real.log n := by
        by_cases hzero : n / a = 0
        · rw [hzero]
          simp [Real.log_nonneg hnR]
        · exact Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hzero)) (by exact_mod_cast hN)
      have hs : Real.sqrt ((n / a : ℕ) : ℝ) ≤ Real.sqrt n :=
        Real.sqrt_le_sqrt (by exact_mod_cast hN)
      have hs2 : 2 * Real.sqrt ((n / a : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by gcongr
      exact mul_le_mul_of_nonneg hs2 hlog (by positivity) (Real.log_nonneg hnR)
    _ = (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), (a.divisors.card : ℝ)) *
        (2 * Real.sqrt n * Real.log n) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_band_card_divisors_le_lowCut_sq n) (by positivity)

/-- Sharper proper-power error bound retaining the square-root reciprocal weight. -/
theorem dilatedDivisorPrimePowerCap_le_sharp (n : ℕ) (hn : 0 < n) :
    dilatedDivisorPrimePowerCap n ≤
      ((lowCut n : ℝ) * Real.sqrt (lowCut n)) * (2 * Real.sqrt n * Real.log n) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  unfold dilatedDivisorPrimePowerCap
  calc
    _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (a.divisors.card : ℝ) *
          (2 * Real.sqrt ((n / a : ℕ) : ℝ) * Real.log ((n / a : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
      have ha0 : 0 < a := by omega
      by_cases hzero : n / a = 0
      · simp [hzero, properPrimePowerWeight]
      · have hN : 1 ≤ n / a := Nat.one_le_iff_ne_zero.mpr hzero
        have hproper : (∑ k ∈ Finset.Icc (cutoffU n + 1) (n / a),
            if k.Prime then 0 else ArithmeticFunction.vonMangoldt k) ≤
              2 * Real.sqrt ((n / a : ℕ) : ℝ) * Real.log ((n / a : ℕ) : ℝ) := by
          calc
            _ ≤ ∑ k ∈ Finset.Icc 1 (n / a), properPrimePowerWeight k := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro k hk
                obtain ⟨hkU, hkN⟩ := Finset.mem_Icc.mp hk
                exact Finset.mem_Icc.mpr ⟨by omega, hkN⟩
              · intro k _hk _hnot
                exact properPrimePowerWeight_nonneg k
            _ ≤ _ := sum_properPrimePowerWeight_le _ hN
        exact mul_le_mul_of_nonneg_left hproper (Nat.cast_nonneg _)
    _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ((a.divisors.card : ℝ) / Real.sqrt a) * (2 * Real.sqrt n * Real.log n) := by
      apply sum_le_sum
      intro a ha
      have ha0 : 0 < a := by have := (Finset.mem_Icc.mp ha).1; omega
      have hNle : n / a ≤ n := Nat.div_le_self n a
      have hlogN : Real.log ((n / a : ℕ) : ℝ) ≤ Real.log n := by
        by_cases hzero : n / a = 0
        · rw [hzero]
          simp [Real.log_nonneg hnR]
        · exact Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hzero)) (by exact_mod_cast hNle)
      have hlogN0 : 0 ≤ Real.log ((n / a : ℕ) : ℝ) := by
        by_cases hzero : n / a = 0
        · simp [hzero, Real.log_nonneg hnR]
        · exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hzero))
      have hroot := card_divisors_mul_sqrt_div_le n a ha0
      have h2 := mul_le_mul hroot hlogN hlogN0 (by positivity)
      convert mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 by norm_num) using 1 <;> ring
    _ = (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (a.divisors.card : ℝ) / Real.sqrt a) * (2 * Real.sqrt n * Real.log n) := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_band_card_divisors_div_sqrt_le n) (by positivity)

/-- The square of the fourth-root cutoff is at most `√n`. -/
theorem lowCut_sq_le_sqrt (n : ℕ) (hn : 1 ≤ n) :
    (lowCut n : ℝ) ^ 2 ≤ Real.sqrt n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (lowCut n)) hB 2
  have hpow : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
    rw [Real.sqrt_eq_rpow]
  exact h.trans_eq hpow

/-- Prime-part amplitude with divisor weights and Chebyshev bounds. -/
def dilatedDivisorPrimeAmplitudeCap (n : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (a.divisors.card : ℝ) *
      (Real.log 4 * ((n / a : ℕ) : ℝ) + Real.log 4 * (cutoffU n : ℝ))

/-- The prime part has a divisor-weighted linear amplitude cap. -/
theorem dilatedPrimePart_norm_le_divisorAmplitudeCap (n : ℕ) (t : ℝ) :
    ‖dilatedPrimePart n t‖ ≤ dilatedDivisorPrimeAmplitudeCap n := by
  unfold dilatedPrimePart dilatedDivisorPrimeAmplitudeCap
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro a ha
  have hprimeN := primeSum_norm_le_theta (n / a) ((a : ℝ) * t)
  have hprimeU := primeSum_norm_le_theta (cutoffU n) ((a : ℝ) * t)
  have hthetaN : Chebyshev.theta ((n / a : ℕ) : ℝ) ≤ Real.log 4 * ((n / a : ℕ) : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
  have hthetaU : (Chebyshev.theta (cutoffU n) : ℝ) ≤ Real.log 4 * (cutoffU n : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
  have herr : ‖primeSum (n / a) ((a : ℝ) * t) - primeSum (cutoffU n) ((a : ℝ) * t)‖ ≤
      Real.log 4 * ((n / a : ℕ) : ℝ) + Real.log 4 * (cutoffU n : ℝ) := by
    calc
      _ ≤ Chebyshev.theta ((n / a : ℕ) : ℝ) + (Chebyshev.theta (cutoffU n) : ℝ) :=
        (norm_sub_le _ _).trans (add_le_add hprimeN hprimeU)
      _ ≤ _ := add_le_add hthetaN hthetaU
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (abs_lowMoebiusWeight_le (cutoffU n) a) herr
    (norm_nonneg _) (Nat.cast_nonneg _)

/-- Actual amplitude cap, including the proper-prime-power correction. -/
def dilatedDivisorActualAmplitudeCap (n : ℕ) : ℝ :=
  dilatedDivisorPrimeAmplitudeCap n + dilatedDivisorPrimePowerCap n

/-- The actual polynomial obeys the divisor-weighted amplitude cap. -/
theorem plainPolynomial_tauCoeff_norm_le_divisorAmplitudeCap (n : ℕ) (t : ℝ)
    (hUa : ∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a) :
    ‖plainPolynomial n (tauCoeff n) t‖ ≤ dilatedDivisorActualAmplitudeCap n := by
  rw [plainPolynomial_tauCoeff_eq_primePart_add_power n t hUa]
  unfold dilatedDivisorActualAmplitudeCap
  exact (norm_add_le _ _).trans (add_le_add
    (dilatedPrimePart_norm_le_divisorAmplitudeCap n t)
    (dilatedPrimePowerPart_norm_le_divisorCap n t))

/-- Explicit actual-amplitude bound with a harmonic-square main term. -/
theorem dilatedDivisorActualAmplitudeCap_le (n : ℕ) (hn : 0 < n) :
    dilatedDivisorActualAmplitudeCap n ≤
      Real.log 4 * (n : ℝ) * (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2 +
        (lowCut n : ℝ) ^ 2 * (Real.log 4 * (cutoffU n : ℝ)) +
        (lowCut n : ℝ) ^ 2 * (2 * Real.sqrt n * Real.log n) := by
  have hlong : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (a.divisors.card : ℝ) * (Real.log 4 * ((n / a : ℕ) : ℝ))) ≤
        Real.log 4 * (n : ℝ) * (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2 := by
    calc
      _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          Real.log 4 * (n : ℝ) * ((a.divisors.card : ℝ) / (a : ℝ)) := by
        apply sum_le_sum
        intro a ha
        have ha0 : 0 < a := by have := (Finset.mem_Icc.mp ha).1; omega
        have hNcast : ((n / a : ℕ) : ℝ) ≤ (n : ℝ) / (a : ℝ) := Nat.cast_div_le
        have h := mul_le_mul_of_nonneg_left hNcast
          (show 0 ≤ (a.divisors.card : ℝ) * Real.log 4 by positivity)
        convert h using 1 <;> field_simp <;> ring
      _ = Real.log 4 * (n : ℝ) * ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (a.divisors.card : ℝ) / (a : ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_band_card_divisors_div_le_harmonic_sq n) (by positivity)
  have hshort : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (a.divisors.card : ℝ) * (Real.log 4 * (cutoffU n : ℝ))) ≤
        (lowCut n : ℝ) ^ 2 * (Real.log 4 * (cutoffU n : ℝ)) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_band_card_divisors_le_lowCut_sq n) (by positivity)
  unfold dilatedDivisorActualAmplitudeCap dilatedDivisorPrimeAmplitudeCap
  simp_rw [mul_add, Finset.sum_add_distrib]
  exact add_le_add (add_le_add hlong hshort) (dilatedDivisorPrimePowerCap_le n hn)

/-- Total divisor-weighted actual-plus-model amplitude. -/
def dilatedDivisorInnerAmplitudeCap (n : ℕ) : ℝ :=
  dilatedDivisorActualAmplitudeCap n + dilatedDivisorModelAmplitudeCap n

/-- Concrete amplitude-sum cap required by the inner square-error estimate. -/
theorem dilatedPrimeModel_amplitude_sum_le_divisorCap (n q h : ℕ) (hq : 0 < q) (β : ℝ)
    (hUa : ∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a) :
    ‖plainPolynomial n (tauCoeff n) ((h : ℝ) / (q : ℝ) + β)‖ +
      ‖dilatedPrimeModel n q h β‖ ≤ dilatedDivisorInnerAmplitudeCap n := by
  unfold dilatedDivisorInnerAmplitudeCap
  exact add_le_add (plainPolynomial_tauCoeff_norm_le_divisorAmplitudeCap n _ hUa)
    (dilatedPrimeModel_norm_le_divisorCap n q h hq β)

/-- Full explicit bound for the divisor-weighted total amplitude. -/
theorem dilatedDivisorInnerAmplitudeCap_le (n : ℕ) (hn : 3 ≤ n) :
    dilatedDivisorInnerAmplitudeCap n ≤
      (Real.log 4 + 2) * (n : ℝ) * (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2 +
        (lowCut n : ℝ) ^ 2 * (Real.log 4 * (cutoffU n : ℝ)) +
        (lowCut n : ℝ) ^ 2 * ((cutoffU n + 1 : ℕ) : ℝ) +
        (lowCut n : ℝ) ^ 2 * (2 * Real.sqrt n * Real.log n) := by
  unfold dilatedDivisorInnerAmplitudeCap
  have hA := dilatedDivisorActualAmplitudeCap_le n (by omega)
  have hM := dilatedDivisorModelAmplitudeCap_le n hn
  linarith

/-- The eighth-root cutoff times the fourth-root cutoff is at most `n`. -/
theorem cutoffU_mul_lowCut_le (n : ℕ) (hn : 1 ≤ n) : cutoffU n * lowCut n ≤ n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hUB : cutoffU n ≤ lowCut n := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hsqrt : Real.sqrt n ≤ (n : ℝ) :=
    (Real.sqrt_le_left (Nat.cast_nonneg n)).mpr (by nlinarith)
  have hB2 : (lowCut n : ℝ) ^ 2 ≤ (n : ℝ) := (lowCut_sq_le_sqrt n hn).trans hsqrt
  have hBB : lowCut n * lowCut n ≤ n := by
    exact_mod_cast (show (lowCut n : ℝ) * lowCut n ≤ n by nlinarith)
  exact (Nat.mul_le_mul hUB (Nat.le_refl (lowCut n))).trans hBB

/-- The standard atom endpoint condition holds for every `a ≤ B₁`. -/
theorem cutoffU_le_n_div (n : ℕ) (hn : 1 ≤ n) {a : ℕ} (ha0 : 0 < a) (ha : a ≤ lowCut n) :
    cutoffU n ≤ n / a := by
  apply (Nat.le_div_iff_mul_le ha0).mpr
  exact (Nat.mul_le_mul_left (cutoffU n) ha).trans (cutoffU_mul_lowCut_le n hn)

/-- Base-two natural logarithm is bounded by twice the real logarithm. -/
theorem nat_log_two_le_two_log (N : ℕ) (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h₂ := Real.log_two_gt_d9
  have h := Real.natLog_le_logb N 2
  simp only [Nat.cast_ofNat, Real.logb] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr ?_)
  nlinarith only [mul_nonneg hL (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]

/-- The long modulus cutoff is at most twice the real logarithm. -/
theorem longModulusCutoff_le_two_log (n : ℕ) (hn : 1 ≤ n / lowCut n) :
    (longModulusCutoff n : ℝ) ≤ 2 * Real.log n := by
  unfold longModulusCutoff
  exact (nat_log_two_le_two_log _ hn).trans (by
    have hle : n / lowCut n ≤ n := Nat.div_le_self n _
    have hlog : Real.log ((n / lowCut n : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast (show 0 < n / lowCut n by omega))
        (by exact_mod_cast hle)
    linarith)

/-- The integer square root is below `n/B₁`. -/
theorem natSqrt_le_n_div_lowCut (n : ℕ) (hn : 1 ≤ n) : Nat.sqrt n ≤ n / lowCut n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB0 : 0 < lowCut n :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hnR (by norm_num))
  have hs : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    have h := Real.sqrt_le_sqrt (show ((Nat.sqrt n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) by
      exact_mod_cast Nat.sqrt_le' n)
    simpa only [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] using h
  have hB : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hprod : ((Nat.sqrt n * lowCut n : ℕ) : ℝ) ≤ n := by
    push_cast
    calc
      (Nat.sqrt n : ℝ) * (lowCut n : ℝ) ≤ Real.sqrt n * (n : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul hs hB (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
        norm_num
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
      _ = n := Real.rpow_one _
  exact (Nat.le_div_iff_mul_le hB0).mpr (by exact_mod_cast hprod)

/-- The logarithm at the long endpoint is comparable to `log n`. -/
theorem log_n_div_lowCut_ge_quarter (n : ℕ) (hn : 16 ≤ n) :
    (1 / 4 : ℝ) * Real.log n ≤ Real.log ((n / lowCut n : ℕ) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsdiv := natSqrt_le_n_div_lowCut n hn1
  have hslt : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 := by
    apply (Real.sqrt_lt (Nat.cast_nonneg n) (by positivity)).mpr
    exact_mod_cast (show n < (Nat.sqrt n + 1) ^ 2 by
      simpa only [pow_two] using Nat.lt_succ_sqrt n)
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt n := by
    have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have h := Real.sqrt_le_sqrt h16
    rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at h
    exact h
  have hslow : (1 / 2 : ℝ) * Real.sqrt n ≤ (Nat.sqrt n : ℝ) := by linarith
  have hspos : 0 < (1 / 2 : ℝ) * Real.sqrt n := by positivity
  have hsdivR : (Nat.sqrt n : ℝ) ≤ ((n / lowCut n : ℕ) : ℝ) := by exact_mod_cast hsdiv
  have hlog := Real.log_le_log hspos (hslow.trans hsdivR)
  have hrewrite : Real.log ((1 / 2 : ℝ) * Real.sqrt n) =
      (1 / 2 : ℝ) * Real.log n - Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by positivity),
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  rw [hrewrite] at hlog
  have h16log : Real.log (16 : ℝ) ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h16eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [h16eq] at h16log
  linarith

/-- Coarse `32n log²n` bound for the total divisor-weighted amplitude. -/
theorem dilatedDivisorInnerAmplitudeCap_le_thirtyTwo (n : ℕ) (hn : 16 ≤ n) :
    dilatedDivisorInnerAmplitudeCap n ≤ 32 * (n : ℝ) * (Real.log n) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hlog40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog1 : 1 < Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have hlog3 : 1 < Real.log 3 := by
      simpa only [Real.log_exp] using
        (Real.log_lt_log_iff (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3)).mpr Real.exp_one_lt_three
    exact hlog3.trans_le (Real.log_le_log (by norm_num) h3)
  have hlog0 : 0 ≤ Real.log n := by linarith
  have hBn : lowCut n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hnR (by norm_num))
  have hB0 : 0 < lowCut n :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hnR (by norm_num))
  have hlogB : Real.log (lowCut n) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast hB0) (by exact_mod_cast hBn)
  have hH : (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ≤ 2 * Real.log n := by
    have hharm : (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ≤ 1 + Real.log (lowCut n) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log (lowCut n)
    linarith
  have hH0 : 0 ≤ ∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹ := by positivity
  have hH2 : (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2 ≤ 4 * (Real.log n) ^ 2 := by
    have h := pow_le_pow_left₀ hH0 hH 2
    convert h using 1 <;> ring
  have hB2 : (lowCut n : ℝ) ^ 2 ≤ Real.sqrt n := lowCut_sq_le_sqrt n hn1
  have hU : (cutoffU n : ℝ) ≤ (lowCut n : ℝ) := by
    exact_mod_cast (show cutoffU n ≤ lowCut n by
      apply Nat.floor_mono
      exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
  have hUroot : (cutoffU n : ℝ) ≤ Real.sqrt n := by
    have hsqrtN : Real.sqrt n ≤ (n : ℝ) :=
      (Real.sqrt_le_left (Nat.cast_nonneg n)).mpr (by nlinarith)
    have hB2N : (lowCut n : ℝ) ^ 2 ≤ (n : ℝ) := hB2.trans hsqrtN
    have hBle : (lowCut n : ℝ) ≤ Real.sqrt n := by
      have h := Real.sqrt_le_sqrt hB2N
      simpa only [Real.sqrt_sq (Nat.cast_nonneg _)] using h
    exact hU.trans hBle
  have hsqrt1 : 1 ≤ Real.sqrt n := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn1)
    simpa using h
  have hsqrtSq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hmain : (Real.log 4 + 2) * (n : ℝ) *
      (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2 ≤
        20 * (n : ℝ) * (Real.log n) ^ 2 := by
    have hfac : Real.log 4 + 2 ≤ 5 := by linarith
    have hfacN : (Real.log 4 + 2) * (n : ℝ) ≤ 5 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hfac hn0.le
    have h := mul_le_mul hfacN hH2 (sq_nonneg _) (by positivity)
    convert h using 1 <;> ring
  have hshort1 : (lowCut n : ℝ) ^ 2 * (Real.log 4 * (cutoffU n : ℝ)) ≤ 3 * (n : ℝ) := by
    have hlogU : Real.log 4 * (cutoffU n : ℝ) ≤ 3 * Real.sqrt n :=
      mul_le_mul hlog4 hUroot (Nat.cast_nonneg _) (by positivity)
    have h := mul_le_mul hB2 hlogU (by positivity) (Real.sqrt_nonneg n)
    convert h using 1 <;> nlinarith [hsqrtSq]
  have hshort2 : (lowCut n : ℝ) ^ 2 * ((cutoffU n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have hU1 : ((cutoffU n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by push_cast; linarith
    have h := mul_le_mul hB2 hU1 (by positivity) (Real.sqrt_nonneg n)
    convert h using 1 <;> nlinarith [hsqrtSq]
  have hpower : (lowCut n : ℝ) ^ 2 * (2 * Real.sqrt n * Real.log n) ≤
      2 * (n : ℝ) * Real.log n := by
    have h := mul_le_mul_of_nonneg_right hB2
      (show 0 ≤ 2 * Real.sqrt n * Real.log n by positivity)
    convert h using 1 <;> nlinarith [hsqrtSq]
  have hraw := dilatedDivisorInnerAmplitudeCap_le n (by omega)
  have hnlog : (n : ℝ) * Real.log n ≤ (n : ℝ) * (Real.log n) ^ 2 := by
    have hs : Real.log n ≤ (Real.log n) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hs hn0.le
  have hnself : (n : ℝ) ≤ (n : ℝ) * (Real.log n) ^ 2 := by
    have hs : 1 ≤ (Real.log n) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- Full divisor-weighted linear-error cap. -/
def dilatedDivisorLinearErrorCap (n R H₀ K : ℕ) (M : ℝ) : ℝ :=
  dilatedDivisorLongModelErrorCap n R H₀ K M + dilatedDivisorShortModelErrorCap n +
    dilatedDivisorPrimePowerCap n

/-- The actual-minus-model error is bounded by the divisor-weighted cap. -/
theorem actual_sub_dilatedPrimeModel_norm_le_divisorCap (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ q h R : ℕ, 0 < q → q ≤ longModulusCutoff n → q ≤ R →
        (∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a) →
        ∀ H₀ : ℕ, ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
          ‖plainPolynomial n (tauCoeff n) ((h : ℝ) / (q : ℝ) + β) -
            dilatedPrimeModel n q h β‖ ≤ dilatedDivisorLinearErrorCap n R H₀ K M := by
  obtain ⟨M, hM, hbound⟩ := dilatedLongPrimePart_sub_model_norm_le_divisorCap K
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound] with n hn
  intro q h R hq hqsmall hqRR hUa H₀ β hβ
  unfold dilatedDivisorLinearErrorCap
  exact (actual_sub_dilatedPrimeModel_norm_le n q h β hUa).trans
    (add_le_add ((dilatedPrimePart_sub_model_norm_le_long_short n q h β).trans
      (add_le_add (hn q h R hq hqsmall hqRR H₀ β hβ)
        (dilatedShortPrimePart_sub_model_norm_le_divisorCap n q h hq β)))
      (dilatedPrimePowerPart_norm_le_divisorCap n _))

/-- Short-error component of the explicit scalar budget. -/
def divisorShortErrorBudget (n : ℕ) : ℝ :=
  (lowCut n : ℝ) ^ 2 * ((Real.log 4 + 1) * ((cutoffU n + 1 : ℕ) : ℝ))

/-- Proper-power component of the explicit scalar budget. -/
def divisorPowerErrorBudget (n : ℕ) : ℝ :=
  ((lowCut n : ℝ) * Real.sqrt (lowCut n)) * (2 * Real.sqrt n * Real.log n)

/-- Explicit scalar budget obtained from the weighted envelope, short, and power bounds. -/
def dilatedDivisorLinearErrorBudget (n R H₀ K : ℕ) (M : ℝ) : ℝ :=
  (R : ℝ) * (1 + 2 * Real.pi * (H₀ : ℝ)) * divisorLongEnvelopeCap n K M +
    divisorShortErrorBudget n + divisorPowerErrorBudget n

/-- Eventually the full linear error is bounded by the explicit scalar budget. -/
theorem actual_sub_dilatedPrimeModel_norm_le_divisorBudget (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ q h R : ℕ, 0 < q → q ≤ longModulusCutoff n → q ≤ R →
        (∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a) →
        ∀ H₀ : ℕ, ∀ β ∈ Set.uIoc (-innerArcRadius n q H₀) (innerArcRadius n q H₀),
          ‖plainPolynomial n (tauCoeff n) ((h : ℝ) / (q : ℝ) + β) -
            dilatedPrimeModel n q h β‖ ≤ dilatedDivisorLinearErrorBudget n R H₀ K M := by
  obtain ⟨M, hM, hbound⟩ := actual_sub_dilatedPrimeModel_norm_le_divisorCap K
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound, divisorLongEnvelopeSum_le K hM, Filter.eventually_ge_atTop 3] with n hn henv hn3
  intro q h R hq hqsmall hqRR hUa H₀ β hβ
  have hfull := hn q h R hq hqsmall hqRR hUa H₀ β hβ
  have hA0 : 0 ≤ (R : ℝ) * (1 + 2 * Real.pi * (H₀ : ℝ)) := by positivity
  have hlong : dilatedDivisorLongModelErrorCap n R H₀ K M ≤
      (R : ℝ) * (1 + 2 * Real.pi * (H₀ : ℝ)) * divisorLongEnvelopeCap n K M := by
    unfold dilatedDivisorLongModelErrorCap
    exact mul_le_mul_of_nonneg_left henv hA0
  unfold dilatedDivisorLinearErrorCap at hfull
  unfold dilatedDivisorLinearErrorBudget divisorShortErrorBudget divisorPowerErrorBudget
  exact hfull.trans (add_le_add (add_le_add hlong
    (dilatedDivisorShortModelErrorCap_le n)) (dilatedDivisorPrimePowerCap_le_sharp n (by omega)))

/-- The explicit linear-error budget is eventually nonnegative. -/
theorem dilatedDivisorLinearErrorBudget_eventually_nonneg (K : ℕ) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ dilatedDivisorLinearErrorBudget n
      (longModulusCutoff n) (longModulusCutoff n) K M := by
  filter_upwards [eventually_n_div_lowCut_ge 2, Filter.eventually_ge_atTop 3] with n hN hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hlogB : 0 < Real.log ((n / lowCut n : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n / lowCut n by omega)
  unfold dilatedDivisorLinearErrorBudget divisorLongEnvelopeCap divisorLongEnvelopeMain
    divisorLongEnvelopeNonroot divisorLongEnvelopeRoot divisorShortErrorBudget divisorPowerErrorBudget
  positivity

/-- Finite inner-arc estimate with the polylogarithmic modulus and height cutoffs. -/
theorem dilatedPrimeModel_inner_error_le_divisorBudget (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ‖innerSmallShiftedArcSum n (longModulusCutoff n) (longModulusCutoff n)
          (fun q a β => plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β) ^ 2) -
        innerSmallShiftedArcSum n (longModulusCutoff n) (longModulusCutoff n)
          (fun q a β => dilatedPrimeModel n q a β ^ 2)‖ ≤
        dilatedDivisorInnerAmplitudeCap n *
          dilatedDivisorLinearErrorBudget n (longModulusCutoff n) (longModulusCutoff n) K M *
          (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) := by
  obtain ⟨M, hM, hbound⟩ := actual_sub_dilatedPrimeModel_norm_le_divisorBudget K
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound, dilatedDivisorLinearErrorBudget_eventually_nonneg K hM,
    Filter.eventually_ge_atTop 16] with n hn hE0 hn16
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hUa : ∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a := by
    intro a haU haB
    exact cutoffU_le_n_div n hn1 (by omega) haB
  have hC0 : 0 ≤ dilatedDivisorInnerAmplitudeCap n := by
    unfold dilatedDivisorInnerAmplitudeCap dilatedDivisorActualAmplitudeCap
      dilatedDivisorPrimeAmplitudeCap dilatedDivisorPrimePowerCap
      dilatedDivisorModelAmplitudeCap
    positivity
  apply dilatedPrimeModel_inner_error_le_budget n (longModulusCutoff n) (longModulusCutoff n)
    hn0 _ _ hC0 hE0
  · intro q hq a ha β hβ
    have hq0 : 0 < q := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      omega
    exact dilatedPrimeModel_amplitude_sum_le_divisorCap n q a hq0 β hUa
  · intro q hq a ha β hβ
    have hq0 : 0 < q := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      omega
    have hqsmall : q ≤ longModulusCutoff n := (Finset.mem_filter.mp hq).2
    exact hn q a (longModulusCutoff n) hq0 hqsmall hqsmall hUa
      (longModulusCutoff n) β hβ

/-! ### Milestone 72: scalar inner-arc asymptotic -/

/-- The real harmonic sum at `B₁` is at most `2 log n`. -/
theorem harmonic_lowCut_le_two_log (n : ℕ) (hn : 16 ≤ n) :
    (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2 ≤ 4 * (Real.log n) ^ 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hBn : lowCut n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hnR (by norm_num))
  have hB0 : 0 < lowCut n :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hnR (by norm_num))
  have hlogB : Real.log (lowCut n) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast hB0) (by exact_mod_cast hBn)
  have hlog1 : 1 < Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have hlog3 : 1 < Real.log 3 := by
      simpa only [Real.log_exp] using
        (Real.log_lt_log_iff (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3)).mpr Real.exp_one_lt_three
    exact hlog3.trans_le (Real.log_le_log (by norm_num) h3)
  have hH : (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ≤ 2 * Real.log n := by
    have hharm : (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ≤ 1 + Real.log (lowCut n) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log (lowCut n)
    linarith
  have hH0 : 0 ≤ ∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹ := by positivity
  have h := pow_le_pow_left₀ hH0 hH 2
  convert h using 1 <;> ring

/-- Uniform bounds for the long cutoff and its Abel amplification. -/
theorem longModulus_scalar_bounds (n : ℕ) (hn : 16 ≤ n) (hN : 2 ≤ n / lowCut n) :
    (longModulusCutoff n : ℝ) ≤ 2 * Real.log n ∧
    1 + 2 * Real.pi * (longModulusCutoff n : ℝ) ≤
      3 * (1 + 2 * Real.pi) * Real.log n ∧
    (longModulusCutoff n : ℝ) * (1 + 2 * Real.pi * (longModulusCutoff n : ℝ)) ≤
      6 * (1 + 2 * Real.pi) * (Real.log n) ^ 2 ∧
    2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ) ≤
      8 * (Real.log n) ^ 2 / (n : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog1 : 1 ≤ Real.log n := by
    have h16 : Real.log (16 : ℝ) ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h16eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h16eq] at h16
    nlinarith [Real.log_two_gt_d9]
  have hL := longModulusCutoff_le_two_log n (by omega)
  have hL0 : 0 ≤ (longModulusCutoff n : ℝ) := Nat.cast_nonneg _
  have hA : 1 + 2 * Real.pi * (longModulusCutoff n : ℝ) ≤
      3 * (1 + 2 * Real.pi) * Real.log n := by
    nlinarith [Real.pi_pos]
  have hLA : (longModulusCutoff n : ℝ) *
      (1 + 2 * Real.pi * (longModulusCutoff n : ℝ)) ≤
        6 * (1 + 2 * Real.pi) * (Real.log n) ^ 2 := by
    have h := mul_le_mul hL hA (by positivity) (by positivity)
    convert h using 1 <;> ring
  have hArc : 2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ) ≤
      8 * (Real.log n) ^ 2 / (n : ℝ) := by
    have h2 : 2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) ≤
        8 * (Real.log n) ^ 2 := by nlinarith [sq_nonneg (2 * Real.log n - longModulusCutoff n)]
    exact div_le_div_of_nonneg_right h2 hn0.le
  exact ⟨hL, hA, hLA, hArc⟩

/-- The root-weighted cutoff product is at most `n^(7/8)`. -/
theorem lowCut_root_product_le (n : ℕ) (hn : 1 ≤ n) :
    (lowCut n : ℝ) * Real.sqrt (lowCut n) * Real.sqrt n ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hBs : Real.sqrt (lowCut n) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h := Real.sqrt_le_sqrt hB
    simp only [Real.sqrt_eq_rpow] at h
    rw [← Real.rpow_mul (Nat.cast_nonneg n)] at h
    norm_num at h
    simpa only [Real.sqrt_eq_rpow] using h
  calc
    _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      gcongr
    _ = _ := by rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; norm_num

/-- Non-root secondary envelope bound. -/
theorem divisorLongEnvelopeNonroot_le (n : ℕ) (hn : 16 ≤ n) :
    divisorLongEnvelopeNonroot n ≤ 13 * (lowCut n : ℝ) ^ 2 * (Real.log n) ^ 2 := by
  have hlog1 : 1 ≤ Real.log n := by
    have h16 : Real.log (16 : ℝ) ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h16eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h16eq] at h16
    nlinarith [Real.log_two_gt_d9]
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  unfold divisorLongEnvelopeNonroot
  have hB : 0 ≤ (lowCut n : ℝ) ^ 2 := by positivity
  have hs : 1 ≤ (Real.log n) ^ 2 := by nlinarith
  nlinarith

/-- Root secondary envelope bound. -/
theorem divisorLongEnvelopeRoot_le (n : ℕ) (hn : 16 ≤ n) :
    divisorLongEnvelopeRoot n ≤
      6 * ((lowCut n : ℝ) * Real.sqrt (lowCut n) * Real.sqrt n) * Real.log n := by
  have hlog1 : 1 ≤ Real.log n := by
    have h16 : Real.log (16 : ℝ) ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h16eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h16eq] at h16
    nlinarith [Real.log_two_gt_d9]
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  unfold divisorLongEnvelopeRoot
  have hB : 0 ≤ (lowCut n : ℝ) * Real.sqrt (lowCut n) := by positivity
  have hbracket : 2 * Real.sqrt n * Real.log n + (Real.log 4 + 1) * Real.sqrt n ≤
      6 * Real.sqrt n * Real.log n := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have h := mul_le_mul_of_nonneg_left hbracket hB
  convert h using 1 <;> ring

/-- Short component is at most `8n^(3/4)`. -/
theorem divisorShortErrorBudget_le (n : ℕ) (hn : 1 ≤ n) :
    divisorShortErrorBudget n ≤ 8 * (n : ℝ) ^ (3 / 4 : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hB0 : (1 : ℝ) ≤ lowCut n := by
    exact_mod_cast (show 1 ≤ lowCut n from
      (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hnR (by norm_num)))
  have hUB : cutoffU n ≤ lowCut n := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hU1 : ((cutoffU n + 1 : ℕ) : ℝ) ≤ 2 * (lowCut n : ℝ) := by
    have hB0nat : 1 ≤ lowCut n := by exact_mod_cast hB0
    exact_mod_cast (show cutoffU n + 1 ≤ 2 * lowCut n by omega)
  have hB2 := lowCut_sq_le_sqrt n hn
  have hbase : (lowCut n : ℝ) ^ 2 * ((cutoffU n + 1 : ℕ) : ℝ) ≤
      2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      _ ≤ Real.sqrt n * (2 * (lowCut n : ℝ)) :=
        mul_le_mul hB2 hU1 (by positivity) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt n * (2 * (n : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = _ := by
        calc
          _ = 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [Real.sqrt_eq_rpow]
            ring
          _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num
  have hlog4 : Real.log 4 + 1 ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  unfold divisorShortErrorBudget
  have h := mul_le_mul_of_nonneg_right hbase (show 0 ≤ Real.log 4 + 1 by positivity)
  have hfac := mul_le_mul_of_nonneg_right hlog4
    (show 0 ≤ (lowCut n : ℝ) ^ 2 * ((cutoffU n + 1 : ℕ) : ℝ) by positivity)
  calc
    _ ≤ 4 * ((lowCut n : ℝ) ^ 2 * ((cutoffU n + 1 : ℕ) : ℝ)) := by
      convert hfac using 1 <;> ring
    _ ≤ 4 * (2 * (n : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
    _ = _ := by ring

/-- With `K = 12`, the long main contribution is `O(n/log²n)`. -/
theorem innerMain_contribution_le (n : ℕ) {M : ℝ} (hM : 0 < M)
    (hn : 16 ≤ n) (hN : 2 ≤ n / lowCut n) :
    (32 * (n : ℝ) * (Real.log n) ^ 2) *
        (((longModulusCutoff n : ℝ) * (1 + 2 * Real.pi * (longModulusCutoff n : ℝ))) *
          divisorLongEnvelopeMain n 12 M) *
        (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) ≤
      6144 * (1 + 2 * Real.pi) * M * 2 ^ 13 * 4 ^ 13 * (n : ℝ) *
        (Real.log n) ^ (-(2 : ℝ)) := by
  obtain ⟨hL, hA, hLA, hArc⟩ := longModulus_scalar_bounds n hn hN
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog1 : 1 ≤ Real.log n := by
    have h16 : Real.log (16 : ℝ) ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h16eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h16eq] at h16
    nlinarith [Real.log_two_gt_d9]
  have hH := harmonic_lowCut_le_two_log n hn
  have hy := log_n_div_lowCut_ge_quarter n hn
  have hypos : 0 < Real.log ((n / lowCut n : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n / lowCut n by omega)
  have hx4 : 0 < (1 / 4 : ℝ) * Real.log n := by positivity
  have hyPow : (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(13 : ℝ)) ≤
      ((1 / 4 : ℝ) * Real.log n) ^ (-(13 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hx4 hy (by norm_num)
  calc
    _ ≤ (32 * (n : ℝ) * (Real.log n) ^ 2) *
        ((6 * (1 + 2 * Real.pi) * (Real.log n) ^ 2) *
          (M * 2 ^ 13 * (n : ℝ) * (4 * (Real.log n) ^ 2) *
            (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(13 : ℝ)))) *
        (8 * (Real.log n) ^ 2 / (n : ℝ)) := by
      unfold divisorLongEnvelopeMain
      norm_num
      gcongr
    _ = 6144 * (1 + 2 * Real.pi) * M * 2 ^ 13 * (n : ℝ) * (Real.log n) ^ 8 *
        (Real.log ((n / lowCut n : ℕ) : ℝ)) ^ (-(13 : ℝ)) := by
      field_simp [ne_of_gt hn0]
      ring
    _ ≤ 6144 * (1 + 2 * Real.pi) * M * 2 ^ 13 * (n : ℝ) * (Real.log n) ^ 8 *
        ((1 / 4 : ℝ) * Real.log n) ^ (-(13 : ℝ)) := by gcongr
    _ = 6144 * (1 + 2 * Real.pi) * M * 2 ^ 13 * 4 ^ 13 * (n : ℝ) *
        (Real.log n) ^ (-(5 : ℝ)) := by
      rw [show (1 / 4 : ℝ) * Real.log n = Real.log n / 4 by ring]
      rw [Real.rpow_neg (by positivity) (13 : ℝ), Real.rpow_neg (by positivity) (5 : ℝ)]
      have h13 : (13 : ℝ) = ((13 : ℕ) : ℝ) := by norm_num
      have h5 : (5 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
      rw [h13, h5, Real.rpow_natCast, Real.rpow_natCast, div_pow]
      field_simp
    _ ≤ _ := by
      have hxpow : (Real.log n) ^ (-(5 : ℝ)) ≤ (Real.log n) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
      gcongr

/-- Common absorption of logarithmic powers into `n^(1/16)`. -/
theorem inner_polynomial_absorption (n : ℕ) (hn : 16 ≤ n)
    (hxpow : (Real.log n) ^ (12 : ℕ) ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    Real.sqrt n * (Real.log n) ^ 8 ≤ (n : ℝ) ^ (15 / 16 : ℝ) ∧
    (n : ℝ) ^ (7 / 8 : ℝ) * (Real.log n) ^ 7 ≤ (n : ℝ) ^ (15 / 16 : ℝ) ∧
    (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log n) ^ 4 ≤ (n : ℝ) ^ (15 / 16 : ℝ) ∧
    (n : ℝ) ^ (7 / 8 : ℝ) * (Real.log n) ^ 5 ≤ (n : ℝ) ^ (15 / 16 : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog1 : 1 ≤ Real.log n := by
    have h16 : Real.log (16 : ℝ) ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h16eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h16eq] at h16
    nlinarith [Real.log_two_gt_d9]
  have hpow (k : ℕ) (hk : k ≤ 12) : (Real.log n) ^ k ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    (pow_le_pow_right₀ hlog1 hk).trans hxpow
  have h1 : Real.sqrt n * (Real.log n) ^ 8 ≤ (n : ℝ) ^ (15 / 16 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left (hpow 8 (by omega)) (by positivity)
      _ = (n : ℝ) ^ (9 / 16 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have h2 : (n : ℝ) ^ (7 / 8 : ℝ) * (Real.log n) ^ 7 ≤ (n : ℝ) ^ (15 / 16 : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (7 / 8 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left (hpow 7 (by omega)) (by positivity)
      _ = (n : ℝ) ^ (15 / 16 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
  have h3 : (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log n) ^ 4 ≤ (n : ℝ) ^ (15 / 16 : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left (hpow 4 (by omega)) (by positivity)
      _ = (n : ℝ) ^ (13 / 16 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have h4 : (n : ℝ) ^ (7 / 8 : ℝ) * (Real.log n) ^ 5 ≤ (n : ℝ) ^ (15 / 16 : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (7 / 8 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left (hpow 5 (by omega)) (by positivity)
      _ = (n : ℝ) ^ (15 / 16 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
  exact ⟨h1, h2, h3, h4⟩

/-- Non-root secondary contribution has polynomial saving. -/
theorem innerNonroot_contribution_le (n : ℕ) (hn : 16 ≤ n) (hN : 2 ≤ n / lowCut n)
    (hxpow : (Real.log n) ^ (12 : ℕ) ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    (32 * (n : ℝ) * (Real.log n) ^ 2) *
        (((longModulusCutoff n : ℝ) * (1 + 2 * Real.pi * (longModulusCutoff n : ℝ))) *
          divisorLongEnvelopeNonroot n) *
        (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) ≤
      19968 * (1 + 2 * Real.pi) * (n : ℝ) ^ (15 / 16 : ℝ) := by
  obtain ⟨hL, hA, hLA, hArc⟩ := longModulus_scalar_bounds n hn hN
  have hn0 : (0 : ℝ) < n := by positivity
  have hnon := divisorLongEnvelopeNonroot_le n hn
  have hnon0 : 0 ≤ divisorLongEnvelopeNonroot n := by
    unfold divisorLongEnvelopeNonroot
    positivity
  have hB := lowCut_sq_le_sqrt n (by omega)
  obtain ⟨hpoly, _⟩ := inner_polynomial_absorption n hn hxpow
  calc
    _ ≤ (32 * (n : ℝ) * (Real.log n) ^ 2) *
        ((6 * (1 + 2 * Real.pi) * (Real.log n) ^ 2) *
          (13 * (lowCut n : ℝ) ^ 2 * (Real.log n) ^ 2)) *
        (8 * (Real.log n) ^ 2 / (n : ℝ)) := by gcongr
    _ = 19968 * (1 + 2 * Real.pi) * (lowCut n : ℝ) ^ 2 * (Real.log n) ^ 8 := by
      field_simp [ne_of_gt hn0]
      ring
    _ ≤ 19968 * (1 + 2 * Real.pi) * Real.sqrt n * (Real.log n) ^ 8 := by
      have h := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (Real.log n) ^ 8)
      have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 19968 * (1 + 2 * Real.pi))
      simpa only [mul_assoc] using h'
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpoly
        (by positivity : 0 ≤ 19968 * (1 + 2 * Real.pi))

/-- Root secondary contribution has polynomial saving. -/
theorem innerRoot_contribution_le (n : ℕ) (hn : 16 ≤ n) (hN : 2 ≤ n / lowCut n)
    (hxpow : (Real.log n) ^ (12 : ℕ) ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    (32 * (n : ℝ) * (Real.log n) ^ 2) *
        (((longModulusCutoff n : ℝ) * (1 + 2 * Real.pi * (longModulusCutoff n : ℝ))) *
          divisorLongEnvelopeRoot n) *
        (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) ≤
      9216 * (1 + 2 * Real.pi) * (n : ℝ) ^ (15 / 16 : ℝ) := by
  obtain ⟨hL, hA, hLA, hArc⟩ := longModulus_scalar_bounds n hn hN
  have hn0 : (0 : ℝ) < n := by positivity
  have hroot := divisorLongEnvelopeRoot_le n hn
  have hroot0 : 0 ≤ divisorLongEnvelopeRoot n := by
    unfold divisorLongEnvelopeRoot
    positivity
  have hB := lowCut_root_product_le n (by omega)
  obtain ⟨hpoly, hrootpoly, _⟩ := inner_polynomial_absorption n hn hxpow
  calc
    _ ≤ (32 * (n : ℝ) * (Real.log n) ^ 2) *
        ((6 * (1 + 2 * Real.pi) * (Real.log n) ^ 2) *
          (6 * ((lowCut n : ℝ) * Real.sqrt (lowCut n) * Real.sqrt n) * Real.log n)) *
        (8 * (Real.log n) ^ 2 / (n : ℝ)) := by gcongr
    _ = 9216 * (1 + 2 * Real.pi) *
        ((lowCut n : ℝ) * Real.sqrt (lowCut n) * Real.sqrt n) * (Real.log n) ^ 7 := by
      field_simp [ne_of_gt hn0]
      ring
    _ ≤ 9216 * (1 + 2 * Real.pi) * (n : ℝ) ^ (7 / 8 : ℝ) * (Real.log n) ^ 7 := by
      have h := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (Real.log n) ^ 7)
      have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 9216 * (1 + 2 * Real.pi))
      simpa only [mul_assoc] using h'
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hrootpoly
        (by positivity : 0 ≤ 9216 * (1 + 2 * Real.pi))

/-- Short contribution has polynomial saving. -/
theorem innerShort_contribution_le (n : ℕ) (hn : 16 ≤ n) (hN : 2 ≤ n / lowCut n)
    (hxpow : (Real.log n) ^ (12 : ℕ) ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    (32 * (n : ℝ) * (Real.log n) ^ 2) * divisorShortErrorBudget n *
        (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) ≤
      2048 * (n : ℝ) ^ (15 / 16 : ℝ) := by
  obtain ⟨hL, hA, hLA, hArc⟩ := longModulus_scalar_bounds n hn hN
  have hn0 : (0 : ℝ) < n := by positivity
  have hshort := divisorShortErrorBudget_le n (by omega)
  obtain ⟨hpoly, hrootpoly, hshortpoly, _⟩ := inner_polynomial_absorption n hn hxpow
  calc
    _ ≤ (32 * (n : ℝ) * (Real.log n) ^ 2) * (8 * (n : ℝ) ^ (3 / 4 : ℝ)) *
        (8 * (Real.log n) ^ 2 / (n : ℝ)) := by gcongr
    _ = 2048 * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log n) ^ 4 := by
      field_simp [ne_of_gt hn0]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hshortpoly
        (by positivity : 0 ≤ (2048 : ℝ))

/-- Proper-power contribution has polynomial saving. -/
theorem innerPower_contribution_le (n : ℕ) (hn : 16 ≤ n) (hN : 2 ≤ n / lowCut n)
    (hxpow : (Real.log n) ^ (12 : ℕ) ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    (32 * (n : ℝ) * (Real.log n) ^ 2) * divisorPowerErrorBudget n *
        (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) ≤
      512 * (n : ℝ) ^ (15 / 16 : ℝ) := by
  obtain ⟨hL, hA, hLA, hArc⟩ := longModulus_scalar_bounds n hn hN
  have hn0 : (0 : ℝ) < n := by positivity
  have hB := lowCut_root_product_le n (by omega)
  obtain ⟨hpoly, hrootpoly, hshortpoly, hpowerpoly⟩ := inner_polynomial_absorption n hn hxpow
  have hpowEq : divisorPowerErrorBudget n =
      2 * ((lowCut n : ℝ) * Real.sqrt (lowCut n) * Real.sqrt n) * Real.log n := by
    unfold divisorPowerErrorBudget
    ring
  calc
    _ = (32 * (n : ℝ) * (Real.log n) ^ 2) *
        (2 * ((lowCut n : ℝ) * Real.sqrt (lowCut n) * Real.sqrt n) * Real.log n) *
        (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) := by
      rw [hpowEq]
    _ ≤ (32 * (n : ℝ) * (Real.log n) ^ 2) *
        (2 * ((lowCut n : ℝ) * Real.sqrt (lowCut n) * Real.sqrt n) * Real.log n) *
        (8 * (Real.log n) ^ 2 / (n : ℝ)) := by gcongr
    _ = 512 * ((lowCut n : ℝ) * Real.sqrt (lowCut n) * Real.sqrt n) *
        (Real.log n) ^ 5 := by
      field_simp [ne_of_gt hn0]
      ring
    _ ≤ 512 * (n : ℝ) ^ (7 / 8 : ℝ) * (Real.log n) ^ 5 := by
      have h := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (Real.log n) ^ 5)
      have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (512 : ℝ))
      simpa only [mul_assoc] using h'
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpowerpoly
        (by positivity : 0 ≤ (512 : ℝ))

/-- The explicit finite inner estimate is `O(n/log²n + n^(15/16))`. -/
theorem dilatedPrimeModel_inner_error_le_asymptotic :
    ∃ D₀ D₁ : ℝ, 0 < D₀ ∧ 0 < D₁ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ‖innerSmallShiftedArcSum n (longModulusCutoff n) (longModulusCutoff n)
          (fun q a β => plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β) ^ 2) -
        innerSmallShiftedArcSum n (longModulusCutoff n) (longModulusCutoff n)
          (fun q a β => dilatedPrimeModel n q a β ^ 2)‖ ≤
        D₀ * (n : ℝ) * (Real.log n) ^ (-(2 : ℝ)) +
          D₁ * (n : ℝ) ^ (15 / 16 : ℝ) := by
  obtain ⟨M, hM, hbound⟩ := dilatedPrimeModel_inner_error_le_divisorBudget 12
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpow := ((isLittleO_log_rpow_rpow_atTop (12 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 16)).comp_tendsto ht).bound one_pos
  refine ⟨6144 * (1 + 2 * Real.pi) * M * 2 ^ 13 * 4 ^ 13,
    19968 * (1 + 2 * Real.pi) + 9216 * (1 + 2 * Real.pi) + 2048 + 512,
    by positivity, by positivity, ?_⟩
  filter_upwards [hbound, eventually_n_div_lowCut_ge 2, Filter.eventually_ge_atTop 16,
    dilatedDivisorLinearErrorBudget_eventually_nonneg 12 hM, hpow] with n hb hN hn hE0 hp
  have hn0 : 0 < n := by omega
  have hn0R : (0 : ℝ) < n := by positivity
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hxpow : (Real.log n) ^ (12 : ℕ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h12 : (12 : ℝ) = ((12 : ℕ) : ℝ) := by norm_num
    rw [h12] at hp
    simpa only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_natCast,
      abs_of_nonneg (pow_nonneg hlog0 12), abs_of_nonneg (Real.rpow_nonneg hn0R.le _),
      one_mul] using hp
  have hC := dilatedDivisorInnerAmplitudeCap_le_thirtyTwo n hn
  have hArc0 : 0 ≤ 2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ) := by
    positivity
  have hmain := innerMain_contribution_le n hM hn hN
  have hnon := innerNonroot_contribution_le n hn hN hxpow
  have hroot := innerRoot_contribution_le n hn hN hxpow
  have hshort := innerShort_contribution_le n hn hN hxpow
  have hpower := innerPower_contribution_le n hn hN hxpow
  calc
    _ ≤ dilatedDivisorInnerAmplitudeCap n *
        dilatedDivisorLinearErrorBudget n (longModulusCutoff n) (longModulusCutoff n) 12 M *
        (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) := hb
    _ ≤ (32 * (n : ℝ) * (Real.log n) ^ 2) *
        dilatedDivisorLinearErrorBudget n (longModulusCutoff n) (longModulusCutoff n) 12 M *
        (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hE0) hArc0
    _ = (32 * (n : ℝ) * (Real.log n) ^ 2) *
          (((longModulusCutoff n : ℝ) * (1 + 2 * Real.pi * (longModulusCutoff n : ℝ))) *
            divisorLongEnvelopeMain n 12 M) *
          (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) +
        (32 * (n : ℝ) * (Real.log n) ^ 2) *
          (((longModulusCutoff n : ℝ) * (1 + 2 * Real.pi * (longModulusCutoff n : ℝ))) *
            divisorLongEnvelopeNonroot n) *
          (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) +
        (32 * (n : ℝ) * (Real.log n) ^ 2) *
          (((longModulusCutoff n : ℝ) * (1 + 2 * Real.pi * (longModulusCutoff n : ℝ))) *
            divisorLongEnvelopeRoot n) *
          (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) +
        (32 * (n : ℝ) * (Real.log n) ^ 2) * divisorShortErrorBudget n *
          (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) +
        (32 * (n : ℝ) * (Real.log n) ^ 2) * divisorPowerErrorBudget n *
          (2 * (longModulusCutoff n : ℝ) * (longModulusCutoff n : ℝ) / (n : ℝ)) := by
      unfold dilatedDivisorLinearErrorBudget divisorLongEnvelopeCap
      ring
    _ ≤ 6144 * (1 + 2 * Real.pi) * M * 2 ^ 13 * 4 ^ 13 * (n : ℝ) *
          (Real.log n) ^ (-(2 : ℝ)) +
        19968 * (1 + 2 * Real.pi) * (n : ℝ) ^ (15 / 16 : ℝ) +
        9216 * (1 + 2 * Real.pi) * (n : ℝ) ^ (15 / 16 : ℝ) +
        2048 * (n : ℝ) ^ (15 / 16 : ℝ) +
        512 * (n : ℝ) ^ (15 / 16 : ℝ) := by
      exact add_le_add (add_le_add (add_le_add (add_le_add hmain hnon) hroot) hshort) hpower
    _ = _ := by ring

/-- The signed inner-arc discrepancy for the concrete model is `o(n)`. -/
theorem innerMajorArcDiscrepancy_dilatedPrimeModel :
    InnerMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff longModulusCutoff := by
  obtain ⟨D₀, D₁, hD₀, hD₁, hbound⟩ := dilatedPrimeModel_inner_error_le_asymptotic
  unfold InnerMajorArcDiscrepancy EvenSmall
  intro e he
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hC0 : 0 ≤ 2 * D₀ / e := by positivity
  have hC1 : 0 ≤ 2 * D₁ / e := by positivity
  have hlog := (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop
    (Real.sqrt (2 * D₀ / e) + 1)
  have hroot := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp ht).eventually_ge_atTop
    (2 * D₁ / e)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ‖innerSmallShiftedArcSum n (longModulusCutoff n) (longModulusCutoff n)
          (fun q a β => plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β) ^ 2) -
        innerSmallShiftedArcSum n (longModulusCutoff n) (longModulusCutoff n)
          (fun q a β => dilatedPrimeModel n q a β ^ 2)‖ ≤ e * (n : ℝ) := by
    filter_upwards [hbound, hlog, hroot, Filter.eventually_ge_atTop 1] with n hb hx hz hn
    change Real.sqrt (2 * D₀ / e) + 1 ≤ Real.log n at hx
    change 2 * D₁ / e ≤ (n : ℝ) ^ (1 / 16 : ℝ) at hz
    have hn0 : (0 : ℝ) < n := by positivity
    have hx0 : 0 < Real.log n := by
      have hsqrt : 0 ≤ Real.sqrt (2 * D₀ / e) := Real.sqrt_nonneg _
      linarith
    have hx2 : 2 * D₀ / e ≤ (Real.log n) ^ 2 := by
      calc
        _ = (Real.sqrt (2 * D₀ / e)) ^ 2 := (Real.sq_sqrt hC0).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    have hmain : D₀ * (Real.log n) ^ (-(2 : ℝ)) ≤ e / 2 := by
      rw [Real.rpow_neg hx0.le (2 : ℝ)]
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2, Real.rpow_natCast, ← div_eq_mul_inv]
      apply (div_le_iff₀ (sq_pos_of_pos hx0)).mpr
      have h := (div_le_iff₀ he).mp hx2
      nlinarith
    have hz0 : 0 < (n : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hn0 _
    have hsmall : D₁ * (n : ℝ) ^ (-(1 / 16 : ℝ)) ≤ e / 2 := by
      rw [Real.rpow_neg hn0.le (1 / 16 : ℝ), ← div_eq_mul_inv]
      apply (div_le_iff₀ hz0).mpr
      have h := (div_le_iff₀ he).mp hz
      nlinarith
    calc
      _ ≤ D₀ * (n : ℝ) * (Real.log n) ^ (-(2 : ℝ)) +
          D₁ * (n : ℝ) ^ (15 / 16 : ℝ) := hb
      _ = (D₀ * (Real.log n) ^ (-(2 : ℝ))) * (n : ℝ) +
          (D₁ * (n : ℝ) ^ (-(1 / 16 : ℝ))) * (n : ℝ) := by
        rw [show (15 / 16 : ℝ) = 1 + (-(1 / 16 : ℝ)) by norm_num,
          Real.rpow_add hn0, Real.rpow_one]
        ring
      _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hmain hn0.le)
          (mul_le_mul_of_nonneg_right hsmall hn0.le)
      _ = e * (n : ℝ) := by ring
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N, fun n hn _heven => hN n hn⟩

/-! ### Milestone 73: signed skirt difference and energy interface -/

/-- Square-difference form with a free Young parameter. -/
theorem norm_sq_sub_sq_le_energy (z w : ℂ) {η : ℝ} (hη : 0 < η) :
    ‖z ^ 2 - w ^ 2‖ ≤ (1 + 1 / η) * ‖z - w‖ ^ 2 + η * ‖w‖ ^ 2 := by
  have hfactor : z ^ 2 - w ^ 2 = (2 : ℂ) * w * (z - w) + (z - w) ^ 2 := by ring
  have hmain : 2 * ‖w‖ * ‖z - w‖ ≤ (1 / η) * ‖z - w‖ ^ 2 + η * ‖w‖ ^ 2 := by
    apply le_of_mul_le_mul_right ?_ hη
    have hsq := sq_nonneg (η * ‖w‖ - ‖z - w‖)
    field_simp
    nlinarith only [hsq]
  calc
    _ ≤ ‖(2 : ℂ) * w * (z - w)‖ + ‖(z - w) ^ 2‖ := hfactor ▸ norm_add_le _ _
    _ = 2 * ‖w‖ * ‖z - w‖ + ‖z - w‖ ^ 2 := by simp [norm_pow]
    _ ≤ _ := by linarith

/-- Interval-integral form of the square-difference energy inequality. -/
theorem intervalIntegral_sq_sub_norm_le_energy (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G) {η : ℝ} (hη : 0 < η)
    (m u v : ℝ) (huv : u ≤ v) :
    ‖∫ β in u..v, (F β ^ 2 - G β ^ 2) * phase (-m * β)‖ ≤
      (1 + 1 / η) * (∫ β in u..v, ‖F β - G β‖ ^ 2) +
        η * (∫ β in u..v, ‖G β‖ ^ 2) := by
  have hD : Continuous (fun β => ‖F β - G β‖ ^ 2) := ((hF.sub hG).norm.pow 2)
  have hG2 : Continuous (fun β => ‖G β‖ ^ 2) := hG.norm.pow 2
  have hDi : IntervalIntegrable (fun β => ‖F β - G β‖ ^ 2) volume u v :=
    hD.intervalIntegrable _ _
  have hGi : IntervalIntegrable (fun β => ‖G β‖ ^ 2) volume u v :=
    hG2.intervalIntegrable _ _
  have hcomp : Continuous (fun β => (F β ^ 2 - G β ^ 2) * phase (-m * β)) := by
    unfold phase
    fun_prop
  have hNi : IntervalIntegrable
      (fun β => ‖(F β ^ 2 - G β ^ 2) * phase (-m * β)‖) volume u v :=
    hcomp.norm.intervalIntegrable _ _
  calc
    _ ≤ ∫ β in u..v, ‖(F β ^ 2 - G β ^ 2) * phase (-m * β)‖ :=
      intervalIntegral.norm_integral_le_integral_norm huv
    _ ≤ ∫ β in u..v, ((1 + 1 / η) * ‖F β - G β‖ ^ 2 + η * ‖G β‖ ^ 2) := by
      apply intervalIntegral.integral_mono_on huv hNi ((hDi.const_mul _).add (hGi.const_mul _))
      intro β _hβ
      rw [norm_mul, show ‖phase (-m * β)‖ = 1 by simp, mul_one]
      exact norm_sq_sub_sq_le_energy _ _ hη
    _ = _ := by
      rw [intervalIntegral.integral_add (hDi.const_mul _) (hGi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Direct signed skirt difference as a sum of squared-difference integrals. -/
def skirtSmallShiftedArcDifference (n R H₀ : ℕ) (F G : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
        ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
            (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β)) +
          (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
            (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β)))

/-- The direct squared skirt difference is exactly actual minus model. -/
theorem skirtSmallShiftedArcDifference_eq_sub (n R H₀ : ℕ) (F G : ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ q a : ℕ, Continuous (F q a)) (hG : ∀ q a : ℕ, Continuous (G q a)) :
    skirtSmallShiftedArcDifference n R H₀ F G =
      skirtSmallShiftedArcSum n R H₀ (fun q a β => F q a β ^ 2) -
        skirtSmallShiftedArcSum n R H₀ (fun q a β => G q a β ^ 2) := by
  classical
  unfold skirtSmallShiftedArcDifference skirtSmallShiftedArcSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [← mul_sub]
  congr 1
  have hphase : Continuous (fun β : ℝ => phase (-(n : ℝ) * β)) := by unfold phase; fun_prop
  have hsub (u v : ℝ) :
      (∫ β in u..v, (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β)) =
        (∫ β in u..v, F q a β ^ 2 * phase (-(n : ℝ) * β)) -
          ∫ β in u..v, G q a β ^ 2 * phase (-(n : ℝ) * β) := by
    have hiF : IntervalIntegrable (fun β => F q a β ^ 2 * phase (-(n : ℝ) * β))
        volume u v := (((hF q a).pow 2).mul hphase).intervalIntegrable _ _
    have hiG : IntervalIntegrable (fun β => G q a β ^ 2 * phase (-(n : ℝ) * β))
        volume u v := (((hG q a).pow 2).mul hphase).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hiF hiG]
    apply intervalIntegral.integral_congr
    intro β _hβ
    ring
  rw [hsub, hsub]
  ring

/-- Squared actual-minus-model energy on the same two-sided skirt arcs. -/
def skirtErrorEnergy (n R H₀ : ℕ) (F G : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
          ‖F q a β - G q a β‖ ^ 2) +
        (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
          ‖F q a β - G q a β‖ ^ 2))

/-- Squared model energy on the same two-sided skirt arcs. -/
def skirtModelEnergy (n R H₀ : ℕ) (G : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
          ‖G q a β‖ ^ 2) +
        (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
          ‖G q a β‖ ^ 2))

/-- The signed skirt discrepancy is bounded by its own error and model energies. -/
theorem skirtSmallShiftedArcSum_sub_norm_le_energy (n R H₀ : ℕ)
    (F G : ℕ → ℕ → ℝ → ℂ) (hF : ∀ q a : ℕ, Continuous (F q a))
    (hG : ∀ q a : ℕ, Continuous (G q a)) {η : ℝ} (hη : 0 < η) :
    ‖skirtSmallShiftedArcSum n R H₀ (fun q a β => F q a β ^ 2) -
      skirtSmallShiftedArcSum n R H₀ (fun q a β => G q a β ^ 2)‖ ≤
        (1 + 1 / η) * skirtErrorEnergy n R H₀ F G + η * skirtModelEnergy n R H₀ G := by
  classical
  rw [← skirtSmallShiftedArcDifference_eq_sub n R H₀ F G hF hG]
  have hlocal (q a : ℕ) :
      ‖phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
        ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
            (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β)) +
          (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
            (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β)))‖ ≤
        (1 + 1 / η) *
          ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
              ‖F q a β - G q a β‖ ^ 2) +
            (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
              ‖F q a β - G q a β‖ ^ 2)) +
        η * ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
              ‖G q a β‖ ^ 2) +
            (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
              ‖G q a β‖ ^ 2)) := by
    rw [norm_mul, show ‖phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ = 1 by simp, one_mul]
    have hρ : 0 ≤ innerArcRadius n q H₀ := (innerArcRadius_nonneg_le n q H₀).1
    have hρH : innerArcRadius n q H₀ ≤ (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) :=
      (innerArcRadius_nonneg_le n q H₀).2
    have hleft := intervalIntegral_sq_sub_norm_le_energy (F q a) (G q a)
      (hF q a) (hG q a) hη (n : ℝ) (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))
      (-innerArcRadius n q H₀) (by linarith)
    have hright := intervalIntegral_sq_sub_norm_le_energy (F q a) (G q a)
      (hF q a) (hG q a) hη (n : ℝ) (innerArcRadius n q H₀)
      ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) hρH
    convert (norm_add_le _ _).trans (add_le_add hleft hright) using 1 <;> ring
  unfold skirtSmallShiftedArcDifference
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
            ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
                (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β)) +
              (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
                (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β)))‖ := norm_sum_le ..
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
            ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
                (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β)) +
              (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
                (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β)))‖ := by
      apply sum_le_sum
      intro q _hq
      exact norm_sum_le ..
    _ ≤ _ := by
      calc
        _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ((1 + 1 / η) *
                  ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
                      ‖F q a β - G q a β‖ ^ 2) +
                    (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
                      ‖F q a β - G q a β‖ ^ 2)) +
                η * ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
                      ‖G q a β‖ ^ 2) +
                    (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
                      ‖G q a β‖ ^ 2))) := sum_le_sum fun q _ => sum_le_sum fun a _ => hlocal q a
        _ = _ := by
          unfold skirtErrorEnergy skirtModelEnergy
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]

/-- Separate error-energy and model-energy inputs imply the signed skirt estimate. -/
theorem skirtMajorArcDiscrepancy_of_energy (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R H₀ : ℕ → ℕ)
    (hmodel : ∀ n q h : ℕ, Continuous (model n q h))
    (herr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      skirtErrorEnergy n (R n) (H₀ n)
        (fun q a β => plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β)) (model n) ≤
          δ * (n : ℝ))
    (hmod : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      skirtModelEnergy n (R n) (H₀ n) (model n) ≤ C * (n : ℝ)) :
    SkirtMajorArcDiscrepancy model R H₀ := by
  obtain ⟨C, hC, hmod⟩ := hmod
  intro e he
  let η : ℝ := e / (2 * (C + 1))
  let δ : ℝ := (e / 2) / (1 + 1 / η)
  have hCp : 0 < C + 1 := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδconst : (1 + 1 / η) * δ = e / 2 := by
    dsimp [δ]
    field_simp
  have hηC : η * C ≤ e / 2 := by
    calc
      η * C ≤ η * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = e / 2 := by dsimp [η]; field_simp
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ‖skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β =>
          plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β) ^ 2) -
        skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β => model n q a β ^ 2)‖ ≤
          e * (n : ℝ) := by
    filter_upwards [herr δ hδ, hmod] with n he hn
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    calc
      _ ≤ (1 + 1 / η) * skirtErrorEnergy n (R n) (H₀ n)
          (fun q a β => plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β)) (model n) +
          η * skirtModelEnergy n (R n) (H₀ n) (model n) :=
        skirtSmallShiftedArcSum_sub_norm_le_energy n (R n) (H₀ n) _ _
          (fun q a => continuous_actualArcAmplitude n q a) (hmodel n) hη
      _ ≤ (1 + 1 / η) * (δ * (n : ℝ)) + η * (C * (n : ℝ)) := by gcongr
      _ = ((1 + 1 / η) * δ) * (n : ℝ) + (η * C) * (n : ℝ) := by ring
      _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) := by rw [hδconst]; gcongr
      _ = e * (n : ℝ) := by ring
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N, fun n hn _heven => hN n hn⟩

/-! ### Milestone 74: eventual exact shifted-arc decomposition -/

/-- The wide-arc cutoff arithmetic holds eventually. -/
theorem eventually_arc_cutoff_bound :
    ∀ᶠ n : ℕ in Filter.atTop, 512 * (cutoffB n) ^ 2 * logSq n < n := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 3)).comp_tendsto ht).bound
      (by norm_num : (0 : ℝ) < 1 / 16384)
  filter_upwards [hp, Filter.eventually_ge_atTop 2] with n hp hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hp2 : (Real.log n) ^ 2 ≤ (1 / 16384 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2] at hp
    simpa only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_natCast,
      abs_of_nonneg (pow_nonneg hlog0 2), abs_of_nonneg (Real.rpow_nonneg hn0.le _)] using hp
  have hcut := GoldbachMajorArc.Polylog.cutoff_le_log 1 hn
  simp only [GoldbachMajorArc.Polylog.cutoff, pow_one] at hcut
  have hlogSq : (logSq n : ℝ) ≤ 16 * (Real.log n) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (Nat.log 2 (n + 2))) hcut 2
    unfold logSq
    rw [Nat.cast_pow]
    calc
      _ ≤ (4 * Real.log n) ^ 2 := hsq
      _ = _ := by ring
  have hB : (cutoffB n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hB2 : (cutoffB n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (cutoffB n)) hB 2
    have heq : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    exact hsq.trans_eq heq
  have hterm : ((512 * (cutoffB n) ^ 2 * logSq n : ℕ) : ℝ) ≤
      8192 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ 2 := by
    have hprod := mul_le_mul hB2 hlogSq (by positivity) (by positivity)
    have h512 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 512)
    convert h512 using 1 <;> push_cast <;> ring
  have hhalf : 8192 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ 2 ≤ (1 / 2 : ℝ) * n := by
    have hmul := mul_le_mul_of_nonneg_left hp2
      (show 0 ≤ 8192 * (n : ℝ) ^ (2 / 3 : ℝ) by positivity)
    calc
      _ ≤ 8192 * (n : ℝ) ^ (2 / 3 : ℝ) * ((1 / 16384 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := hmul
      _ = (1 / 2 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  have hmain : ((512 * (cutoffB n) ^ 2 * logSq n : ℕ) : ℝ) < n :=
    hterm.trans_lt (hhalf.trans_lt (by nlinarith))
  exact_mod_cast hmain

/-- The exact shifted-arc decomposition is available eventually, without extra inputs. -/
theorem hasShiftedArcDecomposition : HasShiftedArcDecomposition := by
  unfold HasShiftedArcDecomposition
  filter_upwards [eventually_arc_cutoff_bound, Filter.eventually_ge_atTop 2] with n hn hn2
  have hn0 : (0 : ℝ) < n := by positivity
  have hmainR : ((512 * (cutoffB n) ^ 2 * logSq n : ℕ) : ℝ) < n := by exact_mod_cast hn
  have hQ : 1 ≤ cutoffB n := by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have hQ0 : (0 : ℝ) < cutoffB n := by exact_mod_cast hQ
  have hHr : (cutoffH n : ℝ) / (n : ℝ) < 1 / (2 * (cutoffB n : ℝ)) := by
    have hmul : (cutoffH n : ℝ) * (2 * (cutoffB n : ℝ)) < n := by
      unfold cutoffH
      unfold logSq at hmainR
      convert hmainR using 1 <;> push_cast <;> ring
    have hlt : (cutoffH n : ℝ) < (n : ℝ) / (2 * (cutoffB n : ℝ)) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * cutoffB n)).mpr hmul
    calc
      _ < ((n : ℝ) / (2 * (cutoffB n : ℝ))) / (n : ℝ) :=
        div_lt_div_of_pos_right hlt hn0
      _ = _ := by field_simp
  have hhalf : 1 / (2 * (cutoffB n : ℝ)) < 1 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * cutoffB n)).mpr
    have hQ' : (1 : ℝ) ≤ cutoffB n := by exact_mod_cast hQ
    nlinarith
  have hρ0 : 0 ≤ (cutoffH n : ℝ) / (n : ℝ) := by positivity
  have hρ1 : (cutoffH n : ℝ) / (n : ℝ) < 1 := hHr.trans hhalf
  have hint : ∀ q ∈ Finset.Icc 2 (cutoffB n),
      ∀ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        0 < (a : ℝ) / (q : ℝ) - (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) ∧
          (a : ℝ) / (q : ℝ) + (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) < 1 := by
    intro q hq a ha
    obtain ⟨hq2, hqB⟩ := Finset.mem_Icc.mp hq
    obtain ⟨haRange, haCop⟩ := Finset.mem_filter.mp ha
    have hq0 : 0 < q := by omega
    have hq0R : (0 : ℝ) < q := by exact_mod_cast hq0
    have ha0 : 0 < a := by
      by_contra h
      have haZ : a = 0 := by omega
      subst a
      have hq1 : q = 1 := (Nat.coprime_zero_left q).mp haCop
      omega
    have halt : a < q := by
      have haLe : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp haRange)
      by_contra h
      have haq : a = q := by omega
      subst a
      have hq1 : q = 1 := (Nat.coprime_self q).mp haCop
      omega
    have hqB2 : q ≤ 2 * cutoffB n := by omega
    have hBq : 1 / (2 * (cutoffB n : ℝ)) ≤ 1 / (q : ℝ) :=
      one_div_le_one_div_of_le hq0R (by exact_mod_cast hqB2)
    have hHnq : (cutoffH n : ℝ) / (n : ℝ) < 1 / (q : ℝ) := hHr.trans_le hBq
    have hHq : (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) < 1 / (q : ℝ) := by
      calc
        _ = ((cutoffH n : ℝ) / (n : ℝ)) / (q : ℝ) := by field_simp
        _ ≤ (cutoffH n : ℝ) / (n : ℝ) :=
          div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ q by omega))
        _ < _ := hHnq
    constructor
    · have haq : (1 : ℝ) / q ≤ (a : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ hq0R.le
        exact_mod_cast ha0
      linarith
    · have hle : (a : ℝ) / q + 1 / q ≤ 1 := by
        rw [← add_div]
        apply (div_le_one hq0R).mpr
        exact_mod_cast (show a + 1 ≤ q by omega)
      linarith
  exact deepIntegral_eq_diagonal_sub_actualShiftedArcSum n hn hQ hρ0 hρ1 hint

/-- After M72 and M74, only skirt, large-modulus, and model-main-term inputs remain. -/
theorem evenSmall_deepIntegral_of_skirt_large_model_dilatedPrimeModel
    (hskirt : SkirtMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff longModulusCutoff)
    (hlarge : LargeMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff)
    (hmain : ModelMainTerm dilatedPrimeModel) :
    EvenSmall deepIntegral :=
  evenSmall_deepIntegral_of_inner_skirt_large_dilatedPrimeModel
    longModulusCutoff longModulusCutoff hasShiftedArcDecomposition
    innerMajorArcDiscrepancy_dilatedPrimeModel hskirt hlarge hmain

/-! ### Milestone 75: signed large-modulus energy interface -/

/-- Direct signed large-modulus difference as squared-difference integrals. -/
def largeShiftedArcDifference (n R : ℕ) (F G : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
        ∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
          ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
          (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β)

/-- The direct large-modulus squared difference is exactly actual minus model. -/
theorem largeShiftedArcDifference_eq_sub (n R : ℕ) (F G : ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ q a : ℕ, Continuous (F q a)) (hG : ∀ q a : ℕ, Continuous (G q a)) :
    largeShiftedArcDifference n R F G =
      largeShiftedArcSum n R (fun q a β => F q a β ^ 2) -
        largeShiftedArcSum n R (fun q a β => G q a β ^ 2) := by
  classical
  unfold largeShiftedArcDifference largeShiftedArcSum shiftedArcSumFilter
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [← mul_sub]
  congr 1
  have hphase : Continuous (fun β : ℝ => phase (-(n : ℝ) * β)) := by unfold phase; fun_prop
  have hiF : IntervalIntegrable (fun β => F q a β ^ 2 * phase (-(n : ℝ) * β)) volume
      (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) :=
    (((hF q a).pow 2).mul hphase).intervalIntegrable _ _
  have hiG : IntervalIntegrable (fun β => G q a β ^ 2 * phase (-(n : ℝ) * β)) volume
      (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) :=
    (((hG q a).pow 2).mul hphase).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hiF hiG]
  apply intervalIntegral.integral_congr
  intro β _hβ
  ring

/-- Actual-minus-model energy on the full large-modulus arcs. -/
def largeErrorEnergy (n R : ℕ) (F G : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖F q a β - G q a β‖ ^ 2

/-- Model energy on the full large-modulus arcs. -/
def largeModelEnergy (n R : ℕ) (G : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖G q a β‖ ^ 2

/-- The signed large-modulus discrepancy is bounded by its own energies. -/
theorem largeShiftedArcSum_sub_norm_le_energy (n R : ℕ) (F G : ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ q a : ℕ, Continuous (F q a)) (hG : ∀ q a : ℕ, Continuous (G q a))
    {η : ℝ} (hη : 0 < η) :
    ‖largeShiftedArcSum n R (fun q a β => F q a β ^ 2) -
      largeShiftedArcSum n R (fun q a β => G q a β ^ 2)‖ ≤
        (1 + 1 / η) * largeErrorEnergy n R F G + η * largeModelEnergy n R G := by
  classical
  rw [← largeShiftedArcDifference_eq_sub n R F G hF hG]
  have hlocal (q a : ℕ) :
      ‖phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
        (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
          ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
          (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β))‖ ≤
        (1 + 1 / η) *
          (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
            ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))), ‖F q a β - G q a β‖ ^ 2) +
        η * (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
            ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))), ‖G q a β‖ ^ 2) := by
    rw [norm_mul, show ‖phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ = 1 by simp, one_mul]
    exact intervalIntegral_sq_sub_norm_le_energy (F q a) (G q a) (hF q a) (hG q a)
      hη (n : ℝ) _ _ (by
        have hρ : 0 ≤ (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) := by positivity
        linarith)
  unfold largeShiftedArcDifference
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
            ∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
              ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
              (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β)‖ := norm_sum_le ..
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
            ∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
              ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
              (F q a β ^ 2 - G q a β ^ 2) * phase (-(n : ℝ) * β)‖ := by
      apply sum_le_sum
      intro q _hq
      exact norm_sum_le ..
    _ ≤ _ := by
      calc
        _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ((1 + 1 / η) *
                  (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
                    ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))), ‖F q a β - G q a β‖ ^ 2) +
                η * (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
                    ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))), ‖G q a β‖ ^ 2)) :=
          sum_le_sum fun q _ => sum_le_sum fun a _ => hlocal q a
        _ = _ := by
          unfold largeErrorEnergy largeModelEnergy
          simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- Separate large-sieve error-energy and model-energy inputs imply large-modulus accuracy. -/
theorem largeMajorArcDiscrepancy_of_energy (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R : ℕ → ℕ)
    (hmodel : ∀ n q h : ℕ, Continuous (model n q h))
    (herr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      largeErrorEnergy n (R n)
        (fun q a β => plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β)) (model n) ≤
          δ * (n : ℝ))
    (hmod : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      largeModelEnergy n (R n) (model n) ≤ C * (n : ℝ)) :
    LargeMajorArcDiscrepancy model R := by
  obtain ⟨C, hC, hmod⟩ := hmod
  intro e he
  let η : ℝ := e / (2 * (C + 1))
  let δ : ℝ := (e / 2) / (1 + 1 / η)
  have hCp : 0 < C + 1 := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδconst : (1 + 1 / η) * δ = e / 2 := by dsimp [δ]; field_simp
  have hηC : η * C ≤ e / 2 := by
    calc
      η * C ≤ η * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = e / 2 := by dsimp [η]; field_simp
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ‖largeShiftedArcSum n (R n) (fun q a β =>
          plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β) ^ 2) -
        largeShiftedArcSum n (R n) (fun q a β => model n q a β ^ 2)‖ ≤ e * (n : ℝ) := by
    filter_upwards [herr δ hδ, hmod] with n he hn
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    calc
      _ ≤ (1 + 1 / η) * largeErrorEnergy n (R n)
          (fun q a β => plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β)) (model n) +
          η * largeModelEnergy n (R n) (model n) :=
        largeShiftedArcSum_sub_norm_le_energy n (R n) _ _
          (fun q a => continuous_actualArcAmplitude n q a) (hmodel n) hη
      _ ≤ (1 + 1 / η) * (δ * (n : ℝ)) + η * (C * (n : ℝ)) := by gcongr
      _ = ((1 + 1 / η) * δ) * (n : ℝ) + (η * C) * (n : ℝ) := by ring
      _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) := by rw [hδconst]; gcongr
      _ = e * (n : ℝ) := by ring
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N, fun n hn _heven => hN n hn⟩

/-! ### Milestone 76: reduced model means and exact large-arc modes -/

/-- The Ramanujan sum at numerator one is the Möbius value. -/
theorem goldbachRam_one_eq_moebius (q : ℕ) :
    GoldbachMajorArc.ram q 1 = (ArithmeticFunction.moebius q : ℂ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [GoldbachMajorArc.ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [GoldbachMajorArc.ram_one]
    | succ k =>
      have hd (a : ℕ) : ¬p ^ (a + 1) ∣ 1 := by
        intro ha
        exact (Nat.one_lt_pow (Nat.succ_ne_zero a) hp.one_lt).ne' (Nat.dvd_one.mp ha)
      rw [GoldbachMajorArc.ram_primePower p k 1 hp,
        ArithmeticFunction.moebius_apply_prime_pow hp (Nat.succ_ne_zero k), ite_eq_right (hd k)]
      cases k with
      | zero => norm_num
      | succ k => simp [hd k]
  | coprime q r hq hr hqr iq ir =>
    rw [GoldbachMajorArc.ram_mul (by omega) (by omega) hqr, iq, ir,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hqr, Int.cast_mul]

/-- On a reduced arc, the dilated local mean depends only on the reduced modulus. -/
theorem dilatedLocalMean_eq_moebius {q h : ℕ} (hq : 0 < q) (hh : h.Coprime q) (a : ℕ) :
    dilatedLocalMean q a h =
      (ArithmeticFunction.moebius (dilatedModulus q a) : ℂ) /
        (dilatedModulus q a).totient := by
  unfold dilatedLocalMean
  rw [GoldbachMajorArc.unitMean_eq_ram (coprime_dilatedNumerator hq hh a),
    goldbachRam_one_eq_moebius]

/-- Archimedean transform of one integer Fourier mode on a wide arc. -/
def wideArcModeKernel (n q : ℕ) (m : ℤ) : ℂ :=
  let ρ : ℝ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))
  if m = 0 then ((2 * ρ : ℝ) : ℂ)
  else ((Real.sin (2 * Real.pi * (m : ℝ) * ρ) : ℝ) : ℂ) /
    ((Real.pi * (m : ℝ) : ℝ) : ℂ)

/-- Exact symmetric transform of a Fourier mode, including the zero mode. -/
theorem integral_phase_symmetric_eq_wideArcModeKernel (n q : ℕ) (m : ℤ) :
    (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
      ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))), phase ((m : ℝ) * β)) =
        wideArcModeKernel n q m := by
  let ρ : ℝ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  by_cases hm : m = 0
  · subst m
    simp [wideArcModeKernel, phase, ρ, show ρ - (-ρ) = 2 * ρ by ring]
  · simp only [wideArcModeKernel, hm, if_false]
    exact integral_phase_symmetric m hm ρ

/-- Exact coefficient and sinc expansion of one shifted wide arc. -/
theorem shiftedWideArc_eq_fourier_modes (n q a : ℕ) :
    phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
      (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β) ^ 2 *
          phase (-(n : ℝ) * β)) =
      ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
        tauCoeff n m * tauCoeff n m' *
          phase (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * ((a : ℝ) / (q : ℝ))) *
          wideArcModeKernel n q (((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) := by
  classical
  let c : ℝ := (a : ℝ) / (q : ℝ)
  let ρ : ℝ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))
  have hpoint (β : ℝ) :
      phase (-(n : ℝ) * c) *
          (plainPolynomial n (tauCoeff n) (c + β) ^ 2 * phase (-(n : ℝ) * β)) =
        ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
          (tauCoeff n m * tauCoeff n m' *
            phase (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * c)) *
            phase (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * β) := by
    rw [show phase (-(n : ℝ) * c) *
        (plainPolynomial n (tauCoeff n) (c + β) ^ 2 * phase (-(n : ℝ) * β)) =
        plainPolynomial n (tauCoeff n) (c + β) ^ 2 * phase (-(n : ℝ) * (c + β)) by
      rw [show -(n : ℝ) * (c + β) = -(n : ℝ) * c + -(n : ℝ) * β by ring, phase_add]
      ring]
    rw [plainPolynomial_sq_expand]
    apply Finset.sum_congr rfl
    intro m _hm
    apply Finset.sum_congr rfl
    intro m' _hm'
    rw [show (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * (c + β)) =
      ((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * c +
        ((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * β by ring, phase_add]
    ring
  change phase (-(n : ℝ) * c) *
    (∫ β in (-ρ)..ρ, plainPolynomial n (tauCoeff n) (c + β) ^ 2 * phase (-(n : ℝ) * β)) = _
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro m _hm
    exact (by unfold phase; fun_prop : Continuous fun β : ℝ =>
      ∑ m' ∈ Finset.range (n + 1),
        (tauCoeff n m * tauCoeff n m' *
          phase (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * c)) *
          phase (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * β)).intervalIntegrable _ _
  apply Finset.sum_congr rfl
  intro m _hm
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro m' _hm'
    exact (by unfold phase; fun_prop : Continuous fun β : ℝ =>
      (tauCoeff n m * tauCoeff n m' *
        phase (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * c)) *
        phase (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * β)).intervalIntegrable _ _
  apply Finset.sum_congr rfl
  intro m' _hm'
  rw [intervalIntegral.integral_const_mul]
  change _ * (∫ β in (-ρ)..ρ, phase (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * β)) = _
  rw [show (∫ β in (-ρ)..ρ, phase (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * β)) =
    wideArcModeKernel n q (((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) from
      integral_phase_symmetric_eq_wideArcModeKernel n q _]

/-- Exact Ramanujan/Fourier form of the large-modulus actual arcs. -/
def largeActualFourierSum (n R : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
      tauCoeff n m * tauCoeff n m' *
        ramanujanPhase q (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ)) *
        wideArcModeKernel n q (((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ))

/-- The large actual arcs equal their signed Ramanujan/sinc expansion. -/
theorem largeActualShiftedArcSum_eq_fourier (n R : ℕ) :
    largeActualShiftedArcSum n R = largeActualFourierSum n R := by
  classical
  unfold largeActualShiftedArcSum largeShiftedArcSum shiftedArcSumFilter largeActualFourierSum
  apply Finset.sum_congr rfl
  intro q _hq
  calc
    _ = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
          tauCoeff n m * tauCoeff n m' *
            phase (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * ((a : ℝ) / (q : ℝ))) *
            wideArcModeKernel n q (((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) := by
      apply Finset.sum_congr rfl
      intro a _ha
      exact shiftedWideArc_eq_fourier_modes n q a
    _ = ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          tauCoeff n m * tauCoeff n m' *
            phase (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ) * ((a : ℝ) / (q : ℝ))) *
            wideArcModeKernel n q (((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _hm
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _hm
      apply Finset.sum_congr rfl
      intro m' _hm'
      unfold ramanujanPhase
      simp only [Finset.mul_sum, Finset.sum_mul]

/-! ### Milestone 77: exponential-polynomial form of the dilated model -/

/-- A finite exponential polynomial with integer frequencies. -/
def exponentialPolynomial {ι : Type*} (s : Finset ι) (A : ι → ℂ) (f : ι → ℤ) (β : ℝ) : ℂ :=
  ∑ i ∈ s, A i * phase ((f i : ℝ) * β)

/-- Finite indices for both dilated model kernels.  The middle coordinate selects the
long (`0`) or subtracted short (`1`) kernel. -/
def dilatedModelIndexSet (n : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((Finset.Icc (cutoffU n + 1) (lowCut n)) ×ˢ Finset.range 2) ×ˢ Finset.range (n + 1)

/-- Coefficient attached to a finite model index. -/
def dilatedModelCoeff (n q h : ℕ) (i : (ℕ × ℕ) × ℕ) : ℂ :=
  if i.1.2 = 0 then
    if i.2 ≤ n / i.1.1 then
      (lowMoebiusWeight (cutoffU n) i.1.1 : ℂ) * dilatedLocalMean q i.1.1 h
    else 0
  else
    if i.2 ≤ cutoffU n then
      -((lowMoebiusWeight (cutoffU n) i.1.1 : ℂ) * dilatedLocalMean q i.1.1 h)
    else 0

/-- Integer frequency attached to a finite model index. -/
def dilatedModelFrequency (i : (ℕ × ℕ) × ℕ) : ℤ := ((i.1.1 * i.2 : ℕ) : ℤ)

/-- The model is one finite exponential polynomial with both truncations retained. -/
theorem dilatedPrimeModel_eq_exponentialPolynomial (n q h : ℕ) (hn : 0 < n) (β : ℝ) :
    dilatedPrimeModel n q h β = exponentialPolynomial (dilatedModelIndexSet n)
      (dilatedModelCoeff n q h) dilatedModelFrequency β := by
  classical
  have hUa : cutoffU n ≤ n := by
    exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le
      (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
  have hfilter (N : ℕ) (hN : N ≤ n) :
      (Finset.range (n + 1)).filter (fun j => j ≤ N) = Finset.range (N + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hsum (a N : ℕ) (hN : N ≤ n) (A : ℂ) :
      (∑ j ∈ Finset.range (n + 1), if j ≤ N then
        A * phase ((a : ℝ) * (j : ℝ) * β) else 0) =
        A * GoldbachMajorArc.kernel N ((a : ℝ) * β) := by
    rw [← Finset.sum_filter, hfilter N hN, GoldbachMajorArc.kernel, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    unfold phase GoldbachMajorArc.phase
    congr 2
    push_cast
    ring
  unfold dilatedPrimeModel exponentialPolynomial dilatedModelIndexSet dilatedModelCoeff
    dilatedModelFrequency
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  rw [show Finset.range 2 = {0, 1} by decide]
  simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.sum_singleton, if_pos, if_neg, Nat.cast_mul]
  simp only [one_ne_zero, if_false, ite_mul, zero_mul]
  push_cast
  rw [hsum a (n / a) (Nat.div_le_self n a), hsum a (cutoffU n) hUa]
  ring

/-- Exact sinc expansion of the square of any finite exponential polynomial. -/
theorem exponentialPolynomial_sq_shiftedArc (n q a : ℕ) {ι : Type*}
    (s : Finset ι) (A : ι → ℂ) (f : ι → ℤ) :
    phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
      (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        exponentialPolynomial s A f β ^ 2 * phase (-(n : ℝ) * β)) =
      ∑ i ∈ s, ∑ j ∈ s, A i * A j * phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
        wideArcModeKernel n q (f i + f j - (n : ℤ)) := by
  classical
  let c : ℝ := (a : ℝ) / (q : ℝ)
  let ρ : ℝ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))
  have hpoint (β : ℝ) :
      phase (-(n : ℝ) * c) * (exponentialPolynomial s A f β ^ 2 * phase (-(n : ℝ) * β)) =
        ∑ i ∈ s, ∑ j ∈ s, (A i * A j * phase (-(n : ℝ) * c)) *
          phase (((f i + f j - (n : ℤ) : ℤ) : ℝ) * β) := by
    rw [show phase (-(n : ℝ) * c) *
        (exponentialPolynomial s A f β ^ 2 * phase (-(n : ℝ) * β)) =
        exponentialPolynomial s A f β ^ 2 *
          (phase (-(n : ℝ) * c) * phase (-(n : ℝ) * β)) by ring]
    unfold exponentialPolynomial
    rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _hj
    have hph : phase ((f i : ℝ) * β) * phase ((f j : ℝ) * β) * phase (-(n : ℝ) * β) =
        phase (((f i + f j - (n : ℤ) : ℤ) : ℝ) * β) := by
      rw [← phase_add, ← phase_add]
      congr 1
      push_cast
      ring
    calc
      _ = A i * A j * phase (-(n : ℝ) * c) *
          (phase ((f i : ℝ) * β) * phase ((f j : ℝ) * β) * phase (-(n : ℝ) * β)) := by ring
      _ = _ := by rw [hph]
  change phase (-(n : ℝ) * c) *
    (∫ β in (-ρ)..ρ, exponentialPolynomial s A f β ^ 2 * phase (-(n : ℝ) * β)) = _
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro i _hi
    exact (by unfold phase; fun_prop : Continuous fun β : ℝ => ∑ j ∈ s,
      (A i * A j * phase (-(n : ℝ) * c)) *
        phase (((f i + f j - (n : ℤ) : ℤ) : ℝ) * β)).intervalIntegrable _ _
  apply Finset.sum_congr rfl
  intro i _hi
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro j _hj
    exact (by unfold phase; fun_prop : Continuous fun β : ℝ =>
      (A i * A j * phase (-(n : ℝ) * c)) *
        phase (((f i + f j - (n : ℤ) : ℤ) : ℝ) * β)).intervalIntegrable _ _
  apply Finset.sum_congr rfl
  intro j _hj
  rw [intervalIntegral.integral_const_mul]
  change _ * (∫ β in (-ρ)..ρ, phase (((f i + f j - (n : ℤ) : ℤ) : ℝ) * β)) = _
  rw [show (∫ β in (-ρ)..ρ, phase (((f i + f j - (n : ℤ) : ℤ) : ℝ) * β)) =
    wideArcModeKernel n q (f i + f j - (n : ℤ)) from
      integral_phase_symmetric_eq_wideArcModeKernel n q _]

/-- Exact Fourier/sinc expansion of one modeled wide arc. -/
theorem shiftedWideArc_model_eq_fourier_modes (n q h : ℕ) (hn : 0 < n) :
    phase (-(n : ℝ) * ((h : ℝ) / (q : ℝ))) *
      (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        dilatedPrimeModel n q h β ^ 2 * phase (-(n : ℝ) * β)) =
      ∑ i ∈ dilatedModelIndexSet n, ∑ j ∈ dilatedModelIndexSet n,
        dilatedModelCoeff n q h i * dilatedModelCoeff n q h j *
          phase (-(n : ℝ) * ((h : ℝ) / (q : ℝ))) *
          wideArcModeKernel n q
            (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ)) := by
  simp_rw [dilatedPrimeModel_eq_exponentialPolynomial n q h hn]
  exact exponentialPolynomial_sq_shiftedArc n q h _ _ _

/-! ### Milestone 78: numerator collapse of the modeled large arcs -/

/-- Model coefficient after evaluating the reduced local mean. -/
def dilatedModelScalar (n q : ℕ) (i : (ℕ × ℕ) × ℕ) : ℂ :=
  if i.1.2 = 0 then
    if i.2 ≤ n / i.1.1 then
      (lowMoebiusWeight (cutoffU n) i.1.1 : ℂ) *
        ((ArithmeticFunction.moebius (dilatedModulus q i.1.1) : ℂ) /
          (dilatedModulus q i.1.1).totient)
    else 0
  else
    if i.2 ≤ cutoffU n then
      -((lowMoebiusWeight (cutoffU n) i.1.1 : ℂ) *
        ((ArithmeticFunction.moebius (dilatedModulus q i.1.1) : ℂ) /
          (dilatedModulus q i.1.1).totient))
    else 0

/-- On reduced numerators, the model coefficient is independent of the numerator. -/
theorem dilatedModelCoeff_eq_scalar {q h : ℕ} (hq : 0 < q) (hh : h.Coprime q)
    (n : ℕ) (i : (ℕ × ℕ) × ℕ) :
    dilatedModelCoeff n q h i = dilatedModelScalar n q i := by
  unfold dilatedModelCoeff dilatedModelScalar
  rw [dilatedLocalMean_eq_moebius hq hh]

/-- Signed Ramanujan/Fourier form of the modeled large arcs. -/
def largeModelFourierSum (n R : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ i ∈ dilatedModelIndexSet n, ∑ j ∈ dilatedModelIndexSet n,
      dilatedModelScalar n q i * dilatedModelScalar n q j *
        ramanujanPhase q (-(n : ℝ)) *
        wideArcModeKernel n q
          (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ))

/-- The modeled large arcs equal their numerator-collapsed Fourier expansion. -/
theorem largeModeledShiftedArcSum_eq_fourier (n R : ℕ) (hn : 0 < n) :
    largeModeledShiftedArcSum n R dilatedPrimeModel = largeModelFourierSum n R := by
  classical
  unfold largeModeledShiftedArcSum largeShiftedArcSum shiftedArcSumFilter largeModelFourierSum
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : 0 < q := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    omega
  calc
    _ = ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ∑ i ∈ dilatedModelIndexSet n, ∑ j ∈ dilatedModelIndexSet n,
          dilatedModelCoeff n q h i * dilatedModelCoeff n q h j *
            phase (-(n : ℝ) * ((h : ℝ) / (q : ℝ))) *
            wideArcModeKernel n q
              (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ)) := by
      apply Finset.sum_congr rfl
      intro h _hh
      exact shiftedWideArc_model_eq_fourier_modes n q h hn
    _ = ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ∑ i ∈ dilatedModelIndexSet n, ∑ j ∈ dilatedModelIndexSet n,
          dilatedModelScalar n q i * dilatedModelScalar n q j *
            phase (-(n : ℝ) * ((h : ℝ) / (q : ℝ))) *
            wideArcModeKernel n q
              (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ)) := by
      apply Finset.sum_congr rfl
      intro h hh
      have hh' : h.Coprime q := (Finset.mem_filter.mp hh).2
      simp only [dilatedModelCoeff_eq_scalar hq0 hh']
    _ = ∑ i ∈ dilatedModelIndexSet n, ∑ j ∈ dilatedModelIndexSet n,
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          dilatedModelScalar n q i * dilatedModelScalar n q j *
            phase (-(n : ℝ) * ((h : ℝ) / (q : ℝ))) *
            wideArcModeKernel n q
              (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro j _hj
      unfold ramanujanPhase
      simp only [Finset.mul_sum, Finset.sum_mul]

/-! ### Milestone 79: exact zero/nonzero-mode split for large moduli -/

/-- Zero-frequency part of the actual large-arc Fourier sum. -/
def largeActualZeroFourierSum (n R : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
      if ((m : ℤ) + (m' : ℤ) - (n : ℤ)) = 0 then
        tauCoeff n m * tauCoeff n m' *
          ramanujanPhase q (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ)) *
          wideArcModeKernel n q (((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ))
      else 0

/-- Nonzero-frequency part of the actual large-arc Fourier sum. -/
def largeActualNonzeroFourierSum (n R : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
      if ((m : ℤ) + (m' : ℤ) - (n : ℤ)) ≠ 0 then
        tauCoeff n m * tauCoeff n m' *
          ramanujanPhase q (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ)) *
          wideArcModeKernel n q (((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ))
      else 0

/-- Zero-frequency part of the modeled large-arc Fourier sum. -/
def largeModelZeroFourierSum (n R : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ i ∈ dilatedModelIndexSet n, ∑ j ∈ dilatedModelIndexSet n,
      if dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ) = 0 then
        dilatedModelScalar n q i * dilatedModelScalar n q j *
          ramanujanPhase q (-(n : ℝ)) *
          wideArcModeKernel n q
            (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ))
      else 0

/-- Nonzero-frequency part of the modeled large-arc Fourier sum. -/
def largeModelNonzeroFourierSum (n R : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ i ∈ dilatedModelIndexSet n, ∑ j ∈ dilatedModelIndexSet n,
      if dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ) ≠ 0 then
        dilatedModelScalar n q i * dilatedModelScalar n q j *
          ramanujanPhase q (-(n : ℝ)) *
          wideArcModeKernel n q
            (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ))
      else 0

/-- Actual Fourier sum is its zero mode plus nonzero modes. -/
theorem largeActualFourierSum_eq_zero_add_nonzero (n R : ℕ) :
    largeActualFourierSum n R =
      largeActualZeroFourierSum n R + largeActualNonzeroFourierSum n R := by
  classical
  unfold largeActualFourierSum largeActualZeroFourierSum largeActualNonzeroFourierSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _hm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m' _hm'
  by_cases hz : ((m : ℤ) + (m' : ℤ) - (n : ℤ)) = 0 <;> simp [hz]

/-- Model Fourier sum is its zero mode plus nonzero modes. -/
theorem largeModelFourierSum_eq_zero_add_nonzero (n R : ℕ) :
    largeModelFourierSum n R =
      largeModelZeroFourierSum n R + largeModelNonzeroFourierSum n R := by
  classical
  unfold largeModelFourierSum largeModelZeroFourierSum largeModelNonzeroFourierSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hz : dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ) = 0 <;>
    simp [hz]

/-- The large discrepancy is exactly zero-mode error plus nonzero-mode error. -/
theorem largeShiftedArcSum_sub_eq_fourier_zero_add_nonzero (n R : ℕ) (hn : 0 < n) :
    largeActualShiftedArcSum n R - largeModeledShiftedArcSum n R dilatedPrimeModel =
      (largeActualZeroFourierSum n R - largeModelZeroFourierSum n R) +
        (largeActualNonzeroFourierSum n R - largeModelNonzeroFourierSum n R) := by
  rw [largeActualShiftedArcSum_eq_fourier, largeModeledShiftedArcSum_eq_fourier n R hn,
    largeActualFourierSum_eq_zero_add_nonzero, largeModelFourierSum_eq_zero_add_nonzero]
  ring

/-- Signed zero-mode large-modulus discrepancy. -/
def LargeZeroModeDiscrepancy (R : ℕ → ℕ) : Prop :=
  EvenSmall (fun n => largeActualZeroFourierSum n (R n) - largeModelZeroFourierSum n (R n))

/-- Signed nonzero-mode large-modulus discrepancy. -/
def LargeNonzeroModeDiscrepancy (R : ℕ → ℕ) : Prop :=
  EvenSmall (fun n => largeActualNonzeroFourierSum n (R n) - largeModelNonzeroFourierSum n (R n))

/-- Zero-mode matching and nonzero-mode dispersion imply large-modulus accuracy. -/
theorem largeMajorArcDiscrepancy_of_zero_nonzero (R : ℕ → ℕ)
    (hzero : LargeZeroModeDiscrepancy R) (hnonzero : LargeNonzeroModeDiscrepancy R) :
    LargeMajorArcDiscrepancy dilatedPrimeModel R := by
  intro e he
  obtain ⟨N₀, h₀⟩ := hzero (e / 2) (half_pos he)
  obtain ⟨N₁, h₁⟩ := hnonzero (e / 2) (half_pos he)
  refine ⟨max (max N₀ N₁) 1, fun n hn heven => ?_⟩
  have hn1 : 0 < n := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    omega
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  change ‖largeActualShiftedArcSum n (R n) -
    largeModeledShiftedArcSum n (R n) dilatedPrimeModel‖ ≤ e * (n : ℝ)
  rw [largeShiftedArcSum_sub_eq_fourier_zero_add_nonzero n (R n) hn1]
  calc
    _ ≤ ‖largeActualZeroFourierSum n (R n) - largeModelZeroFourierSum n (R n)‖ +
        ‖largeActualNonzeroFourierSum n (R n) - largeModelNonzeroFourierSum n (R n)‖ :=
      norm_add_le ..
    _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) :=
      add_le_add (h₀ n hn₀ heven) (h₁ n hn₁ heven)
    _ = e * (n : ℝ) := by ring

/-- The Ramanujan sum at zero is the totient. -/
theorem ramanujanPhase_zero {q : ℕ} (hq : 0 < q) :
    ramanujanPhase q 0 = (q.totient : ℂ) := by
  have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [Finset.mem_filter, Nat.coprime_comm]
  unfold ramanujanPhase
  simp only [zero_mul, show phase 0 = 1 by simp [phase], Finset.sum_const, nsmul_eq_mul,
    mul_one, hcard]

/-- Explicit modulus weight of the actual large-arc zero mode. -/
def largeActualZeroWeight (n R : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    (((2 * (cutoffH n : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (n : ℝ))) : ℝ) : ℂ)

/-- The actual large zero mode factors as diagonal sum times an explicit modulus weight. -/
theorem largeActualZeroFourierSum_eq_diagonal_mul_weight (n R : ℕ) :
    largeActualZeroFourierSum n R = diagonalSum n * largeActualZeroWeight n R := by
  classical
  unfold largeActualZeroFourierSum largeActualZeroWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : 0 < q := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    omega
  have hterm (m m' : ℕ) :
      (if ((m : ℤ) + (m' : ℤ) - (n : ℤ)) = 0 then
        tauCoeff n m * tauCoeff n m' *
          ramanujanPhase q (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ)) *
          wideArcModeKernel n q (((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ))
      else 0) =
      (if m + m' = n then tauCoeff n m * tauCoeff n m' else 0) *
        (((2 * (cutoffH n : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (n : ℝ))) : ℝ) : ℂ) := by
    by_cases hmn : m + m' = n
    · have hz : ((m : ℤ) + (m' : ℤ) - (n : ℤ)) = 0 := by
        have : (m : ℤ) + (m' : ℤ) = (n : ℤ) := by exact_mod_cast hmn
        omega
      have hzR : (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ)) = 0 := by rw [hz]; simp
      simp only [hmn, hz, if_pos, hzR]
      norm_num only [Int.cast_zero]
      rw [ramanujanPhase_zero hq0]
      simp [wideArcModeKernel]
      ring
    · have hz : ((m : ℤ) + (m' : ℤ) - (n : ℤ)) ≠ 0 := by
        intro hzero
        apply hmn
        have : (m : ℤ) + (m' : ℤ) = (n : ℤ) := by omega
        exact_mod_cast this
      simp [hmn, hz]
  unfold diagonalSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _hm
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m' _hm'
  exact hterm m m'

/-! ### Milestone 80: one-dimensional zero-mode tail -/

/-- Negative-target Ramanujan phase is the conjugate library Ramanujan sum. -/
theorem ramanujanPhase_neg_nat_eq_conj_ram (q n : ℕ) :
    ramanujanPhase q (-(n : ℝ)) = (starRingEnd ℂ) (GoldbachMajorArc.ram q n) := by
  unfold ramanujanPhase GoldbachMajorArc.ram
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _ha
  unfold phase GoldbachMajorArc.phase
  rw [← Complex.exp_conj]
  congr 2
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_neg,
    map_mul, map_div₀, map_natCast, map_neg, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_natCast]
  ring

/-- Diagonal coefficient of the model at one modulus. -/
def dilatedModelZeroCoefficient (n q : ℕ) : ℂ :=
  ∑ i ∈ dilatedModelIndexSet n, ∑ j ∈ dilatedModelIndexSet n,
    if dilatedModelFrequency i + dilatedModelFrequency j = (n : ℤ) then
      dilatedModelScalar n q i * dilatedModelScalar n q j
    else 0

/-- Model large zero mode as a single sum over moduli. -/
theorem largeModelZeroFourierSum_eq_modulusSum (n R : ℕ) :
    largeModelZeroFourierSum n R =
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        dilatedModelZeroCoefficient n q * ramanujanPhase q (-(n : ℝ)) *
          (((2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) : ℝ) : ℂ)) := by
  classical
  unfold largeModelZeroFourierSum dilatedModelZeroCoefficient
  apply Finset.sum_congr rfl
  intro q _hq
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hz : dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ) = 0
  · have hz' : dilatedModelFrequency i + dilatedModelFrequency j = (n : ℤ) := by omega
    simp only [hz, hz', if_pos]
    simp [wideArcModeKernel, hz]
  · have hz' : dilatedModelFrequency i + dilatedModelFrequency j ≠ (n : ℤ) := by omega
    simp [hz, hz']

/-- The signed zero-mode error is one explicit tail over moduli. -/
theorem largeZeroModeDifference_eq_modulusSum (n R : ℕ) :
    largeActualZeroFourierSum n R - largeModelZeroFourierSum n R =
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        (((2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) : ℝ) : ℂ)) *
          (diagonalSum n * (q.totient : ℂ) -
            dilatedModelZeroCoefficient n q * ramanujanPhase q (-(n : ℝ))) := by
  rw [largeActualZeroFourierSum_eq_diagonal_mul_weight,
    largeModelZeroFourierSum_eq_modulusSum]
  unfold largeActualZeroWeight
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  push_cast
  ring

/-! ### Milestone 81: quantitative Ramanujan and sinc mode bounds -/

/-- Every wide-arc mode kernel is bounded by the zero-mode height. -/
theorem wideArcModeKernel_norm_le_two_radius (n q : ℕ) (m : ℤ) :
    ‖wideArcModeKernel n q m‖ ≤ 2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) := by
  let ρ : ℝ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  by_cases hm : m = 0
  · subst m
    simp [wideArcModeKernel, ρ, abs_of_nonneg hρ]
  · have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hden : 0 < |(Real.pi * (m : ℝ) : ℝ)| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      positivity
    unfold wideArcModeKernel
    rw [if_neg hm]
    change ‖(((Real.sin (2 * Real.pi * (m : ℝ) * ρ) : ℝ) : ℂ) /
      ((Real.pi * (m : ℝ) : ℝ) : ℂ))‖ ≤ 2 * ρ
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      _ ≤ |2 * Real.pi * (m : ℝ) * ρ| / |Real.pi * (m : ℝ)| :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_abs) hden.le
      _ = 2 * ρ := by
        simp only [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hρ]
        field_simp [Real.pi_ne_zero, hmR]
        ring

/-- Nonzero wide-arc modes also have the oscillatory `1/(π|m|)` cap. -/
theorem wideArcModeKernel_norm_le_inv (n q : ℕ) {m : ℤ} (hm : m ≠ 0) :
    ‖wideArcModeKernel n q m‖ ≤ 1 / (Real.pi * |(m : ℝ)|) := by
  let ρ : ℝ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hden : 0 < |(Real.pi * (m : ℝ) : ℝ)| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    positivity
  unfold wideArcModeKernel
  rw [if_neg hm]
  change ‖(((Real.sin (2 * Real.pi * (m : ℝ) * ρ) : ℝ) : ℂ) /
    ((Real.pi * (m : ℝ) : ℝ) : ℂ))‖ ≤ _
  rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ 1 / |Real.pi * (m : ℝ)| :=
      div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hden.le
    _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos]

/-- The real-frequency Ramanujan sum has the trivial modulus cap. -/
theorem ramanujanPhase_norm_le (q : ℕ) (x : ℝ) : ‖ramanujanPhase q x‖ ≤ q := by
  classical
  unfold ramanujanPhase
  calc
    _ ≤ ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (1 : ℝ) := by
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro a _ha
      simpa only [phase, Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ))
    _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) := by simp
    _ ≤ q := by
      exact_mod_cast ((Finset.card_filter_le (Finset.range q) _).trans_eq (Finset.card_range q))

/-- Combined Ramanujan/sinc caps used in nonzero-mode dyadic estimates. -/
theorem ramanujanPhase_mul_wideArcModeKernel_norm_le {q : ℕ} (hq : 0 < q)
    (n : ℕ) (x : ℝ) (m : ℤ) :
    ‖ramanujanPhase q x * wideArcModeKernel n q m‖ ≤
      2 * (cutoffH n : ℝ) / (n : ℝ) ∧
    (m ≠ 0 → ‖ramanujanPhase q x * wideArcModeKernel n q m‖ ≤
      (q : ℝ) / (Real.pi * |(m : ℝ)|)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hr := ramanujanPhase_norm_le q x
  have hk := wideArcModeKernel_norm_le_two_radius n q m
  constructor
  · rw [norm_mul]
    calc
      _ ≤ (q : ℝ) * (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) :=
        mul_le_mul hr hk (norm_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by field_simp
  · intro hm
    rw [norm_mul]
    have hki := wideArcModeKernel_norm_le_inv n q hm
    calc
      _ ≤ (q : ℝ) * (1 / (Real.pi * |(m : ℝ)|)) :=
        mul_le_mul hr hki (norm_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by ring

/-! ### Milestone 82: low/high nonzero-mode decomposition -/

/-- Low nonzero actual modes, excluding zero and using an integer `natAbs` cutoff. -/
def largeActualLowNonzeroFourierSum (n R Z : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
      if (((m : ℤ) + (m' : ℤ) - (n : ℤ)) ≠ 0 ∧
          (((m : ℤ) + (m' : ℤ) - (n : ℤ)).natAbs ≤ Z)) then
        tauCoeff n m * tauCoeff n m' *
          ramanujanPhase q (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ)) *
          wideArcModeKernel n q (((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ))
      else 0

/-- High actual modes above the `natAbs` cutoff. -/
def largeActualHighNonzeroFourierSum (n R Z : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
      if Z < (((m : ℤ) + (m' : ℤ) - (n : ℤ)).natAbs) then
        tauCoeff n m * tauCoeff n m' *
          ramanujanPhase q (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ)) *
          wideArcModeKernel n q (((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ))
      else 0

/-- Low nonzero model modes. -/
def largeModelLowNonzeroFourierSum (n R Z : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ i ∈ dilatedModelIndexSet n, ∑ j ∈ dilatedModelIndexSet n,
      if ((dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ)) ≠ 0 ∧
          (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ)).natAbs ≤ Z) then
        dilatedModelScalar n q i * dilatedModelScalar n q j *
          ramanujanPhase q (-(n : ℝ)) *
          wideArcModeKernel n q
            (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ))
      else 0

/-- High model modes above the `natAbs` cutoff. -/
def largeModelHighNonzeroFourierSum (n R Z : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ i ∈ dilatedModelIndexSet n, ∑ j ∈ dilatedModelIndexSet n,
      if Z < (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ)).natAbs then
        dilatedModelScalar n q i * dilatedModelScalar n q j *
          ramanujanPhase q (-(n : ℝ)) *
          wideArcModeKernel n q
            (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ))
      else 0

/-- Actual nonzero modes split exactly at `Z`. -/
theorem largeActualNonzeroFourierSum_eq_low_add_high (n R Z : ℕ) :
    largeActualNonzeroFourierSum n R =
      largeActualLowNonzeroFourierSum n R Z + largeActualHighNonzeroFourierSum n R Z := by
  classical
  unfold largeActualNonzeroFourierSum largeActualLowNonzeroFourierSum
    largeActualHighNonzeroFourierSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _hm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m' _hm'
  by_cases hz : ((m : ℤ) + (m' : ℤ) - (n : ℤ)) = 0
  · simp [hz]
  · by_cases hZ : (((m : ℤ) + (m' : ℤ) - (n : ℤ)).natAbs ≤ Z)
    · have hnZ : ¬Z < (((m : ℤ) + (m' : ℤ) - (n : ℤ)).natAbs) := by omega
      simp [hz, hZ, hnZ]
    · have hZ' : Z < (((m : ℤ) + (m' : ℤ) - (n : ℤ)).natAbs) := by omega
      simp [hz, hZ, hZ']

/-- Model nonzero modes split exactly at `Z`. -/
theorem largeModelNonzeroFourierSum_eq_low_add_high (n R Z : ℕ) :
    largeModelNonzeroFourierSum n R =
      largeModelLowNonzeroFourierSum n R Z + largeModelHighNonzeroFourierSum n R Z := by
  classical
  unfold largeModelNonzeroFourierSum largeModelLowNonzeroFourierSum
    largeModelHighNonzeroFourierSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hz : dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ) = 0
  · simp [hz]
  · by_cases hZ : (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ)).natAbs ≤ Z
    · have hnZ : ¬Z < (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ)).natAbs := by
        omega
      simp [hz, hZ, hnZ]
    · have hZ' : Z < (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ)).natAbs := by
        omega
      simp [hz, hZ, hZ']

/-- Low-frequency signed nonzero-mode input. -/
def LargeLowNonzeroModeDiscrepancy (R Z : ℕ → ℕ) : Prop :=
  EvenSmall (fun n => largeActualLowNonzeroFourierSum n (R n) (Z n) -
    largeModelLowNonzeroFourierSum n (R n) (Z n))

/-- High-frequency signed nonzero-mode input. -/
def LargeHighNonzeroModeDiscrepancy (R Z : ℕ → ℕ) : Prop :=
  EvenSmall (fun n => largeActualHighNonzeroFourierSum n (R n) (Z n) -
    largeModelHighNonzeroFourierSum n (R n) (Z n))

/-- Low and high estimates imply the complete nonzero-mode estimate. -/
theorem largeNonzeroModeDiscrepancy_of_low_high (R Z : ℕ → ℕ)
    (hlow : LargeLowNonzeroModeDiscrepancy R Z) (hhigh : LargeHighNonzeroModeDiscrepancy R Z) :
    LargeNonzeroModeDiscrepancy R := by
  intro e he
  obtain ⟨N₀, h₀⟩ := hlow (e / 2) (half_pos he)
  obtain ⟨N₁, h₁⟩ := hhigh (e / 2) (half_pos he)
  refine ⟨max N₀ N₁, fun n hn heven => ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  change ‖largeActualNonzeroFourierSum n (R n) - largeModelNonzeroFourierSum n (R n)‖ ≤
    e * (n : ℝ)
  rw [largeActualNonzeroFourierSum_eq_low_add_high, largeModelNonzeroFourierSum_eq_low_add_high]
  have heq :
      (largeActualLowNonzeroFourierSum n (R n) (Z n) +
        largeActualHighNonzeroFourierSum n (R n) (Z n)) -
      (largeModelLowNonzeroFourierSum n (R n) (Z n) +
        largeModelHighNonzeroFourierSum n (R n) (Z n)) =
      (largeActualLowNonzeroFourierSum n (R n) (Z n) -
        largeModelLowNonzeroFourierSum n (R n) (Z n)) +
      (largeActualHighNonzeroFourierSum n (R n) (Z n) -
        largeModelHighNonzeroFourierSum n (R n) (Z n)) := by ring
  rw [heq]
  calc
    _ ≤ ‖largeActualLowNonzeroFourierSum n (R n) (Z n) -
        largeModelLowNonzeroFourierSum n (R n) (Z n)‖ +
      ‖largeActualHighNonzeroFourierSum n (R n) (Z n) -
        largeModelHighNonzeroFourierSum n (R n) (Z n)‖ := norm_add_le ..
    _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) :=
      add_le_add (h₀ n hn₀ heven) (h₁ n hn₁ heven)
    _ = e * (n : ℝ) := by ring

/-! ### Milestone 83: polylogarithmic diagonal mass and actual zero tail -/

/-- The task coefficient is bounded by the divisor function times the logarithm. -/
theorem tauCoeff_norm_le_divisors_log (n m : ℕ) :
    ‖tauCoeff n m‖ ≤ (m.divisors.card : ℝ) * Real.log m := by
  classical
  by_cases hm0 : m = 0
  · subst m
    simp [tauCoeff, lowBandCoefficient]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  unfold tauCoeff lowBandCoefficient
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hstep : ∀ a ∈ (Nat.divisors m).filter
      (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a),
      |lowMoebiusWeight (cutoffU n) a * ArithmeticFunction.vonMangoldt (m / a)| ≤
        (m.divisors.card : ℝ) * ArithmeticFunction.vonMangoldt (m / a) := by
    intro a ha
    obtain ⟨haDiv, hUa, haB, _⟩ := Finset.mem_filter.mp ha
    have hcard : a.divisors.card ≤ m.divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd hm0 (Nat.dvd_of_mem_divisors haDiv))
    have hc : |lowMoebiusWeight (cutoffU n) a| ≤ (m.divisors.card : ℝ) :=
      (abs_lowMoebiusWeight_le _ _).trans (by exact_mod_cast hcard)
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_mul_of_nonneg_right hc ArithmeticFunction.vonMangoldt_nonneg
  calc
    |∑ a ∈ (Nat.divisors m).filter
        (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a),
        lowMoebiusWeight (cutoffU n) a * ArithmeticFunction.vonMangoldt (m / a)|
      ≤ ∑ a ∈ (Nat.divisors m).filter
          (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a),
          |lowMoebiusWeight (cutoffU n) a * ArithmeticFunction.vonMangoldt (m / a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ (Nat.divisors m).filter
        (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a),
        (m.divisors.card : ℝ) * ArithmeticFunction.vonMangoldt (m / a) := sum_le_sum hstep
    _ ≤ ∑ a ∈ Nat.divisors m, (m.divisors.card : ℝ) * ArithmeticFunction.vonMangoldt (m / a) := by
      apply sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro a _ _
      positivity
    _ = (m.divisors.card : ℝ) * ∑ a ∈ Nat.divisors m, ArithmeticFunction.vonMangoldt (m / a) := by
      rw [Finset.mul_sum]
    _ = _ := by rw [sum_vonMangoldt_div_divisors]

/-- Divisor mean-square gives a polylogarithmic `L²` bound for the task coefficients. -/
theorem tauCoeff_l2_le_polylog (n : ℕ) (hn : 3 ≤ n) :
    (∑ m ∈ Finset.range (n + 1), ‖tauCoeff n m‖ ^ 2) ≤
      (n : ℝ) * (harmonic n : ℝ) ^ 3 * (Real.log n) ^ 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hpoint : ∀ m ∈ Finset.range (n + 1),
      ‖tauCoeff n m‖ ^ 2 ≤ (m.divisors.card : ℝ) ^ 2 * (Real.log n) ^ 2 := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases hm0 : m = 0
    · subst m
      simp [tauCoeff, lowBandCoefficient]
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hlogm : Real.log (m : ℝ) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hmpos) (by exact_mod_cast hmn)
    have hlogm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hmpos)
    have hcoef := tauCoeff_norm_le_divisors_log n m
    have hs := pow_le_pow_left₀ (norm_nonneg _) hcoef 2
    have hlog2 := pow_le_pow_left₀ hlogm0 hlogm 2
    calc
      _ ≤ ((m.divisors.card : ℝ) * Real.log m) ^ 2 := hs
      _ = (m.divisors.card : ℝ) ^ 2 * (Real.log m) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog2 (by positivity)
  calc
    _ ≤ ∑ m ∈ Finset.range (n + 1), (m.divisors.card : ℝ) ^ 2 * (Real.log n) ^ 2 :=
      sum_le_sum hpoint
    _ = (∑ m ∈ Finset.range (n + 1), (m.divisors.card : ℝ) ^ 2) * (Real.log n) ^ 2 := by
      rw [Finset.sum_mul]
    _ = (∑ m ∈ Finset.Ioc 0 n, (m.divisors.card : ℝ) ^ 2) * (Real.log n) ^ 2 := by
      have hs : (∑ m ∈ Finset.range (n + 1), (m.divisors.card : ℝ) ^ 2) =
          ∑ m ∈ Finset.Ioc 0 n, (m.divisors.card : ℝ) ^ 2 := by
        symm
        apply Finset.sum_subset
        · intro m hm
          exact Finset.mem_range.mpr (by
            have := (Finset.mem_Ioc.mp hm).2
            omega)
        · intro m hmRange hmNot
          have hm0 : m = 0 := by
            by_contra hmne
            have hmpos : 0 < m := Nat.pos_of_ne_zero hmne
            have hmN : m ≤ n := by
              have := Finset.mem_range.mp hmRange
              omega
            exact hmNot (Finset.mem_Ioc.mpr ⟨hmpos, hmN⟩)
          subst m
          simp
      rw [hs]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (OAI.Problem337.DivisorSquareMean.sum_card_divisors_sq_le_harmonic n) (by positivity)

/-- The diagonal Fourier coefficient is bounded by twice the coefficient `L²` mass. -/
theorem diagonalSum_norm_le_two_l2 (n : ℕ) :
    ‖diagonalSum n‖ ≤ 2 * ∑ m ∈ Finset.range (n + 1), ‖tauCoeff n m‖ ^ 2 := by
  classical
  have hmass (x : ℕ → ℝ) (hx : ∀ m, 0 ≤ x m) :
      (∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
        if m + m' = n then x m else 0) ≤ ∑ m ∈ Finset.range (n + 1), x m := by
    apply sum_le_sum
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hinner : (∑ m' ∈ Finset.range (n + 1), if m + m' = n then x m else 0) = x m := by
      rw [Finset.sum_eq_single (n - m)]
      · simp [Nat.add_sub_of_le hmn]
      · intro b hb hne
        by_cases hdiag : m + b = n
        · have : b = n - m := by omega
          exact (hne this).elim
        · simp [hdiag]
      · intro hnot
        exfalso
        apply hnot
        simp only [Finset.mem_range]
        omega
    rw [hinner]
  have hA := hmass (fun m => ‖tauCoeff n m‖ ^ 2) (fun m => by positivity)
  have hB : (∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
      if m + m' = n then ‖tauCoeff n m'‖ ^ 2 else 0) ≤
        ∑ m ∈ Finset.range (n + 1), ‖tauCoeff n m‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
          if m + m' = n then ‖tauCoeff n m‖ ^ 2 else 0 := by
        apply Finset.sum_congr rfl
        intro m _hm
        apply Finset.sum_congr rfl
        intro m' _hm'
        rw [Nat.add_comm m m']
      _ ≤ _ := hmass (fun m => ‖tauCoeff n m‖ ^ 2) (fun m => by positivity)
  unfold diagonalSum
  calc
    _ ≤ ∑ m ∈ Finset.range (n + 1), ‖∑ m' ∈ Finset.range (n + 1),
        if m + m' = n then tauCoeff n m * tauCoeff n m' else 0‖ := norm_sum_le ..
    _ ≤ ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
        ‖if m + m' = n then tauCoeff n m * tauCoeff n m' else 0‖ := by
      apply sum_le_sum
      intro m _hm
      exact norm_sum_le ..
    _ = ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
        if m + m' = n then ‖tauCoeff n m‖ * ‖tauCoeff n m'‖ else 0 := by
      apply Finset.sum_congr rfl
      intro m _hm
      apply Finset.sum_congr rfl
      intro m' _hm'
      by_cases h : m + m' = n <;> simp [h, norm_mul]
    _ ≤ ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
        if m + m' = n then (‖tauCoeff n m‖ ^ 2 + ‖tauCoeff n m'‖ ^ 2) else 0 := by
      apply sum_le_sum
      intro m _hm
      apply sum_le_sum
      intro m' _hm'
      by_cases h : m + m' = n
      · simp only [h, if_pos]
        nlinarith [sq_nonneg (‖tauCoeff n m‖ - ‖tauCoeff n m'‖)]
      · simp [h]
    _ = (∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
        if m + m' = n then ‖tauCoeff n m‖ ^ 2 else 0) +
      ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
        if m + m' = n then ‖tauCoeff n m'‖ ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _hm
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m' _hm'
      by_cases h : m + m' = n <;> simp [h]
    _ ≤ _ := by linarith

/-- The diagonal sum has polylogarithmic size `O(n log⁵n)`. -/
theorem diagonalSum_norm_le_sixteen (n : ℕ) (hn : 3 ≤ n) :
    ‖diagonalSum n‖ ≤ 16 * (n : ℝ) * (Real.log n) ^ 5 := by
  have hD := (diagonalSum_norm_le_two_l2 n).trans
    (mul_le_mul_of_nonneg_left (tauCoeff_l2_le_polylog n hn) (by norm_num : (0 : ℝ) ≤ 2))
  have hH : (harmonic n : ℝ) ≤ 2 * Real.log n := by
    have hlog1 : 1 < Real.log n := by
      have hlog3 : 1 < Real.log 3 := by
        simpa only [Real.log_exp] using
          (Real.log_lt_log_iff (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3)).mpr Real.exp_one_lt_three
      exact hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    calc
      _ ≤ 1 + Real.log n := harmonic_le_one_add_log _
      _ ≤ 2 * Real.log n := by linarith
  have hH0 : 0 ≤ (harmonic n : ℝ) := by
    exact_mod_cast (harmonic_pos (show n ≠ 0 by omega)).le
  have hH3 := pow_le_pow_left₀ hH0 hH 3
  have hprod := mul_le_mul_of_nonneg_right hH3
    (show 0 ≤ 2 * (n : ℝ) * (Real.log n) ^ 2 by positivity)
  have hbound : 2 * ((n : ℝ) * (harmonic n : ℝ) ^ 3 * (Real.log n) ^ 2) ≤
      16 * (n : ℝ) * (Real.log n) ^ 5 := by
    calc
      _ ≤ 2 * (n : ℝ) * (2 * Real.log n) ^ 3 * (Real.log n) ^ 2 := by
        convert hprod using 1 <;> ring
      _ = _ := by ring
  exact hD.trans hbound

/-- The actual zero-mode modulus weight is at most `2HB/n`. -/
theorem largeActualZeroWeight_norm_le (n R : ℕ) (hn : 0 < n) :
    ‖largeActualZeroWeight n R‖ ≤
      2 * (cutoffH n : ℝ) * (cutoffB n : ℝ) / (n : ℝ) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpoint : ∀ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
      ‖(((2 * (cutoffH n : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (n : ℝ))) : ℝ) : ℂ)‖ ≤
        2 * (cutoffH n : ℝ) / (n : ℝ) := by
    intro q hq
    have hq0 : 0 < q := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hφ : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hmul := mul_le_mul_of_nonneg_left hφ
      (show 0 ≤ 2 * (cutoffH n : ℝ) by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul (mul_nonneg hqR.le hnR.le)
    calc
      _ ≤ 2 * (cutoffH n : ℝ) * (q : ℝ) / ((q : ℝ) * (n : ℝ)) := hdiv
      _ = _ := by field_simp
  have hcard : (((Finset.Icc 1 (cutoffB n)).filter (fun q => R < q)).card : ℝ) ≤ cutoffB n := by
    exact_mod_cast ((Finset.card_filter_le (Finset.Icc 1 (cutoffB n)) _).trans
      (by simp))
  unfold largeActualZeroWeight
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ‖(((2 * (cutoffH n : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (n : ℝ))) : ℝ) : ℂ)‖ :=
      norm_sum_le ..
    _ ≤ ∑ _q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        2 * (cutoffH n : ℝ) / (n : ℝ) := sum_le_sum hpoint
    _ = (((Finset.Icc 1 (cutoffB n)).filter (fun q => R < q)).card : ℝ) *
        (2 * (cutoffH n : ℝ) / (n : ℝ)) := by simp
    _ ≤ (cutoffB n : ℝ) * (2 * (cutoffH n : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- Finite explicit bound for the actual large zero mode. -/
theorem largeActualZeroFourierSum_norm_le (n R : ℕ) (hn : 3 ≤ n) :
    ‖largeActualZeroFourierSum n R‖ ≤
      32 * (cutoffH n : ℝ) * (cutoffB n : ℝ) * (Real.log n) ^ 5 := by
  have hn0 : 0 < n := by omega
  rw [largeActualZeroFourierSum_eq_diagonal_mul_weight, norm_mul]
  have hD := diagonalSum_norm_le_sixteen n hn
  have hW := largeActualZeroWeight_norm_le n R hn0
  calc
    _ ≤ (16 * (n : ℝ) * (Real.log n) ^ 5) *
        (2 * (cutoffH n : ℝ) * (cutoffB n : ℝ) / (n : ℝ)) :=
      mul_le_mul hD hW (norm_nonneg _) (by positivity)
    _ = _ := by
      have hnR : (0 : ℝ) < n := by positivity
      field_simp
      ring

/-- The actual large zero mode is `o(n)`, independently of the lower modulus cutoff. -/
theorem largeActualZeroFourierSum_small (R : ℕ → ℕ) :
    EvenSmall (fun n => largeActualZeroFourierSum n (R n)) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := ((isLittleO_log_rpow_rpow_atTop (7 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 3)).comp_tendsto ht).bound one_pos
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ‖largeActualZeroFourierSum n (R n)‖ ≤ (131072 : ℝ) *
        (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ 7 := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hcut := GoldbachMajorArc.Polylog.cutoff_le_log 1 (show 2 ≤ n by omega)
    simp only [GoldbachMajorArc.Polylog.cutoff, pow_one] at hcut
    have hlogSq : (logSq n : ℝ) ≤ 16 * (Real.log n) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (Nat.log 2 (n + 2))) hcut 2
      unfold logSq
      rw [Nat.cast_pow]
      calc
        _ ≤ (4 * Real.log n) ^ 2 := hsq
        _ = _ := by ring
    have hB : (cutoffB n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hB2 : (cutoffB n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (cutoffB n)) hB 2
      have heq : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      exact hsq.trans_eq heq
    have hH : (cutoffH n : ℝ) ≤ 4096 * (cutoffB n : ℝ) * (Real.log n) ^ 2 := by
      unfold cutoffH
      push_cast
      calc
        _ ≤ 256 * (cutoffB n : ℝ) * (16 * (Real.log n) ^ 2) := by
          have hlogSq' : (Nat.log 2 (n + 2) : ℝ) ^ 2 ≤ 16 * (Real.log n) ^ 2 := by
            simpa only [logSq, Nat.cast_pow] using hlogSq
          exact mul_le_mul_of_nonneg_left hlogSq'
            (show 0 ≤ 256 * (cutoffB n : ℝ) by positivity)
        _ = _ := by ring
    have hbase := largeActualZeroFourierSum_norm_le n (R n) hn
    have hprod : (cutoffH n : ℝ) * (cutoffB n : ℝ) ≤
        4096 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ 2 := by
      calc
        _ ≤ (4096 * (cutoffB n : ℝ) * (Real.log n) ^ 2) * (cutoffB n : ℝ) :=
          mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg _)
        _ = 4096 * (Real.log n) ^ 2 * (cutoffB n : ℝ) ^ 2 := by ring
        _ ≤ 4096 * (Real.log n) ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ 32 * (cutoffH n : ℝ) * (cutoffB n : ℝ) * (Real.log n) ^ 5 := hbase
      _ ≤ 32 * (4096 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ 2) * (Real.log n) ^ 5 := by
        have h := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ (Real.log n) ^ 5)
        have h32 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 32)
        convert h32 using 1 <;> ring
      _ = _ := by ring
  intro e he
  have hp' := ((isLittleO_log_rpow_rpow_atTop (7 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 3)).comp_tendsto ht).bound
      (show 0 < e / 131072 by positivity)
  have hev' : ∀ᶠ n : ℕ in Filter.atTop, ‖largeActualZeroFourierSum n (R n)‖ ≤ e * (n : ℝ) := by
    filter_upwards [hev, hp', Filter.eventually_ge_atTop 1] with n hb hp hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hp7 : (Real.log n) ^ 7 ≤ (e / 131072) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h7 : (7 : ℝ) = ((7 : ℕ) : ℝ) := by norm_num
      rw [h7] at hp
      simpa only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_natCast,
        abs_of_nonneg (pow_nonneg hlog0 7), abs_of_nonneg (Real.rpow_nonneg hn0.le _)] using hp
    calc
      _ ≤ 131072 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ 7 := hb
      _ ≤ 131072 * (n : ℝ) ^ (2 / 3 : ℝ) * ((e / 131072) * (n : ℝ) ^ (1 / 3 : ℝ)) := by
        gcongr
      _ = e * (n : ℝ) := by
        calc
          _ = e * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by
            field_simp
          _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev'
  exact ⟨N, fun n hn _heven => hN n hn⟩

/-! ### Milestone 85: model zero mode by frequency fibres -/

/-- Coefficient obtained by summing one natural-frequency fibre. -/
def natFrequencyCoeff {ι : Type*} (s : Finset ι) (A : ι → ℂ) (f : ι → ℕ) (k : ℕ) : ℂ :=
  ∑ i ∈ s.filter (fun i => f i = k), A i

/-- Zero pairs reindexed as a diagonal quadratic form in frequency coefficients. -/
theorem sum_zero_pairs_eq_natFrequencyCoeff (n : ℕ) {ι : Type*}
    (s : Finset ι) (A : ι → ℂ) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≤ n) :
    (∑ i ∈ s, ∑ j ∈ s, if f i + f j = n then A i * A j else 0) =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        if k + l = n then natFrequencyCoeff s A f k * natFrequencyCoeff s A f l else 0 := by
  classical
  have hmaps : ∀ i ∈ s, f i ∈ Finset.range (n + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (by have := hf i hi; omega)
  calc
    _ = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ s.filter (fun i => f i = k),
        ∑ j ∈ s, if f i + f j = n then A i * A j else 0 := by
      exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ s.filter (fun i => f i = k),
        ∑ l ∈ Finset.range (n + 1), ∑ j ∈ s.filter (fun j => f j = l),
          if k + l = n then A i * A j else 0 := by
      apply Finset.sum_congr rfl
      intro k _hk
      apply Finset.sum_congr rfl
      intro i hi
      have hik : f i = k := (Finset.mem_filter.mp hi).2
      simp only [hik]
      calc
        _ = ∑ l ∈ Finset.range (n + 1), ∑ j ∈ s.filter (fun j => f j = l),
            if k + f j = n then A i * A j else 0 := by
          exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro l _hl
          apply Finset.sum_congr rfl
          intro j hj
          have hjl : f j = l := (Finset.mem_filter.mp hj).2
          simp [hjl]
    _ = ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        ∑ i ∈ s.filter (fun i => f i = k), ∑ j ∈ s.filter (fun j => f j = l),
          if k + l = n then A i * A j else 0 := by
      apply Finset.sum_congr rfl
      intro k _hk
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _hk
      apply Finset.sum_congr rfl
      intro l _hl
      by_cases hkl : k + l = n
      · simp only [hkl, if_pos, natFrequencyCoeff, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _hi
        rw [Finset.mul_sum]
      · simp [hkl]

/-- Any diagonal convolution is bounded by twice its coefficient energy. -/
theorem diagonalConvolution_norm_le_two_energy (n : ℕ) (b : ℕ → ℂ) :
    ‖∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
      if k + l = n then b k * b l else 0‖ ≤
        2 * ∑ k ∈ Finset.range (n + 1), ‖b k‖ ^ 2 := by
  classical
  have hmass (x : ℕ → ℝ) (hx : ∀ m, 0 ≤ x m) :
      (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        if k + l = n then x k else 0) ≤ ∑ k ∈ Finset.range (n + 1), x k := by
    apply sum_le_sum
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hinner : (∑ l ∈ Finset.range (n + 1), if k + l = n then x k else 0) = x k := by
      rw [Finset.sum_eq_single (n - k)]
      · simp [Nat.add_sub_of_le hkn]
      · intro c hc hne
        by_cases hdiag : k + c = n
        · have : c = n - k := by omega
          exact (hne this).elim
        · simp [hdiag]
      · intro hnot
        exfalso
        apply hnot
        simp only [Finset.mem_range]
        omega
    rw [hinner]
  have hA := hmass (fun k => ‖b k‖ ^ 2) (fun k => by positivity)
  have hB : (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
      if k + l = n then ‖b l‖ ^ 2 else 0) ≤ ∑ k ∈ Finset.range (n + 1), ‖b k‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          if k + l = n then ‖b k‖ ^ 2 else 0 := by
        apply Finset.sum_congr rfl
        intro k _hk
        apply Finset.sum_congr rfl
        intro l _hl
        rw [Nat.add_comm k l]
      _ ≤ _ := hmass (fun k => ‖b k‖ ^ 2) (fun k => by positivity)
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), ‖∑ l ∈ Finset.range (n + 1),
        if k + l = n then b k * b l else 0‖ := norm_sum_le ..
    _ ≤ ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        ‖if k + l = n then b k * b l else 0‖ := by
      apply sum_le_sum
      intro k _hk
      exact norm_sum_le ..
    _ = ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        if k + l = n then ‖b k‖ * ‖b l‖ else 0 := by
      apply Finset.sum_congr rfl
      intro k _hk
      apply Finset.sum_congr rfl
      intro l _hl
      by_cases h : k + l = n <;> simp [h, norm_mul]
    _ ≤ ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        if k + l = n then (‖b k‖ ^ 2 + ‖b l‖ ^ 2) else 0 := by
      apply sum_le_sum
      intro k _hk
      apply sum_le_sum
      intro l _hl
      by_cases h : k + l = n
      · simp only [h, if_pos]
        nlinarith [sq_nonneg (‖b k‖ - ‖b l‖)]
      · simp [h]
    _ = (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        if k + l = n then ‖b k‖ ^ 2 else 0) +
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        if k + l = n then ‖b l‖ ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _hk
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _hl
      by_cases h : k + l = n <;> simp [h]
    _ ≤ _ := by linarith

/-- Natural frequency behind a model index. -/
def dilatedModelNatFrequency (i : (ℕ × ℕ) × ℕ) : ℕ := i.1.1 * i.2

/-- Active model indices, where the scalar coefficient is nonzero. -/
def dilatedModelActiveIndexSet (n q : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (dilatedModelIndexSet n).filter (fun i => dilatedModelScalar n q i ≠ 0)

/-- A nonzero active coefficient has frequency at most `n`. -/
theorem dilatedModelActive_frequency_le (n q : ℕ) (hn : 1 ≤ n)
    {i : (ℕ × ℕ) × ℕ} (hi : i ∈ dilatedModelActiveIndexSet n q) :
    dilatedModelNatFrequency i ≤ n := by
  obtain ⟨hiSet, hiNe⟩ := Finset.mem_filter.mp hi
  have haBand : i.1.1 ∈ Finset.Icc (cutoffU n + 1) (lowCut n) := by
    exact (Finset.mem_product.mp (Finset.mem_product.mp hiSet).1).1
  obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp haBand
  have ha0 : 0 < i.1.1 := by omega
  have hb2 : i.1.2 < 2 := Finset.mem_range.mp
    (Finset.mem_product.mp (Finset.mem_product.mp hiSet).1).2
  have hjN : i.2 < n + 1 := Finset.mem_range.mp (Finset.mem_product.mp hiSet).2
  unfold dilatedModelScalar at hiNe
  unfold dilatedModelNatFrequency
  by_cases hb : i.1.2 = 0
  · simp only [hb, if_pos] at hiNe
    by_cases hj : i.2 ≤ n / i.1.1
    · have hprod : i.1.1 * i.2 ≤ i.1.1 * (n / i.1.1) := Nat.mul_le_mul_left _ hj
      exact hprod.trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n i.1.1)
    · simp [hj] at hiNe
  · have hb1 : i.1.2 = 1 := by omega
    simp only [hb, if_neg, hb1] at hiNe
    by_cases hj : i.2 ≤ cutoffU n
    · have hprod : i.1.1 * i.2 ≤ lowCut n * cutoffU n :=
        Nat.mul_le_mul haB hj
      exact hprod.trans (by rw [Nat.mul_comm]; exact cutoffU_mul_lowCut_le n hn)
    · simp [hj] at hiNe

/-- Model zero coefficient as diagonal frequency energy. -/
theorem dilatedModelZeroCoefficient_eq_frequencyDiagonal (n q : ℕ) (hn : 1 ≤ n) :
    dilatedModelZeroCoefficient n q =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        if k + l = n then
          natFrequencyCoeff (dilatedModelActiveIndexSet n q) (dilatedModelScalar n q)
            dilatedModelNatFrequency k *
          natFrequencyCoeff (dilatedModelActiveIndexSet n q) (dilatedModelScalar n q)
            dilatedModelNatFrequency l
        else 0 := by
  classical
  let s := dilatedModelIndexSet n
  let A := dilatedModelScalar n q
  let f := dilatedModelNatFrequency
  let t := dilatedModelActiveIndexSet n q
  have hsub : t ⊆ s := by exact Finset.filter_subset _ _
  have hinner (i : (ℕ × ℕ) × ℕ) :
      (∑ j ∈ s, if dilatedModelFrequency i + dilatedModelFrequency j = (n : ℤ) then A i * A j else 0) =
        ∑ j ∈ t, if dilatedModelFrequency i + dilatedModelFrequency j = (n : ℤ) then A i * A j else 0 := by
    symm
    apply Finset.sum_subset hsub
    intro j hj hjt
    have hAj : A j = 0 := by
      by_contra hj0
      exact hjt (Finset.mem_filter.mpr ⟨hj, hj0⟩)
    simp [hAj]
  have horig :
      (∑ i ∈ s, ∑ j ∈ s, if dilatedModelFrequency i + dilatedModelFrequency j = (n : ℤ) then A i * A j else 0) =
        ∑ i ∈ t, ∑ j ∈ t, if dilatedModelFrequency i + dilatedModelFrequency j = (n : ℤ) then A i * A j else 0 := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ t, if dilatedModelFrequency i + dilatedModelFrequency j = (n : ℤ) then A i * A j else 0 := by
        apply Finset.sum_congr rfl
        intro i _hi
        exact hinner i
      _ = _ := by
        symm
        apply Finset.sum_subset hsub
        intro i hi hit
        have hAi : A i = 0 := by
          by_contra hi0
          exact hit (Finset.mem_filter.mpr ⟨hi, hi0⟩)
        simp [hAi]
  have hnat (i j : (ℕ × ℕ) × ℕ) :
      (dilatedModelFrequency i + dilatedModelFrequency j = (n : ℤ)) ↔ f i + f j = n := by
    unfold dilatedModelFrequency f dilatedModelNatFrequency
    norm_cast
  unfold dilatedModelZeroCoefficient
  change (∑ i ∈ s, ∑ j ∈ s, if dilatedModelFrequency i + dilatedModelFrequency j = (n : ℤ) then A i * A j else 0) = _
  rw [horig]
  calc
    _ = ∑ i ∈ t, ∑ j ∈ t, if f i + f j = n then A i * A j else 0 := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro j _hj
      simp only [hnat]
    _ = _ := sum_zero_pairs_eq_natFrequencyCoeff n t A f
      (fun i hi => dilatedModelActive_frequency_le n q hn hi)

/-- Active model scalars are bounded by the atom's divisor count. -/
theorem dilatedModelScalar_norm_le (n q : ℕ) (hq : 0 < q) (i : (ℕ × ℕ) × ℕ) :
    ‖dilatedModelScalar n q i‖ ≤ (i.1.1.divisors.card : ℝ) := by
  let r := dilatedModulus q i.1.1
  have hr : 0 < r := dilatedModulus_pos_dvd hq i.1.1 |>.1
  have hφ : 1 ≤ r.totient := Nat.totient_pos.mpr hr
  have hμZ : |(ArithmeticFunction.moebius r : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  have hμ : ‖(ArithmeticFunction.moebius r : ℂ)‖ ≤ 1 := by
    change ‖((ArithmeticFunction.moebius r : ℤ) : ℂ)‖ ≤ 1
    rw [Complex.norm_intCast]
    exact_mod_cast hμZ
  have hmean : ‖(ArithmeticFunction.moebius r : ℂ) / (r.totient : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast]
    calc
      _ ≤ 1 / (r.totient : ℝ) := div_le_div_of_nonneg_right hμ (by positivity)
      _ ≤ 1 := by
        apply (div_le_one (by positivity)).mpr
        exact_mod_cast hφ
  unfold dilatedModelScalar
  split_ifs <;>
    simp only [norm_zero, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Nat.cast_nonneg,
      mul_one]
  all_goals
    calc
      |lowMoebiusWeight (cutoffU n) i.1.1| *
          ‖(ArithmeticFunction.moebius r : ℂ) / (r.totient : ℂ)‖ ≤
        (i.1.1.divisors.card : ℝ) * 1 :=
      mul_le_mul (abs_lowMoebiusWeight_le _ _) hmean (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Positive-frequency active fibres have at most `2d(k)` indices. -/
theorem dilatedModelActiveFrequencyFibre_card_le (n q k : ℕ) (hk : 0 < k) :
    (((dilatedModelActiveIndexSet n q).filter
      (fun i => dilatedModelNatFrequency i = k)).card) ≤ 2 * k.divisors.card := by
  classical
  let T := (dilatedModelActiveIndexSet n q).filter (fun i => dilatedModelNatFrequency i = k)
  let S := k.divisors ×ˢ Finset.range 2
  let F : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p => ((p.1, p.2), k / p.1)
  have hsub : T ⊆ S.image F := by
    intro i hi
    obtain ⟨hiActive, hifreq⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiSet, hiNe⟩ := Finset.mem_filter.mp hiActive
    have haBand : i.1.1 ∈ Finset.Icc (cutoffU n + 1) (lowCut n) :=
      (Finset.mem_product.mp (Finset.mem_product.mp hiSet).1).1
    have ha0 : 0 < i.1.1 := by have := (Finset.mem_Icc.mp haBand).1; omega
    have hb : i.1.2 ∈ Finset.range 2 :=
      (Finset.mem_product.mp (Finset.mem_product.mp hiSet).1).2
    have hprod : i.1.1 * i.2 = k := hifreq
    have hadvd : i.1.1 ∣ k := ⟨i.2, hprod.symm⟩
    have haDiv : i.1.1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨hadvd, by omega⟩
    have hja : k / i.1.1 = i.2 := by rw [← hprod, Nat.mul_div_right _ ha0]
    apply Finset.mem_image.mpr
    refine ⟨(i.1.1, i.1.2), Finset.mem_product.mpr ⟨haDiv, hb⟩, ?_⟩
    unfold F
    rw [hja]
  calc
    T.card ≤ (S.image F).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = _ := by simp [S, Nat.mul_comm]

/-- Positive-frequency coefficients are bounded by `2d(k)²`. -/
theorem dilatedModelNatFrequencyCoeff_norm_le (n q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    ‖natFrequencyCoeff (dilatedModelActiveIndexSet n q) (dilatedModelScalar n q)
      dilatedModelNatFrequency k‖ ≤ 2 * (k.divisors.card : ℝ) ^ 2 := by
  classical
  let T := (dilatedModelActiveIndexSet n q).filter (fun i => dilatedModelNatFrequency i = k)
  have hpoint : ∀ i ∈ T, ‖dilatedModelScalar n q i‖ ≤ (k.divisors.card : ℝ) := by
    intro i hi
    obtain ⟨hiActive, hifreq⟩ := Finset.mem_filter.mp hi
    have hiSet := (Finset.mem_filter.mp hiActive).1
    have haBand : i.1.1 ∈ Finset.Icc (cutoffU n + 1) (lowCut n) :=
      (Finset.mem_product.mp (Finset.mem_product.mp hiSet).1).1
    have ha0 : 0 < i.1.1 := by have := (Finset.mem_Icc.mp haBand).1; omega
    have hadvd : i.1.1 ∣ k := ⟨i.2, hifreq.symm⟩
    have hcard : i.1.1.divisors.card ≤ k.divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hadvd)
    exact (dilatedModelScalar_norm_le n q hq i).trans (by exact_mod_cast hcard)
  unfold natFrequencyCoeff
  change ‖∑ i ∈ T, dilatedModelScalar n q i‖ ≤ _
  calc
    _ ≤ ∑ i ∈ T, ‖dilatedModelScalar n q i‖ := norm_sum_le ..
    _ ≤ ∑ _i ∈ T, (k.divisors.card : ℝ) := sum_le_sum hpoint
    _ = (T.card : ℝ) * (k.divisors.card : ℝ) := by simp
    _ ≤ (2 * k.divisors.card : ℕ) * (k.divisors.card : ℝ) := by
      have hc := dilatedModelActiveFrequencyFibre_card_le n q k hk
      have hcR : (T.card : ℝ) ≤ (2 * k.divisors.card : ℕ) := by exact_mod_cast hc
      exact mul_le_mul_of_nonneg_right hcR (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

/-- The zero-frequency fibre has at most `2B₁` active indices. -/
theorem dilatedModelActiveZeroFibre_card_le (n q : ℕ) :
    (((dilatedModelActiveIndexSet n q).filter
      (fun i => dilatedModelNatFrequency i = 0)).card) ≤ 2 * lowCut n := by
  classical
  let T := (dilatedModelActiveIndexSet n q).filter (fun i => dilatedModelNatFrequency i = 0)
  let S := (Finset.Icc (cutoffU n + 1) (lowCut n)) ×ˢ Finset.range 2
  let F : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p => ((p.1, p.2), 0)
  have hsub : T ⊆ S.image F := by
    intro i hi
    obtain ⟨hiActive, hifreq⟩ := Finset.mem_filter.mp hi
    have hiSet := (Finset.mem_filter.mp hiActive).1
    have haBand : i.1.1 ∈ Finset.Icc (cutoffU n + 1) (lowCut n) :=
      (Finset.mem_product.mp (Finset.mem_product.mp hiSet).1).1
    have hb : i.1.2 ∈ Finset.range 2 :=
      (Finset.mem_product.mp (Finset.mem_product.mp hiSet).1).2
    have ha0 : 0 < i.1.1 := by have := (Finset.mem_Icc.mp haBand).1; omega
    have hj : i.2 = 0 := by
      unfold dilatedModelNatFrequency at hifreq
      have hprod : i.1.1 * i.2 = 0 := hifreq
      by_contra hj0
      have : 0 < i.2 := Nat.pos_of_ne_zero hj0
      have : 0 < i.1.1 * i.2 := Nat.mul_pos ha0 this
      omega
    apply Finset.mem_image.mpr
    refine ⟨(i.1.1, i.1.2), Finset.mem_product.mpr ⟨haBand, hb⟩, ?_⟩
    unfold F
    rcases i with ⟨⟨a, b⟩, j⟩
    simp_all [F]
  calc
    T.card ≤ (S.image F).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ _ := by simp [S, Nat.mul_comm]

/-- The zero-frequency coefficient is at most `2B₁²`. -/
theorem dilatedModelNatFrequencyCoeff_zero_norm_le (n q : ℕ) (hq : 0 < q) :
    ‖natFrequencyCoeff (dilatedModelActiveIndexSet n q) (dilatedModelScalar n q)
      dilatedModelNatFrequency 0‖ ≤ 2 * (lowCut n : ℝ) ^ 2 := by
  classical
  let T := (dilatedModelActiveIndexSet n q).filter (fun i => dilatedModelNatFrequency i = 0)
  have hpoint : ∀ i ∈ T, ‖dilatedModelScalar n q i‖ ≤ (lowCut n : ℝ) := by
    intro i hi
    have hiSet := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
    have haBand : i.1.1 ∈ Finset.Icc (cutoffU n + 1) (lowCut n) :=
      (Finset.mem_product.mp (Finset.mem_product.mp hiSet).1).1
    exact (dilatedModelScalar_norm_le n q hq i).trans (by
      calc
        (i.1.1.divisors.card : ℝ) ≤ (i.1.1 : ℝ) := by
          exact_mod_cast Nat.card_divisors_le_self i.1.1
        _ ≤ (lowCut n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp haBand).2)
  unfold natFrequencyCoeff
  change ‖∑ i ∈ T, dilatedModelScalar n q i‖ ≤ _
  calc
    _ ≤ ∑ i ∈ T, ‖dilatedModelScalar n q i‖ := norm_sum_le ..
    _ ≤ ∑ _i ∈ T, (lowCut n : ℝ) := sum_le_sum hpoint
    _ = (T.card : ℝ) * (lowCut n : ℝ) := by simp
    _ ≤ (2 * lowCut n : ℕ) * (lowCut n : ℝ) := by
      have hc := dilatedModelActiveZeroFibre_card_le n q
      have hcR : (T.card : ℝ) ≤ (2 * lowCut n : ℕ) := by exact_mod_cast hc
      exact mul_le_mul_of_nonneg_right hcR (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

/-- Uniform model zero-coefficient bound from the divisor estimate with exponent `1/32`. -/
theorem dilatedModelZeroCoefficient_norm_le (N n q : ℕ) (hn : 1 ≤ n) (hq : 0 < q)
    (hdiv : ∀ m ≥ N, (m.divisors.card : ℝ) ≤ (m : ℝ) ^ (1 / 32 : ℝ)) :
    ‖dilatedModelZeroCoefficient n q‖ ≤
      (8 + 8 * ((N : ℝ) + 1) ^ 4) * (n : ℝ) ^ (9 / 8 : ℝ) := by
  classical
  let F := natFrequencyCoeff (dilatedModelActiveIndexSet n q) (dilatedModelScalar n q)
    dilatedModelNatFrequency
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  let C : ℝ := ((N : ℝ) + 1) ^ 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hnr : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hpositive (k : ℕ) (hk : 0 < k) (hkN : k ≤ n) :
      ‖F k‖ ^ 2 ≤ 4 * C * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hd : (k.divisors.card : ℝ) ≤ ((N : ℝ) + 1) * (n : ℝ) ^ (1 / 32 : ℝ) := by
      by_cases hNk : N ≤ k
      · calc
          _ ≤ (k : ℝ) ^ (1 / 32 : ℝ) := hdiv k hNk
          _ ≤ (n : ℝ) ^ (1 / 32 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hkN) (by norm_num)
          _ ≤ _ := by
            have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by
              have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
              linarith
            nlinarith
      · have hkN' : k < N := by omega
        have hdself : (k.divisors.card : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast Nat.card_divisors_le_self k
        have hkR : (k : ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
        calc
          _ ≤ (k : ℝ) := hdself
          _ ≤ (N : ℝ) := hkR
          _ ≤ ((N : ℝ) + 1) * (n : ℝ) ^ (1 / 32 : ℝ) := by nlinarith
    have hd4 : (k.divisors.card : ℝ) ^ 4 ≤ C * (n : ℝ) ^ (1 / 8 : ℝ) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 4
      have heq : (((N : ℝ) + 1) * (n : ℝ) ^ (1 / 32 : ℝ)) ^ 4 =
          C * (n : ℝ) ^ (1 / 8 : ℝ) := by
        dsimp [C]
        rw [mul_pow]
        have hnrpow : ((n : ℝ) ^ (1 / 32 : ℝ)) ^ 4 = (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
          norm_num
        rw [hnrpow]
      exact h.trans_eq heq
    have hF := dilatedModelNatFrequencyCoeff_norm_le n q k hq hk
    have hFs := pow_le_pow_left₀ (norm_nonneg _) hF 2
    calc
      _ ≤ (2 * (k.divisors.card : ℝ) ^ 2) ^ 2 := hFs
      _ = 4 * (k.divisors.card : ℝ) ^ 4 := by ring
      _ ≤ 4 * (C * (n : ℝ) ^ (1 / 8 : ℝ)) := by gcongr
      _ = _ := by ring
  have hzeroSq : ‖F 0‖ ^ 2 ≤ 4 * (lowCut n : ℝ) ^ 4 := by
    have hzero := dilatedModelNatFrequencyCoeff_zero_norm_le n q hq
    have hs := pow_le_pow_left₀ (norm_nonneg _) hzero 2
    calc
      _ ≤ (2 * (lowCut n : ℝ) ^ 2) ^ 2 := hs
      _ = _ := by ring
  have hB4 : (lowCut n : ℝ) ^ 4 ≤ (n : ℝ) := by
    have hBroot : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (lowCut n)) hBroot 4
    have heq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    exact hpow.trans_eq heq
  have hsum : (∑ k ∈ Finset.range (n + 1), ‖F k‖ ^ 2) ≤
      4 * (lowCut n : ℝ) ^ 4 + 4 * C * (n : ℝ) ^ (9 / 8 : ℝ) := by
    rw [Finset.sum_range_succ']
    have hposSum : (∑ k ∈ Finset.range n, ‖F (k + 1)‖ ^ 2) ≤
        ∑ _k ∈ Finset.range n, 4 * C * (n : ℝ) ^ (1 / 8 : ℝ) := by
      apply sum_le_sum
      intro k hk
      apply hpositive (k + 1) (by omega)
      have : k < n := Finset.mem_range.mp hk
      omega
    calc
      _ ≤ (∑ _k ∈ Finset.range n, 4 * C * (n : ℝ) ^ (1 / 8 : ℝ)) + ‖F 0‖ ^ 2 :=
        add_le_add hposSum le_rfl
      _ ≤ (∑ _k ∈ Finset.range n, 4 * C * (n : ℝ) ^ (1 / 8 : ℝ)) +
          4 * (lowCut n : ℝ) ^ 4 := add_le_add_right hzeroSq _
      _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add hn0, Real.rpow_one]
        ring
  rw [dilatedModelZeroCoefficient_eq_frequencyDiagonal n q hn]
  have hdiag := diagonalConvolution_norm_le_two_energy n F
  calc
    _ ≤ 2 * ∑ k ∈ Finset.range (n + 1), ‖F k‖ ^ 2 := hdiag
    _ ≤ 2 * (4 * (lowCut n : ℝ) ^ 4 + 4 * C * (n : ℝ) ^ (9 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 8 * (n : ℝ) + 8 * C * (n : ℝ) ^ (9 / 8 : ℝ) := by nlinarith
    _ ≤ (8 + 8 * C) * (n : ℝ) ^ (9 / 8 : ℝ) := by
      have hpow : (n : ℝ) ≤ (n : ℝ) ^ (9 / 8 : ℝ) := by
        rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add hn0, Real.rpow_one]
        have h18 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hnR (by norm_num)
        nlinarith
      nlinarith
    _ = _ := by rfl

/-- Finite bound for the complete model large zero tail. -/
theorem largeModelZeroFourierSum_norm_le (N n R : ℕ) (hn : 1 ≤ n)
    (hdiv : ∀ m ≥ N, (m.divisors.card : ℝ) ≤ (m : ℝ) ^ (1 / 32 : ℝ)) :
    ‖largeModelZeroFourierSum n R‖ ≤
      (2 * (8 + 8 * ((N : ℝ) + 1) ^ 4)) * (cutoffH n : ℝ) * (cutoffB n : ℝ) *
        (n : ℝ) ^ (1 / 8 : ℝ) := by
  classical
  let C : ℝ := 8 + 8 * ((N : ℝ) + 1) ^ 4
  have hC : 0 < C := by dsimp [C]; positivity
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  rw [largeModelZeroFourierSum_eq_modulusSum]
  have hpoint : ∀ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
      ‖dilatedModelZeroCoefficient n q * ramanujanPhase q (-(n : ℝ)) *
        (((2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) : ℝ) : ℂ))‖ ≤
        2 * C * (cutoffH n : ℝ) / (n : ℝ) * (n : ℝ) ^ (9 / 8 : ℝ) := by
    intro q hq
    have hq0 : 0 < q := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    have hZ := dilatedModelZeroCoefficient_norm_le N n q hn hq0 hdiv
    have hr := ramanujanPhase_norm_le q (-(n : ℝ))
    have hρ : ‖(((2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) : ℝ) : ℂ))‖ =
        2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, hρ]
    have hleft := mul_le_mul hZ hr (norm_nonneg _) (by positivity)
    have hright := mul_le_mul_of_nonneg_right hleft
      (show 0 ≤ 2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) by positivity)
    calc
      _ ≤ ((C * (n : ℝ) ^ (9 / 8 : ℝ)) * (q : ℝ)) *
          (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) := hright
      _ = _ := by field_simp
  have hcard : (((Finset.Icc 1 (cutoffB n)).filter (fun q => R < q)).card : ℝ) ≤ cutoffB n := by
    exact_mod_cast ((Finset.card_filter_le (Finset.Icc 1 (cutoffB n)) _).trans (by simp))
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ‖dilatedModelZeroCoefficient n q * ramanujanPhase q (-(n : ℝ)) *
          (((2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) : ℝ) : ℂ))‖ := norm_sum_le ..
    _ ≤ ∑ _q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        2 * C * (cutoffH n : ℝ) / (n : ℝ) * (n : ℝ) ^ (9 / 8 : ℝ) := sum_le_sum hpoint
    _ = (((Finset.Icc 1 (cutoffB n)).filter (fun q => R < q)).card : ℝ) *
        (2 * C * (cutoffH n : ℝ) / (n : ℝ) * (n : ℝ) ^ (9 / 8 : ℝ)) := by simp
    _ ≤ (cutoffB n : ℝ) * (2 * C * (cutoffH n : ℝ) / (n : ℝ) * (n : ℝ) ^ (9 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add hn0, Real.rpow_one]
      field_simp
      ring

/-- The model large zero mode is unconditionally `o(n)`. -/
theorem largeModelZeroFourierSum_small (R : ℕ → ℕ) :
    EvenSmall (fun n => largeModelZeroFourierSum n (R n)) := by
  obtain ⟨N, hN⟩ := card_divisors_le_rpow_eventually (1 / 32 : ℝ) (by norm_num)
  let C : ℝ := 2 * (8 + 8 * ((N : ℝ) + 1) ^ 4)
  have hC : 0 < C := by dsimp [C]; positivity
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖largeModelZeroFourierSum n (R n)‖ ≤
      (4096 * C) * (n : ℝ) ^ (19 / 24 : ℝ) * (Real.log n) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hcut := GoldbachMajorArc.Polylog.cutoff_le_log 1 (show 2 ≤ n by omega)
    simp only [GoldbachMajorArc.Polylog.cutoff, pow_one] at hcut
    have hlogSq : (logSq n : ℝ) ≤ 16 * (Real.log n) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (Nat.log 2 (n + 2))) hcut 2
      unfold logSq
      rw [Nat.cast_pow]
      calc
        _ ≤ (4 * Real.log n) ^ 2 := hsq
        _ = _ := by ring
    have hB : (cutoffB n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hB2 : (cutoffB n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (cutoffB n)) hB 2
      have heq : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      exact hsq.trans_eq heq
    have hH : (cutoffH n : ℝ) ≤ 4096 * (cutoffB n : ℝ) * (Real.log n) ^ 2 := by
      unfold cutoffH
      push_cast
      calc
        _ ≤ 256 * (cutoffB n : ℝ) * (16 * (Real.log n) ^ 2) := by
          have hlogSq' : (Nat.log 2 (n + 2) : ℝ) ^ 2 ≤ 16 * (Real.log n) ^ 2 := by
            simpa only [logSq, Nat.cast_pow] using hlogSq
          exact mul_le_mul_of_nonneg_left hlogSq' (by positivity)
        _ = _ := by ring
    have hprod : (cutoffH n : ℝ) * (cutoffB n : ℝ) ≤
        4096 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ 2 := by
      calc
        _ ≤ (4096 * (cutoffB n : ℝ) * (Real.log n) ^ 2) * (cutoffB n : ℝ) :=
          mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg _)
        _ = 4096 * (Real.log n) ^ 2 * (cutoffB n : ℝ) ^ 2 := by ring
        _ ≤ 4096 * (Real.log n) ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by gcongr
        _ = _ := by ring
    have hbase := largeModelZeroFourierSum_norm_le N n (R n) (by omega) hN
    have hpow : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) =
        (n : ℝ) ^ (19 / 24 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
    calc
      _ ≤ C * (cutoffH n : ℝ) * (cutoffB n : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := hbase
      _ ≤ C * (4096 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ 2) * (n : ℝ) ^ (1 / 8 : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ))
        have hC' := mul_le_mul_of_nonneg_left h hC.le
        convert hC' using 1 <;> ring
      _ = _ := by rw [← hpow]; ring
  intro e he
  have hp := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 5 / 24)).comp_tendsto ht).bound
      (show 0 < e / (4096 * C) by positivity)
  have hev' : ∀ᶠ n : ℕ in Filter.atTop, ‖largeModelZeroFourierSum n (R n)‖ ≤ e * (n : ℝ) := by
    filter_upwards [hev, hp, Filter.eventually_ge_atTop 1] with n hb hp hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hp2 : (Real.log n) ^ 2 ≤ (e / (4096 * C)) * (n : ℝ) ^ (5 / 24 : ℝ) := by
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2] at hp
      simpa only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_natCast,
        abs_of_nonneg (pow_nonneg hlog0 2), abs_of_nonneg (Real.rpow_nonneg hn0.le _)] using hp
    calc
      _ ≤ (4096 * C) * (n : ℝ) ^ (19 / 24 : ℝ) * (Real.log n) ^ 2 := hb
      _ ≤ (4096 * C) * (n : ℝ) ^ (19 / 24 : ℝ) *
          ((e / (4096 * C)) * (n : ℝ) ^ (5 / 24 : ℝ)) := by gcongr
      _ = e * (n : ℝ) := by
        have hpow : (n : ℝ) ^ (19 / 24 : ℝ) * (n : ℝ) ^ (5 / 24 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn0]; norm_num
        calc
          _ = e * ((n : ℝ) ^ (19 / 24 : ℝ) * (n : ℝ) ^ (5 / 24 : ℝ)) := by
            field_simp
          _ = _ := by rw [hpow]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev'
  exact ⟨N₀, fun n hn _heven => hN₀ n hn⟩

/-! ### Milestone 84: zero-mode input reduces to the model zero tail -/

/-- With the actual zero tail already small, signed zero-mode accuracy is equivalent to
smallness of the model zero tail alone. -/
theorem largeZeroModeDiscrepancy_iff_model_small (R : ℕ → ℕ) :
    LargeZeroModeDiscrepancy R ↔
      EvenSmall (fun n => largeModelZeroFourierSum n (R n)) := by
  have hactual := largeActualZeroFourierSum_small R
  constructor
  · intro hdiff e he
    obtain ⟨N₀, h₀⟩ := hactual (e / 2) (half_pos he)
    obtain ⟨N₁, h₁⟩ := hdiff (e / 2) (half_pos he)
    refine ⟨max N₀ N₁, fun n hn _heven => ?_⟩
    have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
    have heq : largeModelZeroFourierSum n (R n) =
        largeActualZeroFourierSum n (R n) -
          (largeActualZeroFourierSum n (R n) - largeModelZeroFourierSum n (R n)) := by ring
    change ‖largeModelZeroFourierSum n (R n)‖ ≤ e * (n : ℝ)
    rw [heq]
    calc
      _ ≤ ‖largeActualZeroFourierSum n (R n)‖ +
          ‖largeActualZeroFourierSum n (R n) - largeModelZeroFourierSum n (R n)‖ :=
        norm_sub_le ..
      _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) :=
        add_le_add (h₀ n hn₀ (by assumption)) (h₁ n hn₁ (by assumption))
      _ = e * (n : ℝ) := by ring
  · intro hmodel
    intro e he
    obtain ⟨N₀, h₀⟩ := hactual (e / 2) (half_pos he)
    obtain ⟨N₁, h₁⟩ := hmodel (e / 2) (half_pos he)
    refine ⟨max N₀ N₁, fun n hn heven => ?_⟩
    have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
    change ‖largeActualZeroFourierSum n (R n) - largeModelZeroFourierSum n (R n)‖ ≤
      e * (n : ℝ)
    calc
      _ ≤ ‖largeActualZeroFourierSum n (R n)‖ + ‖largeModelZeroFourierSum n (R n)‖ :=
        norm_sub_le ..
      _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) :=
        add_le_add (h₀ n hn₀ heven) (h₁ n hn₁ heven)
      _ = e * (n : ℝ) := by ring

/-- The signed zero-mode large-modulus input is unconditionally proved. -/
theorem largeZeroModeDiscrepancy (R : ℕ → ℕ) : LargeZeroModeDiscrepancy R :=
  (largeZeroModeDiscrepancy_iff_model_small R).2 (largeModelZeroFourierSum_small R)

/-- Large moduli now require only the nonzero-mode estimate. -/
theorem largeMajorArcDiscrepancy_of_nonzero (R : ℕ → ℕ)
    (hnonzero : LargeNonzeroModeDiscrepancy R) :
    LargeMajorArcDiscrepancy dilatedPrimeModel R :=
  largeMajorArcDiscrepancy_of_zero_nonzero R (largeZeroModeDiscrepancy R) hnonzero

/-! ### Milestone 86: actual nonzero modes grouped by offset -/

/-- Coefficient of the actual pair polynomial at an integer offset. -/
def actualPairCoeff (n : ℕ) (z : ℤ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
    if ((m : ℤ) + (m' : ℤ) - (n : ℤ)) = z then tauCoeff n m * tauCoeff n m' else 0

/-- Signed Ramanujan/sinc kernel sum attached to one integer offset. -/
def largeActualModeKernel (n R : ℕ) (z : ℤ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z

/-- Actual large arcs grouped by integer offset. -/
def largeActualGroupedFourierSum (n R : ℕ) : ℂ :=
  ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), actualPairCoeff n z * largeActualModeKernel n R z

/-- The actual Fourier sum is exactly its offset-grouped form. -/
theorem largeActualFourierSum_eq_grouped (n R : ℕ) :
    largeActualFourierSum n R = largeActualGroupedFourierSum n R := by
  classical
  let s := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  let f : ℕ × ℕ → ℤ := fun p => (p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ)
  let Z := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hmaps : ∀ p ∈ s, f p ∈ Z := by
    intro p hp
    have hp1 : p.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
    have hp2 : p.2 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
    exact Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
  have hlocal (q : ℕ) :
      (∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
        tauCoeff n m * tauCoeff n m' *
          ramanujanPhase q (((((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ)) : ℝ)) *
          wideArcModeKernel n q (((m : ℤ) + (m' : ℤ) - (n : ℤ) : ℤ))) =
        ∑ z ∈ Z, actualPairCoeff n z * ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z := by
    let A : ℕ × ℕ → ℂ := fun p => tauCoeff n p.1 * tauCoeff n p.2
    let G : ℤ → ℂ := fun z => ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z
    calc
      _ = ∑ p ∈ s, A p * G (f p) := by
        unfold s A G f
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro m _hm
        apply Finset.sum_congr rfl
        intro m' _hm'
        ring
      _ = ∑ z ∈ Z, ∑ p ∈ s.filter (fun p => f p = z), A p * G (f p) := by
        exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _hz
        calc
          _ = (∑ p ∈ s.filter (fun p => f p = z), A p) * G z := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro p hp
            have hpz : f p = z := (Finset.mem_filter.mp hp).2
            simp [hpz]
          _ = _ := by
            unfold actualPairCoeff
            change (∑ p ∈ s.filter (fun p => f p = z), A p) * G z = _
            rw [show (∑ p ∈ s.filter (fun p => f p = z), A p) = actualPairCoeff n z from ?_]
            · unfold G actualPairCoeff
              ring
            · unfold actualPairCoeff s A f
              rw [Finset.sum_filter, Finset.sum_product]
  unfold largeActualFourierSum largeActualGroupedFourierSum
  calc
    _ = ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ∑ z ∈ Z, actualPairCoeff n z * ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z := by
      apply Finset.sum_congr rfl
      intro q _hq
      exact hlocal q
    _ = ∑ z ∈ Z, ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        actualPairCoeff n z * ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _hz
      unfold largeActualModeKernel
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _hq
      ring

/-- The zero-offset coefficient is exactly the diagonal sum. -/
theorem actualPairCoeff_zero (n : ℕ) : actualPairCoeff n 0 = diagonalSum n := by
  unfold actualPairCoeff diagonalSum
  apply Finset.sum_congr rfl
  intro m _hm
  apply Finset.sum_congr rfl
  intro m' _hm'
  have hiff : (((m : ℤ) + (m' : ℤ) - (n : ℤ)) = 0) ↔ m + m' = n := by
    constructor
    · intro h
      have : (m : ℤ) + (m' : ℤ) = (n : ℤ) := by omega
      exact_mod_cast this
    · intro h
      have : (m : ℤ) + (m' : ℤ) = (n : ℤ) := by exact_mod_cast h
      omega
  simp only [hiff]

/-- The grouped zero-offset term is the actual zero mode. -/
theorem largeActualGrouped_zero_term (n R : ℕ) :
    actualPairCoeff n 0 * largeActualModeKernel n R 0 = largeActualZeroFourierSum n R := by
  rw [actualPairCoeff_zero, largeActualZeroFourierSum_eq_diagonal_mul_weight]
  unfold largeActualModeKernel largeActualZeroWeight
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : 0 < q := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    omega
  norm_num only [Int.cast_zero]
  rw [ramanujanPhase_zero hq0]
  simp only [wideArcModeKernel, if_pos, Int.cast_zero]
  push_cast
  ring

/-- Actual nonzero modes as a signed sum over nonzero integer offsets. -/
def largeActualGroupedNonzeroFourierSum (n R : ℕ) : ℂ :=
  ∑ z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0),
    actualPairCoeff n z * largeActualModeKernel n R z

/-- The actual nonzero Fourier sum is its nonzero-offset grouped form. -/
theorem largeActualNonzeroFourierSum_eq_grouped (n R : ℕ) :
    largeActualNonzeroFourierSum n R = largeActualGroupedNonzeroFourierSum n R := by
  have hfull := largeActualFourierSum_eq_grouped n R
  have hsplit := largeActualFourierSum_eq_zero_add_nonzero n R
  have hz : largeActualGroupedFourierSum n R =
      largeActualZeroFourierSum n R + largeActualGroupedNonzeroFourierSum n R := by
    unfold largeActualGroupedFourierSum largeActualGroupedNonzeroFourierSum
    have hmem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by simp
    rw [← Finset.sum_erase_add _ _ hmem]
    have herase : (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0 =
        (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0) := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_filter, ne_eq]
      tauto
    rw [herase, largeActualGrouped_zero_term]
    ring
  exact add_left_cancel (hsplit.symm.trans (hfull.trans hz))

/-! ### Milestone 87: model nonzero modes grouped by offset -/

/-- Model coefficient of an integer offset at a fixed modulus. -/
def modelPairCoeff (n q : ℕ) (z : ℤ) : ℂ :=
  ∑ i ∈ dilatedModelActiveIndexSet n q, ∑ j ∈ dilatedModelActiveIndexSet n q,
    if ((dilatedModelNatFrequency i : ℤ) + (dilatedModelNatFrequency j : ℤ) - (n : ℤ)) = z then
      dilatedModelScalar n q i * dilatedModelScalar n q j
    else 0

/-- Model large arcs grouped by integer offset. -/
def largeModelGroupedFourierSum (n R : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q z

/-- The model Fourier sum is exactly its offset-grouped form. -/
theorem largeModelFourierSum_eq_grouped (n R : ℕ) (hn : 0 < n) :
    largeModelFourierSum n R = largeModelGroupedFourierSum n R := by
  classical
  let Z := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hlocal (q : ℕ) :
      (∑ i ∈ dilatedModelIndexSet n, ∑ j ∈ dilatedModelIndexSet n,
        dilatedModelScalar n q i * dilatedModelScalar n q j *
          ramanujanPhase q (-(n : ℝ)) *
          wideArcModeKernel n q (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ))) =
        ∑ z ∈ Z, modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q z := by
    let s := dilatedModelActiveIndexSet n q
    let f : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) → ℤ := fun p =>
      (dilatedModelNatFrequency p.1 : ℤ) + (dilatedModelNatFrequency p.2 : ℤ) - (n : ℤ)
    let A : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) → ℂ := fun p =>
      dilatedModelScalar n q p.1 * dilatedModelScalar n q p.2
    let G : ℤ → ℂ := fun z => ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q z
    have hmaps : ∀ p ∈ s ×ˢ s, f p ∈ Z := by
      intro p hp
      have hp1 := dilatedModelActive_frequency_le n q (by omega) (Finset.mem_product.mp hp).1
      have hp2 := dilatedModelActive_frequency_le n q (by omega) (Finset.mem_product.mp hp).2
      exact Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
    have horig :
        (∑ i ∈ dilatedModelIndexSet n, ∑ j ∈ dilatedModelIndexSet n,
          dilatedModelScalar n q i * dilatedModelScalar n q j *
            ramanujanPhase q (-(n : ℝ)) *
            wideArcModeKernel n q (dilatedModelFrequency i + dilatedModelFrequency j - (n : ℤ))) =
          ∑ p ∈ s ×ˢ s, A p * G (f p) := by
      let T := dilatedModelIndexSet n
      have hsub : s ⊆ T := Finset.filter_subset _ _
      have hAj (j : (ℕ × ℕ) × ℕ) (hj : j ∈ T) (hjs : j ∉ s) :
          dilatedModelScalar n q j = 0 := by
        by_contra hj0
        exact hjs (Finset.mem_filter.mpr ⟨hj, hj0⟩)
      have hAi (i : (ℕ × ℕ) × ℕ) (hi : i ∈ T) (his : i ∉ s) :
          dilatedModelScalar n q i = 0 := by
        by_contra hi0
        exact his (Finset.mem_filter.mpr ⟨hi, hi0⟩)
      calc
        _ = ∑ i ∈ T, ∑ j ∈ T, A (i, j) * G (f (i, j)) := by
          simp only [T, A, G, f, dilatedModelFrequency, dilatedModelNatFrequency]
          apply Finset.sum_congr rfl
          intro i _hi
          apply Finset.sum_congr rfl
          intro j _hj
          ring
        _ = ∑ i ∈ T, ∑ j ∈ s, A (i, j) * G (f (i, j)) := by
          apply Finset.sum_congr rfl
          intro i _hi
          symm
          apply Finset.sum_subset hsub
          intro j hj hjs
          have hz := hAj j hj hjs
          unfold A
          rw [hz]
          simp
        _ = ∑ i ∈ s, ∑ j ∈ s, A (i, j) * G (f (i, j)) := by
          symm
          apply Finset.sum_subset hsub
          intro i hi his
          have hz := hAi i hi his
          unfold A
          change (∑ j ∈ s, dilatedModelScalar n q i * dilatedModelScalar n q j * G (f (i, j))) = 0
          rw [hz]
          simp
        _ = _ := by rw [Finset.sum_product]
    calc
      _ = ∑ p ∈ s ×ˢ s, A p * G (f p) := horig
      _ = ∑ z ∈ Z, ∑ p ∈ (s ×ˢ s).filter (fun p => f p = z), A p * G (f p) := by
        exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _hz
        calc
          _ = (∑ p ∈ (s ×ˢ s).filter (fun p => f p = z), A p) * G z := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro p hp
            have hpz : f p = z := (Finset.mem_filter.mp hp).2
            simp [hpz]
          _ = modelPairCoeff n q z * G z := by
            congr 1
            unfold modelPairCoeff
            change (∑ p ∈ (s ×ˢ s).filter (fun p => f p = z), A p) = _
            rw [Finset.sum_filter, Finset.sum_product]
          _ = _ := by unfold G; ring
  unfold largeModelFourierSum largeModelGroupedFourierSum
  apply Finset.sum_congr rfl
  intro q _hq
  exact hlocal q

/-- Model nonzero modes grouped by nonzero integer offset. -/
def largeModelGroupedNonzeroFourierSum (n R : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0),
      modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q z

/-- The model zero-offset coefficient is its previously evaluated zero coefficient. -/
theorem modelPairCoeff_zero (n q : ℕ) : modelPairCoeff n q 0 = dilatedModelZeroCoefficient n q := by
  classical
  unfold modelPairCoeff dilatedModelZeroCoefficient
  let s := dilatedModelIndexSet n
  let t := dilatedModelActiveIndexSet n q
  have hsub : t ⊆ s := Finset.filter_subset _ _
  have hz (j : (ℕ × ℕ) × ℕ) (hj : j ∈ s) (hjt : j ∉ t) : dilatedModelScalar n q j = 0 := by
    by_contra hj0
    exact hjt (Finset.mem_filter.mpr ⟨hj, hj0⟩)
  have hnat (i j : (ℕ × ℕ) × ℕ) :
      ((dilatedModelNatFrequency i : ℤ) + (dilatedModelNatFrequency j : ℤ) - (n : ℤ) = 0) ↔
        dilatedModelFrequency i + dilatedModelFrequency j = (n : ℤ) := by
    unfold dilatedModelFrequency dilatedModelNatFrequency
    omega
  calc
    _ = ∑ i ∈ t, ∑ j ∈ t,
        if dilatedModelFrequency i + dilatedModelFrequency j = (n : ℤ) then
          dilatedModelScalar n q i * dilatedModelScalar n q j else 0 := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro j _hj
      simp only [hnat]
    _ = ∑ i ∈ s, ∑ j ∈ t,
        if dilatedModelFrequency i + dilatedModelFrequency j = (n : ℤ) then
          dilatedModelScalar n q i * dilatedModelScalar n q j else 0 := by
      apply Finset.sum_subset hsub
      intro i hi hit
      simp [hz i hi hit]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_subset hsub
      intro j hj hjt
      simp [hz j hj hjt]

/-- The model nonzero Fourier sum is its nonzero-offset grouped form. -/
theorem largeModelNonzeroFourierSum_eq_grouped (n R : ℕ) (hn : 0 < n) :
    largeModelNonzeroFourierSum n R = largeModelGroupedNonzeroFourierSum n R := by
  have hfull := largeModelFourierSum_eq_grouped n R hn
  have hsplit := largeModelFourierSum_eq_zero_add_nonzero n R
  have hz : largeModelGroupedFourierSum n R =
      largeModelZeroFourierSum n R + largeModelGroupedNonzeroFourierSum n R := by
    rw [largeModelZeroFourierSum_eq_modulusSum]
    unfold largeModelGroupedFourierSum largeModelGroupedNonzeroFourierSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _hq
    have hmem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by simp
    rw [← Finset.sum_erase_add _ _ hmem]
    have herase : (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0 =
        (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0) := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_filter, ne_eq]
      tauto
    rw [herase]
    have hzero : modelPairCoeff n q 0 * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q 0 =
        dilatedModelZeroCoefficient n q * ramanujanPhase q (-(n : ℝ)) *
          (((2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) : ℝ) : ℂ)) := by
      rw [modelPairCoeff_zero]
      simp [wideArcModeKernel]
    rw [hzero]
    ring
  have hsum := hsplit.symm.trans (hfull.trans hz)
  exact add_left_cancel hsum

/-- Signed nonzero discrepancy in joint offset/modulus grouped form. -/
def LargeGroupedNonzeroModeDiscrepancy (R : ℕ → ℕ) : Prop :=
  EvenSmall (fun n => largeActualGroupedNonzeroFourierSum n (R n) -
    largeModelGroupedNonzeroFourierSum n (R n))

/-- The grouped nonzero estimate implies the original nonzero-mode input. -/
theorem largeNonzeroModeDiscrepancy_of_grouped (R : ℕ → ℕ)
    (hgrouped : LargeGroupedNonzeroModeDiscrepancy R) : LargeNonzeroModeDiscrepancy R := by
  intro e he
  obtain ⟨N, hN⟩ := hgrouped e he
  refine ⟨max N 1, fun n hn heven => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 0 < n := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    omega
  change ‖largeActualNonzeroFourierSum n (R n) - largeModelNonzeroFourierSum n (R n)‖ ≤
    e * (n : ℝ)
  rw [largeActualNonzeroFourierSum_eq_grouped, largeModelNonzeroFourierSum_eq_grouped n (R n) hn1]
  exact hN n hnN heven

/-! ### Milestone 88: sharp Ramanujan and gcd-harmonic bounds -/

/-- The library Ramanujan sum is bounded by the gcd. -/
theorem goldbachRam_norm_le_gcd (q m : ℕ) :
    ‖GoldbachMajorArc.ram q m‖ ≤ (q.gcd m : ℝ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [GoldbachMajorArc.ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [GoldbachMajorArc.ram_one]
    | succ j =>
      have hpow : p ^ j ∣ p ^ (j + 1) := pow_dvd_pow p (Nat.le_succ j)
      have hpos := Nat.gcd_pos_of_pos_left m (pow_pos hp.pos (j + 1))
      rw [GoldbachMajorArc.ram_primePower p j m hp]
      by_cases h : p ^ (j + 1) ∣ m
      · rw [if_pos h, if_pos (hpow.trans h)]
        have hcast : (((p ^ (j + 1) : ℕ) : ℂ) - ((p ^ j : ℕ) : ℂ)) =
            Complex.ofReal (((p ^ (j + 1) : ℕ) : ℝ) - ((p ^ j : ℕ) : ℝ)) := by
          simp [Complex.ofReal_sub]
        have hle : ((p ^ j : ℕ) : ℝ) ≤ ((p ^ (j + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right hp.pos (Nat.le_succ j)
        have hnrm : ‖Complex.ofReal (((p ^ (j + 1) : ℕ) : ℝ) - ((p ^ j : ℕ) : ℝ))‖ =
            (((p ^ (j + 1) : ℕ) : ℝ) - ((p ^ j : ℕ) : ℝ)) := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
        have hg : ((p ^ (j + 1) : ℕ) : ℝ) ≤ ((p ^ (j + 1)).gcd m : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hpos (Nat.dvd_gcd dvd_rfl h)
        exact (congrArg norm hcast).trans_le (hnrm.trans_le
          (by linarith [Nat.cast_nonneg (α := ℝ) (p ^ j)]))
      · rw [if_neg h]
        by_cases h' : p ^ j ∣ m
        · rw [if_pos h', zero_sub, norm_neg, Complex.norm_natCast]
          exact_mod_cast Nat.le_of_dvd hpos (Nat.dvd_gcd hpow h')
        · simp [h']
  | coprime q r hq hr hc ihq ihr =>
    have hg : (q * r).gcd m = q.gcd m * r.gcd m := by
      calc
        _ = m.gcd (q * r) := Nat.gcd_comm _ _
        _ = m.gcd q * m.gcd r := hc.gcd_mul m
        _ = _ := by rw [Nat.gcd_comm m q, Nat.gcd_comm m r]
    rw [GoldbachMajorArc.ram_mul (by omega) (by omega) hc, norm_mul, hg, Nat.cast_mul]
    exact mul_le_mul ihq ihr (norm_nonneg _) (Nat.cast_nonneg _)

/-- Sharp gcd bound for any integer-frequency Ramanujan phase. -/
theorem ramanujanPhase_int_norm_le_gcd (q : ℕ) (z : ℤ) :
    ‖ramanujanPhase q (z : ℝ)‖ ≤ (q.gcd z.natAbs : ℝ) := by
  cases z with
  | ofNat m =>
    have heq : ramanujanPhase q (m : ℝ) = GoldbachMajorArc.ram q m := by
      unfold ramanujanPhase GoldbachMajorArc.ram
      apply Finset.sum_congr rfl
      intro a _ha
      unfold phase GoldbachMajorArc.phase
      congr 2
      push_cast
      ring
    change ‖ramanujanPhase q (m : ℝ)‖ ≤ (q.gcd m : ℝ)
    rw [heq]
    exact goldbachRam_norm_le_gcd q m
  | negSucc m =>
    change ‖ramanujanPhase q (-((m + 1 : ℕ) : ℝ))‖ ≤ (q.gcd (m + 1) : ℝ)
    rw [ramanujanPhase_neg_nat_eq_conj_ram, RCLike.norm_conj]
    exact goldbachRam_norm_le_gcd q (m + 1)

/-- Totient expansion of a gcd over a bounded modulus interval. -/
theorem gcd_eq_sum_totient {B q d : ℕ} (hq : q ∈ Finset.Icc 1 B) :
    (q.gcd d : ℝ) = ∑ g ∈ Finset.Icc 1 B, if g ∣ q ∧ g ∣ d then (g.totient : ℝ) else 0 := by
  have hpos := Nat.gcd_pos_of_pos_left d (Finset.mem_Icc.mp hq).1
  have hsub : (Finset.Icc 1 B).filter (fun g => g ∣ q ∧ g ∣ d) = (q.gcd d).divisors := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨Nat.dvd_gcd h1 h2, hpos.ne'⟩
    · rintro ⟨hg, _⟩
      have hg0 := Nat.pos_of_dvd_of_pos hg hpos
      have hgq := hg.trans (Nat.gcd_dvd_left q d)
      exact ⟨⟨hg0, (Nat.le_of_dvd (Finset.mem_Icc.mp hq).1 hgq).trans (Finset.mem_Icc.mp hq).2⟩,
        hgq, hg.trans (Nat.gcd_dvd_right q d)⟩
  rw [← Finset.sum_filter, hsub]
  exact_mod_cast (Nat.sum_totient (q.gcd d)).symm

/-- Averaged reciprocal gcd bound with a divisor-count factor. -/
theorem sum_gcd_div_le (B d : ℕ) (hB : 0 < B) (hd : 0 < d) :
    (∑ q ∈ Finset.Icc 1 B, (q.gcd d : ℝ) / (q : ℝ)) ≤
      (d.divisors.card : ℝ) * (1 + Real.log B) := by
  classical
  have hpoint (q : ℕ) (hq : q ∈ Finset.Icc 1 B) :
      (q.gcd d : ℝ) / (q : ℝ) =
        ∑ g ∈ Finset.Icc 1 B, if g ∣ q ∧ g ∣ d then (g.totient : ℝ) / (q : ℝ) else 0 := by
    rw [gcd_eq_sum_totient hq, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro g _hg
    by_cases h : g ∣ q ∧ g ∣ d <;> simp [h]
  calc
    _ = ∑ q ∈ Finset.Icc 1 B, ∑ g ∈ Finset.Icc 1 B,
        if g ∣ q ∧ g ∣ d then (g.totient : ℝ) / (q : ℝ) else 0 := sum_congr rfl hpoint
    _ = ∑ g ∈ Finset.Icc 1 B, ∑ q ∈ Finset.Icc 1 B,
        if g ∣ q ∧ g ∣ d then (g.totient : ℝ) / (q : ℝ) else 0 := by rw [Finset.sum_comm]
    _ ≤ ∑ g ∈ Finset.Icc 1 B,
        if g ∣ d then (g.totient : ℝ) / (g : ℝ) * (1 + Real.log B) else 0 := by
      apply sum_le_sum
      intro g hg
      have hg0 : 0 < g := (Finset.mem_Icc.mp hg).1
      by_cases hgd : g ∣ d
      · simp only [hgd, and_true, if_pos]
        rw [← Finset.sum_filter]
        have hrow : (∑ q ∈ (Finset.Icc 1 B).filter (fun q => g ∣ q), (g.totient : ℝ) / (q : ℝ)) =
            (g.totient : ℝ) * ∑ q ∈ (Finset.Icc 1 B).filter (fun q => g ∣ q), (q : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q hq
          field_simp
        rw [hrow, DyadicMixedB4GcdHarmonic.sum_inverse_multiples g B hg0]
        have hH := DyadicMixedB4GcdHarmonic.sum_inverse_Icc_le (B / g)
        have hlog : (1 + Real.log (B / g : ℕ)) ≤ 1 + Real.log B := by
          have hmono : Real.log (B / g : ℕ) ≤ Real.log B := by
            by_cases hz : B / g = 0
            · rw [hz]
              simp only [Nat.cast_zero, Real.log_zero]
              have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
              exact Real.log_nonneg hB1
            · apply Real.log_le_log
              · exact_mod_cast (Nat.pos_of_ne_zero hz)
              · exact_mod_cast (Nat.div_le_self B g)
          linarith
        have hprod := mul_le_mul_of_nonneg_left (hH.trans hlog) (Nat.cast_nonneg g.totient)
        calc
          _ ≤ (g.totient : ℝ) * ((g : ℝ)⁻¹ * (1 + Real.log B)) := by
            convert mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (g : ℝ)⁻¹) using 1 <;> ring
          _ = _ := by ring
      · simp [hgd]
    _ ≤ ∑ g ∈ Finset.Icc 1 B, if g ∣ d then (1 + Real.log B) else 0 := by
      apply sum_le_sum
      intro g _hg
      by_cases hgd : g ∣ d
      · simp only [hgd, if_pos]
        have hφ : (g.totient : ℝ) ≤ g := by exact_mod_cast Nat.totient_le g
        have hlog : 0 ≤ 1 + Real.log B := by
          have : (1 : ℝ) ≤ B := by exact_mod_cast hB
          positivity
        have hg0 : (0 : ℝ) < g := by exact_mod_cast (Finset.mem_Icc.mp _hg).1
        have := mul_le_mul_of_nonneg_right (div_le_one hg0 |>.mpr hφ) hlog
        convert this using 1 <;> ring
      · simp [hgd]
    _ = ((Finset.Icc 1 B).filter (fun g => g ∣ d)).card * (1 + Real.log B) := by
      rw [← Finset.sum_filter]
      simp
      ring
    _ ≤ _ := by
      have hcard : ((Finset.Icc 1 B).filter (fun g => g ∣ d)).card ≤ d.divisors.card := by
        · apply Finset.card_le_card
          intro g hg
          obtain ⟨hgB, hgd⟩ := Finset.mem_filter.mp hg
          exact Nat.mem_divisors.mpr ⟨hgd, by omega⟩
      have hcardR : (((Finset.Icc 1 B).filter (fun g => g ∣ d)).card : ℝ) ≤ d.divisors.card := by
        exact_mod_cast hcard
      have hlog : 0 ≤ 1 + Real.log B := by
        have : (1 : ℝ) ≤ B := by exact_mod_cast hB
        positivity
      exact mul_le_mul_of_nonneg_right hcardR hlog

/-- Per-offset Ramanujan/sinc kernel cap with divisor and logarithmic factors. -/
theorem largeActualModeKernel_norm_le (n R : ℕ) (hn : 0 < n) (hB : 0 < cutoffB n)
    {z : ℤ} (hz : z ≠ 0) :
    ‖largeActualModeKernel n R z‖ ≤
      (2 * (cutoffH n : ℝ) / (n : ℝ)) * (z.natAbs.divisors.card : ℝ) *
        (1 + Real.log (cutoffB n)) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hpoint : ∀ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
      ‖ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z‖ ≤
        (2 * (cutoffH n : ℝ) / (n : ℝ)) * ((q.gcd z.natAbs : ℝ) / (q : ℝ)) := by
    intro q hq
    have hq0 : 0 < q := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    rw [norm_mul]
    have hr := ramanujanPhase_int_norm_le_gcd q z
    have hk := wideArcModeKernel_norm_le_two_radius n q z
    calc
      _ ≤ (q.gcd z.natAbs : ℝ) * (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) :=
        mul_le_mul hr hk (norm_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by field_simp
  unfold largeActualModeKernel
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ‖ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z‖ := norm_sum_le ..
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        (2 * (cutoffH n : ℝ) / (n : ℝ)) * ((q.gcd z.natAbs : ℝ) / (q : ℝ)) :=
      sum_le_sum hpoint
    _ ≤ ∑ q ∈ Finset.Icc 1 (cutoffB n),
        (2 * (cutoffH n : ℝ) / (n : ℝ)) * ((q.gcd z.natAbs : ℝ) / (q : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro q _ _
      positivity
    _ = (2 * (cutoffH n : ℝ) / (n : ℝ)) *
        ∑ q ∈ Finset.Icc 1 (cutoffB n), (q.gcd z.natAbs : ℝ) / (q : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ (2 * (cutoffH n : ℝ) / (n : ℝ)) *
        ((z.natAbs.divisors.card : ℝ) * (1 + Real.log (cutoffB n))) := by
      exact mul_le_mul_of_nonneg_left (sum_gcd_div_le (cutoffB n) z.natAbs hB hd) (by positivity)
    _ = _ := by ring

/-! ### Milestone 89: high-offset cap and grouped low/high split -/

/-- Nonreciprocal averaged gcd bound, with one extra logarithmic factor. -/
theorem sum_gcd_le (B d : ℕ) (hB : 0 < B) (hd : 0 < d) :
    (∑ q ∈ Finset.Icc 1 B, (q.gcd d : ℝ)) ≤
      (B : ℝ) * (d.divisors.card : ℝ) * (1 + Real.log B) := by
  have hpoint : ∀ q ∈ Finset.Icc 1 B,
      (q.gcd d : ℝ) ≤ (B : ℝ) * ((q.gcd d : ℝ) / (q : ℝ)) := by
    intro q hq
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    have hqB : q ≤ B := (Finset.mem_Icc.mp hq).2
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    have hfrac : (1 : ℝ) ≤ (B : ℝ) / q := by
      apply (le_div_iff₀ hqR).mpr
      simp only [one_mul]
      exact_mod_cast hqB
    calc
      _ = (q.gcd d : ℝ) / (q : ℝ) * (q : ℝ) := by field_simp
      _ ≤ (q.gcd d : ℝ) / (q : ℝ) * (B : ℝ) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 B, (B : ℝ) * ((q.gcd d : ℝ) / (q : ℝ)) := sum_le_sum hpoint
    _ = (B : ℝ) * ∑ q ∈ Finset.Icc 1 B, (q.gcd d : ℝ) / (q : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (B : ℝ) * ((d.divisors.card : ℝ) * (1 + Real.log B)) := by
      exact mul_le_mul_of_nonneg_left (sum_gcd_div_le B d hB hd) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Oscillatory cap for the signed actual kernel at a nonzero offset. -/
theorem largeActualModeKernel_norm_le_high (n R : ℕ) (hB : 0 < cutoffB n)
    {z : ℤ} (hz : z ≠ 0) :
    ‖largeActualModeKernel n R z‖ ≤
      ((cutoffB n : ℝ) * (1 + Real.log (cutoffB n)) / Real.pi) *
        (z.natAbs.divisors.card : ℝ) / |(z : ℝ)| := by
  classical
  have hd : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hzR : (0 : ℝ) < |(z : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hz
  have hpoint : ∀ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
      ‖ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z‖ ≤
        (q.gcd z.natAbs : ℝ) / (Real.pi * |(z : ℝ)|) := by
    intro q hq
    have hq0 : 0 < q := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      omega
    rw [norm_mul]
    have hr := ramanujanPhase_int_norm_le_gcd q z
    have hk := wideArcModeKernel_norm_le_inv n q hz
    calc
      _ ≤ (q.gcd z.natAbs : ℝ) * (1 / (Real.pi * |(z : ℝ)|)) :=
        mul_le_mul hr hk (norm_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by ring
  unfold largeActualModeKernel
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ‖ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z‖ := norm_sum_le ..
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        (q.gcd z.natAbs : ℝ) / (Real.pi * |(z : ℝ)|) := sum_le_sum hpoint
    _ ≤ ∑ q ∈ Finset.Icc 1 (cutoffB n),
        (q.gcd z.natAbs : ℝ) / (Real.pi * |(z : ℝ)|) := by
      apply sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro q _ _
      positivity
    _ = (∑ q ∈ Finset.Icc 1 (cutoffB n), (q.gcd z.natAbs : ℝ)) /
        (Real.pi * |(z : ℝ)|) := by rw [Finset.sum_div]
    _ ≤ ((cutoffB n : ℝ) * (z.natAbs.divisors.card : ℝ) *
        (1 + Real.log (cutoffB n))) / (Real.pi * |(z : ℝ)|) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_gcd_le (cutoffB n) z.natAbs hB hd
    _ = _ := by
      field_simp [Real.pi_ne_zero, ne_of_gt hzR]

/-- Grouped actual low nonzero offsets. -/
def largeActualGroupedLowNonzeroFourierSum (n R Z : ℕ) : ℂ :=
  ∑ z ∈ ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0)).filter
    (fun z => z.natAbs ≤ Z), actualPairCoeff n z * largeActualModeKernel n R z

/-- Grouped actual high nonzero offsets. -/
def largeActualGroupedHighNonzeroFourierSum (n R Z : ℕ) : ℂ :=
  ∑ z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => Z < z.natAbs),
    actualPairCoeff n z * largeActualModeKernel n R z

/-- The grouped actual nonzero sum splits at `Z`. -/
theorem largeActualGroupedNonzeroFourierSum_eq_low_add_high (n R Z : ℕ) :
    largeActualGroupedNonzeroFourierSum n R =
      largeActualGroupedLowNonzeroFourierSum n R Z +
        largeActualGroupedHighNonzeroFourierSum n R Z := by
  classical
  let S := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0)
  let f : ℤ → ℂ := fun z => actualPairCoeff n z * largeActualModeKernel n R z
  have hhigh : (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => Z < z.natAbs) =
      S.filter (fun z => ¬z.natAbs ≤ Z) := by
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_Icc, not_le]
    constructor
    · intro hz
      have hz0 : z ≠ 0 := by
        intro h
        subst z
        simp at hz
      exact ⟨⟨hz.1, hz0⟩, hz.2⟩
    · intro hz
      exact ⟨hz.1.1, hz.2⟩
  change (∑ z ∈ S, f z) = (∑ z ∈ S.filter (fun z => z.natAbs ≤ Z), f z) +
    ∑ z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => Z < z.natAbs), f z
  rw [hhigh]
  exact (Finset.sum_filter_add_sum_filter_not S (fun z => z.natAbs ≤ Z) f).symm

/-! ### Milestone 90: joint grouped low/high nonzero interface -/

/-- Grouped model low nonzero offsets. -/
def largeModelGroupedLowNonzeroFourierSum (n R Z : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ z ∈ ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0)).filter
      (fun z => z.natAbs ≤ Z),
      modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q z

/-- Grouped model high nonzero offsets. -/
def largeModelGroupedHighNonzeroFourierSum (n R Z : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => Z < z.natAbs),
      modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q z

/-- The grouped model nonzero sum splits at `Z`. -/
theorem largeModelGroupedNonzeroFourierSum_eq_low_add_high (n R Z : ℕ) :
    largeModelGroupedNonzeroFourierSum n R =
      largeModelGroupedLowNonzeroFourierSum n R Z +
        largeModelGroupedHighNonzeroFourierSum n R Z := by
  classical
  unfold largeModelGroupedNonzeroFourierSum largeModelGroupedLowNonzeroFourierSum
    largeModelGroupedHighNonzeroFourierSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  let S := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0)
  let f : ℤ → ℂ := fun z => modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ)) *
    wideArcModeKernel n q z
  have hhigh : (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => Z < z.natAbs) =
      S.filter (fun z => ¬z.natAbs ≤ Z) := by
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_Icc, not_le]
    constructor
    · intro hz
      have hz0 : z ≠ 0 := by
        intro h
        subst z
        simp at hz
      exact ⟨⟨hz.1, hz0⟩, hz.2⟩
    · intro hz
      exact ⟨hz.1.1, hz.2⟩
  change (∑ z ∈ S, f z) = (∑ z ∈ S.filter (fun z => z.natAbs ≤ Z), f z) +
    ∑ z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => Z < z.natAbs), f z
  rw [hhigh]
  exact (Finset.sum_filter_add_sum_filter_not S (fun z => z.natAbs ≤ Z) f).symm

/-- Low-offset joint grouped nonzero input. -/
def LargeGroupedLowNonzeroModeDiscrepancy (R Z : ℕ → ℕ) : Prop :=
  EvenSmall (fun n => largeActualGroupedLowNonzeroFourierSum n (R n) (Z n) -
    largeModelGroupedLowNonzeroFourierSum n (R n) (Z n))

/-- High-offset joint grouped nonzero input. -/
def LargeGroupedHighNonzeroModeDiscrepancy (R Z : ℕ → ℕ) : Prop :=
  EvenSmall (fun n => largeActualGroupedHighNonzeroFourierSum n (R n) (Z n) -
    largeModelGroupedHighNonzeroFourierSum n (R n) (Z n))

/-- Joint low and high estimates imply the grouped nonzero discrepancy. -/
theorem largeGroupedNonzeroModeDiscrepancy_of_low_high (R Z : ℕ → ℕ)
    (hlow : LargeGroupedLowNonzeroModeDiscrepancy R Z)
    (hhigh : LargeGroupedHighNonzeroModeDiscrepancy R Z) :
    LargeGroupedNonzeroModeDiscrepancy R := by
  intro e he
  obtain ⟨N₀, h₀⟩ := hlow (e / 2) (half_pos he)
  obtain ⟨N₁, h₁⟩ := hhigh (e / 2) (half_pos he)
  refine ⟨max N₀ N₁, fun n hn heven => ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  change ‖largeActualGroupedNonzeroFourierSum n (R n) -
    largeModelGroupedNonzeroFourierSum n (R n)‖ ≤ e * (n : ℝ)
  rw [largeActualGroupedNonzeroFourierSum_eq_low_add_high,
    largeModelGroupedNonzeroFourierSum_eq_low_add_high]
  have heq :
      (largeActualGroupedLowNonzeroFourierSum n (R n) (Z n) +
        largeActualGroupedHighNonzeroFourierSum n (R n) (Z n)) -
      (largeModelGroupedLowNonzeroFourierSum n (R n) (Z n) +
        largeModelGroupedHighNonzeroFourierSum n (R n) (Z n)) =
      (largeActualGroupedLowNonzeroFourierSum n (R n) (Z n) -
        largeModelGroupedLowNonzeroFourierSum n (R n) (Z n)) +
      (largeActualGroupedHighNonzeroFourierSum n (R n) (Z n) -
        largeModelGroupedHighNonzeroFourierSum n (R n) (Z n)) := by ring
  rw [heq]
  calc
    _ ≤ ‖largeActualGroupedLowNonzeroFourierSum n (R n) (Z n) -
        largeModelGroupedLowNonzeroFourierSum n (R n) (Z n)‖ +
      ‖largeActualGroupedHighNonzeroFourierSum n (R n) (Z n) -
        largeModelGroupedHighNonzeroFourierSum n (R n) (Z n)‖ := norm_add_le ..
    _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) :=
      add_le_add (h₀ n hn₀ heven) (h₁ n hn₁ heven)
    _ = e * (n : ℝ) := by ring

/-- Large moduli require only joint grouped low/high nonzero estimates. -/
theorem largeMajorArcDiscrepancy_of_grouped_low_high (R Z : ℕ → ℕ)
    (hlow : LargeGroupedLowNonzeroModeDiscrepancy R Z)
    (hhigh : LargeGroupedHighNonzeroModeDiscrepancy R Z) :
    LargeMajorArcDiscrepancy dilatedPrimeModel R :=
  largeMajorArcDiscrepancy_of_nonzero R
    (largeNonzeroModeDiscrepancy_of_grouped R
      (largeGroupedNonzeroModeDiscrepancy_of_low_high R Z hlow hhigh))

/-! ### Milestone 91: dyadic high-offset shells -/

/-- High-offset dyadic shell `log₂|z| = j`. -/
def highOffsetShell (n Z j : ℕ) : Finset ℤ :=
  ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => Z < z.natAbs)).filter
    (fun z => Nat.log 2 z.natAbs = j)

/-- Actual grouped high contribution in one dyadic shell. -/
def largeActualGroupedHighShell (n R Z j : ℕ) : ℂ :=
  ∑ z ∈ highOffsetShell n Z j, actualPairCoeff n z * largeActualModeKernel n R z

/-- Model grouped high contribution in one dyadic shell. -/
def largeModelGroupedHighShell (n R Z j : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ z ∈ highOffsetShell n Z j,
      modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q z

/-- Actual high offsets are the finite sum of their dyadic shells. -/
theorem largeActualGroupedHigh_eq_sum_shells (n R Z : ℕ) :
    largeActualGroupedHighNonzeroFourierSum n R Z =
      ∑ j ∈ Finset.range (Nat.log 2 n + 1), largeActualGroupedHighShell n R Z j := by
  classical
  let S := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => Z < z.natAbs)
  let f : ℤ → ℕ := fun z => Nat.log 2 z.natAbs
  have hmaps : ∀ z ∈ S, f z ∈ Finset.range (Nat.log 2 n + 1) := by
    intro z hz
    obtain ⟨hzRange, hzZ⟩ := Finset.mem_filter.mp hz
    have hzle : z.natAbs ≤ n := by
      obtain ⟨hzl, hzu⟩ := Finset.mem_Icc.mp hzRange
      omega
    have hlog : Nat.log 2 z.natAbs ≤ Nat.log 2 n := Nat.log_mono_right hzle
    apply Finset.mem_range.mpr
    dsimp [f]
    omega
  unfold largeActualGroupedHighNonzeroFourierSum largeActualGroupedHighShell highOffsetShell
  change (∑ z ∈ S, actualPairCoeff n z * largeActualModeKernel n R z) =
    ∑ j ∈ Finset.range (Nat.log 2 n + 1),
      ∑ z ∈ S.filter (fun z => f z = j), actualPairCoeff n z * largeActualModeKernel n R z
  exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm

/-- Model high offsets are the finite sum of their dyadic shells. -/
theorem largeModelGroupedHigh_eq_sum_shells (n R Z : ℕ) :
    largeModelGroupedHighNonzeroFourierSum n R Z =
      ∑ j ∈ Finset.range (Nat.log 2 n + 1), largeModelGroupedHighShell n R Z j := by
  classical
  let S := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => Z < z.natAbs)
  let f : ℤ → ℕ := fun z => Nat.log 2 z.natAbs
  have hmaps : ∀ z ∈ S, f z ∈ Finset.range (Nat.log 2 n + 1) := by
    intro z hz
    obtain ⟨hzRange, hzZ⟩ := Finset.mem_filter.mp hz
    have hzle : z.natAbs ≤ n := by
      obtain ⟨hzl, hzu⟩ := Finset.mem_Icc.mp hzRange
      omega
    have hlog : Nat.log 2 z.natAbs ≤ Nat.log 2 n := Nat.log_mono_right hzle
    apply Finset.mem_range.mpr
    dsimp [f]
    omega
  unfold largeModelGroupedHighNonzeroFourierSum largeModelGroupedHighShell highOffsetShell
  calc
    _ = ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ∑ j ∈ Finset.range (Nat.log 2 n + 1), ∑ z ∈ S.filter (fun z => f z = j),
          modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q z := by
      apply Finset.sum_congr rfl
      intro q _hq
      exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = _ := by rw [Finset.sum_comm]

/-- Joint grouped high discrepancy in one dyadic shell. -/
def largeGroupedHighShellDifference (n R Z j : ℕ) : ℂ :=
  largeActualGroupedHighShell n R Z j - largeModelGroupedHighShell n R Z j

/-- The joint high discrepancy is the finite sum of shell differences. -/
theorem largeGroupedHighDifference_eq_sum_shells (n R Z : ℕ) :
    largeActualGroupedHighNonzeroFourierSum n R Z - largeModelGroupedHighNonzeroFourierSum n R Z =
      ∑ j ∈ Finset.range (Nat.log 2 n + 1), largeGroupedHighShellDifference n R Z j := by
  rw [largeActualGroupedHigh_eq_sum_shells, largeModelGroupedHigh_eq_sum_shells]
  unfold largeGroupedHighShellDifference
  rw [Finset.sum_sub_distrib]

/-! ### Milestone 92: explicit dyadic shell scales -/

/-- Shell `j` has the expected lower and upper `2^j` bounds. -/
theorem natAbs_bounds_of_mem_highOffsetShell {n Z j : ℕ} {z : ℤ}
    (hz : z ∈ highOffsetShell n Z j) :
    2 ^ j ≤ z.natAbs ∧ z.natAbs < 2 ^ (j + 1) := by
  obtain ⟨hzHigh, hzLog⟩ := Finset.mem_filter.mp hz
  have hzZ := (Finset.mem_filter.mp hzHigh).2
  have hz0 : z.natAbs ≠ 0 := by omega
  have hlog : Nat.log 2 z.natAbs = j := hzLog
  constructor
  · rw [← hlog]
    exact Nat.pow_log_le_self 2 hz0
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z.natAbs
    rw [hlog] at h
    exact h

/-- Real absolute offset is at least `2^j` on shell `j`. -/
theorem two_pow_le_abs_of_mem_highOffsetShell {n Z j : ℕ} {z : ℤ}
    (hz : z ∈ highOffsetShell n Z j) : (2 ^ j : ℝ) ≤ |(z : ℝ)| := by
  have h := (natAbs_bounds_of_mem_highOffsetShell hz).1
  have hR : ((2 ^ j : ℕ) : ℝ) ≤ (z.natAbs : ℝ) := by exact_mod_cast h
  calc
    (2 ^ j : ℝ) = ((2 ^ j : ℕ) : ℝ) := by norm_num
    _ ≤ (z.natAbs : ℝ) := hR
    _ = |(z : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Uniform oscillatory actual-kernel cap on a dyadic shell. -/
theorem largeActualModeKernel_norm_le_shell (n R Z j : ℕ) (hB : 0 < cutoffB n)
    {z : ℤ} (hz : z ∈ highOffsetShell n Z j) :
    ‖largeActualModeKernel n R z‖ ≤
      ((cutoffB n : ℝ) * (1 + Real.log (cutoffB n)) / Real.pi) *
        (z.natAbs.divisors.card : ℝ) / (2 ^ j : ℝ) := by
  have hzHigh := (Finset.mem_filter.mp hz).1
  have hz0 : z ≠ 0 := by
    have hzZ := (Finset.mem_filter.mp hzHigh).2
    intro h
    subst z
    simp at hzZ
  have hbase := largeActualModeKernel_norm_le_high n R hB hz0
  have hpow := two_pow_le_abs_of_mem_highOffsetShell hz
  have hpow0 : (0 : ℝ) < 2 ^ j := by positivity
  have hnum : 0 ≤ ((cutoffB n : ℝ) * (1 + Real.log (cutoffB n)) / Real.pi) *
      (z.natAbs.divisors.card : ℝ) := by positivity
  apply hbase.trans
  exact div_le_div_of_nonneg_left hnum hpow0 hpow

/-! ### Milestone 93: scalar high-shell envelopes -/

/-- Divisor-weighted actual pair-coefficient envelope on one high shell. -/
def actualHighShellEnvelope (n Z j : ℕ) : ℝ :=
  ∑ z ∈ highOffsetShell n Z j,
    ‖actualPairCoeff n z‖ * (z.natAbs.divisors.card : ℝ)

/-- Gcd-weighted model pair-coefficient envelope on one high shell. -/
def modelHighShellEnvelope (n R Z j : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ z ∈ highOffsetShell n Z j, (q.gcd n : ℝ) * ‖modelPairCoeff n q z‖

/-- Actual high shell is bounded by its scalar envelope. -/
theorem largeActualGroupedHighShell_norm_le (n R Z j : ℕ) (hB : 0 < cutoffB n) :
    ‖largeActualGroupedHighShell n R Z j‖ ≤
      ((cutoffB n : ℝ) * (1 + Real.log (cutoffB n)) / (Real.pi * (2 ^ j : ℝ))) *
        actualHighShellEnvelope n Z j := by
  classical
  unfold largeActualGroupedHighShell actualHighShellEnvelope
  calc
    _ ≤ ∑ z ∈ highOffsetShell n Z j,
        ‖actualPairCoeff n z * largeActualModeKernel n R z‖ := norm_sum_le ..
    _ ≤ ∑ z ∈ highOffsetShell n Z j,
        (((cutoffB n : ℝ) * (1 + Real.log (cutoffB n)) / Real.pi) *
          (z.natAbs.divisors.card : ℝ) / (2 ^ j : ℝ)) * ‖actualPairCoeff n z‖ := by
      apply sum_le_sum
      intro z hz
      rw [norm_mul]
      have hk := largeActualModeKernel_norm_le_shell n R Z j hB hz
      have h := mul_le_mul_of_nonneg_left hk (norm_nonneg (actualPairCoeff n z))
      convert h using 1 <;> ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _hz
      field_simp [Real.pi_ne_zero]

/-- Model high shell is bounded by its scalar gcd envelope. -/
theorem largeModelGroupedHighShell_norm_le (n R Z j : ℕ) :
    ‖largeModelGroupedHighShell n R Z j‖ ≤
      (1 / (Real.pi * (2 ^ j : ℝ))) * modelHighShellEnvelope n R Z j := by
  classical
  unfold largeModelGroupedHighShell modelHighShellEnvelope
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ‖∑ z ∈ highOffsetShell n Z j,
          modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q z‖ :=
      norm_sum_le ..
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ∑ z ∈ highOffsetShell n Z j,
          ‖modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q z‖ := by
      apply sum_le_sum
      intro q _hq
      exact norm_sum_le ..
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ∑ z ∈ highOffsetShell n Z j,
          (1 / (Real.pi * (2 ^ j : ℝ))) * ((q.gcd n : ℝ) * ‖modelPairCoeff n q z‖) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro z hz
      have hq0 : 0 < q := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        omega
      have hz0 : z ≠ 0 := by
        have hzZ := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
        intro h
        subst z
        simp at hzZ
      have hr : ‖ramanujanPhase q (-(n : ℝ))‖ ≤ (q.gcd n : ℝ) := by
        convert ramanujanPhase_int_norm_le_gcd q (-(n : ℤ)) using 1 <;> simp
      have hk := wideArcModeKernel_norm_le_inv n q hz0
      have hpow := two_pow_le_abs_of_mem_highOffsetShell hz
      have hpow0 : (0 : ℝ) < 2 ^ j := by positivity
      have hki : ‖wideArcModeKernel n q z‖ ≤ 1 / (Real.pi * (2 ^ j : ℝ)) := by
        apply hk.trans
        have h' := mul_le_mul_of_nonneg_left hpow Real.pi_pos.le
        exact one_div_le_one_div_of_le (by positivity) h'
      rw [norm_mul, norm_mul]
      have hprod := mul_le_mul hr hki (norm_nonneg _) (Nat.cast_nonneg _)
      have hprod' := mul_le_mul_of_nonneg_left hprod (norm_nonneg (modelPairCoeff n q z))
      convert hprod' using 1 <;> ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _hq
      rw [Finset.mul_sum]

/-! ### Milestone 94: unified signed `(q,z)` nonzero summand -/

/-- Unified actual-minus-model coefficient and kernel at one modulus and offset. -/
def groupedNonzeroSummand (n R : ℕ) (q : ℕ) (z : ℤ) : ℂ :=
  (actualPairCoeff n z * ramanujanPhase q (z : ℝ) -
    modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ))) * wideArcModeKernel n q z

/-- Double sum of the unified signed nonzero summand. -/
def largeGroupedNonzeroDoubleSum (n R : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0),
      groupedNonzeroSummand n R q z

/-- The grouped nonzero discrepancy is exactly the unified double sum. -/
theorem largeGroupedNonzeroDifference_eq_doubleSum (n R : ℕ) :
    largeActualGroupedNonzeroFourierSum n R - largeModelGroupedNonzeroFourierSum n R =
      largeGroupedNonzeroDoubleSum n R := by
  classical
  unfold largeActualGroupedNonzeroFourierSum largeModelGroupedNonzeroFourierSum
    largeGroupedNonzeroDoubleSum groupedNonzeroSummand largeActualModeKernel
  have hactual :
      (∑ z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0),
        actualPairCoeff n z *
          ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
            ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z) =
        ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
          ∑ z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0),
            actualPairCoeff n z * ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z := by
    calc
      _ = ∑ z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0),
          ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
            actualPairCoeff n z * ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z := by
        apply Finset.sum_congr rfl
        intro z _hz
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _hq
        ring
      _ = _ := by rw [Finset.sum_comm]
  rw [hactual, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _hz
  ring

/-- Unified summand restricted to a high dyadic shell. -/
def largeGroupedHighShellDoubleSum (n R Z j : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ z ∈ highOffsetShell n Z j, groupedNonzeroSummand n R q z

/-- Each signed high shell difference is exactly its unified double sum. -/
theorem largeGroupedHighShellDifference_eq_doubleSum (n R Z j : ℕ) :
    largeGroupedHighShellDifference n R Z j = largeGroupedHighShellDoubleSum n R Z j := by
  classical
  unfold largeGroupedHighShellDifference largeActualGroupedHighShell largeModelGroupedHighShell
    largeGroupedHighShellDoubleSum groupedNonzeroSummand largeActualModeKernel
  have hactual :
      (∑ z ∈ highOffsetShell n Z j, actualPairCoeff n z *
        ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
          ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z) =
        ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
          ∑ z ∈ highOffsetShell n Z j,
            actualPairCoeff n z * ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z := by
    calc
      _ = ∑ z ∈ highOffsetShell n Z j,
          ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
            actualPairCoeff n z * ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z := by
        apply Finset.sum_congr rfl
        intro z _hz
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _hq
        ring
      _ = _ := by rw [Finset.sum_comm]
  rw [hactual, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _hz
  ring

/-! ### Milestone 95: unified low-offset double sum -/

/-- Unified signed summand summed over low nonzero offsets. -/
def largeGroupedLowDoubleSum (n R Z : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ z ∈ ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0)).filter
      (fun z => z.natAbs ≤ Z), groupedNonzeroSummand n R q z

/-- The joint low-offset discrepancy is exactly its unified double sum. -/
theorem largeGroupedLowDifference_eq_doubleSum (n R Z : ℕ) :
    largeActualGroupedLowNonzeroFourierSum n R Z - largeModelGroupedLowNonzeroFourierSum n R Z =
      largeGroupedLowDoubleSum n R Z := by
  classical
  let S := ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0)).filter
    (fun z => z.natAbs ≤ Z)
  unfold largeActualGroupedLowNonzeroFourierSum largeModelGroupedLowNonzeroFourierSum
    largeGroupedLowDoubleSum groupedNonzeroSummand largeActualModeKernel
  change (∑ z ∈ S, actualPairCoeff n z *
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z) -
    (∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q), ∑ z ∈ S,
      modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q z) = _
  have hactual :
      (∑ z ∈ S, actualPairCoeff n z *
        ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
          ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z) =
        ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q), ∑ z ∈ S,
          actualPairCoeff n z * ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z := by
    calc
      _ = ∑ z ∈ S, ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
          actualPairCoeff n z * ramanujanPhase q (z : ℝ) * wideArcModeKernel n q z := by
        apply Finset.sum_congr rfl
        intro z _hz
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _hq
        ring
      _ = _ := by rw [Finset.sum_comm]
  rw [hactual, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _hz
  ring

/-! ### Milestone 96: coprime and noncoprime offset split -/

/-- Coprimality of an integer offset to a natural modulus. -/
def offsetCoprime (q : ℕ) (z : ℤ) : Prop := z.natAbs.Coprime q

instance (q : ℕ) (z : ℤ) : Decidable (offsetCoprime q z) := by
  unfold offsetCoprime
  infer_instance

/-- On coprime offsets the Ramanujan phase is the Möbius value. -/
theorem ramanujanPhase_int_of_coprime {q : ℕ} {z : ℤ} (hz : offsetCoprime q z) :
    ramanujanPhase q (z : ℝ) = (ArithmeticFunction.moebius q : ℂ) := by
  cases z with
  | ofNat m =>
    have hc : m.Coprime q := hz
    have heq : ramanujanPhase q (m : ℝ) = GoldbachMajorArc.ram q m := by
      unfold ramanujanPhase GoldbachMajorArc.ram
      apply Finset.sum_congr rfl
      intro a _ha
      unfold phase GoldbachMajorArc.phase
      congr 2
      push_cast
      ring
    change ramanujanPhase q (m : ℝ) = (ArithmeticFunction.moebius q : ℂ)
    rw [heq, GoldbachMajorArc.ram_unit q m hc, goldbachRam_one_eq_moebius]
  | negSucc m =>
    change ramanujanPhase q (-((m + 1 : ℕ) : ℝ)) = _
    have hc : (m + 1).Coprime q := hz
    rw [ramanujanPhase_neg_nat_eq_conj_ram, GoldbachMajorArc.ram_unit q (m + 1) hc,
      goldbachRam_one_eq_moebius]
    simp

/-- Unified nonzero sum restricted to offsets coprime to the modulus. -/
def largeGroupedCoprimeDoubleSum (n R : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ z ∈ ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0)).filter
      (fun z => offsetCoprime q z), groupedNonzeroSummand n R q z

/-- Unified nonzero sum restricted to offsets not coprime to the modulus. -/
def largeGroupedNoncoprimeDoubleSum (n R : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    ∑ z ∈ ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z => z ≠ 0)).filter
      (fun z => ¬offsetCoprime q z), groupedNonzeroSummand n R q z

/-- The unified nonzero sum splits exactly by offset/modulus coprimality. -/
theorem largeGroupedNonzeroDoubleSum_eq_coprime_add_noncoprime (n R : ℕ) :
    largeGroupedNonzeroDoubleSum n R =
      largeGroupedCoprimeDoubleSum n R + largeGroupedNoncoprimeDoubleSum n R := by
  classical
  unfold largeGroupedNonzeroDoubleSum largeGroupedCoprimeDoubleSum
    largeGroupedNoncoprimeDoubleSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  exact (Finset.sum_filter_add_sum_filter_not _ (fun z => offsetCoprime q z)
    (fun z => groupedNonzeroSummand n R q z)).symm

/-- Simplified summand on coprime offsets. -/
theorem groupedNonzeroSummand_of_coprime (n R q : ℕ) {z : ℤ} (hz : offsetCoprime q z) :
    groupedNonzeroSummand n R q z =
      (actualPairCoeff n z * (ArithmeticFunction.moebius q : ℂ) -
        modelPairCoeff n q z * ramanujanPhase q (-(n : ℝ))) * wideArcModeKernel n q z := by
  unfold groupedNonzeroSummand
  rw [ramanujanPhase_int_of_coprime hz]

/-! ### Milestone 97: progression endpoint and proper-power decomposition -/

/-- The prime-indicator class mass is the residue-prefix prime sum. -/
theorem classMass_eq_residuePrefix (m q b : ℕ) :
    GoldbachMajorArc.classMass m q b =
      OAI.LargePrimeGaps.residuePrefix GoldbachMajorArc.primeWeight (m - 1) q b := by
  unfold GoldbachMajorArc.classMass OAI.LargePrimeGaps.residuePrefix
    OAI.LargePrimeGaps.residueSlice
  symm
  apply Finset.sum_subset
  · intro k hk
    obtain ⟨hk0, hkm⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (Finset.mem_filter.mp hk).2⟩
  · intro k hk hnot
    have hk0 : k = 0 := by
      by_contra hkne
      have hkpos : 0 < k := Nat.pos_of_ne_zero hkne
      have hkm : k ≤ m - 1 := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        omega
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hkpos, hkm⟩,
        (Finset.mem_filter.mp hk).2⟩)
    subst k
    simp [GoldbachMajorArc.primeWeight]

/-- Pointwise prime weight plus proper-prime-power weight is von Mangoldt. -/
theorem primeWeight_add_properPrimePowerWeight (k : ℕ) :
    GoldbachMajorArc.primeWeight k + properPrimePowerWeight k =
      ArithmeticFunction.vonMangoldt k := by
  unfold GoldbachMajorArc.primeWeight properPrimePowerWeight
  by_cases hk : k.Prime
  · simp [hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
  · simp [hk]

/-- Exact progression error as a von Mangoldt endpoint discrepancy minus proper powers. -/
theorem classError_eq_mangoldt_sub_proper (m q b : ℕ) :
    GoldbachMajorArc.classError m q b =
      ((OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt (m - 1) q b) -
        if b.Coprime q then (m : ℝ) / q.totient else 0) -
      OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight (m - 1) q b := by
  rw [GoldbachMajorArc.classError, classMass_eq_residuePrefix]
  unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  have hpoint : ∀ k ∈ (Finset.Ioc 0 (m - 1)).filter (fun k => k % q = b),
      GoldbachMajorArc.primeWeight k =
        ArithmeticFunction.vonMangoldt k - properPrimePowerWeight k := by
    intro k _hk
    rw [← primeWeight_add_properPrimePowerWeight k]
    ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib]
  ring

/-! ### Milestone 98: class error bounded by BV plus proper powers -/

/-- Proper-prime-power residue-prefix mass has the global `2√N log N` cap. -/
theorem residuePrefix_properPrimePowerWeight_le (N q b : ℕ) :
    OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight N q b ≤
      2 * Real.sqrt N * Real.log N := by
  unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  by_cases hN : N = 0
  · subst N
    simp
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  calc
    _ ≤ ∑ k ∈ Finset.Ioc 0 N, properPrimePowerWeight k := by
      apply sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro k _ _
      exact properPrimePowerWeight_nonneg k
    _ = ∑ k ∈ Finset.Icc 1 N, properPrimePowerWeight k := by
      apply Finset.sum_congr
      · ext k
        simp only [Finset.mem_Ioc, Finset.mem_Icc]
        omega
      · intro k _hk
        rfl
    _ ≤ _ := sum_properPrimePowerWeight_le N hN1

/-- A coprime progression error is bounded by BV at the preceding endpoint, an endpoint
correction, and the global proper-prime-power mass. -/
theorem classError_abs_le_bv (m q b : ℕ) (hq : 0 < q) (hb : b < q) (hcop : b.Coprime q) :
    |GoldbachMajorArc.classError m q b| ≤
      (OAI.LargePrimeGaps.endpointError (m - 1 : ℕ) q : ℝ) +
        (1 / (q.totient : ℝ)) +
        (2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ)) := by
  by_cases hm0 : m = 0
  · subst m
    simp [GoldbachMajorArc.classError, GoldbachMajorArc.classMass]
    positivity
  let N := m - 1
  have hmN : m = N + 1 := by dsimp [N]; omega
  change |GoldbachMajorArc.classError m q b| ≤
    (OAI.LargePrimeGaps.endpointError N q : ℝ) + (1 / (q.totient : ℝ)) +
      (2 * Real.sqrt (N : ℕ) * Real.log (N : ℕ))
  rw [classError_eq_mangoldt_sub_proper, if_pos hcop]
  change |(OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt N q b -
      (m : ℝ) / (q.totient : ℝ)) -
    OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight N q b| ≤ _
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hendpoint : |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt
      N q b - (N : ℝ) / (q.totient : ℝ)| ≤ (OAI.LargePrimeGaps.endpointError N q : ℝ) := by
    simpa only [Nat.floor_natCast] using OAI.LargePrimeGaps.endpointClassError_le N hb hcop
  have hmain : |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt
      N q b - (m : ℝ) / (q.totient : ℝ)| ≤
        (OAI.LargePrimeGaps.endpointError N q : ℝ) + 1 / (q.totient : ℝ) := by
    have heq : OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt
        N q b - (m : ℝ) / (q.totient : ℝ) =
        (OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt N q b -
          (N : ℝ) / (q.totient : ℝ)) - 1 / (q.totient : ℝ) := by
      rw [hmN]
      push_cast
      ring
    rw [heq]
    calc
      _ ≤ |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt N q b -
          (N : ℝ) / (q.totient : ℝ)| + |1 / (q.totient : ℝ)| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sub_le (OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt
            N q b - (N : ℝ) / (q.totient : ℝ)) (1 / (q.totient : ℝ)))
      _ ≤ _ := by
        rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (q.totient : ℝ))]
        exact add_le_add hendpoint (le_refl _)
  have hproper0 : 0 ≤ OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight N q b := by
    unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
    apply Finset.sum_nonneg
    intro k _hk
    exact properPrimePowerWeight_nonneg k
  have hproper := residuePrefix_properPrimePowerWeight_le N q b
  calc
    _ ≤ |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt N q b -
        (m : ℝ) / (q.totient : ℝ)| +
        |OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight N q b| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sub_le (OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt
          N q b - (m : ℝ) / (q.totient : ℝ))
          (OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight N q b))
    _ ≤ _ := by
      rw [abs_of_nonneg hproper0]
      exact add_le_add hmain hproper

/-- Sharp BV bound retaining the proper-power residue mass rather than coarsening it. -/
theorem classError_abs_le_bv_exact (m q b : ℕ) (hq : 0 < q) (hb : b < q) (hcop : b.Coprime q) :
    |GoldbachMajorArc.classError m q b| ≤
      (OAI.LargePrimeGaps.endpointError (m - 1 : ℕ) q : ℝ) +
        (1 / (q.totient : ℝ)) +
        OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight (m - 1) q b := by
  by_cases hm0 : m = 0
  · subst m
    have hproper0 : 0 ≤ OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight 0 q b := by
      unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
      apply Finset.sum_nonneg
      intro k _hk
      exact properPrimePowerWeight_nonneg k
    simp [GoldbachMajorArc.classError, GoldbachMajorArc.classMass]
    positivity
  let N := m - 1
  have hmN : m = N + 1 := by dsimp [N]; omega
  change |GoldbachMajorArc.classError m q b| ≤
    (OAI.LargePrimeGaps.endpointError N q : ℝ) + (1 / (q.totient : ℝ)) +
      OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight N q b
  rw [classError_eq_mangoldt_sub_proper, if_pos hcop]
  change |(OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt N q b -
      (m : ℝ) / (q.totient : ℝ)) -
    OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight N q b| ≤ _
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hendpoint : |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt
      N q b - (N : ℝ) / (q.totient : ℝ)| ≤ (OAI.LargePrimeGaps.endpointError N q : ℝ) := by
    simpa only [Nat.floor_natCast] using OAI.LargePrimeGaps.endpointClassError_le N hb hcop
  have hmain : |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt
      N q b - (m : ℝ) / (q.totient : ℝ)| ≤
        (OAI.LargePrimeGaps.endpointError N q : ℝ) + 1 / (q.totient : ℝ) := by
    have heq : OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt
        N q b - (m : ℝ) / (q.totient : ℝ) =
        (OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt N q b -
          (N : ℝ) / (q.totient : ℝ)) - 1 / (q.totient : ℝ) := by
      rw [hmN]
      push_cast
      ring
    rw [heq]
    calc
      _ ≤ |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt N q b -
          (N : ℝ) / (q.totient : ℝ)| + |1 / (q.totient : ℝ)| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sub_le (OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt
            N q b - (N : ℝ) / (q.totient : ℝ)) (1 / (q.totient : ℝ)))
      _ ≤ _ := by
        rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (q.totient : ℝ))]
        exact add_le_add hendpoint (le_refl _)
  have hproper0 : 0 ≤ OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight N q b := by
    unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
    apply Finset.sum_nonneg
    intro k _hk
    exact properPrimePowerWeight_nonneg k
  calc
    _ ≤ |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt N q b -
        (m : ℝ) / (q.totient : ℝ)| +
        |OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight N q b| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sub_le (OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt
          N q b - (m : ℝ) / (q.totient : ℝ))
          (OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight N q b))
    _ ≤ _ := by
      rw [abs_of_nonneg hproper0]
      exact add_le_add hmain (le_refl _)

/-! ### Milestone 99: summed coprime class errors with separate proper powers -/

/-- Absolute progression error summed over coprime classes and moduli. -/
def coprimeClassErrorEnergy (m Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
    |GoldbachMajorArc.classError m q b|

/-- Proper-prime-power mass summed over coprime classes and moduli. -/
def properResidueMass (m Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
    OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight (m - 1) q b

/-- BV endpoint error weighted by the number of coprime classes. -/
def weightedEndpointError (m Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) *
    (OAI.LargePrimeGaps.endpointError (m - 1 : ℕ) q : ℝ)

/-- Coprime class errors split into BV endpoints, an endpoint-count correction, and a
separate proper-power residue mass. -/
theorem coprimeClassErrorEnergy_le (m Q : ℕ) :
    coprimeClassErrorEnergy m Q ≤ weightedEndpointError m Q + Q + properResidueMass m Q := by
  unfold coprimeClassErrorEnergy properResidueMass weightedEndpointError
  have hQ : (Q : ℝ) = ∑ _q ∈ Finset.Icc 1 Q, (1 : ℝ) := by simp
  rw [hQ]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
  have hpoint : ∀ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
      |GoldbachMajorArc.classError m q b| ≤
        (OAI.LargePrimeGaps.endpointError (m - 1 : ℕ) q : ℝ) +
          (1 / (q.totient : ℝ)) +
          OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight (m - 1) q b := by
    intro b hb
    obtain ⟨hbRange, hcop⟩ := Finset.mem_filter.mp hb
    exact classError_abs_le_bv_exact m q b hq0 (Finset.mem_range.mp hbRange) hcop
  calc
    _ ≤ ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        ((OAI.LargePrimeGaps.endpointError (m - 1 : ℕ) q : ℝ) + 1 / q.totient +
          OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight (m - 1) q b) :=
      sum_le_sum hpoint
    _ = (∑ _b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        ((OAI.LargePrimeGaps.endpointError (m - 1 : ℕ) q : ℝ) + 1 / q.totient)) +
        ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight (m - 1) q b := by
      rw [Finset.sum_add_distrib]
    _ = _ := by
      have hcard : ((Finset.range q).filter (fun b => Nat.Coprime b q)).card = q.totient := by
        rw [Nat.totient_eq_card_coprime]
        congr 1
        ext b
        simp only [Finset.mem_filter, Nat.coprime_comm]
      rw [sum_const, nsmul_eq_mul, hcard]
      have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
      field_simp [ne_of_gt hφ]

/-- BV is available at every sufficiently large endpoint and every cutoff below its
chosen power. -/
theorem endpointError_sum_bv (σ A : ℝ) (hσ : σ < 1 / 2) (hA : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ m Q : ℕ,
      N ≤ m → (Q : ℝ) ≤ (m : ℝ) ^ σ →
        (∑ q ∈ Finset.Icc 1 Q, (OAI.LargePrimeGaps.endpointError m q : ℝ)) ≤
          M * (m : ℝ) * (Real.log m) ^ (-A) := by
  obtain ⟨M, hM, hbound⟩ := OAI.LargePrimeGaps.roughFifthBVSubHalf σ A hσ hA
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hbound
  refine ⟨M, hM, Filter.eventually_atTop.mpr ⟨⌈N₀⌉₊, ?_⟩⟩
  intro N hN m Q hm hQ
  have hNC : N₀ ≤ (N : ℝ) := Nat.ceil_le.mp hN
  have hmR : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub : Finset.Icc 1 Q ⊆ Finset.Icc 1 ⌊(m : ℝ) ^ σ⌋₊ := by
    apply Finset.Icc_subset_Icc_right
    exact (Nat.le_floor_iff (by positivity)).mpr hQ
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => (OAI.LargePrimeGaps.endpointError m q).coe_nonneg)).trans
      (hN₀ m (hNC.trans hmR))

/-- Totient-weighted BV bound, with the cutoff as an explicit factor. -/
theorem weightedEndpointError_bv (σ A : ℝ) (hσ : σ < 1 / 2) (hA : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ m Q : ℕ,
      N ≤ m - 1 → (Q : ℝ) ≤ (m - 1 : ℕ) ^ σ →
        weightedEndpointError m Q ≤
          M * (Q : ℝ) * ((m - 1 : ℕ) : ℝ) * (Real.log ((m - 1 : ℕ) : ℝ)) ^ (-A) := by
  obtain ⟨M, hM, hbound⟩ := endpointError_sum_bv σ A hσ hA
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound] with N hN
  intro m Q hm hQ
  unfold weightedEndpointError
  have hpoint : ∀ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) *
      (OAI.LargePrimeGaps.endpointError (m - 1 : ℕ) q : ℝ) ≤
        (Q : ℝ) * (OAI.LargePrimeGaps.endpointError (m - 1 : ℕ) q : ℝ) := by
    intro q hq
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    have hφR : (q.totient : ℝ) ≤ Q := by
      exact_mod_cast (Nat.totient_le q).trans hqQ
    exact mul_le_mul_of_nonneg_right hφR (OAI.LargePrimeGaps.endpointError _ _).coe_nonneg
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (Q : ℝ) *
        (OAI.LargePrimeGaps.endpointError (m - 1 : ℕ) q : ℝ) := sum_le_sum hpoint
    _ = (Q : ℝ) * ∑ q ∈ Finset.Icc 1 Q,
        (OAI.LargePrimeGaps.endpointError (m - 1 : ℕ) q : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (Q : ℝ) * (M * ((m - 1 : ℕ) : ℝ) *
        (Real.log ((m - 1 : ℕ) : ℝ)) ^ (-A)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact hN (m - 1) Q hm hQ
    _ = _ := by ring

/-! ### Milestone 100: proper residue mass without class overcounting -/

/-- Summing proper-prime-power mass over coprime residue classes is bounded by the
uncut global mass. -/
theorem sum_coprime_residuePrefix_proper_le (N q : ℕ) (hq : 0 < q) :
    (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
      OAI.LargePrimeGaps.residuePrefix properPrimePowerWeight N q b) ≤
        ∑ k ∈ Finset.Ioc 0 N, properPrimePowerWeight k := by
  unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  simp only [Finset.sum_filter]
  have hcomm :
      (∑ b ∈ Finset.range q, if b.Coprime q then
        ∑ k ∈ Finset.Ioc 0 N, (if k % q = b then properPrimePowerWeight k else 0) else 0) =
      ∑ b ∈ Finset.range q, ∑ k ∈ Finset.Ioc 0 N,
        if b.Coprime q then (if k % q = b then properPrimePowerWeight k else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro b _hb
    by_cases hb : b.Coprime q <;> simp [hb]
  rw [hcomm, Finset.sum_comm]
  apply sum_le_sum
  intro k _hk
  rw [← Finset.sum_filter]
  by_cases hcop : (k % q).Coprime q
  · rw [Finset.sum_eq_single (k % q)]
    · simp [hcop]
    · intro b hb hne
      by_cases hkb : k % q = b
      · exact (hne hkb.symm).elim
      · simp [hkb]
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), hcop⟩
  · simp [hcop]
    exact properPrimePowerWeight_nonneg k

/-- The summed proper-power residue mass is at most `Q` times the global mass. -/
theorem properResidueMass_le (m Q : ℕ) :
    properResidueMass m Q ≤ (Q : ℝ) * (2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ)) := by
  unfold properResidueMass
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Ioc 0 (m - 1), properPrimePowerWeight k := by
      apply sum_le_sum
      intro q hq
      exact sum_coprime_residuePrefix_proper_le (m - 1) q (Finset.mem_Icc.mp hq).1
    _ = (Q : ℝ) * ∑ k ∈ Finset.Ioc 0 (m - 1), properPrimePowerWeight k := by simp
    _ ≤ _ := by
      have hglobal : (∑ k ∈ Finset.Ioc 0 (m - 1), properPrimePowerWeight k) ≤
          2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ) := by
        by_cases hzero : m - 1 = 0
        · simp [hzero]
        · have hN1 : 1 ≤ m - 1 := Nat.one_le_iff_ne_zero.mpr hzero
          have hset : Finset.Ioc 0 (m - 1) = Finset.Icc 1 (m - 1) := by
            ext k
            simp only [Finset.mem_Ioc, Finset.mem_Icc]
            omega
          rw [hset]
          exact sum_properPrimePowerWeight_le _ hN1
      exact mul_le_mul_of_nonneg_left hglobal (Nat.cast_nonneg Q)

/-! ### Milestone 101: BV-controlled coprime class-error energy -/

/-- The summed coprime class error is controlled by weighted BV and an explicit
proper-power correction. -/
theorem coprimeClassErrorEnergy_bv (σ A : ℝ) (hσ : σ < 1 / 2) (hA : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ m Q : ℕ,
      N ≤ m - 1 → (Q : ℝ) ≤ (m - 1 : ℕ) ^ σ →
        coprimeClassErrorEnergy m Q ≤
          M * (Q : ℝ) * ((m - 1 : ℕ) : ℝ) * (Real.log ((m - 1 : ℕ) : ℝ)) ^ (-A) +
            Q + (Q : ℝ) * (2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ)) := by
  obtain ⟨M, hM, hbound⟩ := weightedEndpointError_bv σ A hσ hA
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound] with N hN
  intro m Q hm hQ
  calc
    _ ≤ weightedEndpointError m Q + Q + properResidueMass m Q := coprimeClassErrorEnergy_le m Q
    _ ≤ (M * (Q : ℝ) * ((m - 1 : ℕ) : ℝ) * (Real.log ((m - 1 : ℕ) : ℝ)) ^ (-A)) +
        Q + (Q : ℝ) * (2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ)) := by
      exact add_le_add (add_le_add (hN m Q hm hQ) (le_refl _)) (properResidueMass_le m Q)

/-! ### Milestone 102: coprime/noncoprime prefix-class split -/

/-- Noncoprime class-error energy. -/
def noncoprimeClassErrorEnergy (m Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).filter (fun b => ¬Nat.Coprime b q),
    |GoldbachMajorArc.classError m q b|

/-- All class errors, with no coprimality restriction. -/
def fullClassErrorEnergy (m Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ Finset.range q, |GoldbachMajorArc.classError m q b|

/-- Full class energy is exactly coprime plus noncoprime energy. -/
theorem fullClassErrorEnergy_eq_coprime_add_noncoprime (m Q : ℕ) :
    fullClassErrorEnergy m Q = coprimeClassErrorEnergy m Q + noncoprimeClassErrorEnergy m Q := by
  unfold fullClassErrorEnergy coprimeClassErrorEnergy noncoprimeClassErrorEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _hq
  exact (Finset.sum_filter_add_sum_filter_not _ (fun b => Nat.Coprime b q) _).symm

/-- Noncoprime prime-weight residue mass is at most the noncoprime von Mangoldt mass. -/
theorem sum_noncoprime_residuePrefix_primeWeight_le (N q : ℕ) (hq : 0 < q) :
    (∑ b ∈ (Finset.range q).filter (fun b => ¬Nat.Coprime b q),
      OAI.LargePrimeGaps.residuePrefix GoldbachMajorArc.primeWeight N q b) ≤
        ∑ k ∈ (Finset.Ioc 0 N).filter (fun k => ¬Nat.Coprime k q),
          ArithmeticFunction.vonMangoldt k := by
  unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  simp only [Finset.sum_filter]
  have hcomm :
      (∑ b ∈ Finset.range q, if ¬b.Coprime q then
        ∑ k ∈ Finset.Ioc 0 N, (if k % q = b then GoldbachMajorArc.primeWeight k else 0) else 0) =
      ∑ b ∈ Finset.range q, ∑ k ∈ Finset.Ioc 0 N,
        if ¬b.Coprime q then (if k % q = b then GoldbachMajorArc.primeWeight k else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro b _hb
    by_cases hb : b.Coprime q <;> simp [hb]
  rw [hcomm, Finset.sum_comm]
  apply sum_le_sum
  intro k _hk
  rw [← Finset.sum_filter]
  by_cases hcop : (k % q).Coprime q
  · simp [hcop]
    split_ifs <;> positivity
  · have hprime : GoldbachMajorArc.primeWeight k ≤ ArithmeticFunction.vonMangoldt k := by
      unfold GoldbachMajorArc.primeWeight
      by_cases hk : k.Prime
      · simp [hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
      · simp [hk, ArithmeticFunction.vonMangoldt_nonneg]
    calc
      _ ≤ GoldbachMajorArc.primeWeight k := by
        rw [Finset.sum_eq_single (k % q)]
        · simp [hcop]
        · intro b hb hne
          by_cases hkb : k % q = b
          · exact (hne hkb.symm).elim
          · simp [hkb]
        · intro hnot
          exfalso
          apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), hcop⟩
      _ ≤ _ := by
        by_cases hkq : k.Coprime q
        · exfalso
          apply hcop
          have hqk := hkq.symm
          change Nat.gcd q k = 1 at hqk
          rw [Nat.gcd_rec] at hqk
          exact hqk
        · simpa [hkq] using hprime

/-- The noncoprime class error has only a logarithmic sparse-support cost. -/
theorem noncoprimeClassErrorEnergy_le (m Q : ℕ) (hQ : 0 < Q) :
    noncoprimeClassErrorEnergy m Q ≤
      (Q : ℝ) * ((Nat.log 2 (m - 1) : ℝ) * Real.log Q) := by
  unfold noncoprimeClassErrorEnergy
  have hpoint (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      (∑ b ∈ (Finset.range q).filter (fun b => ¬Nat.Coprime b q),
        |GoldbachMajorArc.classError m q b|) ≤
          (Nat.log 2 (m - 1) : ℝ) * Real.log Q := by
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    have hclass : ∀ b ∈ (Finset.range q).filter (fun b => ¬Nat.Coprime b q),
        |GoldbachMajorArc.classError m q b| =
          OAI.LargePrimeGaps.residuePrefix GoldbachMajorArc.primeWeight (m - 1) q b := by
      intro b hb
      have hbc : ¬b.Coprime q := (Finset.mem_filter.mp hb).2
      unfold GoldbachMajorArc.classError
      rw [if_neg hbc]
      rw [classMass_eq_residuePrefix]
      simp only [sub_zero]
      apply abs_of_nonneg
      unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
      apply Finset.sum_nonneg
      intro k _hk
      unfold GoldbachMajorArc.primeWeight
      split_ifs <;> positivity
    rw [Finset.sum_congr rfl hclass]
    calc
      _ ≤ ∑ k ∈ (Finset.Ioc 0 (m - 1)).filter (fun k => ¬Nat.Coprime k q),
          ArithmeticFunction.vonMangoldt k := sum_noncoprime_residuePrefix_primeWeight_le (m - 1) q hq0
      _ ≤ (Nat.log 2 (m - 1) : ℝ) * Real.log q :=
        OAI.LargePrimeGaps.vonMangoldt_noncoprime_sum_le (m - 1) hq0
      _ ≤ _ := by
        have hlogq : Real.log (q : ℝ) ≤ Real.log Q := by
          apply Real.log_le_log (by exact_mod_cast hq0)
          exact_mod_cast (Finset.mem_Icc.mp hq).2
        exact mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, (Nat.log 2 (m - 1) : ℝ) * Real.log Q := sum_le_sum hpoint
    _ = _ := by simp

/-! ### Milestone 103: maximal-prefix error from class energy -/

/-- Full class energy summed over every prefix of `N`. -/
def prefixClassEnergy (N Q : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (N + 2), fullClassErrorEnergy m Q

/-- Center discrepancy at one prefix is bounded by full class energy. -/
theorem center_prefix_norm_le_fullClassErrorEnergy (q a m : ℕ) (hq : 0 < q) :
    ‖∑ k ∈ Finset.range m,
        GoldbachMajorArc.centerErrorTerm ((a : ℝ) / q) (GoldbachMajorArc.unitMean q a) k‖ ≤
      fullClassErrorEnergy m q := by
  rw [GoldbachMajorArc.center_prefix_eq hq a m]
  calc
    _ ≤ ∑ b ∈ Finset.range q,
        ‖(GoldbachMajorArc.classError m q b : ℂ) *
          GoldbachMajorArc.phase ((b : ℝ) * ((a : ℝ) / q))‖ := norm_sum_le ..
    _ = ∑ b ∈ Finset.range q, |GoldbachMajorArc.classError m q b| := by
      apply Finset.sum_congr rfl
      intro b _hb
      rw [norm_mul, GoldbachMajorArc.phase, Complex.norm_exp_ofReal_mul_I, mul_one]
      simp only [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ fullClassErrorEnergy m q := by
      unfold fullClassErrorEnergy
      exact Finset.single_le_sum (s := Finset.Icc 1 q)
        (f := fun k => ∑ b ∈ Finset.range k, |GoldbachMajorArc.classError m k b|)
        (fun k _hk => by positivity) (Finset.mem_Icc.mpr ⟨hq, le_rfl⟩)

/-- Maximal-prefix error at a reduced center is bounded by summed full class energy. -/
theorem prefixError_le_prefixClassEnergy (N Q q a : ℕ) (hq : 0 < q) (hqQ : q ≤ Q) :
    GoldbachMajorArc.prefixError N ((a : ℝ) / q) (GoldbachMajorArc.unitMean q a) ≤
      prefixClassEnergy N Q := by
  unfold GoldbachMajorArc.prefixError prefixClassEnergy
  apply Finset.sup'_le
  intro m hm
  calc
    _ ≤ fullClassErrorEnergy m q := center_prefix_norm_le_fullClassErrorEnergy q a m hq
    _ ≤ fullClassErrorEnergy m Q := by
      unfold fullClassErrorEnergy
      apply sum_le_sum_of_subset_of_nonneg
      · exact Finset.Icc_subset_Icc_right hqQ
      · intro b _ _
        positivity
    _ ≤ _ := by
      exact Finset.single_le_sum (s := Finset.range (N + 2))
        (f := fun k => fullClassErrorEnergy k Q)
        (fun k _hk => by unfold fullClassErrorEnergy; positivity) hm

/-! ### Milestone 104: full class energy from BV and sparse noncoprime support -/

/-- Full class error is controlled by BV, proper powers, and sparse noncoprime support. -/
theorem fullClassErrorEnergy_bv (σ A : ℝ) (hσ : σ < 1 / 2) (hA : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ m Q : ℕ,
      N ≤ m - 1 → (Q : ℝ) ≤ (m - 1 : ℕ) ^ σ → 0 < Q →
        fullClassErrorEnergy m Q ≤
          (M * (Q : ℝ) * ((m - 1 : ℕ) : ℝ) * (Real.log ((m - 1 : ℕ) : ℝ)) ^ (-A) +
            Q + (Q : ℝ) * (2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ))) +
          (Q : ℝ) * ((Nat.log 2 (m - 1) : ℝ) * Real.log Q) := by
  obtain ⟨M, hM, hbound⟩ := coprimeClassErrorEnergy_bv σ A hσ hA
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound] with N hN
  intro m Q hm hQ hQ0
  rw [fullClassErrorEnergy_eq_coprime_add_noncoprime]
  exact add_le_add (hN m Q hm hQ) (noncoprimeClassErrorEnergy_le m Q hQ0)

/-! ### Milestone 105: small/large prefix split for BV -/

/-- Prefixes eligible for BV at a fixed threshold and power cutoff. -/
def largePrefixSet (N Q N₀ : ℕ) (σ : ℝ) : Finset ℕ :=
  (Finset.range (N + 2)).filter (fun m => N₀ ≤ m - 1 ∧ (Q : ℝ) ≤ (m - 1 : ℕ) ^ σ)

/-- Complementary small prefixes. -/
def smallPrefixSet (N Q N₀ : ℕ) (σ : ℝ) : Finset ℕ :=
  (Finset.range (N + 2)).filter (fun m => ¬(N₀ ≤ m - 1 ∧ (Q : ℝ) ≤ (m - 1 : ℕ) ^ σ))

/-- Full class energy summed over BV-eligible prefixes. -/
def largePrefixClassEnergy (N Q N₀ : ℕ) (σ : ℝ) : ℝ :=
  ∑ m ∈ largePrefixSet N Q N₀ σ, fullClassErrorEnergy m Q

/-- Full class energy summed over small prefixes. -/
def smallPrefixClassEnergy (N Q N₀ : ℕ) (σ : ℝ) : ℝ :=
  ∑ m ∈ smallPrefixSet N Q N₀ σ, fullClassErrorEnergy m Q

/-- Prefix class energy splits exactly into small and BV-eligible parts. -/
theorem prefixClassEnergy_eq_small_add_large (N Q N₀ : ℕ) (σ : ℝ) :
    prefixClassEnergy N Q = smallPrefixClassEnergy N Q N₀ σ + largePrefixClassEnergy N Q N₀ σ := by
  classical
  unfold prefixClassEnergy smallPrefixClassEnergy largePrefixClassEnergy smallPrefixSet largePrefixSet
  simpa only [add_comm] using (Finset.sum_filter_add_sum_filter_not (Finset.range (N + 2))
    (fun m => N₀ ≤ m - 1 ∧ (Q : ℝ) ≤ (m - 1 : ℕ) ^ σ)
    (fun m => fullClassErrorEnergy m Q)).symm

/-- BV controls every BV-eligible prefix, with the same explicit full-class bound. -/
theorem largePrefixClassEnergy_bv (σ A : ℝ) (hσ : σ < 1 / 2) (hA : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ Q N₀ : ℕ, 0 < Q → N ≤ N₀ →
      largePrefixClassEnergy N Q N₀ σ ≤
        ∑ m ∈ largePrefixSet N Q N₀ σ,
          ((M * (Q : ℝ) * ((m - 1 : ℕ) : ℝ) * (Real.log ((m - 1 : ℕ) : ℝ)) ^ (-A) +
              Q + (Q : ℝ) * (2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ))) +
            (Q : ℝ) * ((Nat.log 2 (m - 1) : ℝ) * Real.log Q)) := by
  obtain ⟨M, hM, hbound⟩ := fullClassErrorEnergy_bv σ A hσ hA
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound] with N hN
  intro Q N₀ hQ hNN₀
  unfold largePrefixClassEnergy
  apply sum_le_sum
  intro m hm
  obtain ⟨hmrange, hmN, hmQ⟩ := Finset.mem_filter.mp hm
  exact hN m Q (hNN₀.trans hmN) hmQ hQ

/-! ### Milestone 106: trivial full-class Chebyshev bound -/

/-- Prime-weight mass over all residue classes is bounded by Chebyshev's `ψ`. -/
theorem sum_residuePrefix_primeWeight_le_psi (N q : ℕ) (hq : 0 < q) :
    (∑ b ∈ Finset.range q, OAI.LargePrimeGaps.residuePrefix GoldbachMajorArc.primeWeight N q b) ≤
      Chebyshev.psi N := by
  unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ k ∈ Finset.Ioc 0 N, GoldbachMajorArc.primeWeight k := by
      apply sum_le_sum
      intro k _hk
      apply le_of_eq
      calc
        _ = (if k % q = k % q then GoldbachMajorArc.primeWeight k else 0) := by
          apply Finset.sum_eq_single (k % q)
          · intro b hb hne
            by_cases hkb : b = k % q
            · exact (hne hkb).elim
            · exact if_neg (Ne.symm hkb)
          · intro hnot
            exfalso
            apply hnot
            exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
        _ = _ := by simp
    _ ≤ ∑ k ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt k := by
      apply sum_le_sum
      intro k _hk
      unfold GoldbachMajorArc.primeWeight
      by_cases hk : k.Prime
      · simp [hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
      · simp [hk, ArithmeticFunction.vonMangoldt_nonneg]
    _ ≤ ∑ k ∈ Finset.Icc 0 N, ArithmeticFunction.vonMangoldt k := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le k, (Finset.mem_Ioc.mp hk).2⟩
      · intro k _ _
        exact ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by rw [Chebyshev.psi_eq_sum_Icc]; norm_num

/-- The class-mass sum is bounded by Chebyshev's `ψ`. -/
theorem sum_classMass_le_psi (m q : ℕ) (hq : 0 < q) :
    (∑ b ∈ Finset.range q, GoldbachMajorArc.classMass m q b) ≤ Chebyshev.psi (m - 1) := by
  calc
    _ = ∑ b ∈ Finset.range q,
        OAI.LargePrimeGaps.residuePrefix GoldbachMajorArc.primeWeight (m - 1) q b := by
      apply Finset.sum_congr rfl
      intro b _hb
      exact classMass_eq_residuePrefix m q b
    _ ≤ _ := by
      have hcast : Chebyshev.psi (m - 1 : ℕ) = Chebyshev.psi ((m : ℝ) - 1) := by
        cases m with
        | zero => norm_num [Chebyshev.psi]
        | succ m =>
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
      rw [← hcast]
      exact sum_residuePrefix_primeWeight_le_psi (m - 1) q hq

/-- The coprime mean contribution sums to `m`. -/
theorem sum_coprime_mean_eq (m q : ℕ) (hq : 0 < q) :
    (∑ b ∈ Finset.range q, if b.Coprime q then (m : ℝ) / (q.totient : ℝ) else 0) = m := by
  rw [← Finset.sum_filter]
  have hcard : ((Finset.range q).filter (fun b => Nat.Coprime b q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext b
    simp only [Finset.mem_filter, Nat.coprime_comm]
  rw [sum_const, nsmul_eq_mul, hcard]
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  field_simp [ne_of_gt hφ]

/-- Full class error at one modulus is at most `ψ(m-1)+m`. -/
theorem fullClassErrorEnergy_one_modulus_le (m q : ℕ) (hq : 0 < q) :
    (∑ b ∈ Finset.range q, |GoldbachMajorArc.classError m q b|) ≤
      Chebyshev.psi (m - 1) + m := by
  have hpoint : ∀ b ∈ Finset.range q, |GoldbachMajorArc.classError m q b| ≤
      GoldbachMajorArc.classMass m q b + if b.Coprime q then (m : ℝ) / (q.totient : ℝ) else 0 := by
    intro b _hb
    unfold GoldbachMajorArc.classError
    by_cases hb : b.Coprime q
    · rw [if_pos hb]
      have hmass0 : 0 ≤ GoldbachMajorArc.classMass m q b := by
        unfold GoldbachMajorArc.classMass
        apply Finset.sum_nonneg
        intro k _hk
        unfold GoldbachMajorArc.primeWeight
        split_ifs <;> positivity
      have hmean0 : 0 ≤ (m : ℝ) / (q.totient : ℝ) := by positivity
      calc
        _ ≤ |GoldbachMajorArc.classMass m q b| + |(m : ℝ) / (q.totient : ℝ)| := by
          simpa only [Real.norm_eq_abs] using
            (norm_sub_le (GoldbachMajorArc.classMass m q b) ((m : ℝ) / (q.totient : ℝ)))
        _ = _ := by rw [abs_of_nonneg hmass0, abs_of_nonneg hmean0]
    · rw [if_neg hb, sub_zero]
      have hmass0 : 0 ≤ GoldbachMajorArc.classMass m q b := by
        unfold GoldbachMajorArc.classMass
        apply Finset.sum_nonneg
        intro k _hk
        unfold GoldbachMajorArc.primeWeight
        split_ifs <;> positivity
      simpa using (abs_of_nonneg hmass0).le
  calc
    _ ≤ ∑ b ∈ Finset.range q,
        (GoldbachMajorArc.classMass m q b + if b.Coprime q then (m : ℝ) / (q.totient : ℝ) else 0) :=
      sum_le_sum hpoint
    _ = (∑ b ∈ Finset.range q, GoldbachMajorArc.classMass m q b) +
        ∑ b ∈ Finset.range q, if b.Coprime q then (m : ℝ) / (q.totient : ℝ) else 0 := by
      rw [Finset.sum_add_distrib]
    _ ≤ Chebyshev.psi (m - 1) + m := by
      have hmass : (∑ b ∈ Finset.range q, GoldbachMajorArc.classMass m q b) ≤
          Chebyshev.psi (m - 1) := sum_classMass_le_psi m q hq
      have hmean : (∑ b ∈ Finset.range q,
          if b.Coprime q then (m : ℝ) / (q.totient : ℝ) else 0) = m :=
        sum_coprime_mean_eq m q hq
      exact add_le_add hmass hmean.le

/-- Full class energy has the explicit trivial bound `Q*(ψ(m-1)+m)`. -/
theorem fullClassErrorEnergy_le_trivial (m Q : ℕ) :
    fullClassErrorEnergy m Q ≤ (Q : ℝ) * (Chebyshev.psi (m - 1) + m) := by
  unfold fullClassErrorEnergy
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, (Chebyshev.psi (m - 1) + m) := by
      apply sum_le_sum
      intro q hq
      exact fullClassErrorEnergy_one_modulus_le m q (Finset.mem_Icc.mp hq).1
    _ = _ := by
      simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel_left]
      have hQ : Q + 1 - 1 = Q := Nat.add_sub_cancel _ _
      rw [hQ]

/-! ### Milestone 107: explicit small-prefix logarithmic bound -/

/-- Trivial full-class bound in explicit logarithmic form. -/
theorem fullClassErrorEnergy_le_log (m Q : ℕ) :
    fullClassErrorEnergy m Q ≤
      (Q : ℝ) * ((Real.log 4 + 1) * (m : ℝ) +
        2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ)) := by
  by_cases hm : m = 0
  · subst m
    simp [fullClassErrorEnergy, GoldbachMajorArc.classError, GoldbachMajorArc.classMass]
  by_cases hm1 : m = 1
  · subst m
    calc
      _ ≤ (Q : ℝ) * (Chebyshev.psi 0 + 1) := by
        simpa using fullClassErrorEnergy_le_trivial 1 Q
      _ ≤ _ := by
        norm_num [Chebyshev.psi]
        have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
          simpa only [Real.log_exp] using
            (Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_three.le (by norm_num : (3 : ℝ) ≤ 4)))
        nlinarith
  have hm2 : 2 ≤ m := by omega
  have hN1 : 1 ≤ (m - 1 : ℕ) := by omega
  have hpsi := Chebyshev.psi_le (x := (m - 1 : ℕ)) (by exact_mod_cast hN1)
  have hpsi' : Chebyshev.psi ((m : ℝ) - 1) ≤ Real.log 4 * ((m - 1 : ℕ) : ℝ) +
      2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ) := by
    have hcast : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hcast]
    exact hpsi
  have hNm : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.sub_le m 1)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ (Q : ℝ) * (Chebyshev.psi (m - 1) + m) := fullClassErrorEnergy_le_trivial m Q
    _ ≤ (Q : ℝ) * ((Real.log 4 * ((m - 1 : ℕ) : ℝ) +
          2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ)) + m) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hpsi' (le_refl _)) (Nat.cast_nonneg Q)
    _ ≤ _ := by
      have hmain : Real.log 4 * ((m - 1 : ℕ) : ℝ) + (m : ℝ) ≤
          (Real.log 4 + 1) * (m : ℝ) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add hmain (le_refl (2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ))))
        (Nat.cast_nonneg Q)
      calc
        _ = (Q : ℝ) * ((Real.log 4 * ((m - 1 : ℕ) : ℝ) + (m : ℝ)) +
            2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ)) := by ring
        _ ≤ _ := hmul
        _ = _ := by ring

/-- The small-prefix class energy obeys the same explicit logarithmic bound. -/
theorem smallPrefixClassEnergy_le_log (N Q N₀ : ℕ) (σ : ℝ) :
    smallPrefixClassEnergy N Q N₀ σ ≤
      ∑ m ∈ smallPrefixSet N Q N₀ σ,
        (Q : ℝ) * ((Real.log 4 + 1) * (m : ℝ) +
          2 * Real.sqrt (m - 1 : ℕ) * Real.log (m - 1 : ℕ)) := by
  unfold smallPrefixClassEnergy
  apply sum_le_sum
  intro m _hm
  exact fullClassErrorEnergy_le_log m Q

/-! ### Milestone 108: uniform maximal-prefix interface -/

/-- A uniform full-class bound at every prefix gives the same maximal-prefix bound,
without summing over prefixes. -/
theorem prefixError_le_of_uniform_fullClassErrorEnergy (N Q q a : ℕ) (hq : 0 < q)
    (hqQ : q ≤ Q) {E : ℝ}
    (hE : ∀ m ∈ Finset.range (N + 2), fullClassErrorEnergy m Q ≤ E) :
    GoldbachMajorArc.prefixError N ((a : ℝ) / q) (GoldbachMajorArc.unitMean q a) ≤ E := by
  unfold GoldbachMajorArc.prefixError
  apply Finset.sup'_le
  intro m hm
  calc
    _ ≤ fullClassErrorEnergy m q := center_prefix_norm_le_fullClassErrorEnergy q a m hq
    _ ≤ fullClassErrorEnergy m Q := by
      unfold fullClassErrorEnergy
      apply sum_le_sum_of_subset_of_nonneg
      · exact Finset.Icc_subset_Icc_right hqQ
      · intro b _ _
        positivity
    _ ≤ E := hE m hm

/-! ### Milestone 109: exact dilated atom errors on the skirt -/

/-- Signed error of one dilated atom, including both the long endpoint and the short
truncation occurring in `dilatedPrimeModel`. -/
def dilatedAtomError (n q h a : ℕ) (β : ℝ) : ℂ :=
  (primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
      dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β)) -
    (primeSum (cutoffU n) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
      dilatedLocalMean q a h * GoldbachMajorArc.kernel (cutoffU n) ((a : ℝ) * β))

/-- The prime-indicator part minus its model is exactly the weighted sum of the signed
atom errors. -/
theorem dilatedPrimePart_sub_model_eq_sum_atomError (n q h : ℕ) (β : ℝ) :
    dilatedPrimePart n ((h : ℝ) / (q : ℝ) + β) - dilatedPrimeModel n q h β =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedAtomError n q h a β := by
  unfold dilatedPrimePart dilatedPrimeModel dilatedAtomError
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  ring

/-- The complete linear error is the signed atom-error sum plus the proper-prime-power
part. -/
theorem actual_sub_dilatedPrimeModel_eq_atomErrors_add_power (n q h : ℕ) (β : ℝ)
    (hUa : ∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a) :
    plainPolynomial n (tauCoeff n) ((h : ℝ) / (q : ℝ) + β) - dilatedPrimeModel n q h β =
      (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedAtomError n q h a β) +
        dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β) := by
  rw [plainPolynomial_tauCoeff_eq_primePart_add_power n _ hUa]
  rw [show dilatedPrimePart n ((h : ℝ) / (q : ℝ) + β) +
      dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β) - dilatedPrimeModel n q h β =
    (dilatedPrimePart n ((h : ℝ) / (q : ℝ) + β) - dilatedPrimeModel n q h β) +
      dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β) by ring]
  rw [dilatedPrimePart_sub_model_eq_sum_atomError]

/-- The signed prime-part error is bounded by the weighted atomwise norms. -/
theorem dilatedPrimePart_sub_model_norm_le (n q h : ℕ) (β : ℝ) :
    ‖dilatedPrimePart n ((h : ℝ) / (q : ℝ) + β) - dilatedPrimeModel n q h β‖ ≤
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ * ‖dilatedAtomError n q h a β‖ := by
  rw [dilatedPrimePart_sub_model_eq_sum_atomError]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro a _ha
  exact le_of_eq (norm_mul _ _)

/-- Cauchy–Schwarz for a finite sum of complex terms, with the sharp cardinality factor. -/
theorem norm_sum_sq_le_card_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
  calc
    _ ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2
    _ ≤ _ := by simpa [nsmul_eq_mul] using hcs

/-- Squared norm of the signed atom sum, with one Cauchy–Schwarz cardinality factor. -/
theorem dilated_atomError_sum_norm_sq_le (n q h : ℕ) (β : ℝ) :
    ‖∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedAtomError n q h a β‖ ^ 2 ≤
      ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) *
        ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2 * ‖dilatedAtomError n q h a β‖ ^ 2 := by
  simpa only [norm_mul, norm_pow, mul_pow] using
    norm_sum_sq_le_card_mul_sum (Finset.Icc (cutoffU n + 1) (lowCut n))
      (fun a => (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedAtomError n q h a β)

/-- Pointwise linear-error energy is bounded by the weighted atom energies and the separate
proper-prime-power energy. -/
theorem actual_sub_dilatedPrimeModel_norm_sq_le (n q h : ℕ) (β : ℝ)
    (hUa : ∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a) :
    ‖plainPolynomial n (tauCoeff n) ((h : ℝ) / (q : ℝ) + β) - dilatedPrimeModel n q h β‖ ^ 2 ≤
      2 * (((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) *
        ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2 * ‖dilatedAtomError n q h a β‖ ^ 2) +
        2 * ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
  rw [actual_sub_dilatedPrimeModel_eq_atomErrors_add_power n q h β hUa]
  have hnorm := norm_add_le
    (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedAtomError n q h a β)
    (dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hatom := dilated_atomError_sum_norm_sq_le n q h β
  nlinarith [sq_nonneg (‖∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedAtomError n q h a β‖ -
    ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖)]

/-! ### Milestone 110: the dilated Gallagher window scale -/

/-- Natural short-window length adapted to dilation by `a` on an arc of denominator `q`.
Up to the harmless factor `12`, this is the reciprocal of the effective radius
`a * cutoffH/(q*n)`. -/
def dilatedShortWindow (n q a : ℕ) : ℕ :=
  ⌊((q : ℝ) * (n : ℝ)) /
    (12 * (a : ℝ) * (cutoffH n : ℝ))⌋₊

/-- The dilated short window satisfies the low-frequency width condition for the effective
radius `a*ρ`. -/
theorem dilatedShortWindow_width (n q a : ℕ) (hn : 0 < n) (hq : 0 < q) (ha : 0 < a)
    (hH : 0 < cutoffH n) :
    6 * (dilatedShortWindow n q a : ℝ) *
      ((a : ℝ) * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) ≤ 1 := by
  have hfloor : (dilatedShortWindow n q a : ℝ) ≤
      ((q : ℝ) * (n : ℝ)) / (12 * (a : ℝ) * (cutoffH n : ℝ)) :=
    Nat.floor_le (by positivity)
  calc
    _ ≤ 6 * (((q : ℝ) * (n : ℝ)) / (12 * (a : ℝ) * (cutoffH n : ℝ))) *
        ((a : ℝ) * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
      gcongr
    _ = 1 / 2 := by
      field_simp [ne_of_gt hn, ne_of_gt hq, ne_of_gt ha, ne_of_gt hH] <;> norm_num
    _ ≤ 1 := by norm_num

/-! ### Milestone 111: Fourier adapters for dilated atom errors -/

/-- The two geometric-kernel implementations are definitionally equal after expanding them. -/
theorem goldbachGRHKernel_eq_majorArc (N : ℕ) (β : ℝ) :
    GoldbachGRHKernel.kernel N β = GoldbachMajorArc.kernel N β := by
  unfold GoldbachGRHKernel.kernel GoldbachWindow.poly GoldbachMajorArc.kernel
  simp only [one_mul]
  rfl

/-- The prime polynomial used by the short-window library is the root major-arc prime sum. -/
theorem goldbachFourthMoment_primeSum_eq_majorArc (N : ℕ) (θ : ℝ) :
    GoldbachFourthMoment.primeSum N θ = GoldbachMajorArc.primeSum N θ := by
  unfold GoldbachFourthMoment.primeSum GoldbachFourthMoment.primeWeight
    GoldbachMajorArc.primeSum GoldbachMajorArc.primeWeight
  apply Finset.sum_congr rfl
  intro k _hk
  by_cases hk : k.Prime <;>
    simp [hk, GoldbachFourthMoment.phase, GoldbachMajorArc.phase]

/-- The short-window additive model agrees with the root major-arc unit mean. -/
theorem goldbachGRHWindow_additiveModel_eq_majorArc (q a : ℕ) [NeZero q] :
    GoldbachGRHWindow.additiveModel q (a : ZMod q) = GoldbachMajorArc.unitMean q a := by
  rw [GoldbachGRHWindow.additiveModel_eq_reduced_sum]
  unfold GoldbachMajorArc.unitMean GoldbachMajorArc.phase
  congr 1
  apply Finset.sum_congr rfl
  intro r _hr
  congr 2
  ring

/-- An endpoint error at a dilated reduced center is exactly the library's Fourier error
polynomial evaluated at the dilated archimedean offset. -/
theorem dilated_endpoint_error_eq_errorPoly (N q a h : ℕ) (ha : 0 < a) (hq : 0 < q) (β : ℝ) :
    let r := dilatedModulus q a
    let b := dilatedNumerator q a h
    letI : NeZero r := ⟨(dilatedModulus_pos_dvd hq a).1.ne'⟩
    GoldbachWindow.poly (N + 1) (GoldbachGRHAnalytic.errorCoeff (b : ZMod r)) ((a : ℝ) * β) =
      primeSum N ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
        dilatedLocalMean q a h * GoldbachMajorArc.kernel N ((a : ℝ) * β) := by
  dsimp only
  letI : NeZero (dilatedModulus q a) := ⟨(dilatedModulus_pos_dvd hq a).1.ne'⟩
  rw [GoldbachGRHAnalytic.shifted_error_eq, goldbachFourthMoment_primeSum_eq_majorArc,
    goldbachGRHWindow_additiveModel_eq_majorArc, goldbachGRHKernel_eq_majorArc]
  unfold dilatedLocalMean
  rw [dilated_center q a h ha hq β, primeSum_eq_goldbachMajorArc]

/-- A complete atom error, including its short truncation, is the difference of the two
corresponding Fourier error polynomials. -/
theorem dilatedAtomError_eq_errorPoly_sub (n q h a : ℕ) (ha : 0 < a) (hq : 0 < q) (β : ℝ) :
    let r := dilatedModulus q a
    let b := dilatedNumerator q a h
    letI : NeZero r := ⟨(dilatedModulus_pos_dvd hq a).1.ne'⟩
    dilatedAtomError n q h a β =
      GoldbachWindow.poly (n / a + 1) (GoldbachGRHAnalytic.errorCoeff (b : ZMod r)) ((a : ℝ) * β) -
        GoldbachWindow.poly (cutoffU n + 1) (GoldbachGRHAnalytic.errorCoeff (b : ZMod r))
          ((a : ℝ) * β) := by
  dsimp only
  unfold dilatedAtomError
  rw [dilated_endpoint_error_eq_errorPoly (n / a) q a h ha hq β,
    dilated_endpoint_error_eq_errorPoly (cutoffU n) q a h ha hq β]

/-! ### Milestone 112: atom energy transported to reduced denominators -/

/-- A common enlarged effective radius for all denominators at a fixed atom. -/
def dilatedCommonRadius (n a : ℕ) : ℝ :=
  (a : ℝ) * (cutoffH n : ℝ) / (n : ℝ)

/-- Every effective arc radius is dominated by the common radius at that atom. -/
theorem dilated_effective_radius_le_common (n q a : ℕ) (hn : 0 < n) (hq : 0 < q)
    (ha : 0 < a) :
    (a : ℝ) * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) ≤ dilatedCommonRadius n a := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold dilatedCommonRadius
  calc
    _ = ((a : ℝ) * (cutoffH n : ℝ)) / ((q : ℝ) * (n : ℝ)) := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) hnR
      nlinarith [mul_nonneg hqR.le hnR.le]

/-- Energy of one long dilated atom on its full symmetric arc, scaled by the dilation
factor, is bounded by the complete reduced-denominator error at the common enlarged radius. -/
theorem integral_dilated_long_atom_error_le_denominatorError
    (n q h a : ℕ) (hn : 0 < n) (hq : 0 < q) (ha : 0 < a) :
    (a : ℝ) * (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
      ‖primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
        dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β)‖ ^ 2) ≤
      BeaumontSmallModuliPolylog.denominatorError (dilatedModulus q a) (n / a)
        (dilatedCommonRadius n a) := by
  let r := dilatedModulus q a
  let b := dilatedNumerator q a h
  let ρ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))
  let δ := dilatedCommonRadius n a
  letI : NeZero r := ⟨(dilatedModulus_pos_dvd hq a).1.ne'⟩
  let f : ℝ → ℝ := fun y =>
    ‖GoldbachWindow.poly (n / a + 1) (GoldbachGRHAnalytic.errorCoeff (b : ZMod r)) y‖ ^ 2
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρδ : (a : ℝ) * ρ ≤ δ := by
    simpa only [ρ, δ] using dilated_effective_radius_le_common n q a hn hq ha
  have hf : Continuous f := by
    unfold f GoldbachWindow.poly GoldbachFourthMoment.phase
    fun_prop
  have hlong :
      (∫ β in (-ρ)..ρ,
        ‖primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
          dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β)‖ ^ 2) =
        ∫ β in (-ρ)..ρ, f ((a : ℝ) * β) := by
    apply intervalIntegral.integral_congr
    intro β _hβ
    dsimp [f, b, r]
    rw [dilated_endpoint_error_eq_errorPoly (n / a) q a h ha hq β]
  calc
    _ = (a : ℝ) • ∫ β in (-ρ)..ρ, f ((a : ℝ) * β) := by rw [smul_eq_mul, hlong]
    _ = ∫ y in (a : ℝ) * (-ρ)..(a : ℝ) * ρ, f y :=
      intervalIntegral.smul_integral_comp_mul_left f (a : ℝ)
    _ = ∫ y in (-((a : ℝ) * ρ))..((a : ℝ) * ρ), f y := by ring_nf
    _ ≤ ∫ y in (-δ)..δ, f y := by
      exact intervalIntegral.integral_mono_interval (neg_le_neg hρδ)
        (by have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg a; nlinarith) hρδ
        (Filter.Eventually.of_forall fun _ => by positivity) (hf.intervalIntegrable _ _)
    _ ≤ _ := by
      unfold BeaumontSmallModuliPolylog.denominatorError
      rw [dif_neg (NeZero.ne r)]
      change (∫ y in (-δ)..δ, f y) ≤
        ∑ c : ZMod r, ∫ y in (-δ)..δ,
          ‖GoldbachWindow.poly (n / a + 1) (GoldbachGRHAnalytic.errorCoeff c) y‖ ^ 2
      dsimp only [f]
      refine Finset.single_le_sum (s := (Finset.univ : Finset (ZMod r)))
        (f := fun c : ZMod r => ∫ y in (-δ)..δ,
          ‖GoldbachWindow.poly (n / a + 1) (GoldbachGRHAnalytic.errorCoeff c) y‖ ^ 2)
        ?_ (Finset.mem_univ (b : ZMod r))
      intro c _hc
      exact intervalIntegral.integral_nonneg (by
        have hδ : 0 ≤ δ := by dsimp [δ, dilatedCommonRadius]; positivity
        linarith) (fun _ _ => by positivity)

/-- Nonnegativity of the complete local denominator error. -/
theorem denominatorError_nonneg (q N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ BeaumontSmallModuliPolylog.denominatorError q N δ := by
  unfold BeaumontSmallModuliPolylog.denominatorError
  split
  · exact le_rfl
  · apply Finset.sum_nonneg
    intro c _hc
    exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)

/-- One reduced denominator is dominated by the total error through any larger cutoff. -/
theorem denominatorError_le_totalError {q N R : ℕ} {δ : ℝ}
    (hq : 0 < q) (hqR : q ≤ R) (hδ : 0 ≤ δ) :
    BeaumontSmallModuliPolylog.denominatorError q N δ ≤
      BeaumontSmallModuliPolylog.totalError N R δ := by
  unfold BeaumontSmallModuliPolylog.totalError
  refine Finset.single_le_sum (s := Finset.Icc 1 R)
    (f := fun k => BeaumontSmallModuliPolylog.denominatorError k N δ) ?_
    (Finset.mem_Icc.mpr ⟨hq, hqR⟩)
  intro k _hk
  exact denominatorError_nonneg k N hδ

/-- Full small-modulus arc energy of one long atom, before dilation by `a`. -/
def dilatedLongAtomArcEnergy (n R a : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 R, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
    ∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
      ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
      ‖primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
        dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β)‖ ^ 2

/-- Aggregated atom transport.  The factor `R²` is a crude bound on the number of original
centers and absorbs any collisions after reduction. -/
theorem dilatedLongAtomArcEnergy_le_totalError (n R a : ℕ) (hn : 0 < n) (ha : 0 < a) :
    (a : ℝ) * dilatedLongAtomArcEnergy n R a ≤
      (R : ℝ) ^ 2 * BeaumontSmallModuliPolylog.totalError (n / a) R
        (dilatedCommonRadius n a) := by
  let T := BeaumontSmallModuliPolylog.totalError (n / a) R (dilatedCommonRadius n a)
  have hδ : 0 ≤ dilatedCommonRadius n a := by
    unfold dilatedCommonRadius
    positivity
  have hT : 0 ≤ T := by
    unfold T BeaumontSmallModuliPolylog.totalError
    apply Finset.sum_nonneg
    intro q _hq
    exact denominatorError_nonneg q (n / a) hδ
  have hsingle (q : ℕ) (hq : q ∈ Finset.Icc 1 R)
      (h : ℕ) (_hh : h ∈ (Finset.range q).filter (fun h => h.Coprime q)) :
      (a : ℝ) * (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
          ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
          dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β)‖ ^ 2) ≤ T := by
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    have hr := dilatedModulus_pos_dvd hq0 a
    have hrR : dilatedModulus q a ≤ R :=
      (Nat.le_of_dvd hq0 hr.2).trans (Finset.mem_Icc.mp hq).2
    exact (integral_dilated_long_atom_error_le_denominatorError n q h a hn hq0 ha).trans
      (denominatorError_le_totalError hr.1 hrR hδ)
  calc
    _ = ∑ q ∈ Finset.Icc 1 R, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
        (a : ℝ) * (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
          ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
          dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β)‖ ^ 2) := by
      simp only [dilatedLongAtomArcEnergy, Finset.mul_sum]
    _ ≤ ∑ q ∈ Finset.Icc 1 R, ∑ _h ∈ (Finset.range q).filter (fun h => h.Coprime q), T := by
      exact Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h hh => hsingle q hq h hh
    _ = ∑ q ∈ Finset.Icc 1 R,
        (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) * T := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _q ∈ Finset.Icc 1 R, (R : ℝ) * T := by
      apply Finset.sum_le_sum
      intro q hq
      have hcard : ((Finset.range q).filter (fun h => h.Coprime q)).card ≤ q := by
        simpa using Finset.card_filter_le (Finset.range q) (fun h => h.Coprime q)
      have hcardReal : (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast hcard
      have hqR : (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
      exact mul_le_mul_of_nonneg_right (hcardReal.trans hqR) hT
    _ = _ := by
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      rw [show R + 1 - 1 = R by omega]
      dsimp [T]
      ring

/-! ### Milestone 114: arbitrary logarithmic saving in the Beaumont estimate -/

/-- General-exponent form of the Beaumont endpoint/bulk/diagonal numerical budget. -/
theorem energy_charge_pow (B A : ℕ) (N H Q L D E : ℝ)
    (hN : 0 ≤ N) (hH : 0 < H) (hQ : 0 ≤ Q) (hL : 0 < L)
    (hsmall : 480 * Q ^ 3 * H * L ^ (B + 2) ≤ N)
    (hbulk : 96 * D * Q ^ 3 * L ^ (B + 1) ≤ L ^ A)
    (hdiagonal : 36 * Q ^ 2 * L ^ (B + 2) ≤ H ^ 2)
    (hE : H ^ 2 / 4 * E ≤
      40 * Q ^ 3 * H ^ 3 * L ^ 2 + 8 * D * Q ^ 3 * N * H ^ 2 * L / L ^ A +
        3 * Q ^ 2 * N * L ^ 2) :
    E ≤ N / L ^ B := by
  have hfirst : (12 * L ^ B) * (40 * Q ^ 3 * H ^ 3 * L ^ 2) ≤ N * H ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hsmall (sq_nonneg H)
    convert hm using 1 <;> ring
  have hsecond : (12 * L ^ B) * (8 * D * Q ^ 3 * N * H ^ 2 * L / L ^ A) ≤ N * H ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hbulk (by positivity : 0 ≤ N * H ^ 2)
    have he : (12 * L ^ B) * (8 * D * Q ^ 3 * N * H ^ 2 * L / L ^ A) =
        (96 * D * Q ^ 3 * L ^ (B + 1) * (N * H ^ 2)) / L ^ A := by ring
    rw [he]
    apply (div_le_iff₀ (by positivity : 0 < L ^ A)).2
    convert hm using 1 <;> ring
  have hthird : (12 * L ^ B) * (3 * Q ^ 2 * N * L ^ 2) ≤ N * H ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hdiagonal hN
    convert hm using 1 <;> ring
  have hmul := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 12 * L ^ B)
  have hlast : (H ^ 2 / 4 * E) * (12 * L ^ B) ≤ 3 * (N * H ^ 2) := by
    nlinarith only [hmul, hfirst, hsecond, hthird]
  apply (le_div_iff₀ (by positivity : 0 < L ^ B)).2
  apply le_of_mul_le_mul_left (a := 3 * H ^ 2) ?_ (by positivity : 0 < 3 * H ^ 2)
  nlinarith only [hlast]

/-- Beaumont's local Fourier estimate with any fixed logarithmic saving. -/
theorem totalError_small_pow (J A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n Q h : ℕ, ∀ δ : ℝ,
      2 ≤ n → 0 < h → h ≤ n → Q ≤ n → T ≤ 2 * h →
      (n : ℝ) ≤ (2 * (h : ℝ)) ^ 3 →
      (Q : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ) ≤ (h : ℝ) →
      (Q : ℝ) ≤ (Real.log (2 * (h : ℝ))) ^ J →
      0 ≤ δ → 6 * (h : ℝ) * δ ≤ 1 → 16 ≤ Real.log (n : ℝ) →
      480 * (Q : ℝ) ^ 3 * (h : ℝ) * (Real.log (n : ℝ)) ^ (B + 2) ≤ (n : ℝ) →
      96 * (C * 3 ^ A) * (Q : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ (B + 1) ≤
        (Real.log (n : ℝ)) ^ A →
      36 * (Q : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (B + 2) ≤ (h : ℝ) ^ 2 →
      BeaumontSmallModuliPolylog.totalError n Q δ ≤
        (n : ℝ) / (Real.log (n : ℝ)) ^ B := by
  obtain ⟨C, hC, T, hT⟩ := BeaumontSmallModuliPolylog.totalError_bound J A
  refine ⟨C, hC, T, ?_⟩
  intro n Q h δ hn hh hhn hQn hTh hcube hscale hQ hd hw hlog hsmall hbulk hdiag
  let L := Real.log (n : ℝ)
  have hL : 16 ≤ L := hlog
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
  have hn2 : ((n + 1 + h : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (by omega : n + 1 + h ≤ 3 * n)
  have hlogplus : L + 1 ≤ 2 * L := by linarith
  have hlogfive0 : 0 ≤ Real.log (5 * (n : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 5 * n))
  have hlogfive : Real.log (5 * (n : ℝ)) + 1 ≤ 4 * L := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    have hf := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    dsimp [L] at *
    linarith
  apply energy_charge_pow B A (n : ℝ) (h : ℝ) (Q : ℝ) L (C * 3 ^ A)
    (BeaumontSmallModuliPolylog.totalError n Q δ) hn0.le hh0 (by positivity) hL0
    hsmall hbulk hdiag
  apply (hT n Q h δ hn hh hhn hQn hTh hcube hscale hQ hd hw).trans
  calc
    _ ≤ (Q : ℝ) ^ 2 * ((h : ℝ) * (2 * L)) *
          (4 * (Q : ℝ) * (h : ℝ) ^ 2 * (4 * L) +
            2 * (2 * (n : ℝ)) * (C * (Q : ℝ) * (h : ℝ) * 3 ^ A / L ^ A) +
            (Q : ℝ) * 2 * (h : ℝ) ^ 2 * (2 * L)) +
          (Q : ℝ) ^ 2 * (3 * (n : ℝ)) * L ^ 2 := by
      change _ ≤ _
      gcongr
    _ = _ := by ring

/-! ### Milestone 115: the atomwise Beaumont scale inequality -/

/-- Real-variable core of the atomwise Beaumont scale check.  The polynomial gain is
`n^(1/12)` after using `a ≤ n^(1/4)`. -/
theorem beaumont_atom_scale_key {n a H Q N h L : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hH : 0 < H) (hQ : 0 ≤ Q) (hN : 0 ≤ N) (hL : 1 ≤ L)
    (hQle : Q ≤ 2 * L) (hHle : H ≤ 4096 * n ^ (1 / 3 : ℝ) * L ^ 2)
    (hale : a ≤ n ^ (1 / 4 : ℝ)) (hNle : N ≤ n / a)
    (hh : n / (24 * a * H) ≤ h)
    (hasm : 393216 * L ^ 4 ≤ n ^ (1 / 12 : ℝ)) :
    Q ^ 2 * N ^ (4 / 9 : ℝ) ≤ h := by
  have hQ2 : Q ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hQ hQle 2
  have hNp : N ^ (4 / 9 : ℝ) ≤ (n / a) ^ (4 / 9 : ℝ) :=
    Real.rpow_le_rpow hN hNle (by norm_num)
  have hfirst : Q ^ 2 * N ^ (4 / 9 : ℝ) ≤ 4 * L ^ 2 * (n / a) ^ (4 / 9 : ℝ) := by
    calc
      _ ≤ (2 * L) ^ 2 * (n / a) ^ (4 / 9 : ℝ) :=
        mul_le_mul hQ2 hNp (by positivity) (by positivity)
      _ = _ := by ring
  let Hcap := 4096 * n ^ (1 / 3 : ℝ) * L ^ 2
  have hHcap : 0 < Hcap := by dsimp [Hcap]; positivity
  have hn2 : n / n ^ (1 / 3 : ℝ) = n ^ (2 / 3 : ℝ) := by
    have h := (Real.rpow_sub hn (1 : ℝ) (1 / 3 : ℝ)).symm
    norm_num at h
    simpa only [Real.rpow_one] using h
  have hcap : n / (24 * a * Hcap) = n ^ (2 / 3 : ℝ) / (98304 * a * L ^ 2) := by
    calc
      _ = (n / n ^ (1 / 3 : ℝ)) / (98304 * a * L ^ 2) := by
        dsimp [Hcap]
        field_simp [ne_of_gt hn, ne_of_gt ha, ne_of_gt hHcap, ne_of_gt (show 0 < L by linarith)]
        <;> ring
      _ = _ := by rw [hn2]
  have haPow : a ^ (5 / 9 : ℝ) ≤ n ^ (5 / 36 : ℝ) := by
    calc
      _ ≤ (n ^ (1 / 4 : ℝ)) ^ (5 / 9 : ℝ) :=
        Real.rpow_le_rpow ha.le hale (by norm_num)
      _ = _ := by
        rw [← Real.rpow_mul hn.le]
        norm_num
  have hkey : 393216 * L ^ 4 * n ^ (4 / 9 : ℝ) * a ^ (5 / 9 : ℝ) ≤
      n ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ 393216 * L ^ 4 * n ^ (4 / 9 : ℝ) * n ^ (5 / 36 : ℝ) := by gcongr
      _ = (393216 * L ^ 4) * n ^ (7 / 12 : ℝ) := by
        rw [show (7 / 12 : ℝ) = 4 / 9 + 5 / 36 by norm_num, Real.rpow_add hn]
        ring
      _ ≤ n ^ (1 / 12 : ℝ) * n ^ (7 / 12 : ℝ) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hn]
        norm_num
  have hmid : 4 * L ^ 2 * (n / a) ^ (4 / 9 : ℝ) ≤ n / (24 * a * Hcap) := by
    rw [hcap, Real.div_rpow hn.le ha.le]
    rw [show 4 * L ^ 2 * (n ^ (4 / 9 : ℝ) / a ^ (4 / 9 : ℝ)) =
      (4 * L ^ 2 * n ^ (4 / 9 : ℝ)) / a ^ (4 / 9 : ℝ) by ring]
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos ha (4 / 9 : ℝ)) (by positivity)).2
    have hm := mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg ha.le (4 / 9 : ℝ))
    have ha_id : a ^ (5 / 9 : ℝ) * a ^ (4 / 9 : ℝ) = a := by
      rw [← Real.rpow_add ha]
      norm_num
    have hm' : 393216 * L ^ 4 * n ^ (4 / 9 : ℝ) * a ≤
        n ^ (2 / 3 : ℝ) * a ^ (4 / 9 : ℝ) := by
      calc
        _ = 393216 * L ^ 4 * n ^ (4 / 9 : ℝ) *
            (a ^ (5 / 9 : ℝ) * a ^ (4 / 9 : ℝ)) := by rw [ha_id]
        _ = 393216 * L ^ 4 * n ^ (4 / 9 : ℝ) * a ^ (5 / 9 : ℝ) *
            a ^ (4 / 9 : ℝ) := by ring
        _ ≤ _ := hm
    convert hm' using 1 <;> ring
  have hcap_le : n / (24 * a * Hcap) ≤ n / (24 * a * H) := by
    apply div_le_div_of_nonneg_left hn.le (by positivity)
    exact mul_le_mul_of_nonneg_left hHle (by positivity)
  exact hfirst.trans (hmid.trans (hcap_le.trans hh))

/-- Explicit logarithmic envelope for the wide-arc height. -/
theorem cutoffH_le_power_log (n : ℕ) (hn : 2 ≤ n) :
    (cutoffH n : ℝ) ≤ 4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2 := by
  have hcut := GoldbachMajorArc.Polylog.cutoff_le_log 1 hn
  simp only [GoldbachMajorArc.Polylog.cutoff, pow_one] at hcut
  have hlogSq : (logSq n : ℝ) ≤ 16 * (Real.log n) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (Nat.log 2 (n + 2))) hcut 2
    unfold logSq
    rw [Nat.cast_pow]
    calc
      _ ≤ (4 * Real.log n) ^ 2 := hsq
      _ = _ := by ring
  have hB : (cutoffB n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  unfold cutoffH
  push_cast
  calc
    _ ≤ 256 * (n : ℝ) ^ (1 / 3 : ℝ) * (16 * (Real.log n) ^ 2) := by
      gcongr
      simpa only [logSq, Nat.cast_pow] using hlogSq
    _ = _ := by ring

/-- Lower half-floor bound for the dilated short window, whenever its real scale is at
least one. -/
theorem dilatedShortWindow_lower (n a : ℕ)
    (hx : 1 ≤ (n : ℝ) / (12 * (a : ℝ) * (cutoffH n : ℝ))) :
    (n : ℝ) / (24 * (a : ℝ) * (cutoffH n : ℝ)) ≤ (dilatedShortWindow n 1 a : ℝ) := by
  have h := DyadicMixedB4Scale.floor_half_le hx
  unfold dilatedShortWindow
  simp only [Nat.cast_one, one_mul]
  change (n : ℝ) / (24 * (a : ℝ) * (cutoffH n : ℝ)) ≤
    (⌊(n : ℝ) / (12 * (a : ℝ) * (cutoffH n : ℝ))⌋₊ : ℝ)
  calc
    _ = ((n : ℝ) / (12 * (a : ℝ) * (cutoffH n : ℝ))) / 2 := by ring
    _ ≤ _ := h

/-- Safe lower bound for the natural atom endpoint `n/a`, using real division only in the
explicit estimate. -/
theorem atomEndpoint_lower {n a : ℕ} (ha : 0 < a) (hN : 1 ≤ n / a) :
    (n : ℝ) / (2 * (a : ℝ)) ≤ ((n / a : ℕ) : ℝ) := by
  have hx : 1 ≤ (n : ℝ) / (a : ℝ) := by
    have hNc : (1 : ℝ) ≤ ((n / a : ℕ) : ℝ) := by exact_mod_cast hN
    exact hNc.trans Nat.cast_div_le
  calc
    _ = ((n : ℝ) / (a : ℝ)) / 2 := by ring
    _ ≤ (⌊(n : ℝ) / (a : ℝ)⌋₊ : ℝ) := DyadicMixedB4Scale.floor_half_le hx
    _ = _ := by rw [Nat.floor_div_eq_div]

/-- The Beaumont short-progression scale condition holds eventually at every atom in the
balanced low band. -/
theorem eventually_beaumont_atom_scale :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (longModulusCutoff n : ℝ) ^ 2 * ((n / a : ℕ) : ℝ) ^ (4 / 9 : ℝ) ≤
        (dilatedShortWindow n 1 a : ℝ) := by
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    simpa only [Real.log_exp] using
      (Real.log_le_log (Real.exp_pos 1)
        (le_trans Real.exp_one_lt_three.le (by norm_num : (3 : ℝ) ≤ 4)))
  filter_upwards [
    GoldbachGRHBudget.eventually_log_pow_le 4 (1 / 12 : ℝ) (1 / 393216 : ℝ)
      (by norm_num) (by norm_num),
    GoldbachGRHBudget.eventually_log_pow_le 2 (5 / 12 : ℝ) (1 / 49152 : ℝ)
      (by norm_num) (by norm_num),
    Filter.eventually_ge_atTop 16, eventually_n_div_lowCut_ge 1] with n hp hpden hn hNmin
  intro a ha
  obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
  have ha0 : 0 < a := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha0
  have h4n : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have h4log : Real.log 4 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4n
  have hL1 : 1 ≤ Real.log (n : ℝ) := hlog4.trans h4log
  have hL0 : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hL1
  have hRle : (longModulusCutoff n : ℝ) ≤ 2 * Real.log n :=
    longModulusCutoff_le_two_log n hNmin
  have hHle : (cutoffH n : ℝ) ≤ 4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2 :=
    cutoffH_le_power_log n (by omega)
  have hale : (a : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have haBreal : (a : ℝ) ≤ (lowCut n : ℝ) := by exact_mod_cast haB
    have hBpow : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    exact haBreal.trans hBpow
  have hNle : ((n / a : ℕ) : ℝ) ≤ (n : ℝ) / (a : ℝ) := Nat.cast_div_le
  have hordered := cutoffs_ordered n (by omega : 0 < n)
  have hB1 : 1 ≤ cutoffB n := hordered.1.trans hordered.2.1
  have hlogNat : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
  have hH0 : 0 < cutoffH n := by
    unfold cutoffH
    positivity
  have hprod : 12 * (a : ℝ) * (cutoffH n : ℝ) ≤ (n : ℝ) := by
    calc
      _ ≤ 12 * (n : ℝ) ^ (1 / 4 : ℝ) *
          (4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) := by gcongr
      _ = 49152 * (n : ℝ) ^ (7 / 12 : ℝ) * (Real.log n) ^ 2 := by
        rw [show (7 / 12 : ℝ) = 1 / 4 + 1 / 3 by norm_num, Real.rpow_add hnR]
        ring
      _ ≤ 49152 * (n : ℝ) ^ (7 / 12 : ℝ) *
          ((1 / 49152 : ℝ) * (n : ℝ) ^ (5 / 12 : ℝ)) := by gcongr
      _ = (n : ℝ) ^ (7 / 12 : ℝ) * (n : ℝ) ^ (5 / 12 : ℝ) := by field_simp
      _ = n := by
        rw [← Real.rpow_add hnR]
        norm_num
  have hx : 1 ≤ (n : ℝ) / (12 * (a : ℝ) * (cutoffH n : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    simpa using hprod
  have hh := dilatedShortWindow_lower n a hx
  have hasm : 393216 * (Real.log n) ^ 4 ≤ (n : ℝ) ^ (1 / 12 : ℝ) := by
    calc
      _ ≤ 393216 * ((1 / 393216 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ)) := by gcongr
      _ = _ := by field_simp
  exact beaumont_atom_scale_key hnR haR (by exact_mod_cast hH0) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hL1 hRle hHle hale hNle hh hasm

/-- Every dilated short window eventually has the global polynomial lower bound `n^(1/3)`. -/
theorem eventually_dilatedShortWindow_global_lower :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (n : ℝ) ^ (1 / 3 : ℝ) ≤ (dilatedShortWindow n 1 a : ℝ) := by
  filter_upwards [
    GoldbachGRHBudget.eventually_log_pow_le 2 (5 / 12 : ℝ) (1 / 49152 : ℝ)
      (by norm_num) (by norm_num),
    GoldbachGRHBudget.eventually_log_pow_le 2 (1 / 12 : ℝ) (1 / 98304 : ℝ)
      (by norm_num) (by norm_num),
    Filter.eventually_ge_atTop 16] with n hpden hp hn
  intro a ha
  obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
  have ha0 : 0 < a := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha0
  have h4n : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hL0 : 0 < Real.log (n : ℝ) := by
    have hlog : Real.log 4 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4n
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      simpa only [Real.log_exp] using
        (Real.log_le_log (Real.exp_pos 1)
          (le_trans Real.exp_one_lt_three.le (by norm_num : (3 : ℝ) ≤ 4)))
    exact zero_lt_one.trans_le (hlog4.trans hlog)
  have hHle := cutoffH_le_power_log n (by omega)
  have hordered := cutoffs_ordered n (by omega : 0 < n)
  have hB1 : 1 ≤ cutoffB n := hordered.1.trans hordered.2.1
  have hlogNat : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
  have hH0 : 0 < cutoffH n := by unfold cutoffH; positivity
  have hHcap0 : 0 < 4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2 := by positivity
  have hale : (a : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have haBreal : (a : ℝ) ≤ (lowCut n : ℝ) := by exact_mod_cast haB
    exact haBreal.trans (Nat.floor_le (by positivity))
  have hprod : 12 * (a : ℝ) * (cutoffH n : ℝ) ≤ (n : ℝ) := by
    calc
      _ ≤ 12 * (n : ℝ) ^ (1 / 4 : ℝ) *
          (4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) := by gcongr
      _ = 49152 * (n : ℝ) ^ (7 / 12 : ℝ) * (Real.log n) ^ 2 := by
        rw [show (7 / 12 : ℝ) = 1 / 4 + 1 / 3 by norm_num, Real.rpow_add hnR]
        ring
      _ ≤ 49152 * (n : ℝ) ^ (7 / 12 : ℝ) *
          ((1 / 49152 : ℝ) * (n : ℝ) ^ (5 / 12 : ℝ)) := by gcongr
      _ = (n : ℝ) ^ (7 / 12 : ℝ) * (n : ℝ) ^ (5 / 12 : ℝ) := by field_simp
      _ = n := by rw [← Real.rpow_add hnR]; norm_num
  have hx : 1 ≤ (n : ℝ) / (12 * (a : ℝ) * (cutoffH n : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    simpa using hprod
  have hcap_actual : (n : ℝ) / (24 * (a : ℝ) *
      (4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2)) ≤
      (n : ℝ) / (24 * (a : ℝ) * (cutoffH n : ℝ)) := by
    apply div_le_div_of_nonneg_left hnR.le (by positivity)
    exact mul_le_mul_of_nonneg_left hHle (by positivity)
  have hh := hcap_actual.trans (dilatedShortWindow_lower n a hx)
  have hcomp : (n : ℝ) / (24 * (n : ℝ) ^ (1 / 4 : ℝ) *
      (4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2)) ≤
      (n : ℝ) / (24 * (a : ℝ) *
        (4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2)) := by
    apply div_le_div_of_nonneg_left hnR.le (by positivity)
    gcongr
  apply (show (n : ℝ) ^ (1 / 3 : ℝ) ≤ _ from ?_).trans (hcomp.trans hh)
  calc
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (5 / 12 : ℝ) /
        (98304 * (Real.log n) ^ 2) := by
      apply (le_div_iff₀ (by positivity)).2
      have hm := mul_le_mul_of_nonneg_left hp
        (by positivity : 0 ≤ 98304 * (n : ℝ) ^ (1 / 3 : ℝ))
      calc
        _ = 98304 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2 := by ring
        _ ≤ 98304 * (n : ℝ) ^ (1 / 3 : ℝ) *
            ((1 / 98304 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ)) := hm
        _ = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) := by field_simp
        _ = _ := by rw [← Real.rpow_add hnR]; norm_num
    _ = (n : ℝ) / (24 * (n : ℝ) ^ (1 / 4 : ℝ) *
        (4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2)) := by
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      have hadd : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) =
          (n : ℝ) ^ (7 / 12 : ℝ) := by rw [← Real.rpow_add hnR]; norm_num
      calc
        _ = 98304 * (Real.log n) ^ 2 * ((n : ℝ) ^ (5 / 12 : ℝ) *
            ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))) := by ring
        _ = 98304 * (Real.log n) ^ 2 * ((n : ℝ) ^ (5 / 12 : ℝ) *
            (n : ℝ) ^ (7 / 12 : ℝ)) := by rw [hadd]
        _ = 98304 * (Real.log n) ^ 2 * n := by
          rw [← Real.rpow_add hnR]
          norm_num
        _ = _ := by ring

/-- A fractional-power comparison used in the global height lower bound. -/
theorem power_quarter_le_third_half (n : ℕ)
    (hp : 2 ≤ (n : ℝ) ^ (1 / 12 : ℝ)) :
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) / 2 := by
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnpos : (0 : ℝ) < n := by
    by_contra hnot
    have hn0 : (n : ℝ) = 0 := le_antisymm (le_of_not_gt hnot) hnR
    rw [hn0] at hp
    norm_num at hp
  have hn4 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hnR _
  have hstep : 2 * (n : ℝ) ^ (1 / 4 : ℝ) ≤
      (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) := by
    calc
      _ = (n : ℝ) ^ (1 / 4 : ℝ) * 2 := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hn4
  have hadd : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) =
      (n : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      _ = (n : ℝ) ^ ((1 / 4 : ℝ) + 1 / 12) := (Real.rpow_add hnpos _ _).symm
      _ = _ := by norm_num
  rw [hadd] at hstep
  linarith

/-- The wide-arc height dominates its denominator cutoff. -/
theorem cutoffB_le_cutoffH (n : ℕ) (hn : 1 ≤ n) :
    (cutoffB n : ℝ) ≤ (cutoffH n : ℝ) := by
  have hlog : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
  have hfactor : 1 ≤ 256 * logSq n := by
    unfold logSq
    have hsq : 1 ≤ (Nat.log 2 (n + 2)) ^ 2 := Nat.one_le_pow _ _ hlog
    omega
  have hfactor' : cutoffB n ≤ (256 * logSq n) * cutoffB n := by
    calc
      _ = 1 * cutoffB n := by simp
      _ ≤ _ := Nat.mul_le_mul_right (cutoffB n) hfactor
  calc
    _ ≤ ((256 * logSq n * cutoffB n : ℕ) : ℝ) := by exact_mod_cast hfactor'
    _ = (cutoffH n : ℝ) := by unfold cutoffH logSq; push_cast; ring

/-- The wide-arc height is eventually bounded below by `n^(1/4)`. -/
theorem eventually_power_quarter_le_cutoffH :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 / 4 : ℝ) ≤ (cutoffH n : ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 2, Filter.eventually_ge_atTop 16] with n hp hn
  have hn0 : 0 < n := by omega
  have hx : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hBhalf : (n : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (cutoffB n : ℝ) :=
    DyadicMixedB4Scale.floor_half_le hx
  exact (power_quarter_le_third_half n hp).trans
    (hBhalf.trans (cutoffB_le_cutoffH n (by omega)))

/-- Basic geometric and size conditions for the dilated Beaumont estimate at every atom. -/
theorem eventually_beaumont_atom_basic (T : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      let N := n / a
      let h := dilatedShortWindow n 1 a
      let R := longModulusCutoff n
      2 ≤ N ∧ 0 < h ∧ h ≤ N ∧ R ≤ N ∧ T ≤ 2 * h ∧ (N : ℝ) ≤ (2 * (h : ℝ)) ^ 3 ∧
        16 ≤ Real.log N ∧ 0 ≤ dilatedCommonRadius n a ∧
        6 * (h : ℝ) * dilatedCommonRadius n a ≤ 1 ∧
        (R : ℝ) ≤ (Real.log (2 * (h : ℝ))) ^ 2 := by
  have htlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_dilatedShortWindow_global_lower,
    eventually_power_quarter_le_cutoffH, eventually_n_div_lowCut_ge 2,
    Filter.eventually_ge_atTop 64,
    GoldbachGRHBudget.eventually_log_pow_le 1 (3 / 4 : ℝ) (1 / 4 : ℝ)
      (by norm_num) (by norm_num),
    htlog.eventually_ge_atTop 64,
    htpow.eventually_ge_atTop (max T 1)] with n hhglobal hHquarter hNmin hn hp1 hlog64 hpT
  intro a ha
  have hga := hhglobal a ha
  obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
  have ha0 : 0 < a := by omega
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hNmin_a : 2 ≤ n / a := hNmin.trans (Nat.div_le_div_left haB ha0)
  have hN1 : 1 ≤ n / a := by omega
  have hH1 : (1 : ℝ) ≤ cutoffH n := by
    have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    exact hn4.trans hHquarter
  have hH0 : 0 < cutoffH n := by exact_mod_cast (show 0 < (cutoffH n : ℝ) by linarith)
  have hupper : (dilatedShortWindow n 1 a : ℝ) ≤
      (n : ℝ) / (12 * (a : ℝ) * (cutoffH n : ℝ)) := by
    unfold dilatedShortWindow
    simp only [Nat.cast_one, one_mul]
    exact Nat.floor_le (by positivity)
  have hNlower := atomEndpoint_lower ha0 hN1
  have hleN : dilatedShortWindow n 1 a ≤ n / a := by
    apply_mod_cast (show (dilatedShortWindow n 1 a : ℝ) ≤ ((n / a : ℕ) : ℝ) from ?_)
    calc
      _ ≤ (n : ℝ) / (12 * (a : ℝ) * (cutoffH n : ℝ)) := hupper
      _ ≤ (n : ℝ) / (12 * (a : ℝ)) := by
        apply div_le_div_of_nonneg_left hnR.le (by positivity)
        calc
          _ = (12 * (a : ℝ)) * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hH1 (by positivity)
      _ ≤ (n : ℝ) / (2 * (a : ℝ)) := by
        apply div_le_div_of_nonneg_left hnR.le (by positivity)
        have haR : (0 : ℝ) < a := by exact_mod_cast ha0
        nlinarith
      _ ≤ _ := hNlower
  have hB0 : 0 < lowCut n := by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hBpow : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hNlowerB : (n : ℝ) / (2 * (lowCut n : ℝ)) ≤ ((n / a : ℕ) : ℝ) := by
    calc
      _ ≤ (n : ℝ) / (2 * (a : ℝ)) := by
        apply div_le_div_of_nonneg_left hnR.le (by positivity)
        gcongr
      _ ≤ _ := hNlower
  have hmid : (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤
      (n : ℝ) / (2 * (lowCut n : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ = (n : ℝ) ^ (3 / 4 : ℝ) * (lowCut n : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = n := by rw [← Real.rpow_add hnR]; norm_num
  have hRle : (longModulusCutoff n : ℝ) ≤ 2 * Real.log n :=
    longModulusCutoff_le_two_log n (by omega)
  have hp1' : Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
    simpa only [pow_one] using hp1
  have hRN : longModulusCutoff n ≤ n / a := by
    apply_mod_cast (show (longModulusCutoff n : ℝ) ≤ ((n / a : ℕ) : ℝ) from ?_)
    calc
      _ ≤ 2 * Real.log n := hRle
      _ ≤ 2 * ((1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by ring
      _ ≤ (n : ℝ) / (2 * (lowCut n : ℝ)) := hmid
      _ ≤ _ := hNlowerB
  have hpos : 0 < dilatedShortWindow n 1 a := by
    apply_mod_cast (show 0 < (dilatedShortWindow n 1 a : ℝ) from
      (Real.rpow_pos_of_pos hnR (1 / 3 : ℝ)).trans_le hga)
  have hT : T ≤ 2 * dilatedShortWindow n 1 a := by
    have hpT' : (T : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      (le_max_left (T : ℝ) (1 : ℝ)).trans hpT
    have hpTh : (T : ℝ) ≤ (dilatedShortWindow n 1 a : ℝ) := hpT'.trans hga
    have hTreal : (T : ℝ) ≤ 2 * (dilatedShortWindow n 1 a : ℝ) := by linarith
    exact_mod_cast hTreal
  have hcube : ((n / a : ℕ) : ℝ) ≤ (2 * (dilatedShortWindow n 1 a : ℝ)) ^ 3 := by
    have hNle : ((n / a : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n a
    have htwo : 2 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (dilatedShortWindow n 1 a : ℝ) := by
      gcongr
    have hpow := pow_le_pow_left₀ (by positivity) htwo 3
    have hpowid : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      norm_num
    calc
      _ ≤ (n : ℝ) := hNle
      _ ≤ 8 * (n : ℝ) := by nlinarith
      _ = (2 * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by rw [mul_pow, hpowid]; ring
      _ ≤ _ := hpow
  have hlogN : 16 ≤ Real.log ((n / a : ℕ) : ℝ) := by
    have hminlog := log_n_div_lowCut_ge_quarter n (by omega)
    have hmono : Real.log ((n / lowCut n : ℕ) : ℝ) ≤ Real.log ((n / a : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n / lowCut n))
        (by exact_mod_cast (Nat.div_le_div_left haB ha0))
    have h64 : (64 : ℝ) ≤ Real.log (n : ℝ) := hlog64
    linarith
  have hwidth : 6 * (dilatedShortWindow n 1 a : ℝ) * dilatedCommonRadius n a ≤ 1 := by
    simpa [dilatedCommonRadius, mul_div_assoc] using
      (dilatedShortWindow_width n 1 a hn0 (by omega) ha0 hH0)
  have hlogh : (1 / 3 : ℝ) * Real.log n ≤ Real.log (2 * (dilatedShortWindow n 1 a : ℝ)) := by
    have hmono : Real.log ((n : ℝ) ^ (1 / 3 : ℝ)) ≤
        Real.log (2 * (dilatedShortWindow n 1 a : ℝ)) := by
      apply Real.log_le_log (Real.rpow_pos_of_pos hnR _)
      calc
        _ ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
          have : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
          nlinarith
        _ ≤ _ := by gcongr
    simpa [Real.log_rpow hnR] using hmono
  have hRlog : (longModulusCutoff n : ℝ) ≤
      (Real.log (2 * (dilatedShortWindow n 1 a : ℝ))) ^ 2 := by
    calc
      _ ≤ 2 * Real.log n := hRle
      _ ≤ ((1 / 3 : ℝ) * Real.log n) ^ 2 := by
        have hL : (64 : ℝ) ≤ Real.log (n : ℝ) := hlog64
        nlinarith
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlogh 2
  exact ⟨hNmin_a, hpos, hleN, hRN, hT, hcube, hlogN,
    by unfold dilatedCommonRadius; positivity, hwidth, hRlog⟩

/-- The endpoint budget in the arbitrary-saving Beaumont estimate, uniformly over atoms. -/
theorem eventually_beaumont_atom_endpoint (B : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      480 * (longModulusCutoff n : ℝ) ^ 3 * (dilatedShortWindow n 1 a : ℝ) *
        (Real.log ((n / a : ℕ) : ℝ)) ^ (B + 2) ≤ ((n / a : ℕ) : ℝ) := by
  filter_upwards [eventually_power_quarter_le_cutoffH, eventually_n_div_lowCut_ge 1,
    Filter.eventually_ge_atTop 16,
    GoldbachGRHBudget.eventually_log_pow_le (B + 5) (1 / 4 : ℝ) (1 / 640 : ℝ)
      (by norm_num) (by norm_num)] with n hHquarter hNmin hn hp
  intro a ha
  obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
  have ha0 : 0 < a := by omega
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have haR : (0 : ℝ) < a := by exact_mod_cast ha0
  have hN1 : 1 ≤ n / a := hNmin.trans (Nat.div_le_div_left haB ha0)
  have hH1 : (1 : ℝ) ≤ cutoffH n := by
    have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    exact hn4.trans hHquarter
  have hH0 : 0 < cutoffH n := by exact_mod_cast (show 0 < (cutoffH n : ℝ) by linarith)
  have hRle : (longModulusCutoff n : ℝ) ≤ 2 * Real.log n :=
    longModulusCutoff_le_two_log n hNmin
  have hLNle : Real.log ((n / a : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n / a))
      (by exact_mod_cast Nat.div_le_self n a)
  have hupper : (dilatedShortWindow n 1 a : ℝ) ≤
      (n : ℝ) / (12 * (a : ℝ) * (cutoffH n : ℝ)) := by
    unfold dilatedShortWindow
    simp only [Nat.cast_one, one_mul]
    exact Nat.floor_le (by positivity)
  have hkey : 80 * (longModulusCutoff n : ℝ) ^ 3 * (Real.log n) ^ (B + 2) ≤
      (cutoffH n : ℝ) := by
    calc
      _ ≤ 80 * (2 * Real.log n) ^ 3 * (Real.log n) ^ (B + 2) := by gcongr
      _ = 640 * (Real.log n) ^ (B + 5) := by ring
      _ ≤ 640 * ((1 / 640 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = (n : ℝ) ^ (1 / 4 : ℝ) := by field_simp
      _ ≤ _ := hHquarter
  have htarget : 480 * (longModulusCutoff n : ℝ) ^ 3 *
      ((n : ℝ) / (12 * (a : ℝ) * (cutoffH n : ℝ))) * (Real.log n) ^ (B + 2) ≤
        (n : ℝ) / (2 * (a : ℝ)) := by
    rw [show 480 * (longModulusCutoff n : ℝ) ^ 3 *
        ((n : ℝ) / (12 * (a : ℝ) * (cutoffH n : ℝ))) * (Real.log n) ^ (B + 2) =
      (40 * (longModulusCutoff n : ℝ) ^ 3 * (n : ℝ) * (Real.log n) ^ (B + 2)) /
        ((a : ℝ) * (cutoffH n : ℝ)) by
      field_simp [ne_of_gt hnR, ne_of_gt haR, ne_of_gt hH0]
      all_goals ring]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hm := mul_le_mul_of_nonneg_right hkey
      (by positivity : 0 ≤ (n : ℝ) * (a : ℝ))
    convert hm using 1 <;> ring
  calc
    _ ≤ 480 * (longModulusCutoff n : ℝ) ^ 3 *
        ((n : ℝ) / (12 * (a : ℝ) * (cutoffH n : ℝ))) * (Real.log n) ^ (B + 2) := by
      have hpow := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hN1)) hLNle (B + 2)
      gcongr
    _ ≤ (n : ℝ) / (2 * (a : ℝ)) := htarget
    _ ≤ _ := atomEndpoint_lower ha0 hN1

/-- The diagonal budget in the arbitrary-saving Beaumont estimate, uniformly over atoms. -/
theorem eventually_beaumont_atom_diagonal (B : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      36 * (longModulusCutoff n : ℝ) ^ 2 * (Real.log ((n / a : ℕ) : ℝ)) ^ (B + 2) ≤
        (dilatedShortWindow n 1 a : ℝ) ^ 2 := by
  filter_upwards [eventually_dilatedShortWindow_global_lower, eventually_n_div_lowCut_ge 1,
    Filter.eventually_ge_atTop 16,
    GoldbachGRHBudget.eventually_log_pow_le (B + 4) (2 / 3 : ℝ) (1 / 144 : ℝ)
      (by norm_num) (by norm_num)] with n hhglobal hNmin hn hp
  intro a ha
  have hga := hhglobal a ha
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hRle : (longModulusCutoff n : ℝ) ≤ 2 * Real.log n :=
    longModulusCutoff_le_two_log n hNmin
  have hN1 : 1 ≤ n / a := hNmin.trans (Nat.div_le_div_left (Finset.mem_Icc.mp ha).2
    (by have := (Finset.mem_Icc.mp ha).1; omega))
  have hLNle : Real.log ((n / a : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n / a))
      (by exact_mod_cast Nat.div_le_self n a)
  calc
    _ ≤ 36 * (2 * Real.log n) ^ 2 * (Real.log n) ^ (B + 2) := by
      have hpow := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hN1)) hLNle (B + 2)
      gcongr
    _ = 144 * (Real.log n) ^ (B + 4) := by ring
    _ ≤ 144 * ((1 / 144 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by gcongr
    _ = (n : ℝ) ^ (2 / 3 : ℝ) := by field_simp
    _ = ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hga 2

/-! ### Milestone 120: arbitrary logarithmic saving for every long atom -/

/-- The scaled full small-modulus energy of every long atom has any prescribed fixed
logarithmic saving over its endpoint length. -/
theorem dilatedLongAtomArcEnergy_small_pow (B : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      (a : ℝ) * dilatedLongAtomArcEnergy n (longModulusCutoff n) a ≤
        (longModulusCutoff n : ℝ) ^ 2 *
          (((n / a : ℕ) : ℝ) / (Real.log ((n / a : ℕ) : ℝ)) ^ B) := by
  obtain ⟨C, hC, T, hT⟩ := totalError_small_pow 2 (B + 5) B
  let D := C * 3 ^ (B + 5)
  have hD : 0 < D := by dsimp [D]; positivity
  have htlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_beaumont_atom_basic T, eventually_beaumont_atom_scale,
    eventually_beaumont_atom_endpoint B, eventually_beaumont_atom_diagonal B,
    eventually_n_div_lowCut_ge 2, Filter.eventually_ge_atTop 16,
    htlog.eventually_ge_atTop (4 * (49152 * D))] with n hbasic hscale hendpoint hdiag
    hNmin hn hK
  intro a ha
  obtain ⟨hN2, hhpos, hhN, hRN, hT2, hcube, hlogN, hδ, hwidth, hRlog⟩ := hbasic a ha
  have hn0 : 0 < n := by omega
  obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
  have ha0 : 0 < a := by omega
  have hN0N : n / lowCut n ≤ n / a := Nat.div_le_div_left haB ha0
  have hmono : Real.log ((n / lowCut n : ℕ) : ℝ) ≤ Real.log ((n / a : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n / lowCut n))
      (by exact_mod_cast hN0N)
  have hLNlower : (1 / 4 : ℝ) * Real.log n ≤ Real.log ((n / a : ℕ) : ℝ) :=
    (log_n_div_lowCut_ge_quarter n (by omega)).trans hmono
  have hRle : (longModulusCutoff n : ℝ) ≤ 2 * Real.log n :=
    longModulusCutoff_le_two_log n (by omega)
  have hRbound : (longModulusCutoff n : ℝ) ≤ 8 * Real.log ((n / a : ℕ) : ℝ) := by
    calc
      _ ≤ 2 * Real.log n := hRle
      _ ≤ _ := by linarith
  have hK' : 49152 * D ≤ Real.log ((n / a : ℕ) : ℝ) := by
    have hKreal : 4 * (49152 * D) ≤ (Real.log ∘ Nat.cast) n := hK
    dsimp only [Function.comp_apply] at hKreal
    linarith
  have hbulk : 96 * (C * 3 ^ (B + 5)) * (longModulusCutoff n : ℝ) ^ 3 *
      (Real.log ((n / a : ℕ) : ℝ)) ^ (B + 1) ≤
        (Real.log ((n / a : ℕ) : ℝ)) ^ (B + 5) := by
    change 96 * D * (longModulusCutoff n : ℝ) ^ 3 *
      (Real.log ((n / a : ℕ) : ℝ)) ^ (B + 1) ≤ _
    calc
      _ ≤ 96 * D * (8 * Real.log ((n / a : ℕ) : ℝ)) ^ 3 *
          (Real.log ((n / a : ℕ) : ℝ)) ^ (B + 1) := by gcongr
      _ = 49152 * D * (Real.log ((n / a : ℕ) : ℝ)) ^ (B + 4) := by ring
      _ ≤ Real.log ((n / a : ℕ) : ℝ) * (Real.log ((n / a : ℕ) : ℝ)) ^ (B + 4) := by
        gcongr
      _ = _ := by ring
  have htotal := hT (n / a) (longModulusCutoff n) (dilatedShortWindow n 1 a)
    (dilatedCommonRadius n a) hN2 hhpos hhN hRN hT2 hcube (hscale a ha) hRlog hδ hwidth
    hlogN (hendpoint a ha) hbulk (hdiag a ha)
  exact (dilatedLongAtomArcEnergy_le_totalError n (longModulusCutoff n) a hn0 ha0).trans
    (mul_le_mul_of_nonneg_left htotal (sq_nonneg (longModulusCutoff n : ℝ)))

/-! ### Milestone 121: full-circle Parseval after dilation -/

/-- Dilation by a positive natural number does not change full-circle polynomial energy. -/
theorem integral_poly_norm_sq_mul_nat_eq (N a : ℕ) (b : ℕ → ℂ) (ha : 0 < a) :
    (∫ t in (0 : ℝ)..1, ‖GoldbachWindow.poly N b ((a : ℝ) * t)‖ ^ 2) =
      ∫ t in (0 : ℝ)..1, ‖GoldbachWindow.poly N b t‖ ^ 2 := by
  let g : ℝ → ℝ := fun t => ‖GoldbachWindow.poly N b t‖ ^ 2
  have hper : Function.Periodic g 1 := by
    intro t
    dsimp [g]
    congr 2
    unfold GoldbachWindow.poly
    apply Finset.sum_congr rfl
    intro m _hm
    rw [mul_add, GoldbachFourthMoment.phase_add, mul_one,
      GoldbachGRHKernel.phase_nat, mul_one]
  have hcont : Continuous g := by
    unfold g GoldbachWindow.poly GoldbachFourthMoment.phase
    fun_prop
  exact goldbach_periodic_integral_mul_nat g hper
    (hcont.intervalIntegrable _ _) a ha

/-- Parseval after an arbitrary positive natural dilation. -/
theorem integral_poly_norm_sq_mul_nat_parseval (N a : ℕ) (b : ℕ → ℂ) (ha : 0 < a) :
    (∫ t in (0 : ℝ)..1, ‖GoldbachWindow.poly N b ((a : ℝ) * t)‖ ^ 2) =
      ∑ k ∈ Finset.range N, ‖b k‖ ^ 2 := by
  rw [integral_poly_norm_sq_mul_nat_eq N a b ha]
  exact GoldbachWindow.parseval N b

/-! ### Milestone 122: elementary full-circle endpoint-error energy -/

/-- Prime-sum energy is invariant under translation by a full period. -/
theorem integral_primeSum_norm_sq_add (N : ℕ) (c : ℝ) :
    (∫ y in (0 : ℝ)..1, ‖GoldbachFourthMoment.primeSum N (c + y)‖ ^ 2) =
      ∫ y in (0 : ℝ)..1, ‖GoldbachFourthMoment.primeSum N y‖ ^ 2 := by
  let b : ℕ → ℂ := fun k =>
    (GoldbachFourthMoment.primeWeight k : ℂ) * GoldbachFourthMoment.phase ((k : ℝ) * c)
  have hshift (y : ℝ) : GoldbachFourthMoment.primeSum N (c + y) =
      GoldbachWindow.poly (N + 1) b y := by
    unfold GoldbachFourthMoment.primeSum GoldbachWindow.poly
    apply Finset.sum_congr rfl
    intro k _hk
    dsimp [b]
    rw [mul_add, GoldbachFourthMoment.phase_add]
    ring
  calc
    _ = ∑ k ∈ Finset.range (N + 1), ‖b k‖ ^ 2 := by
      simp_rw [hshift]
      exact GoldbachWindow.parseval (N + 1) b
    _ = ∑ k ∈ Finset.range (N + 1), ‖(GoldbachFourthMoment.primeWeight k : ℂ)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _hk
      dsimp [b]
      rw [norm_mul, mul_pow, show ‖GoldbachFourthMoment.phase ((k : ℝ) * c)‖ = 1 from
        Complex.norm_exp_ofReal_mul_I _]
      ring
    _ = _ := by
      have h := GoldbachWindow.parseval (N + 1)
        (fun k => (GoldbachFourthMoment.primeWeight k : ℂ))
      simpa only [GoldbachWindow.poly, GoldbachFourthMoment.primeSum] using h.symm

/-- Full-circle energy of a dilated endpoint error has an elementary `N log²N` cap. -/
theorem dilated_endpoint_fullCircle_energy_le (N q a h : ℕ)
    (hN : 2 ≤ N) (ha : 0 < a) (hq : 0 < q) :
    (∫ β in (0 : ℝ)..1,
      ‖primeSum N ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
        dilatedLocalMean q a h * GoldbachMajorArc.kernel N ((a : ℝ) * β)‖ ^ 2) ≤
      2 * ((N : ℝ) + 1) * ((Real.log N) ^ 2 + 1) := by
  let r := dilatedModulus q a
  let b := dilatedNumerator q a h
  letI : NeZero r := ⟨(dilatedModulus_pos_dvd hq a).1.ne'⟩
  let f : ℝ → ℝ := fun y =>
    ‖GoldbachWindow.poly (N + 1) (GoldbachGRHAnalytic.errorCoeff (b : ZMod r)) y‖ ^ 2
  have hdilate :
      (∫ β in (0 : ℝ)..1,
        ‖primeSum N ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
          dilatedLocalMean q a h * GoldbachMajorArc.kernel N ((a : ℝ) * β)‖ ^ 2) =
        ∫ y in (0 : ℝ)..1, f y := by
    calc
      _ = ∫ β in (0 : ℝ)..1, f ((a : ℝ) * β) := by
        apply intervalIntegral.integral_congr
        intro β _hβ
        dsimp [f, b, r]
        rw [dilated_endpoint_error_eq_errorPoly N q a h ha hq β]
      _ = _ := integral_poly_norm_sq_mul_nat_eq (N + 1) a _ ha
  rw [hdilate]
  have hprimecont : Continuous (GoldbachFourthMoment.primeSum N) := by
    unfold GoldbachFourthMoment.primeSum GoldbachFourthMoment.phase
    fun_prop
  have hmodelcont : Continuous (fun y : ℝ =>
      GoldbachGRHWindow.additiveModel r (b : ZMod r) * GoldbachGRHKernel.kernel N y) :=
    continuous_const.mul (GoldbachGRHKernel.kernel_continuous N)
  have hpoint (y : ℝ) : f y ≤
      2 * ‖GoldbachFourthMoment.primeSum N ((b : ℝ) / (r : ℝ) + y)‖ ^ 2 +
        2 * ‖GoldbachGRHWindow.additiveModel r (b : ZMod r) *
          GoldbachGRHKernel.kernel N y‖ ^ 2 := by
    dsimp [f]
    rw [GoldbachGRHAnalytic.shifted_error_eq]
    have hs := norm_sub_le
      (GoldbachFourthMoment.primeSum N ((b : ℝ) / (r : ℝ) + y))
      (GoldbachGRHWindow.additiveModel r (b : ZMod r) * GoldbachGRHKernel.kernel N y)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
    nlinarith [sq_nonneg (‖GoldbachFourthMoment.primeSum N ((b : ℝ) / (r : ℝ) + y)‖ -
      ‖GoldbachGRHWindow.additiveModel r (b : ZMod r) * GoldbachGRHKernel.kernel N y‖)]
  have hmodelint : (∫ y in (0 : ℝ)..1,
      ‖GoldbachGRHWindow.additiveModel r (b : ZMod r) * GoldbachGRHKernel.kernel N y‖ ^ 2) ≤
        (N : ℝ) + 1 := by
    calc
      _ = ‖GoldbachGRHWindow.additiveModel r (b : ZMod r)‖ ^ 2 *
          ∫ y in (0 : ℝ)..1, ‖GoldbachGRHKernel.kernel N y‖ ^ 2 := by
        simp_rw [norm_mul, mul_pow]
        rw [intervalIntegral.integral_const_mul]
      _ = ‖GoldbachGRHWindow.additiveModel r (b : ZMod r)‖ ^ 2 * ((N : ℝ) + 1) := by
        rw [GoldbachGRHKernel.full_parseval]
      _ ≤ _ := by
        have hmean : ‖GoldbachGRHWindow.additiveModel r (b : ZMod r)‖ ≤ 1 := by
          rw [goldbachGRHWindow_additiveModel_eq_majorArc]
          exact BulkCircle.unitMean_norm r b (NeZero.pos r)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hmean 2
        have hn1 : (0 : ℝ) ≤ N + 1 := by positivity
        nlinarith
  calc
    _ ≤ ∫ y in (0 : ℝ)..1,
        (2 * ‖GoldbachFourthMoment.primeSum N ((b : ℝ) / (r : ℝ) + y)‖ ^ 2 +
          2 * ‖GoldbachGRHWindow.additiveModel r (b : ZMod r) *
            GoldbachGRHKernel.kernel N y‖ ^ 2) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · have hfcont : Continuous f := by
          unfold f GoldbachWindow.poly GoldbachFourthMoment.phase
          fun_prop
        exact hfcont.intervalIntegrable _ _
      · exact ((hprimecont.comp (by fun_prop)).norm.pow 2).const_mul 2 |>.add
          ((hmodelcont.norm.pow 2).const_mul 2) |>.intervalIntegrable _ _
      · intro y _hy
        exact hpoint y
    _ = 2 * (∫ y in (0 : ℝ)..1,
          ‖GoldbachFourthMoment.primeSum N ((b : ℝ) / (r : ℝ) + y)‖ ^ 2) +
        2 * (∫ y in (0 : ℝ)..1,
          ‖GoldbachGRHWindow.additiveModel r (b : ZMod r) *
            GoldbachGRHKernel.kernel N y‖ ^ 2) := by
      rw [intervalIntegral.integral_add]
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · exact ((hprimecont.comp (by fun_prop)).norm.pow 2).const_mul 2 |>.intervalIntegrable _ _
      · exact (hmodelcont.norm.pow 2).const_mul 2 |>.intervalIntegrable _ _
    _ ≤ 2 * ((N : ℝ) + 1) * (Real.log N) ^ 2 + 2 * ((N : ℝ) + 1) := by
      have hp := GoldbachGRHAnalytic.prime_sum_energy_le N hN
      have hp' : (∫ y in (0 : ℝ)..1,
          ‖GoldbachFourthMoment.primeSum N ((b : ℝ) / (r : ℝ) + y)‖ ^ 2) ≤
          ((N : ℝ) + 1) * (Real.log N) ^ 2 := by
        rw [integral_primeSum_norm_sq_add]
        exact GoldbachGRHAnalytic.prime_sum_energy_le N hN
      linarith
    _ = _ := by ring

/-! ### Milestone 123: short-truncation energy at full circle -/

/-- Error of the subtracted short atom alone. -/
def dilatedShortAtomError (n q h a : ℕ) (β : ℝ) : ℂ :=
  primeSum (cutoffU n) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
    dilatedLocalMean q a h * GoldbachMajorArc.kernel (cutoffU n) ((a : ℝ) * β)

/-- The short prime part minus its model is exactly the weighted sum of short atom errors. -/
theorem dilatedShortPrimePart_sub_model_eq_sum (n q h : ℕ) (β : ℝ) :
    dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) - dilatedShortPrimeModel n q h β =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedShortAtomError n q h a β := by
  unfold dilatedShortPrimePart dilatedShortPrimeModel dilatedShortAtomError
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  ring

/-- Full-circle energy of the total short-truncation error over all centers up to `R`. -/
def dilatedShortErrorFullCircleEnergy (n R : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 R, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
    ∫ β in (0 : ℝ)..1,
      ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
        dilatedShortPrimeModel n q h β‖ ^ 2

/-- Full-circle short-error energy is bounded by the divisor-weighted atom square sum. -/
theorem dilatedShortErrorFullCircleEnergy_le (n R : ℕ) (hn : 2 ≤ n)
    (hU : 2 ≤ cutoffU n) (hR : 1 ≤ n / lowCut n) :
    dilatedShortErrorFullCircleEnergy n R ≤
      (R : ℝ) ^ 2 * ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) *
        (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2) *
        (2 * ((cutoffU n : ℝ) + 1) * ((Real.log (cutoffU n)) ^ 2 + 1)) := by
  let A := (Finset.Icc (cutoffU n + 1) (lowCut n)).card
  let W := ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2
  let S := 2 * ((cutoffU n : ℝ) + 1) * ((Real.log (cutoffU n)) ^ 2 + 1)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hcenter (q : ℕ) (hq : 0 < q) (h : ℕ) :
      (∫ β in (0 : ℝ)..1,
        ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
          dilatedShortPrimeModel n q h β‖ ^ 2) ≤ (A : ℝ) * W * S := by
    have hpoint (β : ℝ) :
        ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
          dilatedShortPrimeModel n q h β‖ ^ 2 ≤
            (A : ℝ) * ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
              ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2 *
                ‖dilatedShortAtomError n q h a β‖ ^ 2 := by
      rw [dilatedShortPrimePart_sub_model_eq_sum]
      simpa only [norm_mul, norm_pow, mul_pow] using
        norm_sum_sq_le_card_mul_sum (Finset.Icc (cutoffU n + 1) (lowCut n))
          (fun a => (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedShortAtomError n q h a β)
    calc
      _ ≤ ∫ β in (0 : ℝ)..1, (A : ℝ) *
          ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
            ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2 *
              ‖dilatedShortAtomError n q h a β‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · have hcont : Continuous (fun β : ℝ =>
              ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
                dilatedShortPrimeModel n q h β‖ ^ 2) := by
            unfold dilatedShortPrimePart dilatedShortPrimeModel primeSum dilatedLocalMean
              GoldbachMajorArc.unitMean GoldbachMajorArc.kernel GoldbachMajorArc.phase phase
            fun_prop
          exact hcont.intervalIntegrable _ _
        · have hcont : Continuous (fun β : ℝ => (A : ℝ) *
            ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
              ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2 *
                ‖dilatedShortAtomError n q h a β‖ ^ 2) := by
            unfold dilatedShortAtomError primeSum dilatedLocalMean GoldbachMajorArc.unitMean
              GoldbachMajorArc.kernel GoldbachMajorArc.phase phase
            fun_prop
          exact hcont.intervalIntegrable _ _
        · intro β _hβ
          exact hpoint β
      _ = (A : ℝ) * ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2 *
            (∫ β in (0 : ℝ)..1, ‖dilatedShortAtomError n q h a β‖ ^ 2) := by
        rw [intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_finsetSum]
        · apply congrArg (fun x : ℝ => (A : ℝ) * x)
          apply Finset.sum_congr rfl
          intro a _ha
          rw [intervalIntegral.integral_const_mul]
        · intro a _ha
          have hcont : Continuous (fun β : ℝ =>
              ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2 *
                ‖dilatedShortAtomError n q h a β‖ ^ 2) := by
            unfold dilatedShortAtomError primeSum dilatedLocalMean GoldbachMajorArc.unitMean
              GoldbachMajorArc.kernel GoldbachMajorArc.phase phase
            fun_prop
          exact hcont.intervalIntegrable _ _
      _ ≤ (A : ℝ) * W * S := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg A)
        calc
          _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
              ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2 * S := by
            apply Finset.sum_le_sum
            intro a ha
            have ha0 : 0 < a := by have := (Finset.mem_Icc.mp ha).1; omega
            exact mul_le_mul_of_nonneg_left
              (dilated_endpoint_fullCircle_energy_le (cutoffU n) q a h hU ha0 hq) (sq_nonneg _)
          _ = _ := by rw [← Finset.sum_mul]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 R, ∑ _h ∈ (Finset.range _q).filter (fun h => h.Coprime _q),
        (A : ℝ) * W * S := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum
      intro h _hh
      exact hcenter q (Finset.mem_Icc.mp hq).1 h
    _ = (∑ q ∈ Finset.Icc 1 R,
        (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ)) * ((A : ℝ) * W * S) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ (R : ℝ) ^ 2 * ((A : ℝ) * W * S) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ∑ q ∈ Finset.Icc 1 R, (q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          have hc : ((Finset.range q).filter (fun h => h.Coprime q)).card ≤ q := by
            simpa using Finset.card_filter_le (Finset.range q) (fun h => h.Coprime q)
          exact_mod_cast hc
        _ ≤ ∑ _q ∈ Finset.Icc 1 R, (R : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          exact_mod_cast (Finset.mem_Icc.mp hq).2
        _ = _ := by simp [Nat.card_Icc]; ring
    _ = _ := by ring

/-- The total short-truncation error has `o(n)` full-circle energy. -/
theorem dilatedShortErrorFullCircleEnergy_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedShortErrorFullCircleEnergy n (longModulusCutoff n) ≤ ε * (n : ℝ) := by
  have htlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htU := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_n_div_lowCut_ge 1, Filter.eventually_ge_atTop 16,
    htlog.eventually_ge_atTop 1, htU.eventually_ge_atTop 2,
    GoldbachGRHBudget.eventually_log_pow_le 7 (7 / 16 : ℝ) (ε / 256 : ℝ)
      (by norm_num) (by positivity)] with n hNmin hn hL1 hpU hp
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  change 1 ≤ Real.log (n : ℝ) at hL1
  have hU2 : 2 ≤ cutoffU n := Nat.le_floor hpU
  have hU1 : 1 ≤ cutoffU n := by omega
  have hA0 : 0 < lowCut n := by
    have hA1 : 1 ≤ lowCut n := (Nat.one_le_floor_iff _).mpr
      (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
    omega
  have hUleN : cutoffU n ≤ n := by
    unfold cutoffU
    exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le
      (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hAleN : lowCut n ≤ n := by
    unfold lowCut
    exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le
      (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hlogU0 : 0 ≤ Real.log (cutoffU n) := Real.log_nonneg (by exact_mod_cast hU1)
  have hlogU : Real.log (cutoffU n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < cutoffU n)) (by exact_mod_cast hUleN)
  have hlogA0 : 0 ≤ Real.log (lowCut n) := Real.log_nonneg (by exact_mod_cast hA0)
  have hlogA : Real.log (lowCut n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast hA0) (by exact_mod_cast hAleN)
  have hW := OAI.Problem337.DivisorSquareMean.sum_norm_sq_le_log_of_subset
    (fun a => (lowMoebiusWeight (cutoffU n) a : ℂ))
    (Finset.Icc (cutoffU n + 1) (lowCut n)) (lowCut n) 1 (by
      intro a ha
      exact Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp ha).1; omega,
        (Finset.mem_Icc.mp ha).2⟩) (by
      intro a _ha
      rw [Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact abs_lowMoebiusWeight_le (cutoffU n) a)
  simp only [one_pow, one_mul] at hW
  have hAcard : ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) ≤ (lowCut n : ℝ) := by
    have hc : (Finset.Icc (cutoffU n + 1) (lowCut n)).card ≤ lowCut n := by
      simp only [Nat.card_Icc]
      omega
    exact_mod_cast hc
  have hS : 2 * ((cutoffU n : ℝ) + 1) * ((Real.log (cutoffU n)) ^ 2 + 1) ≤
      8 * (cutoffU n : ℝ) * (Real.log n) ^ 2 := by
    have hUplus : (cutoffU n : ℝ) + 1 ≤ 2 * (cutoffU n : ℝ) := by
      have : (1 : ℝ) ≤ cutoffU n := by exact_mod_cast hU1
      linarith
    have hlogs : (Real.log (cutoffU n)) ^ 2 + 1 ≤ 2 * (Real.log n) ^ 2 := by
      have hsq := pow_le_pow_left₀ hlogU0 hlogU 2
      have hLsq : 1 ≤ (Real.log n) ^ 2 := by nlinarith
      nlinarith
    calc
      _ ≤ 2 * (2 * (cutoffU n : ℝ)) * (2 * (Real.log n) ^ 2) := by gcongr
      _ = _ := by ring
  have hmain := dilatedShortErrorFullCircleEnergy_le n (longModulusCutoff n)
    (by omega) hU2 hNmin
  have hRle : (longModulusCutoff n : ℝ) ≤ 2 * Real.log n :=
    longModulusCutoff_le_two_log n hNmin
  have hR2 : (longModulusCutoff n : ℝ) ^ 2 ≤ (2 * Real.log n) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hRle 2
  have hlogfactor : (1 + Real.log (lowCut n)) ^ 3 ≤ (2 * Real.log n) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hAPow : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hUPow : (cutoffU n : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ (longModulusCutoff n : ℝ) ^ 2 *
        ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) *
        (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2) *
        (2 * ((cutoffU n : ℝ) + 1) * ((Real.log (cutoffU n)) ^ 2 + 1)) := hmain
    _ ≤ (longModulusCutoff n : ℝ) ^ 2 *
        ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) *
        ((lowCut n : ℝ) * (1 + Real.log (lowCut n)) ^ 3) *
        (8 * (cutoffU n : ℝ) * (Real.log n) ^ 2) := by
      calc
        _ = ((longModulusCutoff n : ℝ) ^ 2 *
            ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ)) *
            ((∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
              ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2) *
              (2 * ((cutoffU n : ℝ) + 1) * ((Real.log (cutoffU n)) ^ 2 + 1))) := by ring
        _ ≤ ((longModulusCutoff n : ℝ) ^ 2 *
            ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ)) *
            (((lowCut n : ℝ) * (1 + Real.log (lowCut n)) ^ 3) *
              (8 * (cutoffU n : ℝ) * (Real.log n) ^ 2)) := by
          gcongr
          all_goals push_cast
          all_goals ring
        _ = _ := by
          push_cast
          ring_nf
    _ ≤ (2 * Real.log n) ^ 2 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 *
        (2 * Real.log n) ^ 3 * (8 * (n : ℝ) ^ (1 / 16 : ℝ) * (Real.log n) ^ 2) := by
      have hAmul : ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) * (lowCut n : ℝ) ≤
          (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul (hAcard.trans hAPow) hAPow (Nat.cast_nonneg _) (by positivity)
      calc
        _ = (longModulusCutoff n : ℝ) ^ 2 *
            (((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) * (lowCut n : ℝ)) *
            (1 + Real.log (lowCut n)) ^ 3 *
            (8 * (cutoffU n : ℝ) * (Real.log n) ^ 2) := by ring
        _ ≤ (2 * Real.log n) ^ 2 *
            ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) * (2 * Real.log n) ^ 3 *
            (8 * (n : ℝ) ^ (1 / 16 : ℝ) * (Real.log n) ^ 2) := by gcongr
        _ = _ := by ring
    _ = 256 * (n : ℝ) ^ (9 / 16 : ℝ) * (Real.log n) ^ 7 := by
      rw [show (9 / 16 : ℝ) = 1 / 4 + 1 / 4 + 1 / 16 by norm_num]
      rw [Real.rpow_add hnR, Real.rpow_add hnR]
      ring
    _ ≤ 256 * (n : ℝ) ^ (9 / 16 : ℝ) *
        ((ε / 256 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ)) := by gcongr
    _ = ε * ((n : ℝ) ^ (9 / 16 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ)) := by field_simp
    _ = ε * n := by rw [← Real.rpow_add hnR]; norm_num

/-! ### Milestone 125: restriction of short energy to the two skirt intervals -/

/-- For a nonnegative continuous function, the two outer intervals have no more energy than
the full symmetric interval. -/
theorem interval_skirt_energy_le_full (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (ρ ρ₀ : ℝ) (hρ₀ : 0 ≤ ρ₀) :
    (∫ β in (-ρ)..(-ρ₀), f β) + (∫ β in ρ₀..ρ, f β) ≤ ∫ β in (-ρ)..ρ, f β := by
  have h₁ : (∫ β in (-ρ)..(-ρ₀), f β) + (∫ β in (-ρ₀)..0, f β) =
      ∫ β in (-ρ)..0, f β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have h₂ : (∫ β in 0..ρ₀, f β) + (∫ β in ρ₀..ρ, f β) = ∫ β in 0..ρ, f β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have h₃ : (∫ β in (-ρ)..0, f β) + (∫ β in 0..ρ, f β) = ∫ β in (-ρ)..ρ, f β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have h₄ : (∫ β in (-ρ₀)..0, f β) + (∫ β in 0..ρ₀, f β) = ∫ β in (-ρ₀)..ρ₀, f β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hinner : 0 ≤ ∫ β in (-ρ₀)..ρ₀, f β :=
    intervalIntegral.integral_nonneg (by linarith) (fun β _ => hf0 β)
  linarith

/-- Short-truncation error energy on the exact small-modulus skirt. -/
def dilatedShortErrorSkirtEnergy (n R H₀ : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
      ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
        ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
          dilatedShortPrimeModel n q h β‖ ^ 2) +
        (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
          ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
            dilatedShortPrimeModel n q h β‖ ^ 2))

/-- For a nonnegative periodic function, the two outer intervals are bounded by one full
period when the symmetric outer window has radius at most `1/2`. -/
theorem interval_skirt_energy_le_period (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hper : Function.Periodic f 1) {ρ ρ₀ : ℝ}
    (hρ : 0 ≤ ρ) (hρhalf : ρ ≤ 1 / 2) (hρ₀ : 0 ≤ ρ₀) :
    (∫ β in (-ρ)..(-ρ₀), f β) + (∫ β in ρ₀..ρ, f β) ≤ ∫ β in (0 : ℝ)..1, f β := by
  apply (interval_skirt_energy_le_full f hf hf0 ρ ρ₀ hρ₀).trans
  calc
    _ ≤ ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), f β := by
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Filter.Eventually.of_forall fun _ => hf0 _) (hf.intervalIntegrable _ _)
    _ = _ := by
      convert (hper.intervalIntegral_add_eq 0 (-(1 / 2 : ℝ))).symm using 1 <;> norm_num

/-- The short-truncation error is periodic in the archimedean offset. -/
theorem dilated_short_error_periodic (n q h : ℕ) :
    Function.Periodic (fun β : ℝ =>
      ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
        dilatedShortPrimeModel n q h β‖ ^ 2) 1 := by
  have hprime (N a : ℕ) (c β : ℝ) :
      primeSum N ((a : ℝ) * (c + (β + 1))) = primeSum N ((a : ℝ) * (c + β)) := by
    unfold primeSum
    apply Finset.sum_congr rfl
    intro k _hk
    rw [show ((k : ℝ) * ((a : ℝ) * (c + (β + 1)))) =
        (k : ℝ) * ((a : ℝ) * (c + β)) + ((k * a : ℕ) : ℝ) by push_cast; ring]
    unfold phase
    rw [show (((2 * Real.pi * (((k : ℝ) * ((a : ℝ) * (c + β)) + ((k * a : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * ((k : ℝ) * ((a : ℝ) * (c + β))) : ℝ) : ℂ) * Complex.I) +
        (((2 * Real.pi * (((k * a : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.exp_add]
    have hnat : Complex.exp (((2 * Real.pi * (((k * a : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show (((2 * Real.pi * (((k * a : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ((k * a : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_nat_mul_two_pi_mul_I _
    rw [hnat]
    ring
  have hkernel (N a : ℕ) (c β : ℝ) :
      GoldbachMajorArc.kernel N ((a : ℝ) * (c + (β + 1))) =
        GoldbachMajorArc.kernel N ((a : ℝ) * (c + β)) := by
    unfold GoldbachMajorArc.kernel
    apply Finset.sum_congr rfl
    intro k _hk
    rw [show ((k : ℝ) * ((a : ℝ) * (c + (β + 1)))) =
        (k : ℝ) * ((a : ℝ) * (c + β)) + ((k * a : ℕ) : ℝ) by push_cast; ring]
    unfold GoldbachMajorArc.phase
    rw [show (((2 * Real.pi * (((k : ℝ) * ((a : ℝ) * (c + β)) + ((k * a : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * ((k : ℝ) * ((a : ℝ) * (c + β))) : ℝ) : ℂ) * Complex.I) +
        (((2 * Real.pi * (((k * a : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.exp_add]
    have hnat : Complex.exp (((2 * Real.pi * (((k * a : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show (((2 * Real.pi * (((k * a : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ((k * a : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_nat_mul_two_pi_mul_I _
    rw [hnat]
    ring
  have hkernel' (a : ℕ) (β : ℝ) :
      GoldbachMajorArc.kernel (cutoffU n) ((a : ℝ) * (β + 1)) =
        GoldbachMajorArc.kernel (cutoffU n) ((a : ℝ) * β) := by
    simpa using hkernel (cutoffU n) a 0 β
  intro β
  apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
  unfold dilatedShortPrimePart dilatedShortPrimeModel
  simp only [hprime, hkernel']

/-- The two-sided skirt energy is bounded by the full-circle energy at every cutoff. -/
theorem dilatedShortErrorSkirtEnergy_le_fullCircle (n R H₀ : ℕ) (hn : 0 < n)
    (hHn : (cutoffH n : ℝ) / (n : ℝ) ≤ 1 / 2) :
    dilatedShortErrorSkirtEnergy n R H₀ ≤ dilatedShortErrorFullCircleEnergy n R := by
  unfold dilatedShortErrorSkirtEnergy dilatedShortErrorFullCircleEnergy
  have hcell (q : ℕ) (h : ℕ) (hq : 0 < q) :
      ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
        ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
          dilatedShortPrimeModel n q h β‖ ^ 2) +
        (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
          ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
            dilatedShortPrimeModel n q h β‖ ^ 2)) ≤
      ∫ β in (0 : ℝ)..1, ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
        dilatedShortPrimeModel n q h β‖ ^ 2 := by
    have hcont : Continuous (fun β : ℝ =>
        ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
          dilatedShortPrimeModel n q h β‖ ^ 2) := by
      unfold dilatedShortPrimePart dilatedShortPrimeModel primeSum dilatedLocalMean
        GoldbachMajorArc.unitMean GoldbachMajorArc.kernel GoldbachMajorArc.phase phase
      fun_prop
    have hρhalf : (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ 1 / 2 := by
      calc
        _ ≤ (cutoffH n : ℝ) / (n : ℝ) := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
          have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
        _ ≤ _ := hHn
    exact interval_skirt_energy_le_period _ hcont (fun _ => by positivity)
      (dilated_short_error_periodic n q h)
      (by positivity) hρhalf (innerArcRadius_nonneg_le n q H₀).1
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
          ∫ β in (0 : ℝ)..1, ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
            dilatedShortPrimeModel n q h β‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum
      intro h _hh
      exact hcell q h (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
          (Finset.mem_filter.mp hq).2⟩
      · intro q _ _
        apply Finset.sum_nonneg
        intro h _hh
        exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)

/-- The short-truncation error has `o(n)` energy on the actual two-sided skirt. -/
theorem dilatedShortErrorSkirtEnergy_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedShortErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        ε * (n : ℝ) := by
  filter_upwards [dilatedShortErrorFullCircleEnergy_small ε hε,
    eventually_arc_cutoff_bound, Filter.eventually_ge_atTop 2] with n hn hcut hn2
  have hn0 : 0 < n := by omega
  have hB1 : 1 ≤ cutoffB n := by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hmainR : ((512 * (cutoffB n) ^ 2 * logSq n : ℕ) : ℝ) < n := by exact_mod_cast hcut
  have hHr : (cutoffH n : ℝ) / (n : ℝ) < 1 / (2 * (cutoffB n : ℝ)) := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hmul : (cutoffH n : ℝ) * (2 * (cutoffB n : ℝ)) < n := by
      unfold cutoffH
      unfold logSq at hmainR
      convert hmainR using 1 <;> push_cast <;> ring
    have hlt : (cutoffH n : ℝ) < (n : ℝ) / (2 * (cutoffB n : ℝ)) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * cutoffB n)).mpr hmul
    calc
      _ < ((n : ℝ) / (2 * (cutoffB n : ℝ))) / (n : ℝ) :=
        div_lt_div_of_pos_right hlt hnR
      _ = _ := by field_simp
  have hhalf : 1 / (2 * (cutoffB n : ℝ)) ≤ 1 / 2 := by
    have hB : (1 : ℝ) ≤ cutoffB n := by exact_mod_cast hB1
    gcongr
    nlinarith
  have hHn : (cutoffH n : ℝ) / (n : ℝ) ≤ 1 / 2 := hHr.le.trans hhalf
  exact (dilatedShortErrorSkirtEnergy_le_fullCircle n (longModulusCutoff n)
    (longModulusCutoff n) hn0 hHn).trans hn

/-! ### Milestone 126: the model main term after removing its zero mode -/

/-- At the zero denominator cutoff, the large-arc model is the full modeled wide-arc sum. -/
theorem modeledShiftedArcSum_eq_large_zero (model : ℕ → ℕ → ℕ → ℝ → ℂ) (n : ℕ) :
    modeledShiftedArcSum n model = largeModeledShiftedArcSum n 0 model := by
  let S := Finset.Icc 1 (cutoffB n)
  have hS : S.filter (fun q => 0 < q) = S := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    omega
  unfold modeledShiftedArcSum largeModeledShiftedArcSum shiftedArcSum largeShiftedArcSum
    shiftedArcSumFilter
  rw [hS]

/-- The full modeled wide arcs have the previously proved Fourier/sinc expansion. -/
theorem modeledShiftedArcSum_eq_largeModelFourierSum (n : ℕ) (hn : 0 < n) :
    modeledShiftedArcSum n dilatedPrimeModel = largeModelFourierSum n 0 := by
  rw [modeledShiftedArcSum_eq_large_zero]
  exact largeModeledShiftedArcSum_eq_fourier n 0 hn

/-- The full model main-term error is its nonzero-mode residual minus its zero mode. -/
theorem diagonal_sub_modeled_eq_nonzero_sub_zero (n : ℕ) (hn : 0 < n) :
    diagonalSum n - modeledShiftedArcSum n dilatedPrimeModel =
      (diagonalSum n - largeModelNonzeroFourierSum n 0) -
        largeModelZeroFourierSum n 0 := by
  rw [modeledShiftedArcSum_eq_largeModelFourierSum n hn,
    largeModelFourierSum_eq_zero_add_nonzero]
  ring

/-- The remaining main-term input after the model zero mode has been removed. -/
def NonzeroModelMainTerm : Prop :=
  EvenSmall (fun n => diagonalSum n - largeModelNonzeroFourierSum n 0)

/-- The full model zero mode is already small, so only the nonzero model-to-diagonal
estimate remains for the dilated model main term. -/
theorem modelMainTerm_dilatedPrimeModel_of_nonzero
    (hnonzero : NonzeroModelMainTerm) : ModelMainTerm dilatedPrimeModel := by
  have hzero := largeModelZeroFourierSum_small (fun _ => 0)
  intro e he
  obtain ⟨N, hN⟩ := hnonzero (e / 2) (half_pos he)
  obtain ⟨N₀, h₀⟩ := hzero (e / 2) (half_pos he)
  refine ⟨max 1 (max N N₀), fun n hn heven => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnN₀ : N₀ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  change ‖diagonalSum n - modeledShiftedArcSum n dilatedPrimeModel‖ ≤ e * (n : ℝ)
  rw [diagonal_sub_modeled_eq_nonzero_sub_zero n (by omega)]
  calc
    _ ≤ ‖diagonalSum n - largeModelNonzeroFourierSum n 0‖ +
        ‖largeModelZeroFourierSum n 0‖ := norm_sub_le ..
    _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) :=
      add_le_add (hN n hnN heven) (h₀ n hnN₀ heven)
    _ = e * (n : ℝ) := by ring

/-! ### Milestone 127: the diagonal as an exact atom quadruple -/

/-- Full-circle orthogonality extracts the diagonal of the weighted atom expansion. -/
theorem diagonalSum_eq_dilated_quadruple (n : ℕ) :
    diagonalSum n =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ((lowMoebiusWeight (cutoffU n) a : ℂ) *
            (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
            ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
              ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
                if a * j + a' * k = n then
                  (ArithmeticFunction.vonMangoldt j : ℂ) *
                    (ArithmeticFunction.vonMangoldt k : ℂ)
                else 0 := by
  classical
  rw [← integral_sq_phase_eq_diagonal n]
  simp_rw [plainPolynomial_sq_dilated_expand]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro a _ha
    exact ((by
      unfold phase
      fun_prop : Continuous fun t : ℝ =>
        ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ((lowMoebiusWeight (cutoffU n) a : ℂ) *
            (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
            ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
              ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
                ((ArithmeticFunction.vonMangoldt j : ℂ) *
                  (ArithmeticFunction.vonMangoldt k : ℂ)) *
                  phase (((((a * j : ℕ) : ℝ) + ((a' * k : ℕ) : ℝ) - (n : ℝ))) * t))
      |>.intervalIntegrable 0 1 : IntervalIntegrable _ MeasureTheory.volume 0 1)
  apply Finset.sum_congr rfl
  intro a _ha
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro a' _ha'
    exact ((by
      unfold phase
      fun_prop : Continuous fun t : ℝ =>
        ((lowMoebiusWeight (cutoffU n) a : ℂ) *
          (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
          ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
            ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
              ((ArithmeticFunction.vonMangoldt j : ℂ) *
                (ArithmeticFunction.vonMangoldt k : ℂ)) *
                phase (((((a * j : ℕ) : ℝ) + ((a' * k : ℕ) : ℝ) - (n : ℝ))) * t))
      |>.intervalIntegrable 0 1 : IntervalIntegrable _ MeasureTheory.volume 0 1)
  apply Finset.sum_congr rfl
  intro a' _ha'
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  swap
  · intro j _hj
    exact ((by
      unfold phase
      fun_prop : Continuous fun t : ℝ =>
        ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
          ((ArithmeticFunction.vonMangoldt j : ℂ) *
            (ArithmeticFunction.vonMangoldt k : ℂ)) *
            phase (((((a * j : ℕ) : ℝ) + ((a' * k : ℕ) : ℝ) - (n : ℝ))) * t))
      |>.intervalIntegrable 0 1 : IntervalIntegrable _ MeasureTheory.volume 0 1)
  apply congrArg (fun z : ℂ =>
    ((lowMoebiusWeight (cutoffU n) a : ℂ) *
      (lowMoebiusWeight (cutoffU n) a' : ℂ)) * z)
  apply Finset.sum_congr rfl
  intro j _hj
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro k _hk
    exact ((by
      unfold phase
      fun_prop : Continuous fun t : ℝ =>
        ((ArithmeticFunction.vonMangoldt j : ℂ) *
          (ArithmeticFunction.vonMangoldt k : ℂ)) *
          phase (((((a * j : ℕ) : ℝ) + ((a' * k : ℕ) : ℝ) - (n : ℝ))) * t))
      |>.intervalIntegrable 0 1 : IntervalIntegrable _ MeasureTheory.volume 0 1)
  apply Finset.sum_congr rfl
  intro k _hk
  rw [intervalIntegral.integral_const_mul]
  have hcast : (((a * j : ℕ) : ℝ) + ((a' * k : ℕ) : ℝ) - (n : ℝ)) =
      (((((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) : ℤ)) : ℝ) := by
    push_cast
    ring
  rw [hcast, integral_phase_int]
  by_cases hdiag : a * j + a' * k = n
  · have hz : (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) = 0 := by
      omega
    rw [if_pos hz, if_pos hdiag, mul_one]
  · have hz : (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) ≠ 0 := by
      intro hz
      apply hdiag
      omega
    rw [if_neg hz, if_neg hdiag, mul_zero]

/-! ### Milestone 128: nonzero model in the diagonal atom variables -/

/-- Coefficient of frequency `a*j` in the dilated model, combining the long kernel and
its subtracted short truncation without an auxiliary branch index. -/
def dilatedModelAtomScalar (n q a j : ℕ) : ℂ :=
  (if j ≤ n / a then
      (lowMoebiusWeight (cutoffU n) a : ℂ) *
        ((ArithmeticFunction.moebius (dilatedModulus q a) : ℂ) /
          (dilatedModulus q a).totient)
    else 0) -
    (if j ≤ cutoffU n then
      (lowMoebiusWeight (cutoffU n) a : ℂ) *
        ((ArithmeticFunction.moebius (dilatedModulus q a) : ℂ) /
          (dilatedModulus q a).totient)
    else 0)

/-- Summing the old long/short branch coefficient gives the atom coefficient. -/
theorem sum_dilatedModelScalar_branches (n q a j : ℕ) :
    (∑ b ∈ Finset.range 2, dilatedModelScalar n q ((a, b), j)) =
      dilatedModelAtomScalar n q a j := by
  rw [show Finset.range 2 = {0, 1} by decide]
  by_cases hlong : j ≤ n / a <;> by_cases hshort : j ≤ cutoffU n <;>
    simp [dilatedModelScalar, dilatedModelAtomScalar, hlong, hshort]

/-- A pair of old branch sums factors into the two atom coefficients. -/
theorem sum_dilatedModelScalar_pair (n q a j a' k : ℕ) (C : ℂ) :
    (∑ b ∈ Finset.range 2, ∑ b' ∈ Finset.range 2,
      dilatedModelScalar n q ((a, b), j) *
        dilatedModelScalar n q ((a', b'), k) * C) =
      dilatedModelAtomScalar n q a j * dilatedModelAtomScalar n q a' k * C := by
  calc
    _ = (∑ b ∈ Finset.range 2, ∑ b' ∈ Finset.range 2,
        dilatedModelScalar n q ((a, b), j) *
          dilatedModelScalar n q ((a', b'), k)) * C := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _hb
      rw [Finset.sum_mul]
    _ = (∑ b ∈ Finset.range 2, dilatedModelScalar n q ((a, b), j)) *
        (∑ b' ∈ Finset.range 2, dilatedModelScalar n q ((a', b'), k)) * C := by
      rw [Finset.sum_mul_sum]
    _ = _ := by
      rw [sum_dilatedModelScalar_branches, sum_dilatedModelScalar_branches]

/-- Pointwise branch-to-atom identity after reindexing the two old model indices. -/
theorem largeModelNonzeroBranchSum_eq_atom (n q a j a' k : ℕ) :
    (∑ b ∈ Finset.range 2, ∑ b' ∈ Finset.range 2,
      if dilatedModelFrequency ((a, b), j) + dilatedModelFrequency ((a', b'), k) - (n : ℤ) ≠ 0 then
        dilatedModelScalar n q ((a, b), j) * dilatedModelScalar n q ((a', b'), k) *
          ramanujanPhase q (-(n : ℝ)) *
          wideArcModeKernel n q
            (dilatedModelFrequency ((a, b), j) + dilatedModelFrequency ((a', b'), k) - (n : ℤ))
      else 0) =
      if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) ≠ 0 then
        dilatedModelAtomScalar n q a j * dilatedModelAtomScalar n q a' k *
          ramanujanPhase q (-(n : ℝ)) *
          wideArcModeKernel n q
            (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))
      else 0 := by
  classical
  simp only [dilatedModelFrequency, Nat.cast_mul]
  split_ifs with h
  · simpa only [mul_assoc, Nat.cast_mul] using sum_dilatedModelScalar_pair n q a j a' k
      (ramanujanPhase q (-(n : ℝ)) *
        wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)))
  · simp

/-- The nonzero model Fourier sum in the same atom variables as the diagonal quadruple.
The coefficients and the nonzero condition remain signed; no norm or absolute value is
introduced. -/
theorem largeModelNonzeroFourierSum_eq_atomQuadruple (n R : ℕ) :
    largeModelNonzeroFourierSum n R =
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
            ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
              if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) ≠ 0 then
                dilatedModelAtomScalar n q a j * dilatedModelAtomScalar n q a' k *
                  ramanujanPhase q (-(n : ℝ)) *
                  wideArcModeKernel n q
                    (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))
              else 0 := by
  classical
  unfold largeModelNonzeroFourierSum dilatedModelIndexSet
  simp_rw [Finset.sum_product]
  simp_rw [Finset.sum_comm (s := Finset.range 2) (t := Finset.range (n + 1))]
  simp_rw [Finset.sum_comm (s := Finset.range 2)
    (t := Finset.Icc (cutoffU n + 1) (lowCut n))]
  simp_rw [Finset.sum_comm (s := Finset.range (n + 1))
    (t := Finset.Icc (cutoffU n + 1) (lowCut n))]
  simp_rw [Finset.sum_comm (s := Finset.range 2) (t := Finset.range (n + 1))]
  apply Finset.sum_congr rfl
  intro q _hq
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro a' _ha'
  apply Finset.sum_congr rfl
  intro j _hj
  apply Finset.sum_congr rfl
  intro k _hk
  exact largeModelNonzeroBranchSum_eq_atom n q a j a' k

/-! ### Milestone 129: explicit singular kernels for the nonzero model -/

/-- The long-minus-short support factor attached to one atom frequency. -/
def dilatedModelSupport (n a j : ℕ) : ℂ :=
  (if j ≤ n / a then 1 else 0) - (if j ≤ cutoffU n then 1 else 0)

/-- The local Möbius/totient factor at a reduced dilated modulus. -/
def dilatedModelLocalFactor (q a : ℕ) : ℂ :=
  (ArithmeticFunction.moebius (dilatedModulus q a) : ℂ) /
    (dilatedModulus q a).totient

/-- The atom coefficient factors into its Möbius weight, reduced local factor, and support. -/
theorem dilatedModelAtomScalar_eq_factor (n q a j : ℕ) :
    dilatedModelAtomScalar n q a j =
      (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedModelLocalFactor q a *
        dilatedModelSupport n a j := by
  unfold dilatedModelAtomScalar dilatedModelSupport dilatedModelLocalFactor
  by_cases hlong : j ≤ n / a <;> by_cases hshort : j ≤ cutoffU n <;>
    simp [hlong, hshort]

/-- Arithmetic factor of an atom pair at one denominator, including the signed Ramanujan
phase of the target. -/
def dilatedModelArithmeticPair (n q a a' : ℕ) : ℂ :=
  ((lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedModelLocalFactor q a) *
    ((lowMoebiusWeight (cutoffU n) a' : ℂ) * dilatedModelLocalFactor q a') *
    ramanujanPhase q (-(n : ℝ))

/-- The denominator sum carrying the singular-series arithmetic and the archimedean sinc
factor of one nonzero atom-frequency pair. -/
def dilatedModelSingularKernel (n R a a' : ℕ) (j k : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))

/-- The full nonzero model is a sum of support factors times explicit singular kernels.
In particular, at `R = 0` this covers every modeled wide arc. -/
theorem largeModelNonzeroFourierSum_eq_singularKernel (n R : ℕ) :
    largeModelNonzeroFourierSum n R =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) ≠ 0 then
              dilatedModelSupport n a j * dilatedModelSupport n a' k *
                dilatedModelSingularKernel n R a a' j k
            else 0 := by
  classical
  rw [largeModelNonzeroFourierSum_eq_atomQuadruple]
  simp_rw [Finset.sum_comm (s := (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q))
    (t := Finset.Icc (cutoffU n + 1) (lowCut n))]
  simp_rw [Finset.sum_comm (s := (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q))
    (t := Finset.range (n + 1))]
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro a' _ha'
  apply Finset.sum_congr rfl
  intro j _hj
  apply Finset.sum_congr rfl
  intro k _hk
  split_ifs with h
  · unfold dilatedModelSingularKernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _hq
    rw [dilatedModelAtomScalar_eq_factor, dilatedModelAtomScalar_eq_factor]
    unfold dilatedModelArithmeticPair
    ring
  · simp

/-! ### Milestone 130: local arithmetic bounds for the singular kernel -/

/-- The long-minus-short support factor has norm at most one. -/
theorem dilatedModelSupport_norm_le (n a j : ℕ) :
    ‖dilatedModelSupport n a j‖ ≤ 1 := by
  unfold dilatedModelSupport
  by_cases hlong : j ≤ n / a <;> by_cases hshort : j ≤ cutoffU n <;>
    simp [hlong, hshort]

/-- A reduced local Möbius/totient factor is bounded by the reciprocal totient. -/
theorem dilatedModelLocalFactor_norm_le (q a : ℕ) (hq : 0 < q) :
    ‖dilatedModelLocalFactor q a‖ ≤ 1 / ((dilatedModulus q a).totient : ℝ) := by
  let r := dilatedModulus q a
  have hr : 0 < r := (dilatedModulus_pos_dvd hq a).1
  have hφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  have hμ : ‖(ArithmeticFunction.moebius r : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
  rw [dilatedModelLocalFactor, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right hμ hφ.le

/-- Sharp arithmetic cap at one denominator, retaining the target gcd and both reduced
reciprocal totients. -/
theorem dilatedModelArithmeticPair_norm_le (n q a a' : ℕ) (hq : 0 < q) :
    ‖dilatedModelArithmeticPair n q a a'‖ ≤
      (|lowMoebiusWeight (cutoffU n) a| /
          ((dilatedModulus q a).totient : ℝ)) *
        (|lowMoebiusWeight (cutoffU n) a'| /
          ((dilatedModulus q a').totient : ℝ)) *
        (q.gcd n : ℝ) := by
  have hram : ‖ramanujanPhase q (-(n : ℝ))‖ ≤ (q.gcd n : ℝ) := by
    simpa using ramanujanPhase_int_norm_le_gcd q (-(n : ℤ))
  have hloc := dilatedModelLocalFactor_norm_le q a hq
  have hloc' := dilatedModelLocalFactor_norm_le q a' hq
  have hprod : |lowMoebiusWeight (cutoffU n) a| * ‖dilatedModelLocalFactor q a‖ ≤
      |lowMoebiusWeight (cutoffU n) a| / ((dilatedModulus q a).totient : ℝ) := by
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hloc (abs_nonneg (lowMoebiusWeight (cutoffU n) a))
  have hprod' : |lowMoebiusWeight (cutoffU n) a'| * ‖dilatedModelLocalFactor q a'‖ ≤
      |lowMoebiusWeight (cutoffU n) a'| / ((dilatedModulus q a').totient : ℝ) := by
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hloc' (abs_nonneg (lowMoebiusWeight (cutoffU n) a'))
  unfold dilatedModelArithmeticPair
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul hprod hprod' (by positivity) (by positivity)) hram
    (norm_nonneg _) (by positivity)

/-! ### Milestone 131: classical coefficient on atom-coprime moduli -/

/-- The two library implementations of the Ramanujan sum are identical. -/
theorem goldbachExplicit_ram_eq (q h : ℕ) :
    GoldbachExplicitModeledMajor.ram q h = GoldbachMajorArc.ram q h := by
  unfold GoldbachExplicitModeledMajor.ram GoldbachMajorArc.ram
  apply Finset.sum_congr rfl
  intro a _ha
  unfold GoldbachExplicitModeledMajor.phase GoldbachMajorArc.phase
  congr 1

/-- When both atoms are coprime to the denominator, the dilated arithmetic pair is exactly
the classical major-arc coefficient times the two truncated Möbius weights. -/
theorem dilatedModelArithmeticPair_eq_coefficient_of_coprime
    (n q a a' : ℕ) (ha : a.Coprime q) (ha' : a'.Coprime q) :
    dilatedModelArithmeticPair n q a a' =
      (lowMoebiusWeight (cutoffU n) a : ℂ) *
        (lowMoebiusWeight (cutoffU n) a' : ℂ) *
        GoldbachExplicitModeledMajor.coefficient q n := by
  unfold dilatedModelArithmeticPair dilatedModelLocalFactor dilatedModulus
  rw [ha.gcd_eq_one, ha'.gcd_eq_one]
  simp only [Nat.div_one]
  rw [ramanujanPhase_neg_nat_eq_conj_ram]
  unfold GoldbachExplicitModeledMajor.coefficient
  simp_rw [goldbachExplicit_ram_eq]
  rw [goldbachRam_one_eq_moebius]
  ring

/-- On atom-coprime positive moduli, the real arithmetic pair is the classical BandTail
harmonic coefficient, including its real truncated-Möbius multiplier. -/
theorem dilatedModelArithmeticPair_re_of_coprime
    (n q a a' : ℕ) (hq : 0 < q) (ha : a.Coprime q) (ha' : a'.Coprime q) :
    (dilatedModelArithmeticPair n q a a').re =
      (lowMoebiusWeight (cutoffU n) a * lowMoebiusWeight (cutoffU n) a') *
        (BandTail.F n q / (q : ℝ)) := by
  rw [dilatedModelArithmeticPair_eq_coefficient_of_coprime n q a a' ha ha']
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  rw [GoldbachGRHSignedModel.coefficient_re_eq n q hq]
  simp [Complex.mul_im]

/-! ### Milestone 132: multiplicativity of the weight-free reduced pair -/

/-- Reduced dilated moduli multiply over coprime original moduli. -/
theorem dilatedModulus_mul_of_coprime {q r : ℕ} (a : ℕ) (hc : q.Coprime r) :
    dilatedModulus (q * r) a = dilatedModulus q a * dilatedModulus r a := by
  unfold dilatedModulus
  rw [hc.gcd_mul a]
  exact (Nat.div_mul_div_comm (Nat.gcd_dvd_right a q) (Nat.gcd_dvd_right a r)).symm

/-- The local Möbius/totient factor is multiplicative over coprime original moduli. -/
theorem dilatedModelLocalFactor_mul_of_coprime {q r : ℕ} (a : ℕ)
    (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) :
    dilatedModelLocalFactor (q * r) a =
      dilatedModelLocalFactor q a * dilatedModelLocalFactor r a := by
  have hcop : (dilatedModulus q a).Coprime (dilatedModulus r a) :=
    (hc.coprime_dvd_left (dilatedModulus_pos_dvd hq a).2).coprime_dvd_right
      (dilatedModulus_pos_dvd hr a).2
  unfold dilatedModelLocalFactor
  rw [dilatedModulus_mul_of_coprime a hc]
  rw [Nat.totient_mul hcop,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  push_cast
  rw [div_mul_div_comm]

/-- The negative-target Ramanujan phase is multiplicative over coprime moduli. -/
theorem ramanujanPhase_neg_nat_mul_of_coprime (n : ℕ) {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) :
    ramanujanPhase (q * r) (-(n : ℝ)) =
      ramanujanPhase q (-(n : ℝ)) * ramanujanPhase r (-(n : ℝ)) := by
  simp_rw [ramanujanPhase_neg_nat_eq_conj_ram]
  rw [GoldbachMajorArc.ram_mul hq hr hc, map_mul]

/-- Reduced arithmetic pair with the fixed truncated-Möbius weights deliberately removed. -/
def dilatedModelReducedPair (n q a a' : ℕ) : ℂ :=
  dilatedModelLocalFactor q a * dilatedModelLocalFactor q a' *
    ramanujanPhase q (-(n : ℝ))

/-- The weight-free reduced pair is multiplicative over coprime original moduli. -/
theorem dilatedModelReducedPair_mul_of_coprime (n : ℕ) {q r : ℕ} (a a' : ℕ)
    (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) :
    dilatedModelReducedPair n (q * r) a a' =
      dilatedModelReducedPair n q a a' * dilatedModelReducedPair n r a a' := by
  unfold dilatedModelReducedPair
  rw [dilatedModelLocalFactor_mul_of_coprime a hq hr hc,
    dilatedModelLocalFactor_mul_of_coprime a' hq hr hc,
    ramanujanPhase_neg_nat_mul_of_coprime n hq hr hc]
  ring

/-- The arithmetic pair is its fixed Möbius-weight product times the multiplicative
reduced pair. -/
theorem dilatedModelArithmeticPair_eq_weights_mul_reducedPair (n q a a' : ℕ) :
    dilatedModelArithmeticPair n q a a' =
      ((lowMoebiusWeight (cutoffU n) a : ℂ) *
        (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
        dilatedModelReducedPair n q a a' := by
  unfold dilatedModelArithmeticPair dilatedModelReducedPair
  ring

/-! ### Milestone 133: generic prime factors and their finite products -/

/-- At a prime dividing neither atom, the dilated arithmetic pair is the fixed weight product
times the classical local Goldbach coefficient. -/
theorem dilatedModelArithmeticPair_prime_of_not_dvd
    (n p a a' : ℕ) (hp : p.Prime) (hpa : ¬ p ∣ a) (hpa' : ¬ p ∣ a') :
    dilatedModelArithmeticPair n p a a' =
      ((lowMoebiusWeight (cutoffU n) a : ℂ) *
        (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
        (GoldbachExplicitModeledMajor.localCoefficient p n : ℂ) := by
  have ha : a.Coprime p := (hp.coprime_iff_not_dvd.mpr hpa).symm
  have ha' : a'.Coprime p := (hp.coprime_iff_not_dvd.mpr hpa').symm
  rw [dilatedModelArithmeticPair_eq_coefficient_of_coprime n p a a' ha ha',
    GoldbachExplicitModeledMajor.coefficient_prime hp]

/-- Finite product of the generic prime factors.  The fixed Möbius weights occur once,
outside the product of classical local coefficients. -/
theorem dilatedModelArithmeticPair_prod_primes_of_not_dvd
    (n a a' : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hpa : ∀ p ∈ s, ¬ p ∣ a) (hpa' : ∀ p ∈ s, ¬ p ∣ a') :
    dilatedModelArithmeticPair n (∏ p ∈ s, p) a a' =
      ((lowMoebiusWeight (cutoffU n) a : ℂ) *
        (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
        ∏ p ∈ s, (GoldbachExplicitModeledMajor.localCoefficient p n : ℂ) := by
  have ha : a.Coprime (∏ p ∈ s, p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((hs p hp).coprime_iff_not_dvd.mpr (hpa p hp)).symm
  have ha' : a'.Coprime (∏ p ∈ s, p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((hs p hp).coprime_iff_not_dvd.mpr (hpa' p hp)).symm
  rw [dilatedModelArithmeticPair_eq_coefficient_of_coprime n (∏ p ∈ s, p) a a' ha ha',
    GoldbachExplicitModeledMajor.coefficient_prime_product n s hs]
  push_cast
  rfl

/-! ### Milestone 134: complete prime-local classification -/

/-- If `p` divides the atom, the reduced local factor at `p` is one. -/
theorem dilatedModelLocalFactor_prime_of_dvd {p a : ℕ} (hp : p.Prime) (hpa : p ∣ a) :
    dilatedModelLocalFactor p a = 1 := by
  simp [dilatedModelLocalFactor, dilatedModulus, Nat.gcd_eq_right hpa, Nat.div_self hp.pos]

/-- If `p` does not divide the atom, the reduced local factor is `-1/(p-1)`. -/
theorem dilatedModelLocalFactor_prime_of_not_dvd {p a : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) :
    dilatedModelLocalFactor p a = -(1 / ((p : ℂ) - 1)) := by
  have hcop : a.Coprime p := (hp.coprime_iff_not_dvd.mpr hpa).symm
  rw [dilatedModelLocalFactor, dilatedModulus, hcop.gcd_eq_one, Nat.div_one,
    Nat.totient_prime hp, ArithmeticFunction.moebius_apply_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  push_cast
  ring

/-- Explicit Ramanujan phase at a prime. -/
theorem ramanujanPhase_prime (n p : ℕ) (hp : p.Prime) :
    ramanujanPhase p (-(n : ℝ)) = if p ∣ n then (p : ℂ) - 1 else -1 := by
  rw [ramanujanPhase_neg_nat_eq_conj_ram, GoldbachMajorArc.ram_prime hp]
  by_cases hpn : p ∣ n <;> simp [hpn]

/-- Complete real factor at a prime, including both atom-exceptional cases. -/
def dilatedModelPrimeFactor (n p a a' : ℕ) : ℝ :=
  if p ∣ a then
    if p ∣ a' then
      if p ∣ n then (p : ℝ) - 1 else -1
    else
      if p ∣ n then -1 else 1 / ((p : ℝ) - 1)
  else
    if p ∣ a' then
      if p ∣ n then -1 else 1 / ((p : ℝ) - 1)
    else
      GoldbachExplicitModeledMajor.localCoefficient p n

/-- At every prime, the arithmetic pair is the fixed weight product times the explicit local
factor, whether zero, one, or both atoms are divisible by the prime. -/
theorem dilatedModelArithmeticPair_prime (n p a a' : ℕ) (hp : p.Prime) :
    dilatedModelArithmeticPair n p a a' =
      ((lowMoebiusWeight (cutoffU n) a : ℂ) *
        (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
        (dilatedModelPrimeFactor n p a a' : ℂ) := by
  rw [dilatedModelArithmeticPair_eq_weights_mul_reducedPair]
  unfold dilatedModelReducedPair
  have hpC : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  by_cases hpa : p ∣ a <;> by_cases hpa' : p ∣ a' <;> by_cases hpn : p ∣ n <;>
    simp [dilatedModelPrimeFactor, GoldbachExplicitModeledMajor.localCoefficient,
      hpa, hpa', hpn, dilatedModelLocalFactor_prime_of_dvd hp,
      dilatedModelLocalFactor_prime_of_not_dvd hp,
      ramanujanPhase_prime n p hp] <;>
    field_simp [hpC] <;> tauto

/-! ### Milestone 135: squarefree Euler-product assembly -/

/-- Prime-local formula for the weight-free reduced pair. -/
theorem dilatedModelReducedPair_prime (n p a a' : ℕ) (hp : p.Prime) :
    dilatedModelReducedPair n p a a' = (dilatedModelPrimeFactor n p a a' : ℂ) := by
  unfold dilatedModelReducedPair
  have hpC : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  by_cases hpa : p ∣ a <;> by_cases hpa' : p ∣ a' <;> by_cases hpn : p ∣ n <;>
    simp [dilatedModelPrimeFactor, GoldbachExplicitModeledMajor.localCoefficient,
      hpa, hpa', hpn, dilatedModelLocalFactor_prime_of_dvd hp,
      dilatedModelLocalFactor_prime_of_not_dvd hp,
      ramanujanPhase_prime n p hp] <;>
    field_simp [hpC] <;> tauto

/-- The weight-free reduced pair multiplies over any finite set of distinct primes. -/
theorem dilatedModelReducedPair_prod_primes (n a a' : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    dilatedModelReducedPair n (∏ p ∈ s, p) a a' =
      ∏ p ∈ s, dilatedModelReducedPair n p a a' := by
  induction s using Finset.induction_on with
  | empty => simp [dilatedModelReducedPair, dilatedModelLocalFactor, dilatedModulus,
      ramanujanPhase, phase]
  | @insert p s hp ih =>
    have hprime := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      dilatedModelReducedPair_mul_of_coprime n a a' hprime.pos
        (Finset.prod_pos fun r hr => (hs' r hr).pos) hcop,
      ih hs']

/-- The reduced pair on a squarefree modulus is the product of its explicit prime factors. -/
theorem dilatedModelReducedPair_primeFactors (n q a a' : ℕ) (hsq : Squarefree q) :
    dilatedModelReducedPair n q a a' =
      ∏ p ∈ q.primeFactors, (dilatedModelPrimeFactor n p a a' : ℂ) := by
  calc
    _ = dilatedModelReducedPair n (∏ p ∈ q.primeFactors, p) a a' := by
      rw [Nat.prod_primeFactors_of_squarefree hsq]
    _ = ∏ p ∈ q.primeFactors, dilatedModelReducedPair n p a a' :=
      dilatedModelReducedPair_prod_primes n a a' q.primeFactors
        (fun p hp => Nat.prime_of_mem_primeFactors hp)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      exact dilatedModelReducedPair_prime n p a a' (Nat.prime_of_mem_primeFactors hp)

/-- On every squarefree modulus, the arithmetic pair is the fixed Möbius-weight product
times the explicit finite Euler product. -/
theorem dilatedModelArithmeticPair_of_squarefree (n q a a' : ℕ) (hsq : Squarefree q) :
    dilatedModelArithmeticPair n q a a' =
      ((lowMoebiusWeight (cutoffU n) a : ℂ) *
        (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
        ∏ p ∈ q.primeFactors, (dilatedModelPrimeFactor n p a a' : ℂ) := by
  rw [dilatedModelArithmeticPair_eq_weights_mul_reducedPair,
    dilatedModelReducedPair_primeFactors n q a a' hsq]

/-! ### Milestone 136: squarefree and higher-prime-power singular kernels -/

/-- Singular kernel restricted to squarefree moduli. -/
def dilatedModelSquarefreeSingularKernel (n R a a' : ℕ) (j k : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q ∧ Squarefree q),
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))

/-- Singular kernel restricted to non-squarefree moduli. -/
def dilatedModelHigherPowerSingularKernel (n R a a' : ℕ) (j k : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q ∧ ¬Squarefree q),
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))

/-- The complete singular kernel is the squarefree part plus the higher-prime-power part. -/
theorem dilatedModelSingularKernel_eq_squarefree_add_higherPower (n R a a' : ℕ) (j k : ℕ) :
    dilatedModelSingularKernel n R a a' j k =
      dilatedModelSquarefreeSingularKernel n R a a' j k +
        dilatedModelHigherPowerSingularKernel n R a a' j k := by
  classical
  let S := (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q)
  let f : ℕ → ℂ := fun q =>
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))
  have hsq : dilatedModelSquarefreeSingularKernel n R a a' j k =
      ∑ q ∈ S.filter (fun q => Squarefree q), f q := by
    unfold dilatedModelSquarefreeSingularKernel S f
    apply Finset.sum_congr
    · ext q
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      tauto
    · intro q _hq
      rfl
  have hhp : dilatedModelHigherPowerSingularKernel n R a a' j k =
      ∑ q ∈ S.filter (fun q => ¬Squarefree q), f q := by
    unfold dilatedModelHigherPowerSingularKernel S f
    apply Finset.sum_congr
    · ext q
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      tauto
    · intro q _hq
      rfl
  rw [hsq, hhp]
  exact (Finset.sum_filter_add_sum_filter_not S (fun q => Squarefree q) f).symm

/-- The squarefree singular kernel has an explicit finite Euler product at every modulus. -/
theorem dilatedModelSquarefreeSingularKernel_eq_eulerSum (n R a a' : ℕ) (j k : ℕ) :
    dilatedModelSquarefreeSingularKernel n R a a' j k =
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q ∧ Squarefree q),
        (((lowMoebiusWeight (cutoffU n) a : ℂ) *
          (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
          (∏ p ∈ q.primeFactors, (dilatedModelPrimeFactor n p a a' : ℂ))) *
          wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) := by
  classical
  unfold dilatedModelSquarefreeSingularKernel
  apply Finset.sum_congr rfl
  intro q hq
  rw [dilatedModelArithmeticPair_of_squarefree n q a a' (Finset.mem_filter.mp hq).2.2]

/-! ### Milestone 137: the atom-coprime singular kernel is entirely squarefree -/

/-- Singular kernel restricted to moduli coprime to both atoms. -/
def dilatedModelCoprimeSingularKernel (n R a a' : ℕ) (j k : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter
      (fun q => R < q ∧ a.Coprime q ∧ a'.Coprime q),
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))

/-- Non-squarefree part of the atom-coprime singular kernel. -/
def dilatedModelCoprimeHigherPowerSingularKernel (n R a a' : ℕ) (j k : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter
      (fun q => R < q ∧ a.Coprime q ∧ a'.Coprime q ∧ ¬Squarefree q),
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))

/-- Non-squarefree moduli contribute zero when both atoms are coprime to the modulus. -/
theorem dilatedModelCoprimeHigherPowerSingularKernel_eq_zero (n R a a' : ℕ) (j k : ℕ) :
    dilatedModelCoprimeHigherPowerSingularKernel n R a a' j k = 0 := by
  classical
  unfold dilatedModelCoprimeHigherPowerSingularKernel
  apply Finset.sum_eq_zero
  intro q hq
  obtain ⟨hqIcc, hqR, hac, hac', hnsq⟩ := Finset.mem_filter.mp hq
  have hq0 : 0 < q := (Finset.mem_Icc.mp hqIcc).1
  rw [dilatedModelArithmeticPair_eq_coefficient_of_coprime n q a a' hac hac',
    GoldbachExplicitModeledMajor.coefficient_not_squarefree n hq0 hnsq]
  ring

/-- The atom-coprime singular kernel is exactly its squarefree part. -/
theorem dilatedModelCoprimeSingularKernel_eq_squarefree (n R a a' : ℕ) (j k : ℕ) :
    dilatedModelCoprimeSingularKernel n R a a' j k =
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter
        (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q),
        dilatedModelArithmeticPair n q a a' *
          wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) := by
  classical
  let S := (Finset.Icc 1 (cutoffB n)).filter
    (fun q => R < q ∧ a.Coprime q ∧ a'.Coprime q)
  let f : ℕ → ℂ := fun q =>
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun q => Squarefree q) f
  have hzero : (∑ q ∈ S.filter (fun q => ¬Squarefree q), f q) = 0 := by
    have hz := dilatedModelCoprimeHigherPowerSingularKernel_eq_zero n R a a' j k
    unfold dilatedModelCoprimeHigherPowerSingularKernel at hz
    simpa only [S, f, Finset.filter_filter, and_assoc] using hz
  rw [hzero, add_zero] at hsplit
  unfold dilatedModelCoprimeSingularKernel
  simpa only [S, f, Finset.filter_filter, and_assoc] using hsplit.symm

/-! ### Milestone 138: coprime and exceptional global singular kernels -/

/-- The atom-coprime kernel, restricted to its surviving squarefree moduli. -/
def dilatedModelCoprimeSquarefreeSingularKernel (n R a a' : ℕ) (j k : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter
      (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q),
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))

/-- Squarefree moduli sharing a prime with at least one of the two atoms. -/
def dilatedModelExceptionalSquarefreeSingularKernel (n R a a' : ℕ) (j k : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter
      (fun q => (R < q ∧ ¬(a.Coprime q ∧ a'.Coprime q)) ∧ Squarefree q),
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))

/-- Higher-prime-power moduli sharing a prime with at least one of the two atoms. -/
def dilatedModelExceptionalHigherPowerSingularKernel (n R a a' : ℕ) (j k : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter
      (fun q => (R < q ∧ ¬(a.Coprime q ∧ a'.Coprime q)) ∧ ¬Squarefree q),
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))

/-- On atom-coprime moduli, M137 identifies the complete kernel with its squarefree part. -/
theorem dilatedModelCoprimeSquarefreeSingularKernel_eq_coprime
    (n R a a' : ℕ) (j k : ℕ) :
    dilatedModelCoprimeSquarefreeSingularKernel n R a a' j k =
      dilatedModelCoprimeSingularKernel n R a a' j k := by
  unfold dilatedModelCoprimeSquarefreeSingularKernel
  exact (dilatedModelCoprimeSingularKernel_eq_squarefree n R a a' j k).symm

/-- The exceptional squarefree kernel retains its explicit finite Euler products. -/
theorem dilatedModelExceptionalSquarefreeSingularKernel_eq_eulerSum
    (n R a a' : ℕ) (j k : ℕ) :
    dilatedModelExceptionalSquarefreeSingularKernel n R a a' j k =
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter
          (fun q => (R < q ∧ ¬(a.Coprime q ∧ a'.Coprime q)) ∧ Squarefree q),
        (((lowMoebiusWeight (cutoffU n) a : ℂ) *
          (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
          (∏ p ∈ q.primeFactors, (dilatedModelPrimeFactor n p a a' : ℂ))) *
          wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) := by
  classical
  unfold dilatedModelExceptionalSquarefreeSingularKernel
  apply Finset.sum_congr rfl
  intro q hq
  rw [dilatedModelArithmeticPair_of_squarefree n q a a' (Finset.mem_filter.mp hq).2.2]

/-- Exact global denominator partition.  Atom-coprime moduli contribute only their squarefree
part; every remaining modulus is either exceptionally squarefree or an exceptional higher power. -/
theorem dilatedModelSingularKernel_eq_coprimeSquarefree_add_exceptional
    (n R a a' : ℕ) (j k : ℕ) :
    dilatedModelSingularKernel n R a a' j k =
      dilatedModelCoprimeSquarefreeSingularKernel n R a a' j k +
        dilatedModelExceptionalSquarefreeSingularKernel n R a a' j k +
        dilatedModelExceptionalHigherPowerSingularKernel n R a a' j k := by
  classical
  let S := (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q)
  let C := fun q => a.Coprime q ∧ a'.Coprime q
  let f : ℕ → ℂ := fun q =>
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))
  have hmain : dilatedModelSingularKernel n R a a' j k = ∑ q ∈ S, f q := by
    rfl
  have hcop : dilatedModelCoprimeSingularKernel n R a a' j k =
      ∑ q ∈ S.filter C, f q := by
    unfold dilatedModelCoprimeSingularKernel S C f
    apply Finset.sum_congr
    · ext q
      simp only [Finset.mem_filter, Finset.mem_Icc]
      tauto
    · intro q _hq
      rfl
  have hcopSq : dilatedModelCoprimeSquarefreeSingularKernel n R a a' j k =
      ∑ q ∈ (S.filter C).filter (fun q => Squarefree q), f q := by
    unfold dilatedModelCoprimeSquarefreeSingularKernel S C f
    apply Finset.sum_congr
    · ext q
      simp only [Finset.mem_filter, Finset.mem_Icc]
      tauto
    · intro q _hq
      rfl
  have hexcSq : dilatedModelExceptionalSquarefreeSingularKernel n R a a' j k =
      ∑ q ∈ (S.filter (fun q => ¬C q)).filter (fun q => Squarefree q), f q := by
    unfold dilatedModelExceptionalSquarefreeSingularKernel S C f
    apply Finset.sum_congr
    · ext q
      simp only [Finset.mem_filter, Finset.mem_Icc]
      tauto
    · intro q _hq
      rfl
  have hexcHp : dilatedModelExceptionalHigherPowerSingularKernel n R a a' j k =
      ∑ q ∈ (S.filter (fun q => ¬C q)).filter (fun q => ¬Squarefree q), f q := by
    unfold dilatedModelExceptionalHigherPowerSingularKernel S C f
    apply Finset.sum_congr
    · ext q
      simp only [Finset.mem_filter, Finset.mem_Icc]
      tauto
    · intro q _hq
      rfl
  have hsplitC := Finset.sum_filter_add_sum_filter_not S C f
  have hsplitSq := Finset.sum_filter_add_sum_filter_not
    (S.filter (fun q => ¬C q)) (fun q => Squarefree q) f
  have hcopAB : (∑ q ∈ S.filter C, f q) =
      ∑ q ∈ (S.filter C).filter (fun q => Squarefree q), f q := by
    calc
      _ = dilatedModelCoprimeSingularKernel n R a a' j k := hcop.symm
      _ = dilatedModelCoprimeSquarefreeSingularKernel n R a a' j k :=
        (dilatedModelCoprimeSquarefreeSingularKernel_eq_coprime n R a a' j k).symm
      _ = _ := hcopSq
  rw [hmain, hcopSq, hexcSq, hexcHp, add_assoc, hsplitSq, ← hcopAB]
  exact hsplitC.symm

/-! ### Milestone 139: exceptional prime support times a classical coprime cofactor -/

/-- The full prime powers of `q` at primes dividing at least one atom. -/
def dilatedModelExceptionalPart (q a a' : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => p ∣ a * a'), p ^ q.factorization p

/-- The complementary prime powers of `q`, coprime to both atoms. -/
def dilatedModelGenericPart (q a a' : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => ¬p ∣ a * a'), p ^ q.factorization p

/-- The two prime-support factors reconstruct every positive denominator exactly. -/
theorem dilatedModelExceptionalPart_mul_genericPart {q : ℕ} (hq : 0 < q) (a a' : ℕ) :
    dilatedModelExceptionalPart q a a' * dilatedModelGenericPart q a a' = q := by
  rw [dilatedModelExceptionalPart, dilatedModelGenericPart,
    Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hq.ne').symm

/-- The exceptional prime-support factor is positive. -/
theorem dilatedModelExceptionalPart_pos (q a a' : ℕ) :
    0 < dilatedModelExceptionalPart q a a' := by
  unfold dilatedModelExceptionalPart
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

/-- The generic prime-support factor is positive. -/
theorem dilatedModelGenericPart_pos (q a a' : ℕ) :
    0 < dilatedModelGenericPart q a a' := by
  unfold dilatedModelGenericPart
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

/-- The generic cofactor is coprime to the product of the two atoms. -/
theorem dilatedModelGenericPart_coprime_mul (q a a' : ℕ) :
    (dilatedModelGenericPart q a a').Coprime (a * a') := by
  unfold dilatedModelGenericPart
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  obtain ⟨hpq, hpa⟩ := Finset.mem_filter.mp hp
  exact ((Nat.prime_of_mem_primeFactors hpq).coprime_iff_not_dvd.mpr hpa).pow_left _

/-- The generic cofactor is coprime to the first atom. -/
theorem dilatedModelGenericPart_coprime_left (q a a' : ℕ) :
    a.Coprime (dilatedModelGenericPart q a a') := by
  exact (Nat.coprime_mul_iff_right.mp (dilatedModelGenericPart_coprime_mul q a a')).1.symm

/-- The generic cofactor is coprime to the second atom. -/
theorem dilatedModelGenericPart_coprime_right (q a a' : ℕ) :
    a'.Coprime (dilatedModelGenericPart q a a') := by
  exact (Nat.coprime_mul_iff_right.mp (dilatedModelGenericPart_coprime_mul q a a')).2.symm

/-- Every prime divisor of the exceptional part divides one of the atoms. -/
theorem dilatedModelPrime_dvd_exceptionalPart {q a a' p : ℕ} (hp : p.Prime)
    (hpd : p ∣ dilatedModelExceptionalPart q a a') : p ∣ a * a' := by
  unfold dilatedModelExceptionalPart at hpd
  obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
  obtain ⟨hrq, hra⟩ := Finset.mem_filter.mp hr
  have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors hrq)).mp (hp.dvd_of_dvd_pow hpr)
  exact heq ▸ hra

/-- The exceptional and generic prime-support factors are coprime. -/
theorem dilatedModelExceptionalPart_coprime_genericPart (q a a' : ℕ) :
    (dilatedModelExceptionalPart q a a').Coprime (dilatedModelGenericPart q a a') := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpg
  have hpa := dilatedModelPrime_dvd_exceptionalPart hp hpd
  have hg := Nat.dvd_gcd hpg hpa
  rw [(dilatedModelGenericPart_coprime_mul q a a').gcd_eq_one] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

/-- On moduli coprime to both atoms, the weight-free pair is exactly the classical coefficient. -/
theorem dilatedModelReducedPair_eq_coefficient_of_coprime (n q a a' : ℕ)
    (ha : a.Coprime q) (ha' : a'.Coprime q) :
    dilatedModelReducedPair n q a a' = GoldbachExplicitModeledMajor.coefficient q n := by
  unfold dilatedModelReducedPair dilatedModelLocalFactor dilatedModulus
  rw [ha.gcd_eq_one, ha'.gcd_eq_one]
  simp only [Nat.div_one]
  rw [ramanujanPhase_neg_nat_eq_conj_ram]
  unfold GoldbachExplicitModeledMajor.coefficient
  simp_rw [goldbachExplicit_ram_eq]
  rw [goldbachRam_one_eq_moebius]
  ring

/-- Canonical factorization at every positive modulus: an atom-exceptional reduced pair times
an entirely classical coefficient on the generic coprime cofactor. -/
theorem dilatedModelReducedPair_eq_exceptional_mul_classical
    (n q a a' : ℕ) (hq : 0 < q) :
    dilatedModelReducedPair n q a a' =
      dilatedModelReducedPair n (dilatedModelExceptionalPart q a a') a a' *
        GoldbachExplicitModeledMajor.coefficient (dilatedModelGenericPart q a a') n := by
  let d := dilatedModelExceptionalPart q a a'
  let r := dilatedModelGenericPart q a a'
  have hd : 0 < d := dilatedModelExceptionalPart_pos q a a'
  have hr : 0 < r := dilatedModelGenericPart_pos q a a'
  have hdr : d.Coprime r := dilatedModelExceptionalPart_coprime_genericPart q a a'
  have hqr : d * r = q := dilatedModelExceptionalPart_mul_genericPart hq a a'
  have har : a.Coprime r := dilatedModelGenericPart_coprime_left q a a'
  have ha'r : a'.Coprime r := dilatedModelGenericPart_coprime_right q a a'
  calc
    dilatedModelReducedPair n q a a' = dilatedModelReducedPair n (d * r) a a' := by rw [hqr]
    _ = dilatedModelReducedPair n d a a' * dilatedModelReducedPair n r a a' :=
      dilatedModelReducedPair_mul_of_coprime n a a' hd hr hdr
    _ = _ := by rw [dilatedModelReducedPair_eq_coefficient_of_coprime n r a a' har ha'r]

/-- The full arithmetic pair keeps the fixed Möbius weights outside the exceptional/classical
factorization, exactly once. -/
theorem dilatedModelArithmeticPair_eq_exceptional_mul_classical
    (n q a a' : ℕ) (hq : 0 < q) :
    dilatedModelArithmeticPair n q a a' =
      ((lowMoebiusWeight (cutoffU n) a : ℂ) *
        (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
        dilatedModelReducedPair n (dilatedModelExceptionalPart q a a') a a' *
        GoldbachExplicitModeledMajor.coefficient (dilatedModelGenericPart q a a') n := by
  rw [dilatedModelArithmeticPair_eq_weights_mul_reducedPair,
    dilatedModelReducedPair_eq_exceptional_mul_classical n q a a' hq]
  ring

/-! ### Milestone 140: the coprime singular series in classical harmonic form -/

/-- The atom-coprime squarefree kernel is the fixed weight product times the classical singular
coefficient and the original signed archimedean kernel. -/
theorem dilatedModelCoprimeSquarefreeSingularKernel_eq_classicalCoefficient
    (n R a a' : ℕ) (j k : ℕ) :
    dilatedModelCoprimeSquarefreeSingularKernel n R a a' j k =
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter
          (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q),
        ((lowMoebiusWeight (cutoffU n) a : ℂ) *
          (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
          GoldbachExplicitModeledMajor.coefficient q n *
          wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) := by
  classical
  unfold dilatedModelCoprimeSquarefreeSingularKernel
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hqIcc, ⟨hqR, hac, hac'⟩, hsq⟩ := Finset.mem_filter.mp hq
  rw [dilatedModelArithmeticPair_eq_coefficient_of_coprime n q a a' hac hac']

/-- The classical coefficient is real and is exactly the harmonic BandTail coefficient. -/
theorem dilatedModelCoefficient_eq_harmonic (n q : ℕ) (hq : 0 < q) :
    GoldbachExplicitModeledMajor.coefficient q n =
      (((BandTail.F n q / (q : ℝ)) : ℝ) : ℂ) := by
  rw [BandTail.coeff_real hq n, GoldbachGRHSignedModel.coefficient_re_eq n q hq]

/-- Harmonic form of the atom-coprime singular series.  No real-part projection is taken here:
the complete complex sinc kernel is retained. -/
theorem dilatedModelCoprimeSquarefreeSingularKernel_eq_harmonic
    (n R a a' : ℕ) (j k : ℕ) :
    dilatedModelCoprimeSquarefreeSingularKernel n R a a' j k =
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter
          (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q),
        (((lowMoebiusWeight (cutoffU n) a * lowMoebiusWeight (cutoffU n) a' *
          (BandTail.F n q / (q : ℝ))) : ℝ) : ℂ) *
          wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) := by
  rw [dilatedModelCoprimeSquarefreeSingularKernel_eq_classicalCoefficient]
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : 0 < q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  rw [dilatedModelCoefficient_eq_harmonic n q hq0]
  push_cast
  ring

/-- Real part of the coprime singular series: the harmonic coefficient multiplies exactly the
real part of the signed sinc kernel. -/
theorem dilatedModelCoprimeSquarefreeSingularKernel_re
    (n R a a' : ℕ) (j k : ℕ) :
    (dilatedModelCoprimeSquarefreeSingularKernel n R a a' j k).re =
      lowMoebiusWeight (cutoffU n) a * lowMoebiusWeight (cutoffU n) a' *
        ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter
            (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q),
          (BandTail.F n q / (q : ℝ)) *
            (wideArcModeKernel n q
              (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))).re := by
  rw [dilatedModelCoprimeSquarefreeSingularKernel_eq_harmonic, Complex.re_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _hq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Imaginary part of the coprime singular series, with the same harmonic arithmetic factor. -/
theorem dilatedModelCoprimeSquarefreeSingularKernel_im
    (n R a a' : ℕ) (j k : ℕ) :
    (dilatedModelCoprimeSquarefreeSingularKernel n R a a' j k).im =
      lowMoebiusWeight (cutoffU n) a * lowMoebiusWeight (cutoffU n) a' *
        ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter
            (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q),
          (BandTail.F n q / (q : ℝ)) *
            (wideArcModeKernel n q
              (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))).im := by
  rw [dilatedModelCoprimeSquarefreeSingularKernel_eq_harmonic, Complex.im_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _hq
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

/-! ### Milestone 141: moving-cutoff prefix and suffix for the coprime kernel -/

/-- Coprime squarefree singular kernel truncated at an arbitrary moving cutoff `K`. -/
def dilatedModelCoprimeSquarefreePrefixKernel (n R K a a' : ℕ) (j k : ℕ) : ℂ :=
  ∑ q ∈ ((Finset.Icc 1 (cutoffB n)).filter
      (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q)).filter (fun q => q ≤ K),
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))

/-- The complementary coprime squarefree singular suffix above `K`. -/
def dilatedModelCoprimeSquarefreeSuffixKernel (n R K a a' : ℕ) (j k : ℕ) : ℂ :=
  ∑ q ∈ ((Finset.Icc 1 (cutoffB n)).filter
      (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q)).filter (fun q => K < q),
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))

/-- The moving-cutoff prefix and suffix partition the complete coprime squarefree kernel. -/
theorem dilatedModelCoprimeSquarefreeKernel_eq_prefix_add_suffix
    (n R K a a' : ℕ) (j k : ℕ) :
    dilatedModelCoprimeSquarefreeSingularKernel n R a a' j k =
      dilatedModelCoprimeSquarefreePrefixKernel n R K a a' j k +
        dilatedModelCoprimeSquarefreeSuffixKernel n R K a a' j k := by
  classical
  let S := (Finset.Icc 1 (cutoffB n)).filter
    (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q)
  let f : ℕ → ℂ := fun q =>
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun q => q ≤ K) f
  change (∑ q ∈ S, f q) =
    (∑ q ∈ S.filter (fun q => q ≤ K), f q) +
      ∑ q ∈ S.filter (fun q => K < q), f q
  simpa only [not_le] using hsplit.symm

/-- Harmonic form of a moving-cutoff coprime prefix. -/
theorem dilatedModelCoprimeSquarefreePrefixKernel_eq_harmonic
    (n R K a a' : ℕ) (j k : ℕ) :
    dilatedModelCoprimeSquarefreePrefixKernel n R K a a' j k =
      ∑ q ∈ ((Finset.Icc 1 (cutoffB n)).filter
          (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q)).filter (fun q => q ≤ K),
        (((lowMoebiusWeight (cutoffU n) a * lowMoebiusWeight (cutoffU n) a' *
          (BandTail.F n q / (q : ℝ))) : ℝ) : ℂ) *
          wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) := by
  classical
  unfold dilatedModelCoprimeSquarefreePrefixKernel
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hqS, hqK⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqIcc, ⟨hqR, hac, hac'⟩, hsq⟩ := Finset.mem_filter.mp hqS
  have hq0 : 0 < q := (Finset.mem_Icc.mp hqIcc).1
  rw [dilatedModelArithmeticPair_eq_coefficient_of_coprime n q a a' hac hac',
    dilatedModelCoefficient_eq_harmonic n q hq0]
  push_cast
  ring

/-- Harmonic form of the complementary moving-cutoff coprime suffix. -/
theorem dilatedModelCoprimeSquarefreeSuffixKernel_eq_harmonic
    (n R K a a' : ℕ) (j k : ℕ) :
    dilatedModelCoprimeSquarefreeSuffixKernel n R K a a' j k =
      ∑ q ∈ ((Finset.Icc 1 (cutoffB n)).filter
          (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q)).filter (fun q => K < q),
        (((lowMoebiusWeight (cutoffU n) a * lowMoebiusWeight (cutoffU n) a' *
          (BandTail.F n q / (q : ℝ))) : ℝ) : ℂ) *
          wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) := by
  classical
  unfold dilatedModelCoprimeSquarefreeSuffixKernel
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hqS, hqK⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqIcc, ⟨hqR, hac, hac'⟩, hsq⟩ := Finset.mem_filter.mp hqS
  have hq0 : 0 < q := (Finset.mem_Icc.mp hqIcc).1
  rw [dilatedModelArithmeticPair_eq_coefficient_of_coprime n q a a' hac hac',
    dilatedModelCoefficient_eq_harmonic n q hq0]
  push_cast
  ring

/-- Combining the moving-cutoff split with M138 keeps the exceptional correction separate. -/
theorem dilatedModelSingularKernel_eq_coprimePrefix_add_coprimeSuffix_add_exceptional
    (n R K a a' : ℕ) (j k : ℕ) :
    dilatedModelSingularKernel n R a a' j k =
      dilatedModelCoprimeSquarefreePrefixKernel n R K a a' j k +
        dilatedModelCoprimeSquarefreeSuffixKernel n R K a a' j k +
        dilatedModelExceptionalSquarefreeSingularKernel n R a a' j k +
        dilatedModelExceptionalHigherPowerSingularKernel n R a a' j k := by
  rw [dilatedModelSingularKernel_eq_coprimeSquarefree_add_exceptional,
    dilatedModelCoprimeSquarefreeKernel_eq_prefix_add_suffix]

/-! ### Milestone 142: the sinc kernel is real; coprime prefix and suffix have no imaginary part -/

/-- Real-valued symmetric sinc transform before coercion to `ℂ`. -/
def wideArcModeRealKernel (n q : ℕ) (m : ℤ) : ℝ :=
  let ρ : ℝ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))
  if m = 0 then 2 * ρ
  else Real.sin (2 * Real.pi * (m : ℝ) * ρ) / (Real.pi * (m : ℝ))

/-- The complex archimedean kernel is exactly the coercion of its real sinc formula. -/
theorem wideArcModeKernel_eq_real (n q : ℕ) (m : ℤ) :
    wideArcModeKernel n q m = (wideArcModeRealKernel n q m : ℂ) := by
  unfold wideArcModeKernel wideArcModeRealKernel
  by_cases hm : m = 0 <;> simp [hm]

/-- Real part of the archimedean kernel. -/
theorem wideArcModeKernel_re (n q : ℕ) (m : ℤ) :
    (wideArcModeKernel n q m).re = wideArcModeRealKernel n q m := by
  rw [wideArcModeKernel_eq_real]
  exact Complex.ofReal_re _

/-- The archimedean kernel has no imaginary part. -/
theorem wideArcModeKernel_im (n q : ℕ) (m : ℤ) :
    (wideArcModeKernel n q m).im = 0 := by
  rw [wideArcModeKernel_eq_real]
  exact Complex.ofReal_im _

/-- Real zero-mode-height cap for the sinc kernel. -/
theorem wideArcModeRealKernel_abs_le_two_radius (n q : ℕ) (m : ℤ) :
    |wideArcModeRealKernel n q m| ≤
      2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) := by
  have h := wideArcModeKernel_norm_le_two_radius n q m
  rw [wideArcModeKernel_eq_real, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- Real oscillatory cap for every nonzero sinc mode. -/
theorem wideArcModeRealKernel_abs_le_inv (n q : ℕ) {m : ℤ} (hm : m ≠ 0) :
    |wideArcModeRealKernel n q m| ≤ 1 / (Real.pi * |(m : ℝ)|) := by
  have h := wideArcModeKernel_norm_le_inv n q hm
  rw [wideArcModeKernel_eq_real, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- The coprime moving-cutoff prefix is real. -/
theorem dilatedModelCoprimeSquarefreePrefixKernel_im
    (n R K a a' : ℕ) (j k : ℕ) :
    (dilatedModelCoprimeSquarefreePrefixKernel n R K a a' j k).im = 0 := by
  rw [dilatedModelCoprimeSquarefreePrefixKernel_eq_harmonic, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro q _hq
  rw [wideArcModeKernel_eq_real]
  simp

/-- The coprime moving-cutoff suffix is real. -/
theorem dilatedModelCoprimeSquarefreeSuffixKernel_im
    (n R K a a' : ℕ) (j k : ℕ) :
    (dilatedModelCoprimeSquarefreeSuffixKernel n R K a a' j k).im = 0 := by
  rw [dilatedModelCoprimeSquarefreeSuffixKernel_eq_harmonic, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro q _hq
  rw [wideArcModeKernel_eq_real]
  simp

/-- Consequently the complete coprime squarefree kernel is real. -/
theorem dilatedModelCoprimeSquarefreeSingularKernel_im_eq_zero
    (n R a a' : ℕ) (j k : ℕ) :
    (dilatedModelCoprimeSquarefreeSingularKernel n R a a' j k).im = 0 := by
  rw [dilatedModelCoprimeSquarefreeKernel_eq_prefix_add_suffix (K := 0),
    Complex.add_im, dilatedModelCoprimeSquarefreePrefixKernel_im,
    dilatedModelCoprimeSquarefreeSuffixKernel_im, add_zero]

/-- Real harmonic formula for a coprime prefix, with no complex sinc remaining. -/
theorem dilatedModelCoprimeSquarefreePrefixKernel_re
    (n R K a a' : ℕ) (j k : ℕ) :
    (dilatedModelCoprimeSquarefreePrefixKernel n R K a a' j k).re =
      lowMoebiusWeight (cutoffU n) a * lowMoebiusWeight (cutoffU n) a' *
        ∑ q ∈ ((Finset.Icc 1 (cutoffB n)).filter
            (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q)).filter (fun q => q ≤ K),
          (BandTail.F n q / (q : ℝ)) *
            wideArcModeRealKernel n q
              (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) := by
  rw [dilatedModelCoprimeSquarefreePrefixKernel_eq_harmonic, Complex.re_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _hq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [wideArcModeKernel_re]
  ring

/-- Real harmonic formula for a coprime suffix, with no complex sinc remaining. -/
theorem dilatedModelCoprimeSquarefreeSuffixKernel_re
    (n R K a a' : ℕ) (j k : ℕ) :
    (dilatedModelCoprimeSquarefreeSuffixKernel n R K a a' j k).re =
      lowMoebiusWeight (cutoffU n) a * lowMoebiusWeight (cutoffU n) a' *
        ∑ q ∈ ((Finset.Icc 1 (cutoffB n)).filter
            (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q)).filter (fun q => K < q),
          (BandTail.F n q / (q : ℝ)) *
            wideArcModeRealKernel n q
              (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) := by
  rw [dilatedModelCoprimeSquarefreeSuffixKernel_eq_harmonic, Complex.re_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _hq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [wideArcModeKernel_re]
  ring

/-! ### Milestone 143: logarithmic reciprocal-totient caps for real harmonic sinc sums -/

/-- The absolute classical harmonic coefficient is bounded by the reciprocal totient. -/
theorem dilatedModelHarmonicCoeff_abs_le (n q : ℕ) (hq : 0 < q) :
    |BandTail.F n q / (q : ℝ)| ≤ 1 / (q.totient : ℝ) := by
  have hre : |(GoldbachExplicitModeledMajor.coefficient q n).re| ≤
      ‖GoldbachExplicitModeledMajor.coefficient q n‖ := Complex.abs_re_le_norm _
  rw [GoldbachGRHSignedModel.coefficient_re_eq n q hq] at hre
  exact hre.trans (BandTail.coeff_norm_le q n hq)

/-- Divisor-pair majorant for a reciprocal totient. -/
private theorem dilatedModelInvTotient_le_pairs (q : ℕ) (hq : 0 < q) :
    1 / (q.totient : ℝ) ≤
      ∑ ab ∈ q.divisorsAntidiagonal, ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) := by
  have hφ := Nat.totient_pos.mpr hq
  have hcount : q ≤ q.divisors.card * q.totient := by
    calc
      _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _ ∈ q.divisors, q.totient := Finset.sum_le_sum (fun d hd =>
        Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
      _ = _ := by simp
  calc
    _ ≤ (q.divisors.card : ℝ) / q :=
      (div_le_div_iff₀ (by exact_mod_cast hφ) (by exact_mod_cast hq)).mpr
        (by rw [one_mul]; exact_mod_cast hcount)
    _ = ∑ _ ∈ q.divisorsAntidiagonal, (q : ℝ)⁻¹ := by
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (q : ℝ)⁻¹)]
      simp [div_eq_mul_inv]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ab hab
      rw [← (Nat.mem_divisorsAntidiagonal.mp hab).1, Nat.cast_mul, mul_inv]

/-- Self-contained finite reciprocal-totient bound with the explicit logarithmic square cap. -/
theorem dilatedModelSum_inv_totient_le (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, 1 / (q.totient : ℝ)) ≤ (1 + Real.log Q) ^ 2 := by
  let S := Finset.Icc 1 Q
  let w := fun ab : ℕ × ℕ => (ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹
  have hf (q : ℕ) (hq : q ∈ S) :
      q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 = q) := by
    obtain ⟨hq0, hqQ⟩ := Finset.mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have hf := Nat.fst_mem_divisors_of_mem_antidiagonal hab
      have hs := Nat.snd_mem_divisors_of_mem_antidiagonal hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,
          (Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm _ hf, hm _ hs⟩,
        (Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro h
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp h).2, by omega⟩
  have hsum : (∑ i ∈ S, (i : ℝ)⁻¹) ≤ 1 + Real.log Q := by
    simpa only [S, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log Q
  calc
    _ ≤ ∑ q ∈ S, ∑ ab ∈ q.divisorsAntidiagonal, w ab :=
      Finset.sum_le_sum (fun q hq => dilatedModelInvTotient_le_pairs q (Finset.mem_Icc.mp hq).1)
    _ = ∑ q ∈ S, ∑ ab ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 = q), w ab :=
      Finset.sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ ab ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 ∈ S), w ab :=
      Finset.sum_fiberwise_eq_sum_filter _ _ _ _
    _ ≤ ∑ ab ∈ S ×ˢ S, w ab := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => by dsimp [w]; positivity)
    _ = (∑ i ∈ S, (i : ℝ)⁻¹) ^ 2 := by rw [sq, Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum 2

/-- Absolute oscillatory cap for any finite real harmonic sinc sum below `B`. -/
theorem dilatedModelHarmonicSincSum_abs_le_inv (n B : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 B) (m : ℤ) (hm : m ≠ 0) :
    |∑ q ∈ S, (BandTail.F n q / (q : ℝ)) * wideArcModeRealKernel n q m| ≤
      (1 + Real.log B) ^ 2 * (1 / (Real.pi * |(m : ℝ)|)) := by
  calc
    _ ≤ ∑ q ∈ S, |(BandTail.F n q / (q : ℝ)) * wideArcModeRealKernel n q m| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ S, (1 / (q.totient : ℝ)) * (1 / (Real.pi * |(m : ℝ)|)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq0 : 0 < q := (Finset.mem_Icc.mp (hS hq)).1
      rw [abs_mul]
      exact mul_le_mul (dilatedModelHarmonicCoeff_abs_le n q hq0)
        (wideArcModeRealKernel_abs_le_inv n q hm) (abs_nonneg _) (by positivity)
    _ = (∑ q ∈ S, 1 / (q.totient : ℝ)) * (1 / (Real.pi * |(m : ℝ)|)) := by
      rw [Finset.sum_mul]
    _ ≤ (∑ q ∈ Finset.Icc 1 B, 1 / (q.totient : ℝ)) *
        (1 / (Real.pi * |(m : ℝ)|)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (dilatedModelSum_inv_totient_le B) (by positivity)

/-- Absolute zero-mode-height cap for any finite real harmonic sinc sum below `B`. -/
theorem dilatedModelHarmonicSincSum_abs_le_radius (n B : ℕ) (hn : 0 < n)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 B) (m : ℤ) :
    |∑ q ∈ S, (BandTail.F n q / (q : ℝ)) * wideArcModeRealKernel n q m| ≤
      (1 + Real.log B) ^ 2 * (2 * ((cutoffH n : ℝ) / (n : ℝ))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ∑ q ∈ S, |(BandTail.F n q / (q : ℝ)) * wideArcModeRealKernel n q m| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ S, (1 / (q.totient : ℝ)) *
        (2 * ((cutoffH n : ℝ) / (n : ℝ))) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq0 : 0 < q := (Finset.mem_Icc.mp (hS hq)).1
      have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq0
      have hden : (n : ℝ) ≤ (q : ℝ) * (n : ℝ) := by nlinarith
      have hk : |wideArcModeRealKernel n q m| ≤
          2 * ((cutoffH n : ℝ) / (n : ℝ)) := by
        apply (wideArcModeRealKernel_abs_le_two_radius n q m).trans
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnR hden
      rw [abs_mul]
      exact mul_le_mul (dilatedModelHarmonicCoeff_abs_le n q hq0) hk
        (abs_nonneg _) (by positivity)
    _ = (∑ q ∈ S, 1 / (q.totient : ℝ)) *
        (2 * ((cutoffH n : ℝ) / (n : ℝ))) := by rw [Finset.sum_mul]
    _ ≤ (∑ q ∈ Finset.Icc 1 B, 1 / (q.totient : ℝ)) *
        (2 * ((cutoffH n : ℝ) / (n : ℝ))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (dilatedModelSum_inv_totient_le B) (by positivity)

/-- Oscillatory logarithmic cap for the real coprime prefix. -/
theorem dilatedModelCoprimeSquarefreePrefixKernel_re_abs_le_inv
    (n R K a a' : ℕ) (j k : ℕ)
    (hz : (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) ≠ 0) :
    |(dilatedModelCoprimeSquarefreePrefixKernel n R K a a' j k).re| ≤
      |lowMoebiusWeight (cutoffU n) a * lowMoebiusWeight (cutoffU n) a'| *
        ((1 + Real.log (cutoffB n)) ^ 2 *
          (1 / (Real.pi * |((((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) : ℝ)|))) := by
  rw [dilatedModelCoprimeSquarefreePrefixKernel_re, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hS : ((Finset.Icc 1 (cutoffB n)).filter
      (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q)).filter (fun q => q ≤ K) ⊆
      Finset.Icc 1 (cutoffB n) := by
    intro q hq
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have h := dilatedModelHarmonicSincSum_abs_le_inv n (cutoffB n) _ hS _ hz
  simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast] using h

/-- Oscillatory logarithmic cap for the real coprime suffix. -/
theorem dilatedModelCoprimeSquarefreeSuffixKernel_re_abs_le_inv
    (n R K a a' : ℕ) (j k : ℕ)
    (hz : (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) ≠ 0) :
    |(dilatedModelCoprimeSquarefreeSuffixKernel n R K a a' j k).re| ≤
      |lowMoebiusWeight (cutoffU n) a * lowMoebiusWeight (cutoffU n) a'| *
        ((1 + Real.log (cutoffB n)) ^ 2 *
          (1 / (Real.pi * |((((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) : ℝ)|))) := by
  rw [dilatedModelCoprimeSquarefreeSuffixKernel_re, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hS : ((Finset.Icc 1 (cutoffB n)).filter
      (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q)).filter (fun q => K < q) ⊆
      Finset.Icc 1 (cutoffB n) := by
    intro q hq
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have h := dilatedModelHarmonicSincSum_abs_le_inv n (cutoffB n) _ hS _ hz
  simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast] using h

/-- Zero-mode-height logarithmic cap for the real coprime prefix. -/
theorem dilatedModelCoprimeSquarefreePrefixKernel_re_abs_le_radius
    (n R K a a' : ℕ) (hn : 0 < n) (j k : ℕ) :
    |(dilatedModelCoprimeSquarefreePrefixKernel n R K a a' j k).re| ≤
      |lowMoebiusWeight (cutoffU n) a * lowMoebiusWeight (cutoffU n) a'| *
        ((1 + Real.log (cutoffB n)) ^ 2 *
          (2 * ((cutoffH n : ℝ) / (n : ℝ)))) := by
  rw [dilatedModelCoprimeSquarefreePrefixKernel_re, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply dilatedModelHarmonicSincSum_abs_le_radius n (cutoffB n) hn _ _
  intro q hq
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1

/-- Zero-mode-height logarithmic cap for the real coprime suffix. -/
theorem dilatedModelCoprimeSquarefreeSuffixKernel_re_abs_le_radius
    (n R K a a' : ℕ) (hn : 0 < n) (j k : ℕ) :
    |(dilatedModelCoprimeSquarefreeSuffixKernel n R K a a' j k).re| ≤
      |lowMoebiusWeight (cutoffU n) a * lowMoebiusWeight (cutoffU n) a'| *
        ((1 + Real.log (cutoffB n)) ^ 2 *
          (2 * ((cutoffH n : ℝ) / (n : ℝ)))) := by
  rw [dilatedModelCoprimeSquarefreeSuffixKernel_re, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply dilatedModelHarmonicSincSum_abs_le_radius n (cutoffB n) hn _ _
  intro q hq
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1

/-! ### Milestone 145: joint denominator-frequency modes instead of atomwise caps -/

/-- All atom pairs whose signed model frequency is exactly `m`.  This is the finite arithmetic
convolution at a fixed denominator; the Ramanujan phase and archimedean kernel remain outside. -/
def dilatedModelJointMode (n q : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) = m then
          dilatedModelAtomScalar n q a j * dilatedModelAtomScalar n q a' k
        else 0

/-- A uniform finite frequency envelope for the atom quadruple. -/
def dilatedModelFrequencyEnvelope (n : ℕ) : ℕ := n * (lowCut n + 1)

/-- The nonzero model is a joint sum over denominator-frequency modes.  No atomwise triangle
inequality is used, so subsequent dyadic blocks can retain cancellation across all atoms. -/
theorem largeModelNonzeroFourierSum_eq_jointMode (n R : ℕ) :
    largeModelNonzeroFourierSum n R =
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ∑ m ∈ (Finset.Icc (-(dilatedModelFrequencyEnvelope n : ℤ))
            (2 * (dilatedModelFrequencyEnvelope n : ℤ))).filter (fun m => m ≠ 0),
          dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ)) *
            wideArcModeKernel n q m := by
  classical
  rw [largeModelNonzeroFourierSum_eq_atomQuadruple]
  apply Finset.sum_congr rfl
  intro q _hq
  let A := Finset.Icc (cutoffU n + 1) (lowCut n)
  let J := Finset.range (n + 1)
  let X := dilatedModelFrequencyEnvelope n
  let M := Finset.Icc (-(X : ℤ)) (2 * (X : ℤ))
  let M₀ := M.filter (fun m => m ≠ 0)
  have hnX : n ≤ X := by
    unfold X dilatedModelFrequencyEnvelope
    simpa using Nat.mul_le_mul_left n (Nat.le_add_left 1 (lowCut n))
  have hbound (a a' j k : ℕ) (ha : a ∈ A) (ha' : a' ∈ A) (hj : j ∈ J) (hk : k ∈ J) :
      a * j ≤ X ∧ a' * k ≤ X := by
    have haj : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hak : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have haL : a ≤ lowCut n := (Finset.mem_Icc.mp ha).2
    have haL' : a' ≤ lowCut n := (Finset.mem_Icc.mp ha').2
    constructor
    · calc
        a * j ≤ lowCut n * n := Nat.mul_le_mul haL haj
        _ = n * lowCut n := Nat.mul_comm _ _
        _ ≤ n * (lowCut n + 1) := Nat.mul_le_mul_left n (Nat.le_add_right _ _)
        _ = X := rfl
    · calc
        a' * k ≤ lowCut n * n := Nat.mul_le_mul haL' hak
        _ = n * lowCut n := Nat.mul_comm _ _
        _ ≤ n * (lowCut n + 1) := Nat.mul_le_mul_left n (Nat.le_add_right _ _)
        _ = X := rfl
  have hmem (a a' j k : ℕ) (ha : a ∈ A) (ha' : a' ∈ A) (hj : j ∈ J) (hk : k ∈ J) :
      (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) ∈ M := by
    obtain ⟨haj, hak⟩ := hbound a a' j k ha ha' hj hk
    have hajZ : ((a * j : ℕ) : ℤ) ≤ (X : ℤ) := by exact_mod_cast haj
    have hakZ : ((a' * k : ℕ) : ℤ) ≤ (X : ℤ) := by exact_mod_cast hak
    have hnXZ : (n : ℤ) ≤ (X : ℤ) := by exact_mod_cast hnX
    apply Finset.mem_Icc.mpr
    omega
  unfold dilatedModelJointMode
  change _ = (∑ m ∈ M₀,
      (∑ a ∈ A, ∑ a' ∈ A, ∑ j ∈ J, ∑ k ∈ J,
        if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) = m then
          dilatedModelAtomScalar n q a j * dilatedModelAtomScalar n q a' k
        else 0) * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q m)
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a' ha'
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hz : (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) = 0
  · simp only [hz, ne_eq, not_true_eq_false, if_false]
    symm
    apply Finset.sum_eq_zero
    intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_filter.mp hm).2
    simp [Ne.symm hm0]
  · rw [if_pos hz]
    rw [Finset.sum_eq_single (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))]
    · simp
    · intro m _hm hne
      have hne' : (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) ≠ m := by
        intro heq
        exact hne heq.symm
      rw [if_neg hne']
      simp
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_filter.mpr ⟨hmem a a' j k ha ha' hj hk, hz⟩

/-! ### Milestone 146: exact dyadic shells for the joint nonzero frequencies -/

/-- Nonzero integer frequencies in the uniform quadruple envelope. -/
def dilatedModelNonzeroFrequencySet (n : ℕ) : Finset ℤ :=
  (Finset.Icc (-(dilatedModelFrequencyEnvelope n : ℤ))
    (2 * (dilatedModelFrequencyEnvelope n : ℤ))).filter (fun m => m ≠ 0)

/-- The `ℓ`-th dyadic shell, indexed by the binary logarithm of `|m|`. -/
def dilatedModelFrequencyShell (n : ℕ) (ℓ : ℕ) : Finset ℤ :=
  (dilatedModelNonzeroFrequencySet n).filter (fun m => Nat.log 2 m.natAbs = ℓ)

/-- Number of shells needed to cover the finite envelope. -/
def dilatedModelFrequencyShellCount (n : ℕ) : ℕ :=
  Nat.log 2 (2 * dilatedModelFrequencyEnvelope n) + 1

/-- Joint signed contribution of one denominator and one dyadic frequency shell. -/
def dilatedModelJointDyadicBlock (n q : ℕ) (ℓ : ℕ) : ℂ :=
  ∑ m ∈ dilatedModelFrequencyShell n ℓ,
    dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q m

/-- Membership in a logarithmically indexed shell is exactly the usual dyadic inequality. -/
theorem mem_dilatedModelFrequencyShell {n ℓ : ℕ} {m : ℤ} :
    m ∈ dilatedModelFrequencyShell n ℓ ↔
      m ∈ dilatedModelNonzeroFrequencySet n ∧
        2 ^ ℓ ≤ m.natAbs ∧ m.natAbs < 2 ^ (ℓ + 1) := by
  constructor
  · intro hm
    obtain ⟨hmenv, hlog⟩ := Finset.mem_filter.mp hm
    have hm0 : m ≠ 0 := (Finset.mem_filter.mp hmenv).2
    have hlow := Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hm0)
    have hhigh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m.natAbs
    rw [hlog] at hlow hhigh
    exact ⟨hmenv, hlow, by simpa [Nat.succ_eq_add_one] using hhigh⟩
  · rintro ⟨hmenv, hlow, hhigh⟩
    apply Finset.mem_filter.mpr
    refine ⟨hmenv, ?_⟩
    have hm0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Finset.mem_filter.mp hmenv).2
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, hm0⟩)).mpr ⟨hlow, hhigh⟩

/-- Exact decomposition of one denominator's nonzero frequencies into finitely many dyadic shells. -/
theorem dilatedModelNonzeroFrequencySum_eq_dyadic (n q : ℕ) :
    (∑ m ∈ dilatedModelNonzeroFrequencySet n,
      dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q m) =
      ∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
        dilatedModelJointDyadicBlock n q ℓ := by
  classical
  let B := dilatedModelNonzeroFrequencySet n
  let L := Finset.range (dilatedModelFrequencyShellCount n)
  let g := fun m : ℤ => Nat.log 2 m.natAbs
  let f := fun m : ℤ =>
    dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ)) * wideArcModeKernel n q m
  have habs (m : ℤ) (hm : m ∈ B) : m.natAbs ≤ 2 * dilatedModelFrequencyEnvelope n := by
    have hmIcc := (Finset.mem_filter.mp hm).1
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmIcc
    have habsZ : (m.natAbs : ℤ) ≤ (2 * dilatedModelFrequencyEnvelope n : ℕ) := by
      rcases le_total 0 m with hm0 | hm0
      · rw [Int.natAbs_of_nonneg hm0]
        exact hhi
      · have hneg : 0 ≤ -m := by omega
        have hcast := Int.natAbs_of_nonneg hneg
        simp only [Int.natAbs_neg] at hcast
        rw [hcast]
        omega
    exact_mod_cast habsZ
  have hcover : B.filter (fun m => g m ∈ L) = B := by
    apply Finset.filter_eq_self.mpr
    intro m hm
    apply Finset.mem_range.mpr
    have hle := Nat.log_mono_right (b := 2) (habs m hm)
    exact Nat.lt_succ_of_le hle
  have hfiber := Finset.sum_fiberwise_eq_sum_filter B L g f
  rw [hcover] at hfiber
  exact hfiber.symm

/-- The full nonzero model is an exact finite sum of joint denominator-dyadic-frequency blocks. -/
theorem largeModelNonzeroFourierSum_eq_dyadic (n R : ℕ) :
    largeModelNonzeroFourierSum n R =
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
          dilatedModelJointDyadicBlock n q ℓ := by
  rw [largeModelNonzeroFourierSum_eq_jointMode]
  apply Finset.sum_congr rfl
  intro q _hq
  exact dilatedModelNonzeroFrequencySum_eq_dyadic n q

/-! ### Milestone 147: geometrically weighted joint-mode mass bounds -/

/-- Joint mode mass in one shell, retaining the exact atom convolution before any atomwise bound. -/
def dilatedModelJointDyadicMass (n q : ℕ) (ℓ : ℕ) : ℝ :=
  ∑ m ∈ dilatedModelFrequencyShell n ℓ,
    ‖dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ))‖

/-- Joint shell mass is nonnegative. -/
theorem dilatedModelJointDyadicMass_nonneg (n q ℓ : ℕ) :
    0 ≤ dilatedModelJointDyadicMass n q ℓ := by
  unfold dilatedModelJointDyadicMass
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Every dyadic block is bounded by its joint mode mass with the geometric oscillatory factor
`1/(π 2^ℓ)`. -/
theorem dilatedModelJointDyadicBlock_norm_le_inv (n q ℓ : ℕ) :
    ‖dilatedModelJointDyadicBlock n q ℓ‖ ≤
      dilatedModelJointDyadicMass n q ℓ / (Real.pi * (2 : ℝ) ^ ℓ) := by
  classical
  calc
    ‖dilatedModelJointDyadicBlock n q ℓ‖ ≤
        ∑ m ∈ dilatedModelFrequencyShell n ℓ,
          ‖dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ)) *
            wideArcModeKernel n q m‖ := by
      unfold dilatedModelJointDyadicBlock
      exact norm_sum_le _ _
    _ ≤ ∑ m ∈ dilatedModelFrequencyShell n ℓ,
        ‖dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ))‖ /
          (Real.pi * (2 : ℝ) ^ ℓ) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm0 : m ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
      have hlow : 2 ^ ℓ ≤ m.natAbs := ((mem_dilatedModelFrequencyShell.mp hm).2).1
      have hnatZ : (m.natAbs : ℤ) = |m| := by
        simpa using Int.natAbs_of_nonneg (abs_nonneg m)
      have hnatR : (m.natAbs : ℝ) = |(m : ℝ)| := by
        have h := congrArg (fun z : ℤ => (z : ℝ)) hnatZ
        simpa only [Int.cast_natCast, Int.cast_abs] using h
      have hpow : ((2 : ℝ) ^ ℓ) ≤ |(m : ℝ)| := by
        rw [← hnatR]
        exact_mod_cast hlow
      have hinv : 1 / (Real.pi * |(m : ℝ)|) ≤ 1 / (Real.pi * (2 : ℝ) ^ ℓ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left hpow Real.pi_pos.le
      rw [norm_mul, wideArcModeKernel_eq_real, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ ‖dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ))‖ *
            (1 / (Real.pi * |(m : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (wideArcModeRealKernel_abs_le_inv n q hm0) (norm_nonneg _)
        _ ≤ ‖dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ))‖ *
            (1 / (Real.pi * (2 : ℝ) ^ ℓ)) :=
          mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_div]; rfl

/-- Summing the block bounds over shells leaves a geometrically weighted joint-mode mass. -/
theorem dilatedModelJointDyadicSum_norm_le (n q : ℕ) :
    ‖∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
        dilatedModelJointDyadicBlock n q ℓ‖ ≤
      ∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
        dilatedModelJointDyadicMass n q ℓ / (Real.pi * (2 : ℝ) ^ ℓ) := by
  calc
    _ ≤ ∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
        ‖dilatedModelJointDyadicBlock n q ℓ‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun ℓ _ => dilatedModelJointDyadicBlock_norm_le_inv n q ℓ

/-- Global nonzero-model cap with geometric shell decay and joint arithmetic masses still intact. -/
theorem largeModelNonzeroFourierSum_norm_le_jointDyadicMass (n R : ℕ) :
    ‖largeModelNonzeroFourierSum n R‖ ≤
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
          dilatedModelJointDyadicMass n q ℓ / (Real.pi * (2 : ℝ) ^ ℓ) := by
  rw [largeModelNonzeroFourierSum_eq_dyadic]
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        ‖∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
          dilatedModelJointDyadicBlock n q ℓ‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun q _ => dilatedModelJointDyadicSum_norm_le n q

/-! ### Milestone 148: total joint mass and the geometric shell sum -/

/-- Total joint mode mass over the complete nonzero frequency envelope. -/
def dilatedModelJointTotalMass (n q : ℕ) : ℝ :=
  ∑ m ∈ dilatedModelNonzeroFrequencySet n,
    ‖dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ))‖

/-- Total joint mass is nonnegative. -/
theorem dilatedModelJointTotalMass_nonneg (n q : ℕ) :
    0 ≤ dilatedModelJointTotalMass n q := by
  unfold dilatedModelJointTotalMass
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- A shell has no more mass than the full envelope. -/
theorem dilatedModelJointDyadicMass_le_total (n q ℓ : ℕ) :
    dilatedModelJointDyadicMass n q ℓ ≤ dilatedModelJointTotalMass n q := by
  unfold dilatedModelJointDyadicMass dilatedModelJointTotalMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => norm_nonneg _)

/-- The geometric discount collapses to twice the total joint mass, without expanding that mass
into an atom quadruple. -/
theorem dilatedModelJointDyadicWeightedMass_le (n q : ℕ) :
    (∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
        dilatedModelJointDyadicMass n q ℓ / (Real.pi * (2 : ℝ) ^ ℓ)) ≤
      (2 / Real.pi) * dilatedModelJointTotalMass n q := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  calc
    _ = ∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
        (dilatedModelJointDyadicMass n q ℓ / Real.pi) * ((1 : ℝ) / 2) ^ ℓ := by
      apply Finset.sum_congr rfl
      intro ℓ _hℓ
      rw [div_pow]
      field_simp
      simp
    _ ≤ ∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
        (dilatedModelJointTotalMass n q / Real.pi) * ((1 : ℝ) / 2) ^ ℓ := by
      apply Finset.sum_le_sum
      intro ℓ _hℓ
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_right (dilatedModelJointDyadicMass_le_total n q ℓ) hπ.le
    _ = (dilatedModelJointTotalMass n q / Real.pi) *
        ∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n), ((1 : ℝ) / 2) ^ ℓ := by
      rw [Finset.mul_sum]
    _ ≤ (dilatedModelJointTotalMass n q / Real.pi) * 2 := by
      apply mul_le_mul_of_nonneg_left (sum_geometric_two_le _)
        (div_nonneg (dilatedModelJointTotalMass_nonneg n q) hπ.le)
    _ = _ := by ring

/-- The complete nonzero model is capped by `2/π` times the total joint mode mass at each
modulus. -/
theorem largeModelNonzeroFourierSum_norm_le_two_div_pi_jointTotalMass (n R : ℕ) :
    ‖largeModelNonzeroFourierSum n R‖ ≤
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
        (2 / Real.pi) * dilatedModelJointTotalMass n q := by
  calc
    _ ≤ _ := largeModelNonzeroFourierSum_norm_le_jointDyadicMass n R
    _ ≤ _ := Finset.sum_le_sum fun q _ => dilatedModelJointDyadicWeightedMass_le n q

/-! ### Milestone 150: diagonal and model in the same joint frequency coordinates -/

/-- Actual `Λ`-weighted atom convolution at one integer frequency. -/
def dilatedDiagonalJointMode (n : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      ((lowMoebiusWeight (cutoffU n) a : ℂ) *
        (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
        ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
          ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
            if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) = m then
              (ArithmeticFunction.vonMangoldt j : ℂ) *
                (ArithmeticFunction.vonMangoldt k : ℂ)
            else 0

/-- The zero diagonal mode is exactly the diagonal sum. -/
theorem dilatedDiagonalJointMode_zero (n : ℕ) :
    dilatedDiagonalJointMode n 0 = diagonalSum n := by
  rw [diagonalSum_eq_dilated_quadruple]
  unfold dilatedDiagonalJointMode
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro a' _ha'
  apply congrArg (fun z : ℂ =>
    ((lowMoebiusWeight (cutoffU n) a : ℂ) *
      (lowMoebiusWeight (cutoffU n) a' : ℂ)) * z)
  apply Finset.sum_congr rfl
  intro j _hj
  apply Finset.sum_congr rfl
  intro k _hk
  by_cases hdiag : a * j + a' * k = n
  · have hz : (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) = 0 := by omega
    rw [if_pos hz, if_pos hdiag]
  · have hz : (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) ≠ 0 := by omega
    rw [if_neg hz, if_neg hdiag]

/-- The signed main-term residual in joint coordinates. -/
def dilatedModelJointResidual (n R : ℕ) : ℂ :=
  dilatedDiagonalJointMode n 0 -
    ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
      ∑ m ∈ dilatedModelNonzeroFrequencySet n,
        dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ)) *
          wideArcModeKernel n q m

/-- The joint residual is exactly `diagonalSum - largeModelNonzeroFourierSum`. -/
theorem dilatedModelJointResidual_eq (n R : ℕ) :
    dilatedModelJointResidual n R = diagonalSum n - largeModelNonzeroFourierSum n R := by
  unfold dilatedModelJointResidual
  rw [dilatedDiagonalJointMode_zero, largeModelNonzeroFourierSum_eq_jointMode]
  rfl

/-- Smallness of the joint residual is exactly smallness of the original signed residual. -/
theorem evenSmall_jointResidual_iff (R : ℕ) :
    EvenSmall (fun n => dilatedModelJointResidual n R) ↔
      EvenSmall (fun n => diagonalSum n - largeModelNonzeroFourierSum n R) := by
  simp_rw [dilatedModelJointResidual_eq]

/-- The remaining model main-term predicate in joint coordinates. -/
theorem nonzeroModelMainTerm_iff_jointResidual :
    NonzeroModelMainTerm ↔ EvenSmall (fun n => dilatedModelJointResidual n 0) := by
  exact (evenSmall_jointResidual_iff 0).symm

/-! ### Milestone 151: coprime and exceptional joint modes against the zero diagonal mode -/

/-- Unit Dirichlet-kernel convolution on atom-coprime moduli, before the classical local factor. -/
def dilatedModelCoprimeUnitJointMode (n q : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ (Finset.Icc (cutoffU n + 1) (lowCut n)).filter (fun a => a.Coprime q),
    ∑ a' ∈ (Finset.Icc (cutoffU n + 1) (lowCut n)).filter (fun a' => a'.Coprime q),
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) = m then
          ((lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedModelSupport n a j) *
            ((lowMoebiusWeight (cutoffU n) a' : ℂ) * dilatedModelSupport n a' k)
        else 0

/-- Atom-coprime part of the full model joint mode. -/
def dilatedModelCoprimeJointMode (n q : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ (Finset.Icc (cutoffU n + 1) (lowCut n)).filter (fun a => a.Coprime q),
    ∑ a' ∈ (Finset.Icc (cutoffU n + 1) (lowCut n)).filter (fun a' => a'.Coprime q),
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) = m then
          dilatedModelAtomScalar n q a j * dilatedModelAtomScalar n q a' k
        else 0

/-- Exact exceptional joint-mode correction. -/
def dilatedModelExceptionalJointMode (n q : ℕ) (m : ℤ) : ℂ :=
  dilatedModelJointMode n q m - dilatedModelCoprimeJointMode n q m

/-- On an atom-coprime modulus the reduced local factor is independent of the atom. -/
theorem dilatedModelLocalFactor_of_coprime {q a : ℕ} (ha : a.Coprime q) :
    dilatedModelLocalFactor q a =
      (ArithmeticFunction.moebius q : ℂ) / q.totient := by
  unfold dilatedModelLocalFactor dilatedModulus
  rw [ha.gcd_eq_one, Nat.div_one]

/-- The coprime joint mode factors into the common local Möbius/totient factor and the unit
Dirichlet-kernel convolution. -/
theorem dilatedModelCoprimeJointMode_eq_local_sq (n q : ℕ) (m : ℤ) :
    dilatedModelCoprimeJointMode n q m =
      ((ArithmeticFunction.moebius q : ℂ) / q.totient) ^ 2 *
        dilatedModelCoprimeUnitJointMode n q m := by
  classical
  unfold dilatedModelCoprimeJointMode dilatedModelCoprimeUnitJointMode
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a' ha'
  have hac : a.Coprime q := (Finset.mem_filter.mp ha).2
  have hac' : a'.Coprime q := (Finset.mem_filter.mp ha').2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  by_cases hm : (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) = m
  · rw [if_pos hm, if_pos hm, dilatedModelAtomScalar_eq_factor,
      dilatedModelAtomScalar_eq_factor, dilatedModelLocalFactor_of_coprime hac,
      dilatedModelLocalFactor_of_coprime hac']
    ring
  · rw [if_neg hm, if_neg hm]
    ring

/-- The coprime joint mode times its Ramanujan phase is exactly the classical singular coefficient
multiplying the unit atom convolution. -/
theorem dilatedModelCoprimeJointMode_mul_phase (n q : ℕ) (m : ℤ) :
    dilatedModelCoprimeJointMode n q m * ramanujanPhase q (-(n : ℝ)) =
      GoldbachExplicitModeledMajor.coefficient q n *
        dilatedModelCoprimeUnitJointMode n q m := by
  rw [dilatedModelCoprimeJointMode_eq_local_sq, ramanujanPhase_neg_nat_eq_conj_ram]
  unfold GoldbachExplicitModeledMajor.coefficient
  simp_rw [goldbachExplicit_ram_eq, goldbachRam_one_eq_moebius]
  ring

/-- Exact coprime/exceptional partition of a joint model mode. -/
theorem dilatedModelJointMode_eq_coprime_add_exceptional (n q : ℕ) (m : ℤ) :
    dilatedModelJointMode n q m =
      dilatedModelCoprimeJointMode n q m + dilatedModelExceptionalJointMode n q m := by
  unfold dilatedModelExceptionalJointMode
  ring

/-- The signed main-term residual with the classical coprime coefficient and the exceptional
correction kept separate at every frequency. -/
theorem dilatedModelJointResidual_eq_coprime_exceptional (n R : ℕ) :
    dilatedModelJointResidual n R =
      dilatedDiagonalJointMode n 0 -
        (∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
          (∑ m ∈ dilatedModelNonzeroFrequencySet n,
            ((GoldbachExplicitModeledMajor.coefficient q n *
                dilatedModelCoprimeUnitJointMode n q m * wideArcModeKernel n q m) +
              dilatedModelExceptionalJointMode n q m * ramanujanPhase q (-(n : ℝ)) *
                wideArcModeKernel n q m))) := by
  unfold dilatedModelJointResidual
  simp_rw [dilatedModelJointMode_eq_coprime_add_exceptional, add_mul,
    dilatedModelCoprimeJointMode_mul_phase]

/-! ### Milestone 152: the proper-prime-power correction in coefficient form -/

/-- The proper-prime-power correction is the polynomial of its sparse top-cofactor coefficients. -/
theorem dilatedPrimePowerPart_eq_topProper (n : ℕ) (t : ℝ) :
    dilatedPrimePowerPart n t =
      plainPolynomial n (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ)) t := by
  classical
  let A : ℕ → Finset ℕ := fun m => (Nat.divisors m).filter
    (fun a => cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a ∧ cutoffU n < m / a)
  let R : ℕ → Finset ℕ := fun a => Finset.Icc (cutoffU n + 1) (n / a)
  let w : ℕ → ℝ := fun r => if r.Prime then 0 else ArithmeticFunction.vonMangoldt r
  let fL : ℕ → ℕ → ℂ := fun m a =>
    (lowMoebiusWeight (cutoffU n) a : ℂ) * (w (m / a) : ℂ) * phase ((m : ℝ) * t)
  let fR : ℕ → ℕ → ℂ := fun a r =>
    (lowMoebiusWeight (cutoffU n) a : ℂ) * (w r : ℂ) * phase (((a * r : ℕ) : ℝ) * t)
  have hsL0 : plainPolynomial n
      (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ)) t =
      ∑ m ∈ Finset.range (n + 1), ∑ a ∈ A m, fL m a := by
    dsimp only [plainPolynomial, lowBandCoefficientTopProper, A, fL]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun a _ => ?_
    rw [Complex.ofReal_mul]
  have hsR0 : dilatedPrimePowerPart n t =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), ∑ r ∈ R a, fR a r := by
    unfold dilatedPrimePowerPart
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold primePowerCorrection
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hp : r.Prime
    · simp [w, fR, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [w, fR, hp] <;> ring
  have hsL : (∑ m ∈ Finset.range (n + 1), ∑ a ∈ A m, fL m a) =
      ∑ x ∈ (Finset.range (n + 1)).sigma A, fL x.1 x.2 := by
    rw [Finset.sum_sigma']
  have hsR : (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), ∑ r ∈ R a, fR a r) =
      ∑ y ∈ (Finset.Icc (cutoffU n + 1) (lowCut n)).sigma R, fR y.1 y.2 := by
    rw [Finset.sum_sigma']
  have key : (∑ x ∈ (Finset.range (n + 1)).sigma A, fL x.1 x.2) =
      ∑ y ∈ (Finset.Icc (cutoffU n + 1) (lowCut n)).sigma R, fR y.1 y.2 := by
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 / p.2⟩)
      (fun q _ => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨m, a⟩ := p
      obtain ⟨hmrange, hmA⟩ := Finset.mem_sigma.mp hp
      dsimp only at *
      obtain ⟨had, hUa, haB, hUcof, _⟩ := Finset.mem_filter.mp hmA
      have haI : a ∈ Finset.Icc (cutoffU n + 1) (lowCut n) :=
        Finset.mem_Icc.mpr ⟨by omega, haB⟩
      have hrI : m / a ∈ Finset.Icc (cutoffU n + 1) (n / a) := by
        apply Finset.mem_Icc.mpr
        exact ⟨by omega,
          Nat.div_le_div_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmrange))⟩
      exact Finset.mem_sigma.mpr ⟨haI, hrI⟩
    · intro q hq
      obtain ⟨a, r⟩ := q
      obtain ⟨haIcc, hrR⟩ := Finset.mem_sigma.mp hq
      dsimp only at *
      obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp haIcc
      obtain ⟨hrU, hrN⟩ := Finset.mem_Icc.mp hrR
      have ha0 : 0 < a := by omega
      have hr0 : 0 < r := by omega
      have hmul : a * r ≤ n := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le ha0).mp hrN
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hmul), ?_⟩
      apply Finset.mem_filter.mpr
      have hm0 : a * r ≠ 0 := (Nat.mul_pos ha0 hr0).ne'
      refine ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right a r, hm0⟩, ?_⟩
      dsimp only [A]
      have hdiv : (a * r) / a = r := by
        rw [Nat.mul_comm a r, Nat.mul_div_left r ha0]
      change cutoffU n < a ∧ a ≤ lowCut n ∧
        cutoffU n < (a * r) / a ∧ cutoffU n < (a * r) / a
      rw [hdiv]
      exact ⟨by omega, haB, by omega, by omega⟩
    · intro p hp
      obtain ⟨m, a⟩ := p
      dsimp only at *
      obtain ⟨_, hmA⟩ := Finset.mem_sigma.mp hp
      dsimp only at *
      have had := (Nat.mem_divisors.mp (Finset.mem_filter.mp hmA).1).1
      simp only [Sigma.mk.injEq, heq_eq_eq]
      exact ⟨Nat.mul_div_cancel' had, trivial⟩
    · intro q hq
      obtain ⟨a, r⟩ := q
      dsimp only at *
      obtain ⟨haIcc, _⟩ := Finset.mem_sigma.mp hq
      dsimp only at *
      have ha0 : 0 < a := by
        have haU := (Finset.mem_Icc.mp haIcc).1
        omega
      simp only [Sigma.mk.injEq, heq_eq_eq]
      refine ⟨trivial, ?_⟩
      rw [Nat.mul_comm a r, Nat.mul_div_left r ha0]
    · intro p hp
      obtain ⟨m, a⟩ := p
      dsimp only at *
      obtain ⟨_, hmA⟩ := Finset.mem_sigma.mp hp
      dsimp only at *
      have had := (Nat.mem_divisors.mp (Finset.mem_filter.mp hmA).1).1
      dsimp only [fL, fR]
      rw [Nat.mul_div_cancel' had]
  rw [hsL0, hsR0, hsL, key, ← hsR]

/-- Uniform finite full-circle cap for the proper-prime-power correction. -/
theorem dilatedPrimePowerPart_fullCircle_cap {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, (∫ t in (0 : ℝ)..1, ‖dilatedPrimePowerPart n t‖ ^ 2) ≤
      (max (N : ℝ) ((lowCut n : ℝ) ^ ε)) ^ 2 * (Real.log n) ^ 2 *
        (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ := card_divisors_le_rpow_eventually_pow ε hε
  refine ⟨N, fun n => ?_⟩
  let T := max (N : ℝ) ((lowCut n : ℝ) ^ ε)
  have hT : 0 ≤ T := le_trans (Nat.cast_nonneg N) (le_max_left _ _)
  have hcoef : ∀ a, cutoffU n < a → a ≤ lowCut n →
      |lowMoebiusWeight (cutoffU n) a| ≤ T := by
    intro a _ haB
    have h1 : |lowMoebiusWeight (cutoffU n) a| ≤ (a.divisors.card : ℝ) :=
      abs_lowMoebiusWeight_le (cutoffU n) a
    by_cases ha : N ≤ a
    · have h2 : (a.divisors.card : ℝ) ≤ (a : ℝ) ^ ε := hN a ha
      have h3 : (a : ℝ) ^ ε ≤ (lowCut n : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast haB) hε.le
      exact h1.trans (h2.trans (h3.trans (le_max_right _ _)))
    · have h2 : (a.divisors.card : ℝ) ≤ (a : ℝ) :=
        Nat.cast_le.mpr (Nat.card_divisors_le_self a)
      have h3 : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : a ≤ N)
      exact h1.trans (h2.trans (h3.trans (le_max_left _ _)))
  have hsum := sum_topProper_norm_sq_le (n := n) (V := cutoffU n) (T := T) hT hcoef
  simp_rw [dilatedPrimePowerPart_eq_topProper]
  rw [integral_plainPolynomial_norm_sq]
  exact hsum.trans (mul_le_mul_of_nonneg_left (by
    exact_mod_cast card_higherPower_products_le (lowCut n) n) (by positivity))

/-! ### Milestone 153: the proper-prime-power full-circle energy is `o(n)` -/

/-- Eventual sublinear bound for the proper-prime-power correction's full-circle energy. -/
theorem dilatedPrimePowerPart_fullCircle_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∫ t in (0 : ℝ)..1, ‖dilatedPrimePowerPart n t‖ ^ 2) ≤ ε * (n : ℝ) := by
  obtain ⟨N, hcap⟩ := dilatedPrimePowerPart_fullCircle_cap (ε := 1 / 8) (by norm_num)
  have htendpow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hNpow : ∀ᶠ n : ℕ in Filter.atTop, (N : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    htendpow.eventually_ge_atTop _
  have hlog1 : ∀ᶠ n : ℕ in Filter.atTop, Real.log n ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℕ)
      (by norm_num : (0 : ℝ) < 1 / 16)).def (by norm_num : (0 : ℝ) < 1)
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually h),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simpa only [Real.rpow_natCast, pow_one, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (Real.log_nonneg hnR)] using hn
  have hlog2 : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log n) ^ 2 ≤ (ε / 96) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℕ)
      (by norm_num : (0 : ℝ) < 1 / 8)).def (by positivity : 0 < ε / 96)
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually h),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simpa only [Real.rpow_natCast,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (sq_nonneg (Real.log n))] using hn
  filter_upwards [hNpow, hlog1, hlog2, Filter.eventually_ge_atTop 1]
    with n hNpow hnlog hnlog2 hn1
  have hn0 : 0 < n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hBr : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    unfold lowCut
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hBpow : (((lowCut n : ℝ) ^ (1 / 8 : ℝ)) ^ 2) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have hpow : (((lowCut n : ℝ) ^ (1 / 8 : ℝ)) ^ 2) =
        (lowCut n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow]
    calc
      _ ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hBr (by norm_num)
      _ = _ := by rw [← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hmax : (max (N : ℝ) ((lowCut n : ℝ) ^ (1 / 8 : ℝ))) ^ 2 ≤
      (n : ℝ) ^ (1 / 16 : ℝ) := by
    rcases le_total ((lowCut n : ℝ) ^ (1 / 8 : ℝ)) (N : ℝ) with h | h
    · rw [max_eq_left h]
      exact hNpow
    · rw [max_eq_right h]
      exact hBpow
  have hlogtwo : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
    have hpow : ((2 : ℝ) ^ (Nat.log 2 n)) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hn0.ne'
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hk : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
    nlinarith
  have hlogcount : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 16 : ℝ) := by
    have hone : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
      Real.one_le_rpow hnR (by norm_num)
    push_cast
    calc
      (Nat.log 2 n : ℝ) + 1 ≤ 2 * Real.log n + 1 := by linarith
      _ ≤ 2 * (n : ℝ) ^ (1 / 16 : ℝ) + (n : ℝ) ^ (1 / 16 : ℝ) := by
        nlinarith [hnlog, hone]
      _ = 3 * (n : ℝ) ^ (1 / 16 : ℝ) := by ring
  have hBcount : ((lowCut n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hone : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hnR (by norm_num)
    push_cast
    calc
      (lowCut n : ℝ) + 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) + 1 := add_le_add hBr le_rfl
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) + (n : ℝ) ^ (1 / 4 : ℝ) := by nlinarith [hone]
      _ = 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hsqrt : Nat.sqrt n ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    have hR : ((Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)) ≤ n := by
      exact_mod_cast Nat.sqrt_le n
    simpa only [sq] using hR
  have hsqrtR : (Real.sqrt n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hScount : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hone : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← hsqrtR]
      exact Real.one_le_sqrt.mpr hnR
    push_cast
    calc
      (Nat.sqrt n : ℝ) + 1 ≤ Real.sqrt n + 1 := add_le_add hsqrt le_rfl
      _ ≤ Real.sqrt n + Real.sqrt n := by nlinarith [hone]
      _ = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [hsqrtR]; ring
  have hcount : (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ) ≤
      12 * (n : ℝ) ^ (13 / 16 : ℝ) := by
    have hlogcount' : (Nat.log 2 n : ℝ) + 1 ≤ 3 * (n : ℝ) ^ (1 / 16 : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hlogcount
    have hBcount' : (lowCut n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hBcount
    have hScount' : (Nat.sqrt n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hScount
    calc
      _ ≤ (3 * (n : ℝ) ^ (1 / 16 : ℝ)) * (2 * (n : ℝ) ^ (1 / 4 : ℝ)) *
          (2 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
        push_cast
        exact mul_le_mul (mul_le_mul hlogcount' hBcount' (by positivity) (by positivity))
          hScount' (by positivity) (by positivity)
      _ = 12 * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) *
          (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by exact_mod_cast hn0 : (0 : ℝ) < n), ← Real.rpow_add (by exact_mod_cast hn0 : (0 : ℝ) < n)]
        norm_num
  have hmul : (max (N : ℝ) ((lowCut n : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
      (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ) ≤
      (n : ℝ) ^ (1 / 16 : ℝ) * (12 * (n : ℝ) ^ (13 / 16 : ℝ)) :=
    mul_le_mul hmax hcount (by positivity) (by positivity)
  calc
    _ ≤ _ := hcap n
    _ = ((max (N : ℝ) ((lowCut n : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
      (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ)) *
      (Real.log n) ^ 2 := by ring
    _ ≤ ((n : ℝ) ^ (1 / 16 : ℝ) * (12 * (n : ℝ) ^ (13 / 16 : ℝ))) *
      (Real.log n) ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    _ = 12 * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (13 / 16 : ℝ)) *
      (Real.log n) ^ 2 := by ring
    _ = 12 * (n : ℝ) ^ (7 / 8 : ℝ) * (Real.log n) ^ 2 := by
      rw [← Real.rpow_add (by exact_mod_cast hn0 : (0 : ℝ) < n)]
      norm_num
    _ ≤ 12 * (n : ℝ) ^ (7 / 8 : ℝ) * ((ε / 96) * (n : ℝ) ^ (1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hnlog2 (by positivity)
    _ = 12 * ((n : ℝ) ^ (7 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) * (ε / 96) := by ring
    _ = (ε / 8) * (n : ℝ) := by
      rw [← Real.rpow_add (by exact_mod_cast hn0 : (0 : ℝ) < n)]
      norm_num
      field_simp
      ring
    _ ≤ ε * (n : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
      linarith

/-! ### Milestone 154: proper-prime-power skirt energy through total arc length -/

/-- Proper-prime-power energy on the exact two-sided skirt. -/
def dilatedPrimePowerSkirtEnergy (n R H₀ : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
      ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
        ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) +
        (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
          ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2))

/-- Total arc length controls the proper-power skirt energy by its pointwise mass cap. -/
theorem dilatedPrimePowerSkirtEnergy_le_cap (n R H₀ : ℕ) (hn : 0 < n) :
    dilatedPrimePowerSkirtEnergy n R H₀ ≤
      (dilatedDivisorPrimePowerCap n) ^ 2 *
        (2 * ((cutoffH n : ℝ) / (n : ℝ))) * (R + 1 : ℝ) := by
  classical
  let C := dilatedDivisorPrimePowerCap n
  have hC : 0 ≤ C := by
    unfold C dilatedDivisorPrimePowerCap
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hcont (q h : ℕ) : Continuous (fun β : ℝ =>
      ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) := by
    unfold dilatedPrimePowerPart primePowerCorrection phase
    fun_prop
  have hcell (q h : ℕ) (hq : 0 < q) :
      ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
        ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) +
        (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
          ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2)) ≤
        C ^ 2 * (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
    let ρ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))
    let ρ₀ := innerArcRadius n q H₀
    have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ ρ := innerArcRadius_nonneg_le n q H₀
    have hleft : (∫ β in (-ρ)..(-ρ₀),
        ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) ≤ C ^ 2 * ρ := by
      calc
        _ ≤ ∫ _β in (-ρ)..(-ρ₀), C ^ 2 := by
          apply intervalIntegral.integral_mono_on (by linarith)
            ((hcont q h).intervalIntegrable (-ρ) (-ρ₀)) (continuous_const.intervalIntegrable _ _)
          intro β _hβ
          exact pow_le_pow_left₀ (norm_nonneg _)
            (dilatedPrimePowerPart_norm_le_divisorCap n _) 2
        _ ≤ _ := by rw [intervalIntegral.integral_const]; simp; nlinarith [hρ₀.1, hC]
    have hright : (∫ β in ρ₀..ρ,
        ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) ≤ C ^ 2 * ρ := by
      calc
        _ ≤ ∫ _β in ρ₀..ρ, C ^ 2 := by
          apply intervalIntegral.integral_mono_on hρ₀.2
            ((hcont q h).intervalIntegrable ρ₀ ρ) (continuous_const.intervalIntegrable _ _)
          intro β _hβ
          exact pow_le_pow_left₀ (norm_nonneg _)
            (dilatedPrimePowerPart_norm_le_divisorCap n _) 2
        _ ≤ _ := by rw [intervalIntegral.integral_const]; simp; nlinarith [hρ₀.1, hC]
    change _ ≤ C ^ 2 * (2 * ρ)
    nlinarith [hleft, hright]
  have hrow (q : ℕ) (hq : 0 < q) :
      (∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
        ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
          ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) +
          (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
            ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2))) ≤
        C ^ 2 * (2 * ((cutoffH n : ℝ) / (n : ℝ))) := by
    calc
      _ ≤ ∑ _h ∈ (Finset.range q).filter (fun h => h.Coprime q),
          C ^ 2 * (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
        exact Finset.sum_le_sum fun h _ => hcell q h hq
      _ = (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) *
          C ^ 2 * (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) := by simp; ring
      _ ≤ (q : ℝ) * C ^ 2 * (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
        rw [mul_assoc, mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
      _ = _ := by
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        field_simp
  unfold dilatedPrimePowerSkirtEnergy
  calc
    _ ≤ ∑ _q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        C ^ 2 * (2 * ((cutoffH n : ℝ) / (n : ℝ))) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hrow q (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    _ = (((Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R)).card : ℝ) *
        C ^ 2 * (2 * ((cutoffH n : ℝ) / (n : ℝ))) := by simp; ring
    _ ≤ (R + 1 : ℝ) * C ^ 2 * (2 * ((cutoffH n : ℝ) / (n : ℝ))) := by
      rw [mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hsub : (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R) ⊆ Finset.range (R + 1) := by
        intro q hq
        have hqR := (Finset.mem_filter.mp hq).2
        exact Finset.mem_range.mpr (by omega)
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range (R + 1))
    _ = _ := by ring

/-! ### Milestone 155: target and non-target factors of the classical singular coefficient -/

/-- Product of prime powers in `q` supported on primes dividing the target `n`; used on
squarefree `q`, where every such prime occurs to the first power. -/
def dilatedModelTargetPart (q n : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => p ∣ n), p

/-- Complementary squarefree factor supported on primes not dividing `n`. -/
def dilatedModelNonTargetPart (q n : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => ¬p ∣ n), p

/-- The target and non-target factors reconstruct a squarefree modulus. -/
theorem dilatedModelTargetPart_mul_nonTargetPart {q n : ℕ} (hsq : Squarefree q) :
    dilatedModelTargetPart q n * dilatedModelNonTargetPart q n = q := by
  unfold dilatedModelTargetPart dilatedModelNonTargetPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_primeFactors_of_squarefree hsq

/-- The target factor is positive. -/
theorem dilatedModelTargetPart_pos (q n : ℕ) : 0 < dilatedModelTargetPart q n := by
  unfold dilatedModelTargetPart
  exact Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

/-- The non-target factor is positive. -/
theorem dilatedModelNonTargetPart_pos (q n : ℕ) : 0 < dilatedModelNonTargetPart q n := by
  unfold dilatedModelNonTargetPart
  exact Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

/-- The target factor divides `n` when `n` is positive. -/
theorem dilatedModelTargetPart_dvd (q n : ℕ) (hn : 0 < n) :
    dilatedModelTargetPart q n ∣ n := by
  unfold dilatedModelTargetPart
  apply (Finset.prod_dvd_prod_of_subset _ _ id ?_).trans (Nat.prod_primeFactors_dvd n)
  intro p hp
  obtain ⟨hpq, hpn⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpq, hpn, hn.ne'⟩

/-- The non-target factor is coprime to the target integer. -/
theorem dilatedModelNonTargetPart_coprime (q n : ℕ) :
    (dilatedModelNonTargetPart q n).Coprime n := by
  unfold dilatedModelNonTargetPart
  apply Nat.Coprime.prod_left
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).coprime_iff_not_dvd.mpr
    (Finset.mem_filter.mp hp).2

/-- The two factors are coprime. -/
theorem dilatedModelTargetPart_coprime_nonTargetPart (q n : ℕ) (hn : 0 < n) :
    (dilatedModelTargetPart q n).Coprime (dilatedModelNonTargetPart q n) := by
  exact ((dilatedModelNonTargetPart_coprime q n).coprime_dvd_right
    (dilatedModelTargetPart_dvd q n hn)).symm

/-- Canonical target/non-target evaluation of the classical singular coefficient on squarefree
moduli. -/
theorem dilatedModelCoefficient_eq_targetFactors {q n : ℕ} (hsq : Squarefree q) (hn : 0 < n) :
    GoldbachExplicitModeledMajor.coefficient q n =
      (((ArithmeticFunction.moebius (dilatedModelNonTargetPart q n) : ℝ) /
        (((dilatedModelTargetPart q n).totient : ℝ) *
          ((dilatedModelNonTargetPart q n).totient : ℝ) ^ 2)) : ℂ) := by
  let d := dilatedModelTargetPart q n
  let m := dilatedModelNonTargetPart q n
  have hd : 0 < d := dilatedModelTargetPart_pos q n
  have hm : 0 < m := dilatedModelNonTargetPart_pos q n
  have hdm : d.Coprime m := dilatedModelTargetPart_coprime_nonTargetPart q n hn
  have hqm : d * m = q := dilatedModelTargetPart_mul_nonTargetPart hsq
  have hgood : GoldbachExplicitModeledMajor.coefficient d n =
      (((1 / (d.totient : ℝ)) : ℝ) : ℂ) := by
    apply BandTail.good_product
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2⟩
  have hbad : GoldbachExplicitModeledMajor.coefficient m n =
      (((ArithmeticFunction.moebius m : ℝ) / (m.totient : ℝ) ^ 2 : ℝ) : ℂ) := by
    apply BandTail.bad_product
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2⟩
  calc
    _ = GoldbachExplicitModeledMajor.coefficient (d * m) n := by rw [hqm]
    _ = GoldbachExplicitModeledMajor.coefficient d n *
        GoldbachExplicitModeledMajor.coefficient m n :=
      GoldbachExplicitModeledMajor.coefficient_mul hd hm hdm n
    _ = _ := by rw [hgood, hbad]; push_cast; ring

/-- Singular-series factor of the coprime joint convolution, with target and non-target primes
kept explicit. -/
theorem dilatedModelCoprimeJointMode_mul_phase_eq_targetFactors
    {n q : ℕ} (hsq : Squarefree q) (hn : 0 < n) (m : ℤ) :
    dilatedModelCoprimeJointMode n q m * ramanujanPhase q (-(n : ℝ)) =
      (((ArithmeticFunction.moebius (dilatedModelNonTargetPart q n) : ℝ) /
        (((dilatedModelTargetPart q n).totient : ℝ) *
          ((dilatedModelNonTargetPart q n).totient : ℝ) ^ 2)) : ℂ) *
        dilatedModelCoprimeUnitJointMode n q m := by
  rw [dilatedModelCoprimeJointMode_mul_phase, dilatedModelCoefficient_eq_targetFactors hsq hn]

/-! ### Milestone 156: global singular series as a target/non-target double sum -/

/-- Target factors are stable under multiplying by a coprime non-target factor. -/
theorem dilatedModelTargetPart_mul_of_coprime {n d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hdn : d ∣ n) (hmn : m.Coprime n) (hsd : Squarefree d) :
    dilatedModelTargetPart (d * m) n = d := by
  unfold dilatedModelTargetPart
  rw [Nat.primeFactors_mul hd.ne' hm.ne']
  have hfilter : (d.primeFactors ∪ m.primeFactors).filter (fun p => p ∣ n) =
      d.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp | hp, hpn⟩
      · exact hp
      · have hpc : p.Coprime n := Nat.Coprime.coprime_dvd_left
          (Nat.dvd_of_mem_primeFactors hp) hmn
        exfalso
        exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp hpc) hpn
    · intro hp
      exact ⟨Or.inl hp, (Nat.dvd_of_mem_primeFactors hp).trans hdn⟩
  rw [hfilter, Nat.prod_primeFactors_of_squarefree hsd]

/-- Non-target factors are stable under multiplying by a coprime target factor. -/
theorem dilatedModelNonTargetPart_mul_of_coprime {n d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hdn : d ∣ n) (hmn : m.Coprime n) (hsm : Squarefree m) :
    dilatedModelNonTargetPart (d * m) n = m := by
  unfold dilatedModelNonTargetPart
  rw [Nat.primeFactors_mul hd.ne' hm.ne']
  have hfilter : (d.primeFactors ∪ m.primeFactors).filter (fun p => ¬p ∣ n) =
      m.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp | hp, hpn⟩
      · exfalso
        exact hpn ((Nat.dvd_of_mem_primeFactors hp).trans hdn)
      · exact hp
    · intro hp
      refine ⟨Or.inr hp, ?_⟩
      intro hpn
      have hpc : p.Coprime n := Nat.Coprime.coprime_dvd_left
        (Nat.dvd_of_mem_primeFactors hp) hmn
      exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp hpc) hpn
  rw [hfilter, Nat.prod_primeFactors_of_squarefree hsm]

/-- The complete coprime squarefree singular kernel as an explicit target/non-target double sum. -/
theorem dilatedModelCoprimeSquarefreeSingularKernel_eq_targetDoubleSum
    (n R a a' : ℕ) (hn : 0 < n) (j k : ℕ) :
    dilatedModelCoprimeSquarefreeSingularKernel n R a a' j k =
      ∑ d ∈ n.divisors, ∑ m ∈ (Finset.Icc 1 (cutoffB n)).filter (fun m =>
        R < d * m ∧ d * m ≤ cutoffB n ∧ a.Coprime (d * m) ∧ a'.Coprime (d * m) ∧
          Squarefree d ∧ Squarefree m ∧ m.Coprime n),
        ((lowMoebiusWeight (cutoffU n) a : ℂ) *
          (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
          (((ArithmeticFunction.moebius m : ℝ) /
          ((d.totient : ℝ) * (m.totient : ℝ) ^ 2)) : ℂ) *
          wideArcModeKernel n (d * m)
            (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) := by
  classical
  let Q := (Finset.Icc 1 (cutoffB n)).filter
    (fun q => (R < q ∧ a.Coprime q ∧ a'.Coprime q) ∧ Squarefree q)
  let D := n.divisors.sigma (fun d => (Finset.Icc 1 (cutoffB n)).filter (fun m =>
    R < d * m ∧ d * m ≤ cutoffB n ∧ a.Coprime (d * m) ∧ a'.Coprime (d * m) ∧
      Squarefree d ∧ Squarefree m ∧ m.Coprime n))
  let f : ℕ → ℂ := fun q =>
    dilatedModelArithmeticPair n q a a' *
      wideArcModeKernel n q (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))
  let g : (Σ _d : ℕ, ℕ) → ℂ := fun v =>
    ((lowMoebiusWeight (cutoffU n) a : ℂ) *
      (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
      (((ArithmeticFunction.moebius v.2 : ℝ) /
      ((v.1.totient : ℝ) * (v.2.totient : ℝ) ^ 2)) : ℂ) *
      wideArcModeKernel n (v.1 * v.2)
        (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))
  unfold dilatedModelCoprimeSquarefreeSingularKernel
  have hD : (∑ d ∈ n.divisors, ∑ m ∈ (Finset.Icc 1 (cutoffB n)).filter (fun m =>
      R < d * m ∧ d * m ≤ cutoffB n ∧ a.Coprime (d * m) ∧ a'.Coprime (d * m) ∧
        Squarefree d ∧ Squarefree m ∧ m.Coprime n),
      ((lowMoebiusWeight (cutoffU n) a : ℂ) *
        (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
        (((ArithmeticFunction.moebius m : ℝ) /
        ((d.totient : ℝ) * (m.totient : ℝ) ^ 2)) : ℂ) *
        wideArcModeKernel n (d * m)
          (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ))) = ∑ v ∈ D, g v := by
    rw [Finset.sum_sigma']
  rw [hD]
  change (∑ q ∈ Q, f q) = ∑ v ∈ D, g v
  refine Finset.sum_bij' (fun q _ => ⟨dilatedModelTargetPart q n, dilatedModelNonTargetPart q n⟩)
    (fun v _ => v.1 * v.2) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqIcc, ⟨hqR, hac, hac'⟩, hsq⟩ := Finset.mem_filter.mp hq
    have hq0 : 0 < q := (Finset.mem_Icc.mp hqIcc).1
    let d := dilatedModelTargetPart q n
    let m := dilatedModelNonTargetPart q n
    have hd : 0 < d := dilatedModelTargetPart_pos q n
    have hm : 0 < m := dilatedModelNonTargetPart_pos q n
    have hdm : d * m = q := dilatedModelTargetPart_mul_nonTargetPart hsq
    have hdvd : d ∣ n := dilatedModelTargetPart_dvd q n hn
    have hmn : m.Coprime n := dilatedModelNonTargetPart_coprime q n
    apply Finset.mem_sigma.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · apply Finset.mem_Icc.mpr
      refine ⟨hm, ?_⟩
      change m ≤ cutoffB n
      exact (Nat.le_of_dvd hq0 ⟨d, by rw [← hdm, Nat.mul_comm]⟩).trans
        (Finset.mem_Icc.mp hqIcc).2
    · have hsd : Squarefree d := hsq.squarefree_of_dvd ⟨m, hdm.symm⟩
      have hsm : Squarefree m := hsq.squarefree_of_dvd ⟨d, by rw [Nat.mul_comm]; exact hdm.symm⟩
      rw [hdm]
      exact ⟨hqR, (Finset.mem_Icc.mp hqIcc).2, hac, hac', hsd, hsm, hmn⟩
  · intro v hv
    obtain ⟨d, m⟩ := v
    dsimp only at *
    obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hv
    obtain ⟨hmIcc, hqR, hqB, hac, hac', hsd, hsm, hmn⟩ := Finset.mem_filter.mp hm
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hm0 : 0 < m := (Finset.mem_Icc.mp hmIcc).1
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hdm : d.Coprime m := ((hmn.coprime_dvd_right hdn)).symm
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hd0 hm0, hqB⟩
    · exact ⟨⟨hqR, hac, hac'⟩, (Nat.squarefree_mul hdm).mpr ⟨hsd, hsm⟩⟩
  · intro q hq
    exact dilatedModelTargetPart_mul_nonTargetPart (Finset.mem_filter.mp hq).2.2
  · intro v hv
    obtain ⟨d, m⟩ := v
    dsimp only at *
    obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hv
    obtain ⟨hmIcc, hqR, hqB, hac, hac', hsd, hsm, hmn⟩ := Finset.mem_filter.mp hm
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hm0 : 0 < m := (Finset.mem_Icc.mp hmIcc).1
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    apply Sigma.ext
    · exact dilatedModelTargetPart_mul_of_coprime hd0 hm0 hdn hmn hsd
    · exact heq_of_eq (dilatedModelNonTargetPart_mul_of_coprime hd0 hm0 hdn hmn hsm)
  · intro q hq
    obtain ⟨hqIcc, ⟨hqR, hac, hac'⟩, hsq⟩ := Finset.mem_filter.mp hq
    dsimp only [f, g]
    rw [dilatedModelArithmeticPair_eq_coefficient_of_coprime n q a a' hac hac',
      dilatedModelCoefficient_eq_targetFactors hsq hn]
    rw [dilatedModelTargetPart_mul_nonTargetPart hsq]

/-! ### Milestone 157: separate the prime-correlation and unit singular-series residuals -/

/-- Zero/one diagonal convolution with the same atom and support conditions as the actual diagonal. -/
def dilatedDiagonalUnitJointMode (n : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      ((lowMoebiusWeight (cutoffU n) a : ℂ) *
        (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
        ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
          ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
            if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) = m then 1 else 0

/-- Actual minus unit diagonal convolution at a fixed frequency. -/
def dilatedDiagonalPrimeErrorJointMode (n : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      ((lowMoebiusWeight (cutoffU n) a : ℂ) *
        (lowMoebiusWeight (cutoffU n) a' : ℂ)) *
        ∑ j ∈ Finset.Ioc (cutoffU n) (n / a),
          ∑ k ∈ Finset.Ioc (cutoffU n) (n / a'),
            if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) = m then
              (ArithmeticFunction.vonMangoldt j : ℂ) *
                (ArithmeticFunction.vonMangoldt k : ℂ) - 1
            else 0

/-- Exact split of the actual diagonal mode into a unit combinatorial mode and its prime-correlation
error. -/
theorem dilatedDiagonalJointMode_eq_unit_add_primeError (n : ℕ) (m : ℤ) :
    dilatedDiagonalJointMode n m =
      dilatedDiagonalUnitJointMode n m + dilatedDiagonalPrimeErrorJointMode n m := by
  unfold dilatedDiagonalJointMode dilatedDiagonalUnitJointMode dilatedDiagonalPrimeErrorJointMode
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a' _ha'
  rw [← mul_add]
  apply congrArg (fun z : ℂ =>
    ((lowMoebiusWeight (cutoffU n) a : ℂ) *
      (lowMoebiusWeight (cutoffU n) a' : ℂ)) * z)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _hk
  by_cases hm : (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) = m
  · rw [if_pos hm, if_pos hm, if_pos hm]
    ring
  · rw [if_neg hm, if_neg hm, if_neg hm]
    ring

/-- The unit singular-series residual: subtract the complete nonzero model from the unit zero
diagonal mode. -/
def dilatedModelUnitSingularResidual (n R : ℕ) : ℂ :=
  dilatedDiagonalUnitJointMode n 0 -
    ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => R < q),
      ∑ m ∈ dilatedModelNonzeroFrequencySet n,
        dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ)) *
          wideArcModeKernel n q m

/-- The main-term residual is exactly the prime-correlation error plus the unit singular-series
residual. -/
theorem dilatedModelJointResidual_eq_primeError_add_unit (n R : ℕ) :
    dilatedModelJointResidual n R =
      dilatedDiagonalPrimeErrorJointMode n 0 + dilatedModelUnitSingularResidual n R := by
  unfold dilatedModelJointResidual dilatedModelUnitSingularResidual
  rw [dilatedDiagonalJointMode_eq_unit_add_primeError]
  ring

/-- Two sufficient independent inputs for the model main term. -/
theorem nonzeroModelMainTerm_of_primeError_unit
    (hprime : EvenSmall (fun n => dilatedDiagonalPrimeErrorJointMode n 0))
    (hunit : EvenSmall (fun n => dilatedModelUnitSingularResidual n 0)) :
    NonzeroModelMainTerm := by
  have hadd : EvenSmall (fun n => dilatedDiagonalPrimeErrorJointMode n 0 +
      dilatedModelUnitSingularResidual n 0) := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hprime (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hunit (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn he
    have h₁ := hN₁ n ((le_max_left _ _).trans hn) he
    have h₂ := hN₂ n ((le_max_right _ _).trans hn) he
    calc
      _ ≤ ‖dilatedDiagonalPrimeErrorJointMode n 0‖ +
          ‖dilatedModelUnitSingularResidual n 0‖ := norm_add_le _ _
      _ ≤ (ε / 2) * (n : ℝ) + (ε / 2) * (n : ℝ) := add_le_add h₁ h₂
      _ = ε * (n : ℝ) := by ring
  rw [nonzeroModelMainTerm_iff_jointResidual]
  simpa only [dilatedModelJointResidual_eq_primeError_add_unit] using hadd

/-! ### Milestone 158: principal unit convolution and denominator tail -/

/-- Unit convolution at the principal modulus, with no atom-coprime restriction. -/
def dilatedModelFullUnitJointMode (n : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) = m then
          ((lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedModelSupport n a j) *
            ((lowMoebiusWeight (cutoffU n) a' : ℂ) * dilatedModelSupport n a' k)
        else 0

/-- At `q = 1`, the model joint mode is exactly the unrestricted unit convolution. -/
theorem dilatedModelJointMode_one (n : ℕ) (m : ℤ) :
    dilatedModelJointMode n 1 m = dilatedModelFullUnitJointMode n m := by
  unfold dilatedModelJointMode dilatedModelFullUnitJointMode
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro a' _ha'
  apply Finset.sum_congr rfl
  intro j _hj
  apply Finset.sum_congr rfl
  intro k _hk
  by_cases hm : (((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ)) = m
  · rw [if_pos hm, if_pos hm, dilatedModelAtomScalar_eq_factor,
      dilatedModelAtomScalar_eq_factor]
    simp [dilatedModelLocalFactor, dilatedModulus]
  · rw [if_neg hm, if_neg hm]

/-- Principal-arc nonzero-frequency contribution in unit coordinates. -/
def dilatedModelPrincipalUnitSum (n : ℕ) : ℂ :=
  ∑ m ∈ dilatedModelNonzeroFrequencySet n,
    dilatedModelFullUnitJointMode n m * wideArcModeKernel n 1 m

/-- Contribution of all denominators at least two. -/
def dilatedModelDenominatorTail (n : ℕ) : ℂ :=
  ∑ q ∈ Finset.Icc 2 (cutoffB n),
    ∑ m ∈ dilatedModelNonzeroFrequencySet n,
      dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ)) *
        wideArcModeKernel n q m

/-- Exact principal/denominator-tail split of the unit singular-series residual. -/
theorem dilatedModelUnitSingularResidual_eq_principal_tail
    (n : ℕ) (hB : 0 < cutoffB n) :
    dilatedModelUnitSingularResidual n 0 =
      (dilatedDiagonalUnitJointMode n 0 - dilatedModelPrincipalUnitSum n) -
        dilatedModelDenominatorTail n := by
  classical
  have hpos : (Finset.Icc 1 (cutoffB n)).filter (fun q => 0 < q) =
      Finset.Icc 1 (cutoffB n) := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    exact (Finset.mem_Icc.mp hq).1
  have hIcc : Finset.Icc 1 (cutoffB n) = insert 1 (Finset.Icc 2 (cutoffB n)) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 (cutoffB n) := by simp
  have hphase : ramanujanPhase 1 (-(n : ℝ)) = 1 := by
    simp [ramanujanPhase, phase]
  unfold dilatedModelUnitSingularResidual dilatedModelPrincipalUnitSum dilatedModelDenominatorTail
  rw [hpos, hIcc, Finset.sum_insert hnot]
  simp_rw [dilatedModelJointMode_one, hphase, mul_one]
  ring

/-! ### Milestone 160: exact arcwise energy in frequency-difference form -/

/-- Arcwise energy of a real exponential polynomial, retaining every signed frequency-difference
kernel. -/
theorem interval_plainPolynomial_norm_sq_expand (n q : ℕ) (c : ℕ → ℝ) :
    (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
      ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖plainPolynomial n (fun m => (c m : ℂ)) β‖ ^ 2) =
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        (c m * c l) * wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ)) := by
  classical
  let ρ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))
  have hconj (x : ℝ) : (starRingEnd ℂ) (phase x) = phase (-x) := by
    unfold phase
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, map_ofNat]
  have hpoint (β : ℝ) :
      (((‖plainPolynomial n (fun m => (c m : ℂ)) β‖ ^ 2 : ℝ) : ℂ)) =
        ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          (((c m * c l : ℝ) : ℂ)) *
            phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β) := by
    have hnorm : (((‖plainPolynomial n (fun m => (c m : ℂ)) β‖ ^ 2 : ℝ) : ℂ)) =
        plainPolynomial n (fun m => (c m : ℂ)) β *
          (starRingEnd ℂ) (plainPolynomial n (fun m => (c m : ℂ)) β) := by
      have h := Complex.mul_conj' (plainPolynomial n (fun m => (c m : ℂ)) β)
      push_cast at h
      simpa only [Complex.ofReal_pow] using h.symm
    rw [hnorm]
    unfold plainPolynomial
    rw [map_sum]
    simp_rw [map_mul, Complex.conj_ofReal, hconj]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro m _hm
    apply Finset.sum_congr rfl
    intro l _hl
    have hph : phase ((m : ℝ) * β) * phase (-((l : ℝ) * β)) =
        phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β) := by
      rw [← phase_add]
      congr 1
      push_cast
      ring
    calc
      _ = (c m : ℂ) * (c l : ℂ) * (phase ((m : ℝ) * β) * phase (-((l : ℝ) * β))) := by ring
      _ = _ := by rw [hph]; push_cast; ring
  apply Complex.ofReal_injective
  push_cast
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro m _hm
    exact (by unfold phase; fun_prop : Continuous fun β : ℝ => ∑ l ∈ Finset.range (n + 1),
      (((c m * c l : ℝ) : ℂ)) * phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β)).intervalIntegrable _ _
  apply Finset.sum_congr rfl
  intro m _hm
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro l _hl
    exact (by unfold phase; fun_prop : Continuous fun β : ℝ =>
      (((c m * c l : ℝ) : ℂ)) * phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β)).intervalIntegrable _ _
  apply Finset.sum_congr rfl
  intro l _hl
  rw [intervalIntegral.integral_const_mul]
  rw [show (∫ β in (-ρ)..ρ, phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β)) =
    wideArcModeKernel n q ((m : ℤ) - (l : ℤ)) from
      integral_phase_symmetric_eq_wideArcModeKernel n q _]
  rw [wideArcModeKernel_eq_real]
  push_cast
  ring

/-! ### Milestone 161: translated complex arcwise energy and the proper-power interface -/

/-- Translated arcwise energy for arbitrary complex coefficients, in signed frequency-difference
form. -/
theorem interval_plainPolynomial_norm_sq_expand_complex (n q : ℕ) (c : ℕ → ℂ) (c₀ : ℝ) :
    (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
      ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖plainPolynomial n c (c₀ + β)‖ ^ 2) =
      (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        c m * (starRingEnd ℂ) (c l) *
          phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
          (wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ)) : ℂ)).re := by
  classical
  let ρ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))
  have hconj (x : ℝ) : (starRingEnd ℂ) (phase x) = phase (-x) := by
    unfold phase
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, map_ofNat]
  have hpoint (β : ℝ) :
      (((‖plainPolynomial n c (c₀ + β)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          c m * (starRingEnd ℂ) (c l) *
            phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
            phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β) := by
    have hnorm : (((‖plainPolynomial n c (c₀ + β)‖ ^ 2 : ℝ) : ℂ)) =
        plainPolynomial n c (c₀ + β) * (starRingEnd ℂ) (plainPolynomial n c (c₀ + β)) := by
      have h := Complex.mul_conj' (plainPolynomial n c (c₀ + β))
      simpa only [Complex.ofReal_pow] using h.symm
    rw [hnorm]
    unfold plainPolynomial
    rw [map_sum]
    simp_rw [map_mul, hconj]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro m _hm
    apply Finset.sum_congr rfl
    intro l _hl
    have hph : phase ((m : ℝ) * (c₀ + β)) * phase (-((l : ℝ) * (c₀ + β))) =
        phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
          phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β) := by
      rw [← phase_add, ← phase_add]
      congr 1
      push_cast
      ring
    calc
      _ = c m * (starRingEnd ℂ) (c l) *
          (phase ((m : ℝ) * (c₀ + β)) * phase (-((l : ℝ) * (c₀ + β)))) := by ring
      _ = _ := by rw [hph]; ring
  have hcomplex :
      (((∫ β in (-ρ)..ρ, ‖plainPolynomial n c (c₀ + β)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          c m * (starRingEnd ℂ) (c l) *
            phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
            wideArcModeKernel n q ((m : ℤ) - (l : ℤ)) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum]
    swap
    · intro m _hm
      exact (by unfold phase; fun_prop : Continuous fun β : ℝ => ∑ l ∈ Finset.range (n + 1),
        c m * (starRingEnd ℂ) (c l) * phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
          phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β)).intervalIntegrable _ _
    apply Finset.sum_congr rfl
    intro m _hm
    rw [intervalIntegral.integral_finsetSum]
    swap
    · intro l _hl
      exact (by unfold phase; fun_prop : Continuous fun β : ℝ =>
        c m * (starRingEnd ℂ) (c l) * phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
          phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β)).intervalIntegrable _ _
    apply Finset.sum_congr rfl
    intro l _hl
    rw [intervalIntegral.integral_const_mul]
    rw [show (∫ β in (-ρ)..ρ, phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β)) =
      wideArcModeKernel n q ((m : ℤ) - (l : ℤ)) from
        integral_phase_symmetric_eq_wideArcModeKernel n q _]
  have hre := congrArg Complex.re hcomplex
  simpa only [Complex.ofReal_re, Complex.re_sum, wideArcModeKernel_eq_real] using hre

/-- Exact translated energy identity for the proper-prime-power correction. -/
theorem dilatedPrimePowerPart_interval_energy_expand (n q : ℕ) (c₀ : ℝ) :
    (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
      ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖dilatedPrimePowerPart n (c₀ + β)‖ ^ 2) =
      (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        (lowBandCoefficientTopProper n (cutoffU n) m : ℂ) *
          (starRingEnd ℂ) (lowBandCoefficientTopProper n (cutoffU n) l : ℂ) *
          phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
          (wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ)) : ℂ)).re := by
  simp_rw [dilatedPrimePowerPart_eq_topProper]
  exact interval_plainPolynomial_norm_sq_expand_complex n q
    (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ)) c₀

/-! ### Milestone 162: diagonal and off-diagonal arc energy -/

/-- Diagonal contribution to translated arcwise energy. -/
def plainPolynomialArcDiagonalEnergy (n q : ℕ) (c : ℕ → ℂ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), ‖c m‖ ^ 2 * wideArcModeRealKernel n q 0

/-- Off-diagonal frequency-difference contribution to translated arcwise energy. -/
def plainPolynomialArcOffDiagonalEnergy (n q : ℕ) (c : ℕ → ℂ) (c₀ : ℝ) : ℝ :=
  (∑ m ∈ Finset.range (n + 1),
    ∑ l ∈ (Finset.range (n + 1)).filter (fun l => l ≠ m),
      c m * (starRingEnd ℂ) (c l) *
        phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
        (wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ)) : ℂ)).re

/-- Exact diagonal/off-diagonal split of translated arcwise energy. -/
theorem interval_plainPolynomial_norm_sq_eq_diagonal_add_offDiagonal
    (n q : ℕ) (c : ℕ → ℂ) (c₀ : ℝ) :
    (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
      ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖plainPolynomial n c (c₀ + β)‖ ^ 2) =
      plainPolynomialArcDiagonalEnergy n q c + plainPolynomialArcOffDiagonalEnergy n q c c₀ := by
  classical
  rw [interval_plainPolynomial_norm_sq_expand_complex]
  let S := Finset.range (n + 1)
  let A : ℕ → ℕ → ℂ := fun m l =>
    c m * (starRingEnd ℂ) (c l) * phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
      (wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ)) : ℂ)
  have hdiag (m : ℕ) : (A m m).re = ‖c m‖ ^ 2 * wideArcModeRealKernel n q 0 := by
    dsimp [A]
    simp only [sub_self, Int.cast_zero, zero_mul]
    have hp : phase 0 = 1 := by simp [phase]
    rw [hp, Complex.mul_conj']
    norm_cast
    ring
  have hsplit (m : ℕ) (hm : m ∈ S) :
      (∑ l ∈ S, A m l).re = ‖c m‖ ^ 2 * wideArcModeRealKernel n q 0 +
        (∑ l ∈ S.filter (fun l => l ≠ m), A m l).re := by
    have hfilter : S.filter (fun l => l = m) = {m} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hl
        exact hl.2
      · intro hl
        subst l
        exact ⟨hm, rfl⟩
    have h := Finset.sum_filter_add_sum_filter_not S (fun l => l = m) (A m)
    rw [hfilter, Finset.sum_singleton] at h
    have heq : (∑ l ∈ S, A m l) = A m m + ∑ l ∈ S.filter (fun l => l ≠ m), A m l := by
      exact h.symm
    rw [heq, Complex.add_re, hdiag]
  change (∑ m ∈ S, ∑ l ∈ S, A m l).re = _
  simp_rw [Complex.re_sum]
  calc
    _ = ∑ m ∈ S, (‖c m‖ ^ 2 * wideArcModeRealKernel n q 0 +
        (∑ l ∈ S.filter (fun l => l ≠ m), A m l).re) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [← Complex.re_sum]
      exact hsplit m hm
    _ = _ := by
      rw [Finset.sum_add_distrib]
      unfold plainPolynomialArcDiagonalEnergy plainPolynomialArcOffDiagonalEnergy
      change _ = _ + (∑ m ∈ S, ∑ l ∈ S.filter (fun l => l ≠ m), A m l).re
      rw [Complex.re_sum]

/-- Proper-prime-power arc energy split into its sparse diagonal and off-diagonal parts. -/
theorem dilatedPrimePowerPart_interval_energy_eq_diagonal_add_offDiagonal
    (n q : ℕ) (c₀ : ℝ) :
    (∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..
      ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖dilatedPrimePowerPart n (c₀ + β)‖ ^ 2) =
      plainPolynomialArcDiagonalEnergy n q
        (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ)) +
      plainPolynomialArcOffDiagonalEnergy n q
        (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ)) c₀ := by
  simp_rw [dilatedPrimePowerPart_eq_topProper]
  exact interval_plainPolynomial_norm_sq_eq_diagonal_add_offDiagonal n q _ c₀

/-! ### Milestone 163: sparse diagonal proper-power energy on the skirt -/

/-- Zero mode of the real symmetric kernel. -/
theorem wideArcModeRealKernel_zero (n q : ℕ) :
    wideArcModeRealKernel n q 0 =
      2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) := by
  simp [wideArcModeRealKernel]

/-- Diagonal arc energy is the squared coefficient mass times the zero-mode arc width. -/
theorem plainPolynomialArcDiagonalEnergy_eq (n q : ℕ) (c : ℕ → ℂ) :
    plainPolynomialArcDiagonalEnergy n q c =
      (∑ m ∈ Finset.range (n + 1), ‖c m‖ ^ 2) *
        (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
  unfold plainPolynomialArcDiagonalEnergy
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _hm
  rw [wideArcModeRealKernel_zero]

/-- Total diagonal proper-power energy on the small-modulus skirt. -/
def dilatedPrimePowerDiagonalSkirtEnergy (n R : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    ∑ _h ∈ (Finset.range q).filter (fun h => h.Coprime q),
      plainPolynomialArcDiagonalEnergy n q
        (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ))

/-- Uniform finite cap for the sparse diagonal proper-power skirt energy. -/
theorem dilatedPrimePowerDiagonalSkirtEnergy_le_cap {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n R : ℕ, 0 < n →
      dilatedPrimePowerDiagonalSkirtEnergy n R ≤
        ((max (N : ℝ) ((lowCut n : ℝ) ^ δ)) ^ 2 * (Real.log n) ^ 2 *
          (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ)) *
        (2 * ((cutoffH n : ℝ) / (n : ℝ))) * (R + 1 : ℝ) := by
  obtain ⟨N, hN⟩ := card_divisors_le_rpow_eventually_pow δ hδ
  refine ⟨N, fun n R hn => ?_⟩
  let c := fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ)
  let T := max (N : ℝ) ((lowCut n : ℝ) ^ δ)
  let C := T ^ 2 * (Real.log n) ^ 2 *
    (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ)
  have hT : 0 ≤ T := le_trans (Nat.cast_nonneg N) (le_max_left _ _)
  have hcoef : ∀ a, cutoffU n < a → a ≤ lowCut n →
      |lowMoebiusWeight (cutoffU n) a| ≤ T := by
    intro a _ haB
    have h1 : |lowMoebiusWeight (cutoffU n) a| ≤ (a.divisors.card : ℝ) :=
      abs_lowMoebiusWeight_le (cutoffU n) a
    by_cases ha : N ≤ a
    · have h2 : (a.divisors.card : ℝ) ≤ (a : ℝ) ^ δ := hN a ha
      have h3 : (a : ℝ) ^ δ ≤ (lowCut n : ℝ) ^ δ :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast haB) hδ.le
      exact h1.trans (h2.trans (h3.trans (le_max_right _ _)))
    · have h2 : (a.divisors.card : ℝ) ≤ (a : ℝ) :=
        Nat.cast_le.mpr (Nat.card_divisors_le_self a)
      have h3 : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : a ≤ N)
      exact h1.trans (h2.trans (h3.trans (le_max_left _ _)))
  have hL2 : (∑ m ∈ Finset.range (n + 1), ‖c m‖ ^ 2) ≤ C := by
    have h := sum_topProper_norm_sq_le (n := n) (V := cutoffU n) (T := T) hT hcoef
    exact h.trans (mul_le_mul_of_nonneg_left (by
      exact_mod_cast card_higherPower_products_le (lowCut n) n) (by positivity))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrow (q : ℕ) (hq : 0 < q) :
      (∑ _h ∈ (Finset.range q).filter (fun h => h.Coprime q),
        plainPolynomialArcDiagonalEnergy n q c) ≤
        C * (2 * ((cutoffH n : ℝ) / (n : ℝ))) := by
    calc
      _ = (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) *
          ((∑ m ∈ Finset.range (n + 1), ‖c m‖ ^ 2) *
            (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))) := by
        simp_rw [plainPolynomialArcDiagonalEnergy_eq]
        simp
      _ ≤ (q : ℝ) * (C * (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))) := by
        have hcard : (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) ≤ q := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
        have hprod : (∑ m ∈ Finset.range (n + 1), ‖c m‖ ^ 2) *
            (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) ≤
            C * (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right hL2 (by positivity)
        exact mul_le_mul hcard hprod (by positivity) (by positivity)
      _ = _ := by
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        field_simp
  unfold dilatedPrimePowerDiagonalSkirtEnergy
  calc
    _ ≤ ∑ _q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        C * (2 * ((cutoffH n : ℝ) / (n : ℝ))) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hrow q (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    _ = (((Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R)).card : ℝ) *
        C * (2 * ((cutoffH n : ℝ) / (n : ℝ))) := by simp; ring
    _ ≤ (R + 1 : ℝ) * C * (2 * ((cutoffH n : ℝ) / (n : ℝ))) := by
      have hcard : (((Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R)).card : ℝ) ≤
          (R + 1 : ℝ) := by
        have hsub : (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R) ⊆ Finset.range (R + 1) := by
          intro q hq
          have hqR := (Finset.mem_filter.mp hq).2
          exact Finset.mem_range.mpr (by omega)
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range (R + 1))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hC) (by positivity)
    _ = _ := by ring

/-! ### Milestone 164: eventual smallness of the sparse diagonal skirt energy -/

/-- The explicit proper-power mass cap is eventually at most `12 n^(15/16)`. -/
theorem dilatedPrimePowerMassCap_eventually_le (N : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (max (N : ℝ) ((lowCut n : ℝ) ^ (1 / 8 : ℝ))) ^ 2 * (Real.log n) ^ 2 *
        (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ) ≤
      12 * (n : ℝ) ^ (15 / 16 : ℝ) := by
  have htendpow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hNpow : ∀ᶠ n : ℕ in Filter.atTop, (N : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    htendpow.eventually_ge_atTop _
  have hlog1 : ∀ᶠ n : ℕ in Filter.atTop, Real.log n ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℕ)
      (by norm_num : (0 : ℝ) < 1 / 16)).def (by norm_num : (0 : ℝ) < 1)
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually h),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simpa only [Real.rpow_natCast, pow_one, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (Real.log_nonneg hnR)] using hn
  have hlog2 : ∀ᶠ n : ℕ in Filter.atTop, (Real.log n) ^ 2 ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℕ)
      (by norm_num : (0 : ℝ) < 1 / 16)).def (by norm_num : (0 : ℝ) < 1)
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually h),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simpa only [Real.rpow_natCast, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (sq_nonneg (Real.log n))] using hn
  filter_upwards [hNpow, hlog1, hlog2, Filter.eventually_ge_atTop 1]
    with n hNpow hnlog hnlog2 hn1
  have hn0 : 0 < n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hBr : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hBpow : (((lowCut n : ℝ) ^ (1 / 8 : ℝ)) ^ 2) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have hpow : (((lowCut n : ℝ) ^ (1 / 8 : ℝ)) ^ 2) =
        (lowCut n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow]
    calc
      _ ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hBr (by norm_num)
      _ = _ := by rw [← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hmax : (max (N : ℝ) ((lowCut n : ℝ) ^ (1 / 8 : ℝ))) ^ 2 ≤
      (n : ℝ) ^ (1 / 16 : ℝ) := by
    rcases le_total ((lowCut n : ℝ) ^ (1 / 8 : ℝ)) (N : ℝ) with h | h
    · rw [max_eq_left h]
      exact hNpow
    · rw [max_eq_right h]
      exact hBpow
  have hlogtwo : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
    have hpow : ((2 : ℝ) ^ (Nat.log 2 n)) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hn0.ne'
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hk : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
    nlinarith
  have hlogcount : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 16 : ℝ) := by
    have hone : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := Real.one_le_rpow hnR (by norm_num)
    push_cast
    calc
      (Nat.log 2 n : ℝ) + 1 ≤ 2 * Real.log n + 1 := by linarith
      _ ≤ 2 * (n : ℝ) ^ (1 / 16 : ℝ) + (n : ℝ) ^ (1 / 16 : ℝ) := by
        nlinarith [hnlog, hone]
      _ = 3 * (n : ℝ) ^ (1 / 16 : ℝ) := by ring
  have hBcount : ((lowCut n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hone : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hnR (by norm_num)
    push_cast
    nlinarith [hBr, hone]
  have hsqrt : Nat.sqrt n ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    have hR : ((Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)) ≤ n := by
      exact_mod_cast Nat.sqrt_le n
    simpa only [sq] using hR
  have hsqrtR : (Real.sqrt n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hScount : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hone : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← hsqrtR]
      exact Real.one_le_sqrt.mpr hnR
    push_cast
    nlinarith [hsqrt, hone, hsqrtR]
  have hcount : (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ) ≤
      12 * (n : ℝ) ^ (13 / 16 : ℝ) := by
    have hlogcount' : (Nat.log 2 n : ℝ) + 1 ≤ 3 * (n : ℝ) ^ (1 / 16 : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hlogcount
    have hBcount' : (lowCut n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hBcount
    have hScount' : (Nat.sqrt n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hScount
    calc
      _ ≤ (3 * (n : ℝ) ^ (1 / 16 : ℝ)) * (2 * (n : ℝ) ^ (1 / 4 : ℝ)) *
          (2 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
        push_cast
        exact mul_le_mul (mul_le_mul hlogcount' hBcount' (by positivity) (by positivity))
          hScount' (by positivity) (by positivity)
      _ = 12 * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) *
          (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by exact_mod_cast hn0 : (0 : ℝ) < n),
          ← Real.rpow_add (by exact_mod_cast hn0 : (0 : ℝ) < n)]
        norm_num
  calc
    _ = ((max (N : ℝ) ((lowCut n : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
      (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ)) *
      (Real.log n) ^ 2 := by ring
    _ ≤ ((n : ℝ) ^ (1 / 16 : ℝ) * (12 * (n : ℝ) ^ (13 / 16 : ℝ))) *
      (n : ℝ) ^ (1 / 16 : ℝ) := by
      have hmul := mul_le_mul hmax hcount (by positivity) (by positivity)
      exact mul_le_mul hmul hnlog2 (by positivity) (by positivity)
    _ = 12 * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (13 / 16 : ℝ) *
      (n : ℝ) ^ (1 / 16 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add (by exact_mod_cast hn0 : (0 : ℝ) < n),
        ← Real.rpow_add (by exact_mod_cast hn0 : (0 : ℝ) < n)]
      norm_num

/-- The sparse diagonal proper-power skirt energy is eventually `o(n)`. -/
theorem dilatedPrimePowerDiagonalSkirtEnergy_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedPrimePowerDiagonalSkirtEnergy n (longModulusCutoff n) ≤ ε * (n : ℝ) := by
  obtain ⟨N, hcap⟩ := dilatedPrimePowerDiagonalSkirtEnergy_le_cap
    (δ := 1 / 8) (by norm_num)
  have hcapSmall := dilatedPrimePowerMassCap_eventually_le N
  have hlog3 : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log n) ^ 3 ≤ (ε / 294912) * (n : ℝ) ^ (35 / 48 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (3 : ℕ)
      (by norm_num : (0 : ℝ) < 35 / 48)).def (by positivity : 0 < ε / 294912)
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually h),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simpa only [Real.rpow_natCast,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (by positivity : 0 ≤ (Real.log n) ^ 3)] using hn
  filter_upwards [hcapSmall, hlog3, eventually_n_div_lowCut_ge 1,
    Filter.eventually_ge_atTop 3] with n hsmall hnlog hNmin hn3
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hH := cutoffH_le_power_log n (by omega)
  have hRle := longModulusCutoff_le_two_log n hNmin
  have hlog1 : (1 : ℝ) ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hRplus : ((longModulusCutoff n : ℝ) + 1) ≤ 3 * Real.log n := by
    nlinarith
  have hHdiv : 2 * ((cutoffH n : ℝ) / (n : ℝ)) ≤
      2 * (4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2 / (n : ℝ)) := by
    gcongr
  have hpow : (n : ℝ) ^ (15 / 16 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ) =
      (n : ℝ) ^ (13 / 48 : ℝ) := by
    rw [← Real.rpow_add hnR, ← Real.rpow_sub_one hnR.ne']
    norm_num
  calc
    _ ≤ ((max (N : ℝ) ((lowCut n : ℝ) ^ (1 / 8 : ℝ))) ^ 2 * (Real.log n) ^ 2 *
      (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ)) *
      (2 * ((cutoffH n : ℝ) / (n : ℝ))) * ((longModulusCutoff n : ℝ) + 1) :=
        hcap n (longModulusCutoff n) hn0
    _ ≤ (12 * (n : ℝ) ^ (15 / 16 : ℝ)) *
      (2 * ((cutoffH n : ℝ) / (n : ℝ))) * ((longModulusCutoff n : ℝ) + 1) := by
      gcongr
    _ ≤ (12 * (n : ℝ) ^ (15 / 16 : ℝ)) *
      (2 * (4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2 / (n : ℝ))) *
      (3 * Real.log n) := by
      have hRcast : ((longModulusCutoff n : ℝ) + 1) ≤ 3 * Real.log n := hRplus
      gcongr
    _ = 294912 * ((n : ℝ) ^ (15 / 16 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ)) *
      (Real.log n) ^ 3 := by ring
    _ = 294912 * (n : ℝ) ^ (13 / 48 : ℝ) * (Real.log n) ^ 3 := by rw [hpow]
    _ ≤ 294912 * (n : ℝ) ^ (13 / 48 : ℝ) *
      ((ε / 294912) * (n : ℝ) ^ (35 / 48 : ℝ)) :=
        mul_le_mul_of_nonneg_left hnlog (by positivity)
    _ = 294912 * ((n : ℝ) ^ (13 / 48 : ℝ) * (n : ℝ) ^ (35 / 48 : ℝ)) *
      (ε / 294912) := by ring
    _ = ε * (n : ℝ) := by
      rw [← Real.rpow_add hnR]
      norm_num
      ring

/-! ### Milestone 165: numerator collapse for off-diagonal arc energy -/

/-- Off-diagonal energy after summing all reduced numerators into signed Ramanujan phases. -/
def plainPolynomialArcOffDiagonalRamanujanEnergy (n q : ℕ) (c : ℕ → ℂ) : ℝ :=
  (∑ m ∈ Finset.range (n + 1),
    ∑ l ∈ (Finset.range (n + 1)).filter (fun l => l ≠ m),
      c m * (starRingEnd ℂ) (c l) *
        ramanujanPhase q (((m : ℤ) - (l : ℤ) : ℤ) : ℝ) *
        (wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ)) : ℂ)).re

/-- Summing translated off-diagonal energy over reduced numerators gives the exact Ramanujan form. -/
theorem sum_plainPolynomialArcOffDiagonalEnergy_eq_ramanujan
    (n q : ℕ) (c : ℕ → ℂ) :
    (∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
      plainPolynomialArcOffDiagonalEnergy n q c ((h : ℝ) / (q : ℝ))) =
      plainPolynomialArcOffDiagonalRamanujanEnergy n q c := by
  classical
  let H := (Finset.range q).filter (fun h => h.Coprime q)
  let S := Finset.range (n + 1)
  let A : ℕ → ℕ → ℕ → ℂ := fun h m l =>
    c m * (starRingEnd ℂ) (c l) *
      phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * ((h : ℝ) / (q : ℝ))) *
      (wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ)) : ℂ)
  let B : ℕ → ℕ → ℂ := fun m l =>
    c m * (starRingEnd ℂ) (c l) * (wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ)) : ℂ)
  have hcomplex :
      (∑ h ∈ H, ∑ m ∈ S, ∑ l ∈ S.filter (fun l => l ≠ m), A h m l) =
        ∑ m ∈ S, ∑ l ∈ S.filter (fun l => l ≠ m),
          c m * (starRingEnd ℂ) (c l) *
            ramanujanPhase q (((m : ℤ) - (l : ℤ) : ℤ) : ℝ) *
            (wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ)) : ℂ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _hm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _hl
    have hfactor (h : ℕ) : A h m l =
        B m l * phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * ((h : ℝ) / (q : ℝ))) := by
      dsimp [A, B]
      ring
    simp_rw [hfactor]
    rw [← Finset.mul_sum]
    rw [show (∑ h ∈ H, phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * ((h : ℝ) / (q : ℝ)))) =
      ramanujanPhase q (((m : ℤ) - (l : ℤ) : ℤ) : ℝ) from rfl]
    dsimp [B]
    ring
  have hre := congrArg Complex.re hcomplex
  unfold plainPolynomialArcOffDiagonalEnergy plainPolynomialArcOffDiagonalRamanujanEnergy
  simpa only [Complex.re_sum] using hre

/-- Proper-power off-diagonal numerator sums collapse to signed Ramanujan phases. -/
theorem dilatedPrimePowerPart_numerator_offDiagonal_eq_ramanujan (n q : ℕ) :
    (∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
      plainPolynomialArcOffDiagonalEnergy n q
        (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ)) ((h : ℝ) / (q : ℝ))) =
      plainPolynomialArcOffDiagonalRamanujanEnergy n q
        (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ)) := by
  exact sum_plainPolynomialArcOffDiagonalEnergy_eq_ramanujan n q _

/-! ### Milestone 166: gcd-weighted Ramanujan summands -/

/-- Pointwise norm cap for one signed Ramanujan/frequency-difference summand. -/
theorem plainPolynomialArcOffDiagonalRamanujanTerm_norm_le
    (n q : ℕ) (c : ℕ → ℂ) (m l : ℕ) :
    ‖c m * (starRingEnd ℂ) (c l) * ramanujanPhase q (((m : ℤ) - (l : ℤ) : ℤ) : ℝ) *
      (wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ)) : ℂ)‖ ≤
      ‖c m * c l‖ * (q.gcd ((m : ℤ) - (l : ℤ)).natAbs : ℝ) *
        |wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ))| := by
  have hram := ramanujanPhase_int_norm_le_gcd q ((m : ℤ) - (l : ℤ))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcoef : ‖c m * (starRingEnd ℂ) (c l)‖ = ‖c m * c l‖ := by
    simp [norm_mul]
  rw [hcoef]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hram (norm_nonneg _)) (abs_nonneg _)

/-! ### Milestone 167: global gcd-weighted Ramanujan cap -/

/-- The absolute real part of a finite complex sum is bounded by its norm sum. -/
theorem abs_re_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    |(∑ i ∈ s, f i).re| ≤ ∑ i ∈ s, ‖f i‖ :=
  (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)

/-- A pointwise cap on the summands gives a cap on a finite nested complex sum. -/
theorem abs_re_nestedSum_le {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ)
    (A : ι → κ → ℂ) (B : ι → κ → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ t i, ‖A i j‖ ≤ B i j) :
    |(∑ i ∈ s, ∑ j ∈ t i, A i j).re| ≤ ∑ i ∈ s, ∑ j ∈ t i, B i j := by
  calc
    _ ≤ ∑ i ∈ s, ‖∑ j ∈ t i, A i j‖ :=
      abs_re_sum_le s (fun i => ∑ j ∈ t i, A i j)
    _ ≤ ∑ i ∈ s, ∑ j ∈ t i, ‖A i j‖ := by
      apply Finset.sum_le_sum
      intro i _hi
      exact norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact h i hi j hj

/-- Finite cap obtained by applying M166 to every signed off-diagonal summand. -/
def plainPolynomialArcOffDiagonalRamanujanCap (n q : ℕ) (c : ℕ → ℂ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1),
    ∑ l ∈ (Finset.range (n + 1)).filter (fun l => l ≠ m),
      ‖c m * c l‖ * (q.gcd ((m : ℤ) - (l : ℤ)).natAbs : ℝ) *
        |wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ))|

/-- The complete signed off-diagonal Ramanujan energy is bounded by its gcd-weighted finite cap. -/
theorem plainPolynomialArcOffDiagonalRamanujanEnergy_le_cap (n q : ℕ) (c : ℕ → ℂ) :
    |plainPolynomialArcOffDiagonalRamanujanEnergy n q c| ≤
      plainPolynomialArcOffDiagonalRamanujanCap n q c := by
  unfold plainPolynomialArcOffDiagonalRamanujanEnergy
  unfold plainPolynomialArcOffDiagonalRamanujanCap
  refine abs_re_nestedSum_le (ι := ℕ) (κ := ℕ) (Finset.range (n + 1))
    (fun m => (Finset.range (n + 1)).filter (fun l => l ≠ m))
    (fun m l => c m * (starRingEnd ℂ) (c l) *
      ramanujanPhase q (((m : ℤ) - (l : ℤ) : ℤ) : ℝ) *
        (wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ)) : ℂ))
    (fun m l => ‖c m * c l‖ * (q.gcd ((m : ℤ) - (l : ℤ)).natAbs : ℝ) *
      |wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ))|) ?_
  intro m _hm l _hl
  exact plainPolynomialArcOffDiagonalRamanujanTerm_norm_le n q c m l

/-- Proper-power off-diagonal Ramanujan energy is bounded by the global gcd-weighted cap. -/
theorem dilatedPrimePowerPart_offDiagonal_le_cap (n q : ℕ) :
    |plainPolynomialArcOffDiagonalRamanujanEnergy n q
      (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ))| ≤
      plainPolynomialArcOffDiagonalRamanujanCap n q
        (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ)) := by
  exact plainPolynomialArcOffDiagonalRamanujanEnergy_le_cap n q _

/-! ### Milestone 168: proper-power support localization -/

/-- The gcd-weighted cap restricted to an arbitrary finite frequency cover. -/
def plainPolynomialArcOffDiagonalRamanujanCapOn
    (n q : ℕ) (c : ℕ → ℂ) (S : Finset ℕ) : ℝ :=
  ∑ m ∈ S, ∑ l ∈ S.filter (fun l => l ≠ m),
    ‖c m * c l‖ * (q.gcd ((m : ℤ) - (l : ℤ)).natAbs : ℝ) *
      |wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ))|

/-- Frequencies outside a proved support cover can be deleted from both cap sums exactly. -/
theorem plainPolynomialArcOffDiagonalRamanujanCap_eq_on
    (n q : ℕ) (c : ℕ → ℂ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (n + 1))
    (hc : ∀ m ∈ Finset.range (n + 1), m ∉ S → c m = 0) :
    plainPolynomialArcOffDiagonalRamanujanCap n q c =
      plainPolynomialArcOffDiagonalRamanujanCapOn n q c S := by
  classical
  have hinner (m : ℕ) :
      (∑ l ∈ (Finset.range (n + 1)).filter (fun l => l ≠ m),
        ‖c m * c l‖ * (q.gcd ((m : ℤ) - (l : ℤ)).natAbs : ℝ) *
          |wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ))|) =
        ∑ l ∈ S.filter (fun l => l ≠ m),
          ‖c m * c l‖ * (q.gcd ((m : ℤ) - (l : ℤ)).natAbs : ℝ) *
            |wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ))| := by
    symm
    apply Finset.sum_subset
    · intro l hl
      obtain ⟨hlS, hlm⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨hS hlS, hlm⟩
    · intro l hlrange hnot
      have hlS : l ∉ S := by
        intro hl
        apply hnot
        exact Finset.mem_filter.mpr ⟨hl, (Finset.mem_filter.mp hlrange).2⟩
      have hcl : c l = 0 := hc l (Finset.mem_filter.mp hlrange).1 hlS
      simp [hcl]
  unfold plainPolynomialArcOffDiagonalRamanujanCap
    plainPolynomialArcOffDiagonalRamanujanCapOn
  calc
    _ = ∑ m ∈ Finset.range (n + 1), ∑ l ∈ S.filter (fun l => l ≠ m),
        ‖c m * c l‖ * (q.gcd ((m : ℤ) - (l : ℤ)).natAbs : ℝ) *
          |wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ))| := by
      apply Finset.sum_congr rfl
      intro m _hm
      exact hinner m
    _ = _ := by
      symm
      apply Finset.sum_subset hS
      intro m hmrange hmnot
      have hcm : c m = 0 := hc m hmrange hmnot
      simp [hcm]

/-- Frequencies in `[0,n]` belonging to the proved proper-power support cover. -/
def topProperSupportCover (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter
    (fun m => m ∈ higherPowerProducts (lowCut n) n)

/-- A proper-power coefficient outside the support cover vanishes. -/
theorem lowBandCoefficientTopProper_eq_zero_of_not_mem_supportCover
    (n V m : ℕ) (hm : m ∈ Finset.range (n + 1))
    (hnot : m ∉ topProperSupportCover n) :
    lowBandCoefficientTopProper n V m = 0 := by
  by_contra hne
  apply hnot
  apply Finset.mem_filter.mpr
  refine ⟨hm, ?_⟩
  exact lowBandCoefficientTopProper_mem_cover n V m
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hne

/-- The proper-power gcd-weighted cap localizes exactly to its sparse support cover. -/
theorem plainPolynomialArcOffDiagonalRamanujanCap_topProper_eq_support
    (n q : ℕ) :
    plainPolynomialArcOffDiagonalRamanujanCap n q
        (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ)) =
      plainPolynomialArcOffDiagonalRamanujanCapOn n q
        (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ))
        (topProperSupportCover n) := by
  apply plainPolynomialArcOffDiagonalRamanujanCap_eq_on
  · exact Finset.filter_subset _ _
  · intro m hm hnot
    have hmzero := lowBandCoefficientTopProper_eq_zero_of_not_mem_supportCover
      n (cutoffU n) m hm hnot
    simp [hmzero]

/-- The signed proper-power off-diagonal energy is bounded by its support-localized cap. -/
theorem dilatedPrimePowerPart_offDiagonal_le_support_cap (n q : ℕ) :
    |plainPolynomialArcOffDiagonalRamanujanEnergy n q
      (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ))| ≤
      plainPolynomialArcOffDiagonalRamanujanCapOn n q
        (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ))
        (topProperSupportCover n) :=
  (dilatedPrimePowerPart_offDiagonal_le_cap n q).trans_eq
    (plainPolynomialArcOffDiagonalRamanujanCap_topProper_eq_support n q)

/-! ### Milestone 169: the direct support-cardinality cap -/

/-- A uniform coefficient bound turns the localized cap into a support-cardinality estimate. -/
theorem plainPolynomialArcOffDiagonalRamanujanCapOn_le_card
    (n q : ℕ) (c : ℕ → ℂ) (S : Finset ℕ) (hq : 0 < q) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ m ∈ S, ‖c m‖ ≤ C) :
    plainPolynomialArcOffDiagonalRamanujanCapOn n q c S ≤
      C ^ 2 * (q : ℝ) * (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) *
        (S.card : ℝ) ^ 2 := by
  classical
  have hterm (m l : ℕ) (hm : m ∈ S) (hl : l ∈ S) :
      ‖c m * c l‖ * (q.gcd ((m : ℤ) - (l : ℤ)).natAbs : ℝ) *
          |wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ))| ≤
        C ^ 2 * (q : ℝ) * (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
    have hprod : ‖c m * c l‖ ≤ C ^ 2 := by
      rw [norm_mul]
      calc
        ‖c m‖ * ‖c l‖ ≤ C * C :=
          mul_le_mul (hc m hm) (hc l hl) (norm_nonneg _) hC
        _ = C ^ 2 := by ring
    have hgcd : (q.gcd ((m : ℤ) - (l : ℤ)).natAbs : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.gcd_le_left ((m : ℤ) - (l : ℤ)).natAbs hq
    have hkernel := wideArcModeRealKernel_abs_le_two_radius n q ((m : ℤ) - (l : ℤ))
    calc
      _ = (‖c m * c l‖ * (q.gcd ((m : ℤ) - (l : ℤ)).natAbs : ℝ)) *
          |wideArcModeRealKernel n q ((m : ℤ) - (l : ℤ))| := by ring
      _ ≤ (C ^ 2 * (q : ℝ)) *
          (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
        apply mul_le_mul _ hkernel (abs_nonneg _) (by positivity)
        exact mul_le_mul hprod hgcd (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  unfold plainPolynomialArcOffDiagonalRamanujanCapOn
  calc
    _ ≤ ∑ m ∈ S, ∑ l ∈ S.filter (fun l => l ≠ m),
        C ^ 2 * (q : ℝ) * (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro l hl
      exact hterm m l hm (Finset.mem_filter.mp hl).1
    _ ≤ ∑ m ∈ S, ∑ _l ∈ S,
        C ^ 2 * (q : ℝ) * (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
      apply Finset.sum_le_sum
      intro m _hm
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro l _hl _hnot
      positivity
    _ = _ := by simp; ring

/-- The direct proper-power support cap with a uniform logarithmic coefficient envelope. -/
theorem topProperSupportCap_le_card (n q : ℕ) (hq : 0 < q) {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n →
      |lowMoebiusWeight (cutoffU n) a| ≤ T) :
    plainPolynomialArcOffDiagonalRamanujanCapOn n q
        (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ))
        (topProperSupportCover n) ≤
      (T * Real.log n) ^ 2 * (q : ℝ) *
        (2 * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))) *
          ((topProperSupportCover n).card : ℝ) ^ 2 := by
  apply plainPolynomialArcOffDiagonalRamanujanCapOn_le_card _ _ _ _ hq (by positivity)
  intro m hm
  have hmrange := (Finset.mem_filter.mp hm).1
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmrange)
  have hcoef := lowBandCoefficientTopProper_abs_le n (cutoffU n) m hT hc
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst m
    have hnonneg : 0 ≤ T * Real.log (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · simp [hn0]
      · exact mul_nonneg hT (Real.log_nonneg (by exact_mod_cast hn0))
    have hzero : ‖(lowBandCoefficientTopProper n (cutoffU n) 0 : ℂ)‖ ≤ 0 := by
      simpa only [Nat.cast_zero, Real.log_zero, mul_zero] using hcoef
    exact hzero.trans hnonneg
  · have hlog : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hmn)
    exact hcoef.trans (mul_le_mul_of_nonneg_left hlog hT)

/-- For positive `n,q`, the direct support cap cancels the Ramanujan modulus against arc height. -/
theorem topProperSupportCap_le_card_simplified (n q : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n →
      |lowMoebiusWeight (cutoffU n) a| ≤ T) (hn : 0 < n) (hq : 0 < q) :
    plainPolynomialArcOffDiagonalRamanujanCapOn n q
        (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ))
        (topProperSupportCover n) ≤
      (2 * (cutoffH n : ℝ) / (n : ℝ)) * (T * Real.log n) ^ 2 *
        ((topProperSupportCover n).card : ℝ) ^ 2 := by
  apply (topProperSupportCap_le_card n q hq hT hc).trans_eq
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

/-- The direct support cap with the explicit proper-power cover cardinality. -/
theorem topProperSupportCap_le_explicit (n q : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ a, cutoffU n < a → a ≤ lowCut n →
      |lowMoebiusWeight (cutoffU n) a| ≤ T) (hn : 0 < n) (hq : 0 < q) :
    plainPolynomialArcOffDiagonalRamanujanCapOn n q
        (fun m => (lowBandCoefficientTopProper n (cutoffU n) m : ℂ))
        (topProperSupportCover n) ≤
      (2 * (cutoffH n : ℝ) / (n : ℝ)) * (T * Real.log n) ^ 2 *
        (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ) ^ 2 := by
  apply (topProperSupportCap_le_card_simplified n q hT hc hn hq).trans
  have hcardNat : (topProperSupportCover n).card ≤
      (Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) := by
    apply (Finset.card_le_card (show topProperSupportCover n ⊆
      higherPowerProducts (lowCut n) n from fun m hm => (Finset.mem_filter.mp hm).2)).trans
    exact card_higherPower_products_le (lowCut n) n
  have hcard : ((topProperSupportCover n).card : ℝ) ≤
      (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ) := by
    exact_mod_cast hcardNat
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-! ### Milestone 170: periodic transport from Parseval to the proper-power skirt -/

/-- Continuity of the proper-power energy density on a translated arc. -/
theorem continuous_dilated_prime_power_energy (n q h : ℕ) : Continuous (fun β : ℝ =>
    ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) := by
  unfold dilatedPrimePowerPart primePowerCorrection phase
  fun_prop

/-- The proper-power energy density is `1`-periodic in the archimedean offset. -/
theorem dilated_prime_power_periodic (n q h : ℕ) :
    Function.Periodic (fun β : ℝ =>
      ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) 1 := by
  intro β
  apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
  simp_rw [dilatedPrimePowerPart_eq_topProper]
  rw [show (h : ℝ) / (q : ℝ) + (β + 1) =
    ((h : ℝ) / (q : ℝ) + β) + 1 by ring]
  exact plainPolynomial_add_one n _ _

/-- Full-circle proper-power energy is invariant under an arbitrary real translation. -/
theorem integral_dilatedPrimePowerPart_add (n : ℕ) (c : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖dilatedPrimePowerPart n (c + t)‖ ^ 2) =
      ∫ t in (0 : ℝ)..1, ‖dilatedPrimePowerPart n t‖ ^ 2 := by
  let g : ℝ → ℝ := fun t => ‖dilatedPrimePowerPart n t‖ ^ 2
  have hper : Function.Periodic g 1 := by
    simpa [g] using dilated_prime_power_periodic n 0 0
  calc
    _ = ∫ t in c..c + 1, g t := by
      simpa only [g, zero_add, add_zero] using
        (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (1 : ℝ)) g c)
    _ = _ := by
      simpa only [g, zero_add] using hper.intervalIntegral_add_eq c 0

/-- One translated proper-power skirt cell is bounded by its full-circle energy. -/
theorem dilatedPrimePowerPart_skirt_le_fullCircle_cell (n q h H₀ : ℕ) (hn : 0 < n)
    (hq : 0 < q) (hHn : (cutoffH n : ℝ) / (n : ℝ) ≤ 1 / 2) :
    ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
      ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) +
      (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2)) ≤
    ∫ t in (0 : ℝ)..1, ‖dilatedPrimePowerPart n t‖ ^ 2 := by
  have hρhalf : (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ 1 / 2 := by
    calc
      _ ≤ (cutoffH n : ℝ) / (n : ℝ) := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      _ ≤ _ := hHn
  calc
    _ ≤ ∫ t in (0 : ℝ)..1,
        ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + t)‖ ^ 2 :=
      interval_skirt_energy_le_period
        (fun β : ℝ => ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2)
        (continuous_dilated_prime_power_energy n q h) (fun _ => by positivity)
        (dilated_prime_power_periodic n q h)
        (ρ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))
        (ρ₀ := innerArcRadius n q H₀) (by positivity) hρhalf
        (innerArcRadius_nonneg_le n q H₀).1
    _ = _ := integral_dilatedPrimePowerPart_add n ((h : ℝ) / (q : ℝ))

/-- Periodicity and Parseval bound the exact proper-power skirt by logarithmically many
copies of its full-circle energy. -/
theorem dilatedPrimePowerSkirtEnergy_le_fullCircle (n R H₀ : ℕ) (hn : 0 < n)
    (hHn : (cutoffH n : ℝ) / (n : ℝ) ≤ 1 / 2) :
    dilatedPrimePowerSkirtEnergy n R H₀ ≤
      (R + 1 : ℝ) ^ 2 * (∫ t in (0 : ℝ)..1, ‖dilatedPrimePowerPart n t‖ ^ 2) := by
  classical
  let Q := (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R)
  let I := ∫ t in (0 : ℝ)..1, ‖dilatedPrimePowerPart n t‖ ^ 2
  have hI : 0 ≤ I :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
  have hQcard : (Q.card : ℝ) ≤ (R + 1 : ℝ) := by
    have hsub : Q ⊆ Finset.range (R + 1) := by
      intro q hq
      have hqR := (Finset.mem_filter.mp hq).2
      exact Finset.mem_range.mpr (by omega)
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range (R + 1))
  unfold dilatedPrimePowerSkirtEnergy
  change (∑ q ∈ Q, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
    ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
      ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) +
      (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2))) ≤
    (R + 1 : ℝ) ^ 2 * I
  calc
    _ ≤ ∑ q ∈ Q, ∑ _h ∈ (Finset.range q).filter (fun h => h.Coprime q), I := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum
      intro h _hh
      exact dilatedPrimePowerPart_skirt_le_fullCircle_cell n q h H₀ hn
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 hHn
    _ = ∑ q ∈ Q, (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) * I := by
      simp
    _ ≤ ∑ _q ∈ Q, (R + 1 : ℝ) * I := by
      apply Finset.sum_le_sum
      intro q hq
      have hqR : q ≤ R := (Finset.mem_filter.mp hq).2
      have hcard : (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) ≤
          (R + 1 : ℝ) := by
        have hc : ((Finset.range q).filter (fun h => h.Coprime q)).card ≤ q :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
        exact_mod_cast hc.trans (by omega : q ≤ R + 1)
      exact mul_le_mul_of_nonneg_right hcard hI
    _ = (Q.card : ℝ) * ((R + 1 : ℝ) * I) := by simp
    _ ≤ (R + 1 : ℝ) * ((R + 1 : ℝ) * I) := by
      exact mul_le_mul_of_nonneg_right hQcard (mul_nonneg (by positivity) hI)
    _ = _ := by ring

/-! ### Milestone 171: the exact proper-power skirt is small -/

/-- The proper-prime-power correction has `o(n)` energy on the actual two-sided small-modulus skirt. -/
theorem dilatedPrimePowerSkirtEnergy_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedPrimePowerSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        ε * (n : ℝ) := by
  obtain ⟨N, hcap⟩ := dilatedPrimePowerPart_fullCircle_cap (ε := 1 / 8) (by norm_num)
  have hmass := dilatedPrimePowerMassCap_eventually_le N
  have hlog2 : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log n) ^ 2 ≤ (ε / 108) * (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℕ)
      (by norm_num : (0 : ℝ) < 1 / 16)).def (by positivity : 0 < ε / 108)
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually h),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simpa only [Real.rpow_natCast,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (sq_nonneg (Real.log n))] using hn
  filter_upwards [hmass, hlog2, eventually_n_div_lowCut_ge 1,
    eventually_arc_cutoff_bound, Filter.eventually_ge_atTop 3]
    with n hmass hnlog hNmin hcut hn3
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hB1 : 1 ≤ cutoffB n := by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_rpow hnR1 (by norm_num)
  have hmainR : ((512 * (cutoffB n) ^ 2 * logSq n : ℕ) : ℝ) < n := by
    exact_mod_cast hcut
  have hHr : (cutoffH n : ℝ) / (n : ℝ) < 1 / (2 * (cutoffB n : ℝ)) := by
    have hmul : (cutoffH n : ℝ) * (2 * (cutoffB n : ℝ)) < n := by
      unfold cutoffH
      unfold logSq at hmainR
      convert hmainR using 1 <;> push_cast <;> ring
    have hlt : (cutoffH n : ℝ) < (n : ℝ) / (2 * (cutoffB n : ℝ)) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * cutoffB n)).mpr hmul
    calc
      _ < ((n : ℝ) / (2 * (cutoffB n : ℝ))) / (n : ℝ) :=
        div_lt_div_of_pos_right hlt hnR
      _ = _ := by field_simp
  have hhalf : 1 / (2 * (cutoffB n : ℝ)) ≤ 1 / 2 := by
    have hB : (1 : ℝ) ≤ cutoffB n := by exact_mod_cast hB1
    gcongr
    nlinarith
  have hHn : (cutoffH n : ℝ) / (n : ℝ) ≤ 1 / 2 := hHr.le.trans hhalf
  have hRle := longModulusCutoff_le_two_log n hNmin
  have hlog1 : (1 : ℝ) ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hRplus : ((longModulusCutoff n : ℝ) + 1) ≤ 3 * Real.log n := by
    nlinarith
  calc
    _ ≤ ((longModulusCutoff n : ℝ) + 1) ^ 2 *
        (∫ t in (0 : ℝ)..1, ‖dilatedPrimePowerPart n t‖ ^ 2) :=
      dilatedPrimePowerSkirtEnergy_le_fullCircle n (longModulusCutoff n)
        (longModulusCutoff n) hn0 hHn
    _ ≤ ((longModulusCutoff n : ℝ) + 1) ^ 2 *
        ((max (N : ℝ) ((lowCut n : ℝ) ^ (1 / 8 : ℝ))) ^ 2 * (Real.log n) ^ 2 *
          (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (hcap n) (sq_nonneg _)
    _ ≤ ((longModulusCutoff n : ℝ) + 1) ^ 2 *
        (12 * (n : ℝ) ^ (15 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
    _ ≤ (3 * Real.log n) ^ 2 * (12 * (n : ℝ) ^ (15 / 16 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) hRplus 2
    _ = 108 * (n : ℝ) ^ (15 / 16 : ℝ) * (Real.log n) ^ 2 := by ring
    _ ≤ 108 * (n : ℝ) ^ (15 / 16 : ℝ) *
        ((ε / 108) * (n : ℝ) ^ (1 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left hnlog (by positivity)
    _ = ε * ((n : ℝ) ^ (15 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hnR]; norm_num

/-! ### Milestone 172: parent skirt split with only long error and model energy left -/

/-- A three-term majorant integrates over an ordered interval. -/
theorem intervalIntegral_le_three {a b : ℝ} (hab : a ≤ b)
    (f₀ f₁ f₂ f₃ : ℝ → ℝ) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h : ∀ x, f₀ x ≤ 3 * f₁ x + 3 * f₂ x + 3 * f₃ x) :
    (∫ x in a..b, f₀ x) ≤
      3 * (∫ x in a..b, f₁ x) + 3 * (∫ x in a..b, f₂ x) +
        3 * (∫ x in a..b, f₃ x) := by
  have hi₁ : IntervalIntegrable (fun x => 3 * f₁ x) volume a b :=
    (continuous_const.mul hf₁).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun x => 3 * f₂ x) volume a b :=
    (continuous_const.mul hf₂).intervalIntegrable _ _
  have hi₃ : IntervalIntegrable (fun x => 3 * f₃ x) volume a b :=
    (continuous_const.mul hf₃).intervalIntegrable _ _
  calc
    _ ≤ ∫ x in a..b, (3 * f₁ x + 3 * f₂ x + 3 * f₃ x) :=
      intervalIntegral.integral_mono_on hab (hf₀.intervalIntegrable _ _)
        ((hi₁.add hi₂).add hi₃) (fun x _ => h x)
    _ = _ := by
      rw [intervalIntegral.integral_add (hi₁.add hi₂) hi₃,
        intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- The same three-term majorant controls the two outer arc intervals. -/
theorem interval_skirt_energy_le_three {ρ ρ₀ : ℝ} (hρ : ρ₀ ≤ ρ)
    (f₀ f₁ f₂ f₃ : ℝ → ℝ) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h : ∀ x, f₀ x ≤ 3 * f₁ x + 3 * f₂ x + 3 * f₃ x) :
    ((∫ x in (-ρ)..(-ρ₀), f₀ x) + (∫ x in ρ₀..ρ, f₀ x)) ≤
      3 * ((∫ x in (-ρ)..(-ρ₀), f₁ x) + (∫ x in ρ₀..ρ, f₁ x)) +
      3 * ((∫ x in (-ρ)..(-ρ₀), f₂ x) + (∫ x in ρ₀..ρ, f₂ x)) +
      3 * ((∫ x in (-ρ)..(-ρ₀), f₃ x) + (∫ x in ρ₀..ρ, f₃ x)) := by
  have hleft := intervalIntegral_le_three (a := -ρ) (b := -ρ₀) (by linarith)
    f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂ hf₃ h
  have hright := intervalIntegral_le_three (a := ρ₀) (b := ρ) hρ
    f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂ hf₃ h
  linarith

/-- Pointwise actual-minus-model energy splits into long, short, and proper-power parts. -/
theorem actual_sub_dilatedPrimeModel_norm_sq_le_three (n q h : ℕ) (β : ℝ)
    (hUa : ∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a) :
    ‖plainPolynomial n (tauCoeff n) ((h : ℝ) / (q : ℝ) + β) -
      dilatedPrimeModel n q h β‖ ^ 2 ≤
      3 * ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
        dilatedLongPrimeModel n q h β‖ ^ 2 +
      3 * ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
        dilatedShortPrimeModel n q h β‖ ^ 2 +
      3 * ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
  have h₁ := actual_sub_dilatedPrimeModel_norm_le n q h β hUa
  have h₂ := dilatedPrimePart_sub_model_norm_le_long_short n q h β
  have hnorm : ‖plainPolynomial n (tauCoeff n) ((h : ℝ) / (q : ℝ) + β) -
      dilatedPrimeModel n q h β‖ ≤
      ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
        dilatedLongPrimeModel n q h β‖ +
      ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
        dilatedShortPrimeModel n q h β‖ +
      ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ :=
    h₁.trans (add_le_add h₂ (le_refl _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [sq_nonneg (‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
      dilatedLongPrimeModel n q h β‖ -
    ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
      dilatedShortPrimeModel n q h β‖),
    sq_nonneg (‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
      dilatedLongPrimeModel n q h β‖ -
    ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖),
    sq_nonneg (‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
      dilatedShortPrimeModel n q h β‖ -
    ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖)]

/-- Continuity of the long-atom error energy on a translated arc. -/
theorem continuous_dilated_long_error_energy (n q h : ℕ) : Continuous (fun β : ℝ =>
    ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
      dilatedLongPrimeModel n q h β‖ ^ 2) := by
  unfold dilatedLongPrimePart dilatedLongPrimeModel primeSum dilatedLocalMean
    GoldbachMajorArc.unitMean GoldbachMajorArc.kernel GoldbachMajorArc.phase phase
  fun_prop

/-- Continuity of the short-truncation error energy on a translated arc. -/
theorem continuous_dilated_short_error_energy (n q h : ℕ) : Continuous (fun β : ℝ =>
    ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
      dilatedShortPrimeModel n q h β‖ ^ 2) := by
  unfold dilatedShortPrimePart dilatedShortPrimeModel primeSum dilatedLocalMean
    GoldbachMajorArc.unitMean GoldbachMajorArc.kernel GoldbachMajorArc.phase phase
  fun_prop

/-- Long-atom error energy on the exact two-sided skirt. -/
def dilatedLongErrorSkirtEnergy (n R H₀ : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
      ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
        ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
          dilatedLongPrimeModel n q h β‖ ^ 2) +
        (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
          ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
            dilatedLongPrimeModel n q h β‖ ^ 2))

/-- One actual-model skirt cell is controlled by long, short, and proper-power energies. -/
theorem dilatedPrimeModel_skirt_cell_le_three (n q h H₀ : ℕ) (hn : 0 < n) :
    ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
      ‖plainPolynomial n (tauCoeff n) ((h : ℝ) / (q : ℝ) + β) -
        dilatedPrimeModel n q h β‖ ^ 2) +
      (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖plainPolynomial n (tauCoeff n) ((h : ℝ) / (q : ℝ) + β) -
          dilatedPrimeModel n q h β‖ ^ 2)) ≤
    3 * ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
      ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
        dilatedLongPrimeModel n q h β‖ ^ 2) +
      (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
          dilatedLongPrimeModel n q h β‖ ^ 2)) +
    3 * ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
      ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
        dilatedShortPrimeModel n q h β‖ ^ 2) +
      (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
          dilatedShortPrimeModel n q h β‖ ^ 2)) +
    3 * ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
      ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) +
      (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2)) := by
  have hUa : ∀ a, cutoffU n + 1 ≤ a → a ≤ lowCut n → cutoffU n ≤ n / a := by
    intro a haU haB
    exact cutoffU_le_n_div n hn (by omega) haB
  exact interval_skirt_energy_le_three
    (ρ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (ρ₀ := innerArcRadius n q H₀)
    (innerArcRadius_nonneg_le n q H₀).2 _ _ _ _
    (((continuous_actualArcAmplitude n q h).sub
      (continuous_dilatedPrimeModel n q h)).norm.pow 2)
    (continuous_dilated_long_error_energy n q h)
    (continuous_dilated_short_error_energy n q h)
    (continuous_dilated_prime_power_energy n q h)
    (fun β => actual_sub_dilatedPrimeModel_norm_sq_le_three n q h β hUa)

/-- The parent skirt error is controlled by its long, short, and proper-power components. -/
theorem skirtErrorEnergy_dilatedPrimeModel_le_three (n R H₀ : ℕ) (hn : 0 < n) :
    skirtErrorEnergy n R H₀
        (fun q h β => plainPolynomial n (tauCoeff n) ((h : ℝ) / (q : ℝ) + β))
        (dilatedPrimeModel n) ≤
      3 * dilatedLongErrorSkirtEnergy n R H₀ +
      3 * dilatedShortErrorSkirtEnergy n R H₀ +
      3 * dilatedPrimePowerSkirtEnergy n R H₀ := by
  classical
  unfold skirtErrorEnergy dilatedLongErrorSkirtEnergy dilatedShortErrorSkirtEnergy
    dilatedPrimePowerSkirtEnergy
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
          (3 * ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
            ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
              dilatedLongPrimeModel n q h β‖ ^ 2) +
            (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
              ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
                dilatedLongPrimeModel n q h β‖ ^ 2)) +
          3 * ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
            ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
              dilatedShortPrimeModel n q h β‖ ^ 2) +
            (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
              ‖dilatedShortPrimePart n ((h : ℝ) / (q : ℝ) + β) -
                dilatedShortPrimeModel n q h β‖ ^ 2)) +
          3 * ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
            ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) +
            (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
              ‖dilatedPrimePowerPart n ((h : ℝ) / (q : ℝ) + β)‖ ^ 2))) := by
      apply Finset.sum_le_sum
      intro q _hq
      apply Finset.sum_le_sum
      intro h _hh
      exact dilatedPrimeModel_skirt_cell_le_three n q h H₀ hn
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- With only joint long-error energy and model energy left as inputs, the complete signed
small-modulus skirt discrepancy follows. -/
theorem skirtMajorArcDiscrepancy_dilatedPrimeModel_of_longErrorEnergy
    (hlong : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      dilatedLongErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        δ * (n : ℝ))
    (hmod : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      skirtModelEnergy n (longModulusCutoff n) (longModulusCutoff n)
        (dilatedPrimeModel n) ≤ C * (n : ℝ)) :
    SkirtMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff longModulusCutoff := by
  apply skirtMajorArcDiscrepancy_of_energy dilatedPrimeModel longModulusCutoff
    longModulusCutoff (fun n q h => continuous_dilatedPrimeModel n q h) ?_ hmod
  intro δ hδ
  have hδ9 : 0 < δ / 9 := by positivity
  filter_upwards [hlong (δ / 9) hδ9,
    dilatedShortErrorSkirtEnergy_small (δ / 9) hδ9,
    dilatedPrimePowerSkirtEnergy_small (δ / 9) hδ9,
    Filter.eventually_ge_atTop 1] with n hL hS hP hn1
  have hn0 : 0 < n := by omega
  calc
    _ ≤ 3 * dilatedLongErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) +
        3 * dilatedShortErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) +
        3 * dilatedPrimePowerSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) :=
      skirtErrorEnergy_dilatedPrimeModel_le_three n (longModulusCutoff n)
        (longModulusCutoff n) hn0
    _ ≤ 3 * ((δ / 9) * (n : ℝ)) + 3 * ((δ / 9) * (n : ℝ)) +
        3 * ((δ / 9) * (n : ℝ)) := by gcongr
    _ = δ * (n : ℝ) := by ring

/-- Top-level b1-b1 reduction retaining only the precise unresolved inputs. -/
theorem evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy
    (hlong : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      dilatedLongErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        δ * (n : ℝ))
    (hmod : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      skirtModelEnergy n (longModulusCutoff n) (longModulusCutoff n)
        (dilatedPrimeModel n) ≤ C * (n : ℝ))
    (hlarge : LargeMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff)
    (hmain : ModelMainTerm dilatedPrimeModel) :
    EvenSmall deepIntegral :=
  evenSmall_deepIntegral_of_skirt_large_model_dilatedPrimeModel
    (skirtMajorArcDiscrepancy_dilatedPrimeModel_of_longErrorEnergy hlong hmod) hlarge hmain

/-! ### Milestone 173: reduced-model Parseval and arc-localized energy -/

/-- Regrouping a natural-frequency exponential polynomial gives an ordinary coefficient polynomial. -/
theorem exponentialPolynomial_natFrequency_eq_plainPolynomial (n : ℕ) {ι : Type*}
    (s : Finset ι) (A : ι → ℂ) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≤ n) (β : ℝ) :
    exponentialPolynomial s A (fun i => (f i : ℤ)) β =
      plainPolynomial n (natFrequencyCoeff s A f) β := by
  classical
  have hmaps : ∀ i ∈ s, f i ∈ Finset.range (n + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (by have := hf i hi; omega)
  unfold exponentialPolynomial plainPolynomial natFrequencyCoeff
  simp only [Int.cast_natCast]
  symm
  calc
    _ = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ s.filter (fun i => f i = k),
        A i * phase ((f i : ℝ) * β) := by
      apply Finset.sum_congr rfl
      intro k _hk
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to hmaps _

/-- On a reduced center, the model is its active natural-frequency exponential polynomial. -/
theorem dilatedPrimeModel_eq_active_natFrequency (n q h : ℕ) (hn : 0 < n)
    (hq : 0 < q) (hh : h.Coprime q) (β : ℝ) :
    dilatedPrimeModel n q h β =
      exponentialPolynomial (dilatedModelActiveIndexSet n q) (dilatedModelScalar n q)
        (fun i => (dilatedModelNatFrequency i : ℤ)) β := by
  classical
  rw [dilatedPrimeModel_eq_exponentialPolynomial n q h hn]
  unfold exponentialPolynomial dilatedModelActiveIndexSet
  have hmain :
      (∑ i ∈ dilatedModelIndexSet n, dilatedModelCoeff n q h i *
        phase ((dilatedModelFrequency i : ℝ) * β)) =
      ∑ i ∈ dilatedModelIndexSet n, dilatedModelScalar n q i *
        phase (((dilatedModelNatFrequency i : ℤ) : ℝ) * β) := by
    apply Finset.sum_congr rfl
    intro i _hi
    rw [dilatedModelCoeff_eq_scalar hq hh]
    rfl
  rw [hmain]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hnot
  have hzero : dilatedModelScalar n q i = 0 := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hi, hne⟩)
  simp [hzero, dilatedModelFrequency, dilatedModelNatFrequency]

/-- Exact full-circle Parseval identity for the reduced dilated model. -/
theorem integral_dilatedPrimeModel_norm_sq_reduced {n q h : ℕ}
    (hn : 0 < n) (hq : 0 < q) (hh : h.Coprime q) :
    (∫ β in (0 : ℝ)..1, ‖dilatedPrimeModel n q h β‖ ^ 2) =
      ∑ k ∈ Finset.range (n + 1),
        ‖natFrequencyCoeff (dilatedModelActiveIndexSet n q) (dilatedModelScalar n q)
          dilatedModelNatFrequency k‖ ^ 2 := by
  have hpoint (β : ℝ) : dilatedPrimeModel n q h β =
      plainPolynomial n
        (natFrequencyCoeff (dilatedModelActiveIndexSet n q) (dilatedModelScalar n q)
          dilatedModelNatFrequency) β := by
    rw [dilatedPrimeModel_eq_active_natFrequency n q h hn hq hh]
    exact exponentialPolynomial_natFrequency_eq_plainPolynomial n _ _ _
      (fun i hi => dilatedModelActive_frequency_le n q hn hi) β
  simp_rw [hpoint]
  exact integral_plainPolynomial_norm_sq n _

/-- The full-circle reduced-model energy is independent of the reduced numerator. -/
theorem integral_dilatedPrimeModel_norm_sq_reduced_independent
    {n q h k : ℕ} (hn : 0 < n) (hq : 0 < q) (hh : h.Coprime q) (hk : k.Coprime q) :
    (∫ β in (0 : ℝ)..1, ‖dilatedPrimeModel n q h β‖ ^ 2) =
      ∫ β in (0 : ℝ)..1, ‖dilatedPrimeModel n q k β‖ ^ 2 := by
  rw [integral_dilatedPrimeModel_norm_sq_reduced hn hq hh,
    integral_dilatedPrimeModel_norm_sq_reduced hn hq hk]

open scoped ArithmeticFunction.zeta
open OAI.Problem337.DivisorSquareMean

private theorem model_divisor_power_bound_step (j k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∀ a : ℕ, (a + 1) ^ j ≤ (ζ ^ k) (p ^ a)) (a : ℕ) :
    (a + 1) ^ (j + 1) ≤ (ζ ^ (2 * k)) (p ^ a) := by
  rw [Nat.mul_comm 2 k, pow_mul, pow_two, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun b c => (ζ ^ k) b * (ζ ^ k) c),
    Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ _i ∈ Finset.range (a + 1), (a + 1) ^ j := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ, Nat.mul_comm]
      rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi' : a + 1 ≤ (i + 1) * (a - i + 1) := by
        have ha := Nat.add_sub_of_le hia
        nlinarith only [ha, Nat.zero_le (i * (a - i))]
      rw [Nat.pow_div hia hp.pos]
      exact ((Nat.pow_le_pow_left hi' j).trans_eq (mul_pow ..)).trans
        (Nat.mul_le_mul (h i) (h (a - i)))

private theorem model_divisor_fourth_majorant_prime_power {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a + 1) ^ 4 ≤ (ζ ^ 16) (p ^ a) := by
  have h2 (b : ℕ) : (b + 1) ^ 2 ≤ (ζ ^ 4) (p ^ b) := by
    have hs : ArithmeticFunction.sigma 0 = ζ * ζ := by
      rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
    have he : (ArithmeticFunction.sigma 0) * (ArithmeticFunction.sigma 0) = ζ ^ 4 := by
      rw [hs]
      ring
    exact he ▸ square_le_sigma_convolution_prime_pow hp b
  exact model_divisor_power_bound_step 3 8 hp
    (model_divisor_power_bound_step 2 4 hp h2) a

/-- Elementary fourth divisor majorant with sixteen zeta convolutions. -/
theorem model_card_divisors_fourth_le_zeta_sixteen (n : ℕ) :
    n.divisors.card ^ 4 ≤ (ζ ^ 16) n := by
  by_cases hn : n = 0
  · simp [hn]
  have hM : ArithmeticFunction.IsMultiplicative (ζ ^ 16 : ArithmeticFunction ℕ) :=
    ArithmeticFunction.isMultiplicative_zeta.pow
  rw [Nat.card_divisors hn, ← Finset.prod_pow,
    hM.multiplicative_factorization (ζ ^ 16) hn]
  change _ ≤ ∏ p ∈ n.factorization.support, (ζ ^ 16) (p ^ n.factorization p)
  rw [Nat.support_factorization]
  exact Finset.prod_le_prod fun _ hp =>
    model_divisor_fourth_majorant_prime_power (Nat.prime_of_mem_primeFactors hp) _

/-- Elementary fourth divisor moment in harmonic form. -/
theorem model_sum_divisor_fourth_power_le (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (n.divisors.card : ℝ) ^ 4) ≤
      (N : ℝ) * (harmonic N : ℝ) ^ 15 := by
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, (((ζ ^ 16 : ArithmeticFunction ℕ) n : ℕ) : ℝ) :=
      Finset.sum_le_sum fun n _ => by exact_mod_cast model_card_divisors_fourth_le_zeta_sixteen n
    _ ≤ _ := by
      simpa only [Nat.cast_sum] using sum_zeta_pow_le_harmonic 15 N

/-- The positive frequencies in `range (n+1)` reindex to `Ioc 0 n`. -/
theorem sum_range_divisor_fourth_eq_Ioc (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k + 1).divisors.card : ℝ) ^ 4) =
      ∑ k ∈ Finset.Ioc 0 n, (k.divisors.card : ℝ) ^ 4 := by
  classical
  apply Finset.sum_bij (fun k _ => k + 1)
  · intro k hk
    exact Finset.mem_Ioc.mpr ⟨by omega, by simpa using Finset.mem_range.mp hk⟩
  · intro k _hk k' _hk' heq
    omega
  · intro k hk
    obtain ⟨hk0, hkn⟩ := Finset.mem_Ioc.mp hk
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _k _hk
    rfl

/-- Uniform reduced-model full-circle energy cap from the fourth divisor moment. -/
theorem integral_dilatedPrimeModel_norm_sq_le_divisorFourth {n q h : ℕ}
    (hn : 0 < n) (hq : 0 < q) (hh : h.Coprime q) :
    (∫ β in (0 : ℝ)..1, ‖dilatedPrimeModel n q h β‖ ^ 2) ≤
      4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (harmonic n : ℝ) ^ 15 := by
  let F := natFrequencyCoeff (dilatedModelActiveIndexSet n q) (dilatedModelScalar n q)
    dilatedModelNatFrequency
  have hpositive (k : ℕ) (hk : 0 < k) :
      ‖F k‖ ^ 2 ≤ 4 * (k.divisors.card : ℝ) ^ 4 := by
    have h := dilatedModelNatFrequencyCoeff_norm_le n q k hq hk
    calc
      _ ≤ (2 * (k.divisors.card : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by ring
  have hzero : ‖F 0‖ ^ 2 ≤ 4 * (lowCut n : ℝ) ^ 4 := by
    have h := dilatedModelNatFrequencyCoeff_zero_norm_le n q hq
    calc
      _ ≤ (2 * (lowCut n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by ring
  rw [integral_dilatedPrimeModel_norm_sq_reduced hn hq hh]
  change (∑ k ∈ Finset.range (n + 1), ‖F k‖ ^ 2) ≤ _
  rw [Finset.sum_range_succ']
  calc
    _ ≤ (∑ k ∈ Finset.range n, 4 * ((k + 1).divisors.card : ℝ) ^ 4) +
        4 * (lowCut n : ℝ) ^ 4 := by
      apply add_le_add _ hzero
      apply Finset.sum_le_sum
      intro k _hk
      exact hpositive (k + 1) (Nat.succ_pos k)
    _ = 4 * (∑ k ∈ Finset.Ioc 0 n, (k.divisors.card : ℝ) ^ 4) +
        4 * (lowCut n : ℝ) ^ 4 := by
      rw [← Finset.mul_sum, sum_range_divisor_fourth_eq_Ioc]
    _ ≤ 4 * ((n : ℝ) * (harmonic n : ℝ) ^ 15) + 4 * (lowCut n : ℝ) ^ 4 := by
      have hm : 4 * (∑ k ∈ Finset.Ioc 0 n, (k.divisors.card : ℝ) ^ 4) ≤
          4 * ((n : ℝ) * (harmonic n : ℝ) ^ 15) :=
        mul_le_mul_of_nonneg_left (model_sum_divisor_fourth_power_le n)
          (by norm_num : (0 : ℝ) ≤ 4)
      exact add_le_add hm (le_refl _)
    _ = _ := by ring

/-- Logarithmic form of the reduced-model full-circle energy cap. -/
theorem integral_dilatedPrimeModel_norm_sq_le_log {n q h : ℕ}
    (hn : 0 < n) (hq : 0 < q) (hh : h.Coprime q) :
    (∫ β in (0 : ℝ)..1, ‖dilatedPrimeModel n q h β‖ ^ 2) ≤
      4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (1 + Real.log n) ^ 15 := by
  apply (integral_dilatedPrimeModel_norm_sq_le_divisorFourth hn hq hh).trans
  have hH := pow_le_pow_left₀ (real_harmonic_nonneg n) (harmonic_le_one_add_log n) 15
  have hm : 4 * (n : ℝ) * (harmonic n : ℝ) ^ 15 ≤
      4 * (n : ℝ) * (1 + Real.log n) ^ 15 :=
    mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ 4 * n)
  exact add_le_add (le_refl _) hm

/-- The dilated model energy density is `1`-periodic in its archimedean offset. -/
theorem dilated_prime_model_periodic (n q h : ℕ) (hn : 0 < n) :
    Function.Periodic (fun β : ℝ => ‖dilatedPrimeModel n q h β‖ ^ 2) 1 := by
  intro β
  apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
  simp_rw [dilatedPrimeModel_eq_exponentialPolynomial n q h hn]
  unfold exponentialPolynomial
  apply Finset.sum_congr rfl
  intro i _hi
  have hint : phase ((dilatedModelFrequency i : ℤ) : ℝ) = 1 := by
    simpa using phase_int (dilatedModelFrequency i)
  rw [show (dilatedModelFrequency i : ℝ) * (β + 1) =
    (dilatedModelFrequency i : ℝ) * β + (dilatedModelFrequency i : ℝ) by ring,
    phase_add, hint, mul_one]

/-- One reduced model skirt cell is bounded by its full-circle energy. -/
theorem dilatedPrimeModel_skirt_le_fullCircle_cell (n q h H₀ : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hh : h.Coprime q)
    (hHn : (cutoffH n : ℝ) / (n : ℝ) ≤ 1 / 2) :
    ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
      ‖dilatedPrimeModel n q h β‖ ^ 2) +
      (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖dilatedPrimeModel n q h β‖ ^ 2)) ≤
    ∫ β in (0 : ℝ)..1, ‖dilatedPrimeModel n q h β‖ ^ 2 := by
  have hρhalf : (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ 1 / 2 := by
    calc
      _ ≤ (cutoffH n : ℝ) / (n : ℝ) := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      _ ≤ _ := hHn
  exact interval_skirt_energy_le_period
    (fun β : ℝ => ‖dilatedPrimeModel n q h β‖ ^ 2)
    ((continuous_dilatedPrimeModel n q h).norm.pow 2) (fun _ => by positivity)
    (dilated_prime_model_periodic n q h hn)
    (ρ := (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)))
    (ρ₀ := innerArcRadius n q H₀) (by positivity) hρhalf
    (innerArcRadius_nonneg_le n q H₀).1

/-- Explicit finite polylogarithmic cap for the exact dilated-model skirt energy. -/
theorem skirtModelEnergy_dilatedPrimeModel_le_fullCircle_cap (n R H₀ : ℕ)
    (hn : 0 < n) (hHn : (cutoffH n : ℝ) / (n : ℝ) ≤ 1 / 2) :
    skirtModelEnergy n R H₀ (dilatedPrimeModel n) ≤
      (R + 1 : ℝ) ^ 2 *
        (4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (1 + Real.log n) ^ 15) := by
  classical
  let Q := (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R)
  let C := 4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (1 + Real.log n) ^ 15
  have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hcell (q h : ℕ) (hq : 0 < q) (hh : h.Coprime q) :
      ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
        ‖dilatedPrimeModel n q h β‖ ^ 2) +
        (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
          ‖dilatedPrimeModel n q h β‖ ^ 2)) ≤ C :=
    (dilatedPrimeModel_skirt_le_fullCircle_cell n q h H₀ hn hq hh hHn).trans
      (integral_dilatedPrimeModel_norm_sq_le_log hn hq hh)
  have hQcard : (Q.card : ℝ) ≤ (R + 1 : ℝ) := by
    have hsub : Q ⊆ Finset.range (R + 1) := by
      intro q hq
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; omega)
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range (R + 1))
  unfold skirtModelEnergy
  change (∑ q ∈ Q, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
    ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
      ‖dilatedPrimeModel n q h β‖ ^ 2) +
      (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖dilatedPrimeModel n q h β‖ ^ 2))) ≤ (R + 1 : ℝ) ^ 2 * C
  calc
    _ ≤ ∑ q ∈ Q, ∑ _h ∈ (Finset.range q).filter (fun h => h.Coprime q), C := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum
      intro h hh
      exact hcell q h (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        (Finset.mem_filter.mp hh).2
    _ = ∑ q ∈ Q, (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) * C := by
      simp
    _ ≤ ∑ _q ∈ Q, (R + 1 : ℝ) * C := by
      apply Finset.sum_le_sum
      intro q hq
      have hqR : q ≤ R := (Finset.mem_filter.mp hq).2
      have hcard : (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) ≤
          (R + 1 : ℝ) := by
        have hc : ((Finset.range q).filter (fun h => h.Coprime q)).card ≤ q :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
        exact_mod_cast hc.trans (by omega : q ≤ R + 1)
      exact mul_le_mul_of_nonneg_right hcard hC
    _ = (Q.card : ℝ) * ((R + 1 : ℝ) * C) := by simp
    _ ≤ (R + 1 : ℝ) * ((R + 1 : ℝ) * C) := by
      exact mul_le_mul_of_nonneg_right hQcard (mul_nonneg (by positivity) hC)
    _ = _ := by ring

/-- Eventual polylogarithmic model skirt bound.  This is not the constant-`C` premise of M172. -/
theorem skirtModelEnergy_dilatedPrimeModel_eventually_polylog :
    ∀ᶠ n : ℕ in Filter.atTop,
      skirtModelEnergy n (longModulusCutoff n) (longModulusCutoff n)
        (dilatedPrimeModel n) ≤
      1200000 * (n : ℝ) * (Real.log n) ^ 17 := by
  filter_upwards [eventually_arc_cutoff_bound, eventually_n_div_lowCut_ge 1,
    Filter.eventually_ge_atTop 3] with n hcut hNmin hn3
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hB1 : 1 ≤ cutoffB n := by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_rpow hnR1 (by norm_num)
  have hmainR : ((512 * (cutoffB n) ^ 2 * logSq n : ℕ) : ℝ) < n := by
    exact_mod_cast hcut
  have hHr : (cutoffH n : ℝ) / (n : ℝ) < 1 / (2 * (cutoffB n : ℝ)) := by
    have hmul : (cutoffH n : ℝ) * (2 * (cutoffB n : ℝ)) < n := by
      unfold cutoffH
      unfold logSq at hmainR
      convert hmainR using 1 <;> push_cast <;> ring
    have hlt : (cutoffH n : ℝ) < (n : ℝ) / (2 * (cutoffB n : ℝ)) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * cutoffB n)).mpr hmul
    calc
      _ < ((n : ℝ) / (2 * (cutoffB n : ℝ))) / (n : ℝ) :=
        div_lt_div_of_pos_right hlt hnR
      _ = _ := by field_simp
  have hhalf : 1 / (2 * (cutoffB n : ℝ)) ≤ 1 / 2 := by
    have hB : (1 : ℝ) ≤ cutoffB n := by exact_mod_cast hB1
    gcongr
    nlinarith
  have hHn : (cutoffH n : ℝ) / (n : ℝ) ≤ 1 / 2 := hHr.le.trans hhalf
  have hRle := longModulusCutoff_le_two_log n hNmin
  have hlog1 : (1 : ℝ) ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hRplus : ((longModulusCutoff n : ℝ) + 1) ≤ 3 * Real.log n := by
    nlinarith
  have hB4 : (lowCut n : ℝ) ^ 4 ≤ (n : ℝ) := by
    calc
      _ = ((lowCut n : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (Real.sqrt n) ^ 2 := pow_le_pow_left₀ (by positivity) (lowCut_sq_le_sqrt n hn0) 2
      _ = _ := Real.sq_sqrt (Nat.cast_nonneg n)
  have hlogplus : 1 + Real.log n ≤ 2 * Real.log n := by linarith
  have hlogpow : (1 + Real.log n) ^ 15 ≤ (2 * Real.log n) ^ 15 :=
    pow_le_pow_left₀ (by positivity) hlogplus 15
  calc
    _ ≤ ((longModulusCutoff n : ℝ) + 1) ^ 2 *
        (4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (1 + Real.log n) ^ 15) :=
      skirtModelEnergy_dilatedPrimeModel_le_fullCircle_cap n (longModulusCutoff n)
        (longModulusCutoff n) hn0 hHn
    _ ≤ (3 * Real.log n) ^ 2 *
        (4 * (n : ℝ) + 4 * (n : ℝ) * (2 * Real.log n) ^ 15) := by
      have hfactor : 4 * (lowCut n : ℝ) ^ 4 +
          4 * (n : ℝ) * (1 + Real.log n) ^ 15 ≤
          4 * (n : ℝ) + 4 * (n : ℝ) * (2 * Real.log n) ^ 15 := by
        gcongr
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hRplus 2) hfactor (by positivity) (by positivity)
    _ = 36 * (n : ℝ) * (Real.log n) ^ 2 +
        1179648 * (n : ℝ) * (Real.log n) ^ 17 := by ring
    _ ≤ 36 * (n : ℝ) * (Real.log n) ^ 17 +
        1179648 * (n : ℝ) * (Real.log n) ^ 17 := by
      gcongr
      omega
    _ = 1179684 * (n : ℝ) * (Real.log n) ^ 17 := by ring
    _ ≤ _ := by gcongr; norm_num

/-! ### Milestone 174: annulus-localized model energy -/

/-- Real sinc kernel of a symmetric interval of arbitrary radius. -/
def symmetricArcModeRealKernel (ρ : ℝ) (m : ℤ) : ℝ :=
  if m = 0 then 2 * ρ else Real.sin (2 * Real.pi * (m : ℝ) * ρ) / (Real.pi * (m : ℝ))

/-- Exact Fourier transform of an integer mode on an arbitrary symmetric interval. -/
theorem integral_phase_symmetric_eq_symmetricArcModeRealKernel (ρ : ℝ) (m : ℤ) :
    (∫ β in (-ρ)..ρ, phase ((m : ℝ) * β)) =
      (symmetricArcModeRealKernel ρ m : ℂ) := by
  by_cases hm : m = 0
  · subst m
    simp [symmetricArcModeRealKernel, phase, show ρ - (-ρ) = 2 * ρ by ring]
  · simp only [symmetricArcModeRealKernel, hm, if_false]
    rw [Complex.ofReal_div]
    exact integral_phase_symmetric m hm ρ

/-- Arbitrary-radius arcwise energy in signed frequency-difference form. -/
theorem interval_plainPolynomial_norm_sq_expand_complex_radius
    (n : ℕ) (c : ℕ → ℂ) (c₀ ρ : ℝ) :
    (∫ β in (-ρ)..ρ, ‖plainPolynomial n c (c₀ + β)‖ ^ 2) =
      (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        c m * (starRingEnd ℂ) (c l) *
          phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
          (symmetricArcModeRealKernel ρ ((m : ℤ) - (l : ℤ)) : ℂ)).re := by
  classical
  have hconj (x : ℝ) : (starRingEnd ℂ) (phase x) = phase (-x) := by
    unfold phase
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, map_ofNat]
  have hpoint (β : ℝ) :
      (((‖plainPolynomial n c (c₀ + β)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          c m * (starRingEnd ℂ) (c l) *
            phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
            phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β) := by
    have hnorm : (((‖plainPolynomial n c (c₀ + β)‖ ^ 2 : ℝ) : ℂ)) =
        plainPolynomial n c (c₀ + β) * (starRingEnd ℂ) (plainPolynomial n c (c₀ + β)) := by
      have h := Complex.mul_conj' (plainPolynomial n c (c₀ + β))
      simpa only [Complex.ofReal_pow] using h.symm
    rw [hnorm]
    unfold plainPolynomial
    rw [map_sum]
    simp_rw [map_mul, hconj]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro m _hm
    apply Finset.sum_congr rfl
    intro l _hl
    have hph : phase ((m : ℝ) * (c₀ + β)) * phase (-((l : ℝ) * (c₀ + β))) =
        phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
          phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β) := by
      rw [← phase_add, ← phase_add]
      congr 1
      push_cast
      ring
    calc
      _ = c m * (starRingEnd ℂ) (c l) *
          (phase ((m : ℝ) * (c₀ + β)) * phase (-((l : ℝ) * (c₀ + β)))) := by ring
      _ = _ := by rw [hph]; ring
  have hcomplex :
      (((∫ β in (-ρ)..ρ, ‖plainPolynomial n c (c₀ + β)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          c m * (starRingEnd ℂ) (c l) *
            phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
            (symmetricArcModeRealKernel ρ ((m : ℤ) - (l : ℤ)) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum]
    swap
    · intro m _hm
      exact (by unfold phase; fun_prop : Continuous fun β : ℝ => ∑ l ∈ Finset.range (n + 1),
        c m * (starRingEnd ℂ) (c l) * phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
          phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β)).intervalIntegrable _ _
    apply Finset.sum_congr rfl
    intro m _hm
    rw [intervalIntegral.integral_finsetSum]
    swap
    · intro l _hl
      exact (by unfold phase; fun_prop : Continuous fun β : ℝ =>
        c m * (starRingEnd ℂ) (c l) * phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
          phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * β)).intervalIntegrable _ _
    apply Finset.sum_congr rfl
    intro l _hl
    rw [intervalIntegral.integral_const_mul]
    rw [integral_phase_symmetric_eq_symmetricArcModeRealKernel]
  have hre := congrArg Complex.re hcomplex
  simpa only [Complex.ofReal_re, Complex.re_sum] using hre

/-- Outer-minus-inner sinc kernel on a two-sided annulus. -/
def annulusArcModeRealKernel (ρ ρ₀ : ℝ) (m : ℤ) : ℝ :=
  symmetricArcModeRealKernel ρ m - symmetricArcModeRealKernel ρ₀ m

/-- Adjacent-interval algebra for real-valued energy densities. -/
theorem intervalIntegral_eq_inner_add_skirt_real (f : ℝ → ℝ) (hf : Continuous f) (ρ ρ₀ : ℝ) :
    (∫ β in -ρ..ρ, f β) = (∫ β in -ρ₀..ρ₀, f β) +
      ((∫ β in -ρ..-ρ₀, f β) + (∫ β in ρ₀..ρ, f β)) := by
  have h₁ : (∫ β in -ρ..-ρ₀, f β) + (∫ β in -ρ₀..0, f β) = ∫ β in -ρ..0, f β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have h₂ : (∫ β in 0..ρ₀, f β) + (∫ β in ρ₀..ρ, f β) = ∫ β in 0..ρ, f β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have h₃ : (∫ β in -ρ..0, f β) + (∫ β in 0..ρ, f β) = ∫ β in -ρ..ρ, f β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have h₄ : (∫ β in -ρ₀..0, f β) + (∫ β in 0..ρ₀, f β) = ∫ β in -ρ₀..ρ₀, f β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  calc
    _ = (∫ β in -ρ..0, f β) + (∫ β in 0..ρ, f β) := h₃.symm
    _ = ((∫ β in -ρ..-ρ₀, f β) + (∫ β in -ρ₀..0, f β)) +
        ((∫ β in 0..ρ₀, f β) + (∫ β in ρ₀..ρ, f β)) := by rw [h₁, h₂]
    _ = ((∫ β in -ρ₀..0, f β) + (∫ β in 0..ρ₀, f β)) +
        ((∫ β in -ρ..-ρ₀, f β) + (∫ β in ρ₀..ρ, f β)) := by ring
    _ = _ := by rw [h₄]

/-- Exact two-sided annulus energy with outer-minus-inner frequency-difference kernels. -/
theorem interval_plainPolynomial_annulus_norm_sq_expand_complex
    (n : ℕ) (c : ℕ → ℂ) (c₀ ρ ρ₀ : ℝ) :
    ((∫ β in (-ρ)..(-ρ₀), ‖plainPolynomial n c (c₀ + β)‖ ^ 2) +
      (∫ β in ρ₀..ρ, ‖plainPolynomial n c (c₀ + β)‖ ^ 2)) =
      (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        c m * (starRingEnd ℂ) (c l) *
          phase ((((m : ℤ) - (l : ℤ) : ℤ) : ℝ) * c₀) *
          (annulusArcModeRealKernel ρ ρ₀ ((m : ℤ) - (l : ℤ)) : ℂ)).re := by
  have hsplit := intervalIntegral_eq_inner_add_skirt_real
    (fun β => ‖plainPolynomial n c (c₀ + β)‖ ^ 2)
    ((by unfold plainPolynomial phase; fun_prop : Continuous fun β : ℝ =>
      ‖plainPolynomial n c (c₀ + β)‖ ^ 2)) ρ ρ₀
  have hout := interval_plainPolynomial_norm_sq_expand_complex_radius n c c₀ ρ
  have hin := interval_plainPolynomial_norm_sq_expand_complex_radius n c c₀ ρ₀
  calc
    _ = (∫ β in (-ρ)..ρ, ‖plainPolynomial n c (c₀ + β)‖ ^ 2) -
        (∫ β in (-ρ₀)..ρ₀, ‖plainPolynomial n c (c₀ + β)‖ ^ 2) := by linarith
    _ = _ - _ := by rw [hout, hin]
    _ = _ := by
      unfold annulusArcModeRealKernel
      simp only [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]

/-- Reduced dilated-model coefficient at a natural frequency. -/
def dilatedModelReducedFrequencyCoeff (n q : ℕ) : ℕ → ℂ :=
  natFrequencyCoeff (dilatedModelActiveIndexSet n q) (dilatedModelScalar n q)
    dilatedModelNatFrequency

/-- The reduced model is the ordinary polynomial of its regrouped frequency coefficients. -/
theorem dilatedPrimeModel_eq_plainPolynomial_frequencyCoeff (n q h : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hh : h.Coprime q) (β : ℝ) :
    dilatedPrimeModel n q h β =
      plainPolynomial n (dilatedModelReducedFrequencyCoeff n q) β := by
  unfold dilatedModelReducedFrequencyCoeff
  rw [dilatedPrimeModel_eq_active_natFrequency n q h hn hq hh]
  exact exponentialPolynomial_natFrequency_eq_plainPolynomial n _ _ _
    (fun i hi => dilatedModelActive_frequency_le n q hn hi) β

/-- Exact reduced-model energy on one two-sided skirt annulus. -/
def dilatedModelReducedAnnulusEnergy (n q H₀ : ℕ) : ℝ :=
  (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
    dilatedModelReducedFrequencyCoeff n q m *
      (starRingEnd ℂ) (dilatedModelReducedFrequencyCoeff n q l) *
      (annulusArcModeRealKernel
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀)
        ((m : ℤ) - (l : ℤ)) : ℂ)).re

/-- One reduced-model skirt cell equals its exact annulus-kernel quadratic form. -/
theorem dilatedPrimeModel_skirt_cell_eq_reducedAnnulus (n q h H₀ : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hh : h.Coprime q) :
    ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
      ‖dilatedPrimeModel n q h β‖ ^ 2) +
      (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖dilatedPrimeModel n q h β‖ ^ 2)) =
      dilatedModelReducedAnnulusEnergy n q H₀ := by
  have hpoint (β : ℝ) : dilatedPrimeModel n q h β =
      plainPolynomial n (dilatedModelReducedFrequencyCoeff n q) β :=
    dilatedPrimeModel_eq_plainPolynomial_frequencyCoeff n q h hn hq hh β
  simp_rw [hpoint]
  unfold dilatedModelReducedAnnulusEnergy
  simpa [phase] using interval_plainPolynomial_annulus_norm_sq_expand_complex
    n (dilatedModelReducedFrequencyCoeff n q) 0
      ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀)

/-- The complete model skirt energy is an exact numerator-weighted annulus quadratic form. -/
theorem skirtModelEnergy_dilatedPrimeModel_eq_annulus (n R H₀ : ℕ) (hn : 0 < n) :
    skirtModelEnergy n R H₀ (dilatedPrimeModel n) =
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) *
          dilatedModelReducedAnnulusEnergy n q H₀ := by
  classical
  unfold skirtModelEnergy
  calc
    _ = ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        ∑ _h ∈ (Finset.range q).filter (fun h => h.Coprime q),
          dilatedModelReducedAnnulusEnergy n q H₀ := by
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro h hh
      exact dilatedPrimeModel_skirt_cell_eq_reducedAnnulus n q h H₀ hn
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 (Finset.mem_filter.mp hh).2
    _ = _ := by simp

/-! ### Milestone 175: annulus diagonal/off-diagonal split -/

/-- The zero-frequency annulus kernel is exactly the two-sided skirt width. -/
theorem annulusArcModeRealKernel_zero (ρ ρ₀ : ℝ) :
    annulusArcModeRealKernel ρ ρ₀ 0 = 2 * (ρ - ρ₀) := by
  simp [annulusArcModeRealKernel, symmetricArcModeRealKernel]
  ring

/-- Nonzero annulus kernels retain the signed difference of sine transforms. -/
theorem annulusArcModeRealKernel_eq_sin_sub {m : ℤ} (hm : m ≠ 0) (ρ ρ₀ : ℝ) :
    annulusArcModeRealKernel ρ ρ₀ m =
      (Real.sin (2 * Real.pi * (m : ℝ) * ρ) -
        Real.sin (2 * Real.pi * (m : ℝ) * ρ₀)) / (Real.pi * (m : ℝ)) := by
  simp [annulusArcModeRealKernel, symmetricArcModeRealKernel, hm]
  ring

/-- Product-to-sum form preserving the annulus center and width oscillation. -/
theorem annulusArcModeRealKernel_eq_cos_mul_sin {m : ℤ} (hm : m ≠ 0) (ρ ρ₀ : ℝ) :
    annulusArcModeRealKernel ρ ρ₀ m =
      (2 * Real.sin (Real.pi * (m : ℝ) * (ρ - ρ₀)) *
        Real.cos (Real.pi * (m : ℝ) * (ρ + ρ₀))) / (Real.pi * (m : ℝ)) := by
  rw [annulusArcModeRealKernel_eq_sin_sub hm, Real.sin_sub_sin]
  have hsin : (2 * Real.pi * (m : ℝ) * ρ - 2 * Real.pi * (m : ℝ) * ρ₀) / 2 =
      Real.pi * (m : ℝ) * (ρ - ρ₀) := by ring
  have hcos : (2 * Real.pi * (m : ℝ) * ρ + 2 * Real.pi * (m : ℝ) * ρ₀) / 2 =
      Real.pi * (m : ℝ) * (ρ + ρ₀) := by ring
  rw [hsin, hcos]

/-- Zero-frequency contribution to an annulus quadratic form. -/
def plainPolynomialAnnulusDiagonalEnergy (n : ℕ) (c : ℕ → ℂ) (ρ ρ₀ : ℝ) : ℝ :=
  (∑ m ∈ Finset.range (n + 1), ‖c m‖ ^ 2) * annulusArcModeRealKernel ρ ρ₀ 0

/-- Signed nonzero-frequency contribution to an annulus quadratic form. -/
def plainPolynomialAnnulusOffDiagonalEnergy (n : ℕ) (c : ℕ → ℂ) (ρ ρ₀ : ℝ) : ℝ :=
  (∑ m ∈ Finset.range (n + 1),
    ∑ l ∈ (Finset.range (n + 1)).filter (fun l => l ≠ m),
      c m * (starRingEnd ℂ) (c l) *
        (annulusArcModeRealKernel ρ ρ₀ ((m : ℤ) - (l : ℤ)) : ℂ)).re

/-- An annulus quadratic form splits exactly into diagonal and off-diagonal parts. -/
theorem annulus_quadraticForm_eq_diagonal_add_offDiagonal
    (n : ℕ) (c : ℕ → ℂ) (ρ ρ₀ : ℝ) :
    (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
      c m * (starRingEnd ℂ) (c l) *
        (annulusArcModeRealKernel ρ ρ₀ ((m : ℤ) - (l : ℤ)) : ℂ)).re =
      plainPolynomialAnnulusDiagonalEnergy n c ρ ρ₀ +
        plainPolynomialAnnulusOffDiagonalEnergy n c ρ ρ₀ := by
  classical
  let S := Finset.range (n + 1)
  let A : ℕ → ℕ → ℂ := fun m l =>
    c m * (starRingEnd ℂ) (c l) * (annulusArcModeRealKernel ρ ρ₀ ((m : ℤ) - (l : ℤ)) : ℂ)
  have hdiag (m : ℕ) : (A m m).re = ‖c m‖ ^ 2 * annulusArcModeRealKernel ρ ρ₀ 0 := by
    dsimp [A]
    simp only [sub_self]
    rw [Complex.mul_conj']
    norm_cast
  have hsplit (m : ℕ) (hm : m ∈ S) :
      (∑ l ∈ S, A m l).re = ‖c m‖ ^ 2 * annulusArcModeRealKernel ρ ρ₀ 0 +
        (∑ l ∈ S.filter (fun l => l ≠ m), A m l).re := by
    have hfilter : S.filter (fun l => l = m) = {m} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hl
        exact hl.2
      · intro hl
        subst l
        exact ⟨hm, rfl⟩
    have h := Finset.sum_filter_add_sum_filter_not S (fun l => l = m) (A m)
    rw [hfilter, Finset.sum_singleton] at h
    have heq : (∑ l ∈ S, A m l) = A m m + ∑ l ∈ S.filter (fun l => l ≠ m), A m l := h.symm
    rw [heq, Complex.add_re, hdiag]
  change (∑ m ∈ S, ∑ l ∈ S, A m l).re = _
  simp_rw [Complex.re_sum]
  calc
    _ = ∑ m ∈ S, (‖c m‖ ^ 2 * annulusArcModeRealKernel ρ ρ₀ 0 +
        (∑ l ∈ S.filter (fun l => l ≠ m), A m l).re) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [← Complex.re_sum]
      exact hsplit m hm
    _ = _ := by
      rw [Finset.sum_add_distrib]
      unfold plainPolynomialAnnulusDiagonalEnergy plainPolynomialAnnulusOffDiagonalEnergy
      change _ = _ + (∑ m ∈ S, ∑ l ∈ S.filter (fun l => l ≠ m), A m l).re
      rw [Complex.re_sum, Finset.sum_mul]

/-- The reduced-model annulus energy splits into its diagonal and signed off-diagonal parts. -/
theorem dilatedModelReducedAnnulusEnergy_eq_diagonal_add_offDiagonal (n q H₀ : ℕ) :
    dilatedModelReducedAnnulusEnergy n q H₀ =
      plainPolynomialAnnulusDiagonalEnergy n (dilatedModelReducedFrequencyCoeff n q)
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀) +
      plainPolynomialAnnulusOffDiagonalEnergy n (dilatedModelReducedFrequencyCoeff n q)
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀) := by
  exact annulus_quadraticForm_eq_diagonal_add_offDiagonal n _ _ _

/-- Total reduced-model diagonal energy on the small-modulus skirt. -/
def dilatedModelDiagonalAnnulusEnergy (n R H₀ : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) *
      plainPolynomialAnnulusDiagonalEnergy n (dilatedModelReducedFrequencyCoeff n q)
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀)

/-- Total signed reduced-model off-diagonal energy on the small-modulus skirt. -/
def dilatedModelOffDiagonalAnnulusEnergy (n R H₀ : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
    (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) *
      plainPolynomialAnnulusOffDiagonalEnergy n (dilatedModelReducedFrequencyCoeff n q)
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀)

/-- The complete model skirt energy is its diagonal plus signed off-diagonal energy. -/
theorem skirtModelEnergy_dilatedPrimeModel_eq_annulus_diagonal_add_offDiagonal
    (n R H₀ : ℕ) (hn : 0 < n) :
    skirtModelEnergy n R H₀ (dilatedPrimeModel n) =
      dilatedModelDiagonalAnnulusEnergy n R H₀ +
        dilatedModelOffDiagonalAnnulusEnergy n R H₀ := by
  rw [skirtModelEnergy_dilatedPrimeModel_eq_annulus n R H₀ hn]
  unfold dilatedModelDiagonalAnnulusEnergy dilatedModelOffDiagonalAnnulusEnergy
  simp_rw [dilatedModelReducedAnnulusEnergy_eq_diagonal_add_offDiagonal, mul_add,
    Finset.sum_add_distrib]

/-- When `H₀ ≤ H`, the inner radius is the unclipped inner-arc radius. -/
theorem innerArcRadius_eq_of_le (n q H₀ : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hH₀ : H₀ ≤ cutoffH n) :
    innerArcRadius n q H₀ = (H₀ : ℝ) / ((q : ℝ) * (n : ℝ)) := by
  unfold innerArcRadius
  apply min_eq_left
  exact div_le_div_of_nonneg_right (by exact_mod_cast hH₀) (by positivity)

/-- Finite cap for the total diagonal model energy on the exact skirt. -/
theorem dilatedModelDiagonalAnnulusEnergy_le_cap (n R H₀ : ℕ)
    (hn : 0 < n) (hH₀ : H₀ ≤ cutoffH n) :
    dilatedModelDiagonalAnnulusEnergy n R H₀ ≤
      (4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (1 + Real.log n) ^ 15) *
        (2 * (((cutoffH n : ℝ) - (H₀ : ℝ)) / (n : ℝ))) * (R + 1 : ℝ) := by
  classical
  let Q := (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R)
  let C := 4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (1 + Real.log n) ^ 15
  have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrow (q : ℕ) (hq : 0 < q) :
      (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) *
        plainPolynomialAnnulusDiagonalEnergy n (dilatedModelReducedFrequencyCoeff n q)
          ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀) ≤
        C * (2 * (((cutoffH n : ℝ) - (H₀ : ℝ)) / (n : ℝ))) := by
    have hh : (1 : ℕ).Coprime q := by simp
    have hL2 : (∑ k ∈ Finset.range (n + 1),
        ‖dilatedModelReducedFrequencyCoeff n q k‖ ^ 2) ≤ C := by
      have hcap := integral_dilatedPrimeModel_norm_sq_le_log (n := n) (q := q) (h := 1)
        hn hq hh
      rw [integral_dilatedPrimeModel_norm_sq_reduced hn hq hh] at hcap
      exact hcap
    have hρ₀ := innerArcRadius_eq_of_le n q H₀ hn hq hH₀
    have hwidth : 0 ≤ annulusArcModeRealKernel
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀) 0 := by
      rw [annulusArcModeRealKernel_zero, hρ₀]
      have hhR : (H₀ : ℝ) ≤ cutoffH n := by exact_mod_cast hH₀
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hdiff : (H₀ : ℝ) / ((q : ℝ) * (n : ℝ)) ≤
          (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) :=
        div_le_div_of_nonneg_right hhR (by positivity)
      linarith
    have hdiag :
        plainPolynomialAnnulusDiagonalEnergy n (dilatedModelReducedFrequencyCoeff n q)
          ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀) ≤
        C * annulusArcModeRealKernel
          ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀) 0 := by
      unfold plainPolynomialAnnulusDiagonalEnergy
      exact mul_le_mul_of_nonneg_right hL2 hwidth
    have hcard : (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
    calc
      _ ≤ (q : ℝ) * plainPolynomialAnnulusDiagonalEnergy n
          (dilatedModelReducedFrequencyCoeff n q)
          ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀) :=
        mul_le_mul_of_nonneg_right hcard (by unfold plainPolynomialAnnulusDiagonalEnergy; positivity)
      _ ≤ (q : ℝ) * (C * annulusArcModeRealKernel
          ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀) 0) :=
        mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)
      _ = _ := by
        rw [annulusArcModeRealKernel_zero, hρ₀]
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
  have hQcard : (Q.card : ℝ) ≤ (R + 1 : ℝ) := by
    have hsub : Q ⊆ Finset.range (R + 1) := by
      intro q hq
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; omega)
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range (R + 1))
  unfold dilatedModelDiagonalAnnulusEnergy
  change (∑ q ∈ Q, (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) *
    plainPolynomialAnnulusDiagonalEnergy n (dilatedModelReducedFrequencyCoeff n q)
      ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀)) ≤ _
  calc
    _ ≤ ∑ _q ∈ Q, C * (2 * (((cutoffH n : ℝ) - (H₀ : ℝ)) / (n : ℝ))) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hrow q (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    _ = (Q.card : ℝ) * (C * (2 * (((cutoffH n : ℝ) - (H₀ : ℝ)) / (n : ℝ)))) := by simp
    _ ≤ (R + 1 : ℝ) * (C * (2 * (((cutoffH n : ℝ) - (H₀ : ℝ)) / (n : ℝ)))) := by
      apply mul_le_mul_of_nonneg_right hQcard
      have hdiff : (0 : ℝ) ≤ (cutoffH n : ℝ) - (H₀ : ℝ) := by
        have hle : (H₀ : ℝ) ≤ (cutoffH n : ℝ) := by exact_mod_cast hH₀
        linarith
      exact mul_nonneg hC (by positivity)
    _ = _ := by ring

/-- The diagonal reduced-model skirt energy is uniformly `O(n)`. -/
theorem dilatedModelDiagonalAnnulusEnergy_eventually_linear :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedModelDiagonalAnnulusEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        3221400000 * (n : ℝ) := by
  have hlogsmall : ∀ᶠ n : ℕ in Filter.atTop,
      2 * Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℕ)
      (by norm_num : (0 : ℝ) < 1 / 4)).def (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually h),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnorm : ‖Real.log n‖ ≤ (1 / 2 : ℝ) * ‖(n : ℝ) ^ (1 / 4 : ℝ)‖ := by
      simpa only [Real.rpow_natCast, pow_one, one_mul] using hn
    rw [Real.norm_of_nonneg (Real.log_nonneg hnR),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hnorm
    linarith
  have hlog18 : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log n) ^ 18 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (18 : ℕ)
      (by norm_num : (0 : ℝ) < 2 / 3)).def (by norm_num : (0 : ℝ) < 1)
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually h),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simpa only [Real.rpow_natCast, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (by positivity : 0 ≤ (Real.log n) ^ 18)] using hn
  filter_upwards [eventually_n_div_lowCut_ge 1, eventually_power_quarter_le_cutoffH,
    hlogsmall, hlog18, Filter.eventually_ge_atTop 3]
    with n hNmin hquarter hlogsmall hnlog hn3
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hH := cutoffH_le_power_log n (by omega)
  have hRle := longModulusCutoff_le_two_log n hNmin
  have hlog1 : (1 : ℝ) ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hRplus : ((longModulusCutoff n : ℝ) + 1) ≤ 3 * Real.log n := by nlinarith
  have hRreal : (longModulusCutoff n : ℝ) ≤ (cutoffH n : ℝ) :=
    hRle.trans (hlogsmall.trans hquarter)
  have hRnat : longModulusCutoff n ≤ cutoffH n := by exact_mod_cast hRreal
  have hB4 : (lowCut n : ℝ) ^ 4 ≤ (n : ℝ) := by
    calc
      _ = ((lowCut n : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (Real.sqrt n) ^ 2 := pow_le_pow_left₀ (by positivity) (lowCut_sq_le_sqrt n hn0) 2
      _ = _ := Real.sq_sqrt (Nat.cast_nonneg n)
  have hlogplus : 1 + Real.log n ≤ 2 * Real.log n := by linarith
  have hlogpow : (1 + Real.log n) ^ 15 ≤ (2 * Real.log n) ^ 15 :=
    pow_le_pow_left₀ (by positivity) hlogplus 15
  have hpow : (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18 ≤ (n : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hnlog (by positivity)
      _ = _ := by rw [← Real.rpow_add hnR]; norm_num
  have hlog3_18 : (Real.log n) ^ 3 ≤ (Real.log n) ^ 18 :=
    pow_le_pow_right₀ hlog1 (by omega)
  calc
    _ ≤ (4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (1 + Real.log n) ^ 15) *
        (2 * (((cutoffH n : ℝ) - (longModulusCutoff n : ℝ)) / (n : ℝ))) *
        ((longModulusCutoff n : ℝ) + 1) :=
      dilatedModelDiagonalAnnulusEnergy_le_cap n (longModulusCutoff n)
        (longModulusCutoff n) hn0 hRnat
    _ ≤ (4 * (n : ℝ) + 4 * (n : ℝ) * (2 * Real.log n) ^ 15) *
        (2 * ((4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) / (n : ℝ))) *
        (3 * Real.log n) := by
      have hC : 4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (1 + Real.log n) ^ 15 ≤
          4 * (n : ℝ) + 4 * (n : ℝ) * (2 * Real.log n) ^ 15 := by gcongr
      have hwidth : 2 * (((cutoffH n : ℝ) - (longModulusCutoff n : ℝ)) / (n : ℝ)) ≤
          2 * ((4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) / (n : ℝ)) := by
        have hdiff : (cutoffH n : ℝ) - (longModulusCutoff n : ℝ) ≤
            4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2 := by
          have hR0 : (0 : ℝ) ≤ longModulusCutoff n := Nat.cast_nonneg _
          linarith
        gcongr
      have hC0 : 0 ≤ 4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (1 + Real.log n) ^ 15 := by
        positivity
      have hw0 : 0 ≤ 2 * (((cutoffH n : ℝ) - (longModulusCutoff n : ℝ)) / (n : ℝ)) := by
        have : (0 : ℝ) ≤ (cutoffH n : ℝ) - (longModulusCutoff n : ℝ) := by linarith
        positivity
      exact mul_le_mul (mul_le_mul hC hwidth hw0 (by positivity)) hRplus (by positivity) (by positivity)
    _ = 98304 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 3 +
        3221225472 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18 := by
      field_simp
      ring
    _ ≤ 98304 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18 +
        3221225472 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18 := by
      gcongr
    _ = 3221323776 * ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18) := by ring
    _ ≤ 3221323776 * (n : ℝ) := by gcongr
    _ ≤ _ := by gcongr; norm_num

/-- The diagonal annulus energy before the final coarsening: the actual scale is
`n^{1/3} (log n)^{18}`, not `n`. -/
theorem dilatedModelDiagonalAnnulusEnergy_le_pow_log :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedModelDiagonalAnnulusEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        3221323776 * ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18) := by
  have hlogsmall : ∀ᶠ n : ℕ in Filter.atTop,
      2 * Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℕ)
      (by norm_num : (0 : ℝ) < 1 / 4)).def (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually h),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnorm : ‖Real.log n‖ ≤ (1 / 2 : ℝ) * ‖(n : ℝ) ^ (1 / 4 : ℝ)‖ := by
      simpa only [Real.rpow_natCast, pow_one, one_mul] using hn
    rw [Real.norm_of_nonneg (Real.log_nonneg hnR),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hnorm
    linarith
  have hlog18 : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log n) ^ 18 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (18 : ℕ)
      (by norm_num : (0 : ℝ) < 2 / 3)).def (by norm_num : (0 : ℝ) < 1)
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually h),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simpa only [Real.rpow_natCast, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (by positivity : 0 ≤ (Real.log n) ^ 18)] using hn
  filter_upwards [eventually_n_div_lowCut_ge 1, eventually_power_quarter_le_cutoffH,
    hlogsmall, hlog18, Filter.eventually_ge_atTop 3]
    with n hNmin hquarter hlogsmall hnlog hn3
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hH := cutoffH_le_power_log n (by omega)
  have hRle := longModulusCutoff_le_two_log n hNmin
  have hlog1 : (1 : ℝ) ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hRplus : ((longModulusCutoff n : ℝ) + 1) ≤ 3 * Real.log n := by nlinarith
  have hRreal : (longModulusCutoff n : ℝ) ≤ (cutoffH n : ℝ) :=
    hRle.trans (hlogsmall.trans hquarter)
  have hRnat : longModulusCutoff n ≤ cutoffH n := by exact_mod_cast hRreal
  have hB4 : (lowCut n : ℝ) ^ 4 ≤ (n : ℝ) := by
    calc
      _ = ((lowCut n : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (Real.sqrt n) ^ 2 := pow_le_pow_left₀ (by positivity) (lowCut_sq_le_sqrt n hn0) 2
      _ = _ := Real.sq_sqrt (Nat.cast_nonneg n)
  have hlogplus : 1 + Real.log n ≤ 2 * Real.log n := by linarith
  have hlogpow : (1 + Real.log n) ^ 15 ≤ (2 * Real.log n) ^ 15 :=
    pow_le_pow_left₀ (by positivity) hlogplus 15
  have hpow : (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18 ≤ (n : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hnlog (by positivity)
      _ = _ := by rw [← Real.rpow_add hnR]; norm_num
  have hlog3_18 : (Real.log n) ^ 3 ≤ (Real.log n) ^ 18 :=
    pow_le_pow_right₀ hlog1 (by omega)
  calc
    _ ≤ (4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (1 + Real.log n) ^ 15) *
        (2 * (((cutoffH n : ℝ) - (longModulusCutoff n : ℝ)) / (n : ℝ))) *
        ((longModulusCutoff n : ℝ) + 1) :=
      dilatedModelDiagonalAnnulusEnergy_le_cap n (longModulusCutoff n)
        (longModulusCutoff n) hn0 hRnat
    _ ≤ (4 * (n : ℝ) + 4 * (n : ℝ) * (2 * Real.log n) ^ 15) *
        (2 * ((4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) / (n : ℝ))) *
        (3 * Real.log n) := by
      have hC : 4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (1 + Real.log n) ^ 15 ≤
          4 * (n : ℝ) + 4 * (n : ℝ) * (2 * Real.log n) ^ 15 := by gcongr
      have hwidth : 2 * (((cutoffH n : ℝ) - (longModulusCutoff n : ℝ)) / (n : ℝ)) ≤
          2 * ((4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) / (n : ℝ)) := by
        have hdiff : (cutoffH n : ℝ) - (longModulusCutoff n : ℝ) ≤
            4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2 := by
          have hR0 : (0 : ℝ) ≤ longModulusCutoff n := Nat.cast_nonneg _
          linarith
        gcongr
      have hC0 : 0 ≤ 4 * (lowCut n : ℝ) ^ 4 + 4 * (n : ℝ) * (1 + Real.log n) ^ 15 := by
        positivity
      have hw0 : 0 ≤ 2 * (((cutoffH n : ℝ) - (longModulusCutoff n : ℝ)) / (n : ℝ)) := by
        have : (0 : ℝ) ≤ (cutoffH n : ℝ) - (longModulusCutoff n : ℝ) := by linarith
        positivity
      exact mul_le_mul (mul_le_mul hC hwidth hw0 (by positivity)) hRplus (by positivity) (by positivity)
    _ = 98304 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 3 +
        3221225472 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18 := by
      field_simp
      ring
    _ ≤ 98304 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18 +
        3221225472 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18 := by
      gcongr
    _ = 3221323776 * ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18) := by ring

/-- **The diagonal annulus energy is `o(n)`.**  Sharpening M175's `O(n)` bound.  With the
M184 heuristic that the *total* skirt model energy may be `Θ(n log log n)`, this turns the
question of whether `hoff` (the signed off-diagonal annulus energy) can be `O(n)` into a
decidable one. -/
theorem dilatedModelDiagonalAnnulusEnergy_eventually_small :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      dilatedModelDiagonalAnnulusEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        δ * (n : ℝ) := by
  intro δ hδ
  have hlog : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log n) ^ 18 ≤ (δ / 3221323776) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (18 : ℕ)
      (by norm_num : (0 : ℝ) < 2 / 3)).def (by positivity : (0 : ℝ) < δ / 3221323776)
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually h),
      Filter.eventually_ge_atTop 1] with n hn hn1
    simpa only [Real.rpow_natCast,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (by positivity : 0 ≤ (Real.log n) ^ 18)] using hn
  filter_upwards [dilatedModelDiagonalAnnulusEnergy_le_pow_log, hlog,
    Filter.eventually_ge_atTop 1] with n hcap hnlog hn1
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc dilatedModelDiagonalAnnulusEnergy n (longModulusCutoff n) (longModulusCutoff n)
      ≤ 3221323776 * ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18) := hcap
    _ ≤ 3221323776 * ((n : ℝ) ^ (1 / 3 : ℝ) *
          ((δ / 3221323776) * (n : ℝ) ^ (2 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnlog (by positivity)) (by positivity)
    _ = δ * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
    _ = δ * (n : ℝ) := by rw [← Real.rpow_add hnR]; norm_num

/-- Linear off-diagonal annulus energy implies the model-energy premise of M172. -/
theorem skirtModelEnergy_dilatedPrimeModel_O_of_offDiagonal
    (hoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      dilatedModelOffDiagonalAnnulusEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        C * (n : ℝ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in Filter.atTop,
      skirtModelEnergy n (longModulusCutoff n) (longModulusCutoff n)
        (dilatedPrimeModel n) ≤ D * (n : ℝ) := by
  obtain ⟨C, hC, hoff⟩ := hoff
  refine ⟨3221400000 + C, by positivity, ?_⟩
  filter_upwards [dilatedModelDiagonalAnnulusEnergy_eventually_linear, hoff,
    Filter.eventually_ge_atTop 1] with n hdiag hoff hn1
  have hn0 : 0 < n := by omega
  calc
    _ = dilatedModelDiagonalAnnulusEnergy n (longModulusCutoff n) (longModulusCutoff n) +
        dilatedModelOffDiagonalAnnulusEnergy n (longModulusCutoff n) (longModulusCutoff n) :=
      skirtModelEnergy_dilatedPrimeModel_eq_annulus_diagonal_add_offDiagonal
        n (longModulusCutoff n) (longModulusCutoff n) hn0
    _ ≤ 3221400000 * (n : ℝ) + C * (n : ℝ) := add_le_add hdiag hoff
    _ = _ := by ring

/-- The signed skirt discrepancy now needs only joint long error and off-diagonal model energy. -/
theorem skirtMajorArcDiscrepancy_dilatedPrimeModel_of_longErrorEnergy_offDiagonal
    (hlong : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      dilatedLongErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        δ * (n : ℝ))
    (hoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      dilatedModelOffDiagonalAnnulusEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        C * (n : ℝ)) :
    SkirtMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff longModulusCutoff :=
  skirtMajorArcDiscrepancy_dilatedPrimeModel_of_longErrorEnergy hlong
    (skirtModelEnergy_dilatedPrimeModel_O_of_offDiagonal hoff)

/-! ### Milestone 176: signed off-diagonal annulus analysis -/

/-- The annulus kernel is bounded by the exact two-sided annulus width. -/
theorem annulusArcModeRealKernel_abs_le_two_width {ρ ρ₀ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hρ : ρ₀ ≤ ρ) (m : ℤ) :
    |annulusArcModeRealKernel ρ ρ₀ m| ≤ 2 * (ρ - ρ₀) := by
  have hΔ : 0 ≤ ρ - ρ₀ := by linarith
  by_cases hm : m = 0
  · subst m
    rw [annulusArcModeRealKernel_zero, abs_of_nonneg (by positivity)]
  rw [annulusArcModeRealKernel_eq_cos_mul_sin hm, abs_div]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hden : 0 < |Real.pi * (m : ℝ)| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    positivity
  have hnum : |2 * Real.sin (Real.pi * (m : ℝ) * (ρ - ρ₀)) *
      Real.cos (Real.pi * (m : ℝ) * (ρ + ρ₀))| ≤
      2 * (|Real.pi * (m : ℝ)| * (ρ - ρ₀)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hs := Real.abs_sin_le_abs (x := Real.pi * (m : ℝ) * (ρ - ρ₀))
    have hc := Real.abs_cos_le_one (Real.pi * (m : ℝ) * (ρ + ρ₀))
    calc
      _ ≤ 2 * |Real.pi * (m : ℝ) * (ρ - ρ₀)| * 1 := by gcongr
      _ = _ := by rw [abs_mul, abs_of_nonneg hΔ]; ring
  calc
    _ ≤ (2 * (|Real.pi * (m : ℝ)| * (ρ - ρ₀))) / |Real.pi * (m : ℝ)| :=
      div_le_div_of_nonneg_right hnum hden.le
    _ = _ := by field_simp

/-- The annulus kernel also has a uniform oscillatory reciprocal-frequency cap. -/
theorem annulusArcModeRealKernel_abs_le_inv {m : ℤ} (hm : m ≠ 0) (ρ ρ₀ : ℝ) :
    |annulusArcModeRealKernel ρ ρ₀ m| ≤ 2 / (Real.pi * |(m : ℝ)|) := by
  rw [annulusArcModeRealKernel_eq_sin_sub hm, abs_div]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hden : 0 < |Real.pi * (m : ℝ)| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    positivity
  have hnum : |Real.sin (2 * Real.pi * (m : ℝ) * ρ) -
      Real.sin (2 * Real.pi * (m : ℝ) * ρ₀)| ≤ 2 := by
    calc
      _ ≤ |Real.sin (2 * Real.pi * (m : ℝ) * ρ)| +
          |Real.sin (2 * Real.pi * (m : ℝ) * ρ₀)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  calc
    _ ≤ 2 / |Real.pi * (m : ℝ)| := div_le_div_of_nonneg_right hnum hden.le
    _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos]

/-- Signed autocorrelation at a nonzero integer frequency difference. -/
def plainPolynomialAnnulusAutocorrelation (n : ℕ) (c : ℕ → ℂ) (d : ℤ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1),
    ∑ l ∈ (Finset.range (n + 1)).filter (fun l => l ≠ m),
      if (m : ℤ) - (l : ℤ) = d then c m * (starRingEnd ℂ) (c l) else 0

/-- Finite nonzero frequency-difference envelope. -/
def plainPolynomialAnnulusDifferenceSet (n : ℕ) : Finset ℤ :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d => d ≠ 0)

/-- Off-diagonal annulus energy is a signed sum of autocorrelation modes. -/
theorem plainPolynomialAnnulusOffDiagonalEnergy_eq_autocorrelation
    (n : ℕ) (c : ℕ → ℂ) (ρ ρ₀ : ℝ) :
    plainPolynomialAnnulusOffDiagonalEnergy n c ρ ρ₀ =
      (∑ d ∈ plainPolynomialAnnulusDifferenceSet n,
        plainPolynomialAnnulusAutocorrelation n c d *
          (annulusArcModeRealKernel ρ ρ₀ d : ℂ)).re := by
  classical
  let S := Finset.range (n + 1)
  let D := plainPolynomialAnnulusDifferenceSet n
  let P := S.sigma (fun m => S.filter (fun l => l ≠ m))
  let g : (Σ _m : ℕ, ℕ) → ℤ := fun p => (p.1 : ℤ) - (p.2 : ℤ)
  let F : (Σ _m : ℕ, ℕ) → ℂ := fun p => c p.1 * (starRingEnd ℂ) (c p.2)
  let E : (Σ _m : ℕ, ℕ) → ℂ := fun p => F p * (annulusArcModeRealKernel ρ ρ₀ (g p) : ℂ)
  have hmem (p : Σ _m : ℕ, ℕ) (hp : p ∈ P) : g p ∈ D := by
    obtain ⟨m, l⟩ := p
    obtain ⟨hm, hl⟩ := Finset.mem_sigma.mp hp
    have hmN : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hlN : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
    have hlm : l ≠ m := (Finset.mem_filter.mp hl).2
    change ((m : ℤ) - (l : ℤ)) ∈ D
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp [g]
    omega
  have hAut (d : ℤ) : plainPolynomialAnnulusAutocorrelation n c d =
      ∑ p ∈ P.filter (fun p => g p = d), F p := by
    unfold plainPolynomialAnnulusAutocorrelation
    symm
    rw [Finset.sum_filter, Finset.sum_sigma']
  have hcover : P.filter (fun p => g p ∈ D) = P := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact hmem p hp
  have hfiber := Finset.sum_fiberwise_eq_sum_filter P D g E
  rw [hcover] at hfiber
  have hgroup :
      (∑ d ∈ D, plainPolynomialAnnulusAutocorrelation n c d *
        (annulusArcModeRealKernel ρ ρ₀ d : ℂ)) =
        ∑ d ∈ D, ∑ p ∈ P.filter (fun p => g p = d), E p := by
    apply Finset.sum_congr rfl
    intro d _hd
    rw [hAut]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hpd : g p = d := (Finset.mem_filter.mp hp).2
    dsimp [E, F]
    rw [← hpd]
  have hP : (∑ m ∈ S, ∑ l ∈ S.filter (fun l => l ≠ m),
      c m * (starRingEnd ℂ) (c l) *
        (annulusArcModeRealKernel ρ ρ₀ ((m : ℤ) - (l : ℤ)) : ℂ)) = ∑ p ∈ P, E p := by
    rw [Finset.sum_sigma']
  have hcomplex :
      (∑ m ∈ S, ∑ l ∈ S.filter (fun l => l ≠ m),
        c m * (starRingEnd ℂ) (c l) *
          (annulusArcModeRealKernel ρ ρ₀ ((m : ℤ) - (l : ℤ)) : ℂ)) =
        ∑ d ∈ D, plainPolynomialAnnulusAutocorrelation n c d *
          (annulusArcModeRealKernel ρ ρ₀ d : ℂ) := by
    rw [hP]
    exact (hgroup.trans hfiber).symm
  have hre := congrArg Complex.re hcomplex
  exact hre

/-- Reduced-model off-diagonal energy in signed autocorrelation/annulus-kernel form. -/
theorem dilatedModelReducedOffDiagonalEnergy_eq_autocorrelation (n q H₀ : ℕ) :
    plainPolynomialAnnulusOffDiagonalEnergy n (dilatedModelReducedFrequencyCoeff n q)
      ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀) =
      (∑ d ∈ plainPolynomialAnnulusDifferenceSet n,
        plainPolynomialAnnulusAutocorrelation n (dilatedModelReducedFrequencyCoeff n q) d *
          (annulusArcModeRealKernel
            ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀) d : ℂ)).re := by
  exact plainPolynomialAnnulusOffDiagonalEnergy_eq_autocorrelation n _ _ _

/-- Total reduced-model off-diagonal energy in signed autocorrelation form. -/
theorem dilatedModelOffDiagonalAnnulusEnergy_eq_autocorrelation (n R H₀ : ℕ) :
    dilatedModelOffDiagonalAnnulusEnergy n R H₀ =
      ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R),
        (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) *
          (∑ d ∈ plainPolynomialAnnulusDifferenceSet n,
            plainPolynomialAnnulusAutocorrelation n (dilatedModelReducedFrequencyCoeff n q) d *
              (annulusArcModeRealKernel
                ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀) d : ℂ)).re := by
  unfold dilatedModelOffDiagonalAnnulusEnergy
  simp_rw [dilatedModelReducedOffDiagonalEnergy_eq_autocorrelation]

/-- Low frequency-difference part of an off-diagonal annulus form. -/
def plainPolynomialAnnulusOffDiagonalLow (n : ℕ) (c : ℕ → ℂ) (ρ ρ₀ : ℝ) (Z : ℕ) : ℝ :=
  (∑ d ∈ (plainPolynomialAnnulusDifferenceSet n).filter (fun d => d.natAbs ≤ Z),
    plainPolynomialAnnulusAutocorrelation n c d *
      (annulusArcModeRealKernel ρ ρ₀ d : ℂ)).re

/-- High frequency-difference part of an off-diagonal annulus form. -/
def plainPolynomialAnnulusOffDiagonalHigh (n : ℕ) (c : ℕ → ℂ) (ρ ρ₀ : ℝ) (Z : ℕ) : ℝ :=
  (∑ d ∈ (plainPolynomialAnnulusDifferenceSet n).filter (fun d => Z < d.natAbs),
    plainPolynomialAnnulusAutocorrelation n c d *
      (annulusArcModeRealKernel ρ ρ₀ d : ℂ)).re

/-- Exact low/high split of signed off-diagonal annulus energy. -/
theorem plainPolynomialAnnulusOffDiagonalEnergy_eq_low_add_high
    (n : ℕ) (c : ℕ → ℂ) (ρ ρ₀ : ℝ) (Z : ℕ) :
    plainPolynomialAnnulusOffDiagonalEnergy n c ρ ρ₀ =
      plainPolynomialAnnulusOffDiagonalLow n c ρ ρ₀ Z +
        plainPolynomialAnnulusOffDiagonalHigh n c ρ ρ₀ Z := by
  classical
  rw [plainPolynomialAnnulusOffDiagonalEnergy_eq_autocorrelation]
  unfold plainPolynomialAnnulusOffDiagonalLow plainPolynomialAnnulusOffDiagonalHigh
  let D := plainPolynomialAnnulusDifferenceSet n
  let A : ℤ → ℂ := fun d => plainPolynomialAnnulusAutocorrelation n c d *
    (annulusArcModeRealKernel ρ ρ₀ d : ℂ)
  have hsplit : D.filter (fun d => d.natAbs ≤ Z) ∪ D.filter (fun d => Z < d.natAbs) = D := by
    ext d
    apply Finset.mem_union.trans
    constructor
    · intro h
      rcases h with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro hd
      by_cases hZ : d.natAbs ≤ Z
      · exact Or.inl (Finset.mem_filter.mpr ⟨hd, hZ⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hd, by omega⟩)
  have hdisjoint : Disjoint (D.filter (fun d => d.natAbs ≤ Z))
      (D.filter (fun d => Z < d.natAbs)) := by
    apply Finset.disjoint_left.mpr
    intro d hd low
    have hlow := (Finset.mem_filter.mp hd).2
    have hhigh := (Finset.mem_filter.mp low).2
    omega
  change (∑ d ∈ D, A d).re = (∑ d ∈ D.filter (fun d => d.natAbs ≤ Z), A d).re +
    (∑ d ∈ D.filter (fun d => Z < d.natAbs), A d).re
  rw [← Complex.add_re, ← Finset.sum_union hdisjoint, hsplit]

/-- At modulus one the atom scalar is the untwisted Möbius-weighted support. -/
theorem dilatedModelAtomScalar_one (n a j : ℕ) :
    dilatedModelAtomScalar n 1 a j =
      (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedModelSupport n a j := by
  rw [dilatedModelAtomScalar_eq_factor]
  simp [dilatedModelLocalFactor, dilatedModulus]

/-- Untwisted unit/divisor coefficient at the principal modulus. -/
def dilatedUnitFrequencyCoeff (n m : ℕ) : ℂ :=
  ∑ a ∈ m.divisors.filter (fun a =>
    cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a),
      (lowMoebiusWeight (cutoffU n) a : ℂ)

/-- One untwisted unit atom wave with its short truncation removed. -/
def dilatedUnitAtomWave (n a : ℕ) (β : ℝ) : ℂ :=
  ∑ j ∈ Finset.Ioc (cutoffU n) (n / a), phase (((a * j : ℕ) : ℝ) * β)

/-- Dirichlet-kernel subtraction gives the truncated unit atom wave. -/
theorem dilatedUnitAtomWave_eq_kernel_sub (n a : ℕ) (hn : 0 < n)
    (haU : cutoffU n + 1 ≤ a) (haB : a ≤ lowCut n) (β : ℝ) :
    dilatedUnitAtomWave n a β =
      GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β) -
        GoldbachMajorArc.kernel (cutoffU n) ((a : ℝ) * β) := by
  have hUa : cutoffU n ≤ n / a := cutoffU_le_n_div n hn (by omega) haB
  let f : ℕ → ℂ := fun j => GoldbachMajorArc.phase ((j : ℝ) * ((a : ℝ) * β))
  have hset : Finset.Ioc (cutoffU n) (n / a) =
      Finset.Ico (cutoffU n + 1) (n / a + 1) := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  unfold dilatedUnitAtomWave GoldbachMajorArc.kernel
  rw [hset]
  have hterm (j : ℕ) : phase (((a * j : ℕ) : ℝ) * β) = f j := by
    unfold f GoldbachMajorArc.phase phase
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [Finset.sum_Ico_eq_sub f (by omega : cutoffU n + 1 ≤ n / a + 1)]

/-- The principal model is the signed sum of untwisted unit atom waves. -/
theorem dilatedPrimeModel_one_eq_unitAtoms (n h : ℕ) (hn : 0 < n) (β : ℝ) :
    dilatedPrimeModel n 1 h β =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedUnitAtomWave n a β := by
  unfold dilatedPrimeModel
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨haU, haB⟩ := Finset.mem_Icc.mp ha
  rw [dilatedLocalMean_one, dilatedUnitAtomWave_eq_kernel_sub n a hn haU haB]
  ring

/-- Pointwise equality of ordinary polynomials determines every coefficient in their range. -/
theorem plainPolynomial_coeff_eq_of_eq (n : ℕ) (c d : ℕ → ℂ)
    (h : ∀ t : ℝ, plainPolynomial n c t = plainPolynomial n d t)
    {m : ℕ} (hm : m ∈ Finset.range (n + 1)) : c m = d m := by
  let e : ℕ → ℂ := fun k => c k - d k
  have hzero (t : ℝ) : plainPolynomial n e t = 0 := by
    unfold plainPolynomial e
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (h t)
  have hsum : (∑ k ∈ Finset.range (n + 1), ‖e k‖ ^ 2) = 0 := by
    rw [← integral_plainPolynomial_norm_sq]
    simp [hzero]
  have hm0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _hk => sq_nonneg ‖e k‖)).mp hsum m hm
  have hnorm : ‖e m‖ = 0 := by nlinarith [norm_nonneg (e m)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Divisor-hyperbola expansion of the principal unit coefficient polynomial. -/
theorem plainPolynomial_dilatedUnitFrequencyCoeff (n : ℕ) (hn : 0 < n) (β : ℝ) :
    plainPolynomial n (dilatedUnitFrequencyCoeff n) β =
      ∑ a ∈ Finset.Ioc (cutoffU n) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedUnitAtomWave n a β := by
  classical
  let term : ℕ → ℕ → ℂ := fun a b =>
    (lowMoebiusWeight (cutoffU n) a : ℂ) * phase (((a * b : ℕ) : ℝ) * β)
  let supported : ℕ → ℕ → ℂ := fun a b =>
    if cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < b then term a b else 0
  have partition : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold plainPolynomial
  rw [partition, Finset.sum_insert (by simp)]
  simp only [dilatedUnitFrequencyCoeff, Nat.divisors_zero, Finset.filter_empty,
    Finset.sum_empty, zero_mul, zero_add]
  calc
    _ = ∑ m ∈ Finset.Icc 1 n, ∑ a ∈ m.divisors, supported a (m / a) := by
      apply Finset.sum_congr rfl
      intro m _hm
      rw [Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases cond : cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a
      · have ham : a * (m / a) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
        simp only [supported, term, cond, if_pos]
        rw [ham]
      · simp [supported, cond]
    _ = ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n / a), supported a b :=
      DyadicMixedB4Arithmetic.finite_divisor_hyperbola n supported
    _ = ∑ a ∈ (Finset.Icc 1 n).filter (fun a => cutoffU n < a ∧ a ≤ lowCut n),
        ∑ b ∈ (Finset.Icc 1 (n / a)).filter (fun b => cutoffU n < b), term a b := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _ha
      by_cases cond : cutoffU n < a ∧ a ≤ lowCut n
      · rw [if_pos cond, Finset.sum_filter]
        exact Finset.sum_congr rfl fun b _ => by simp [supported, cond]
      · rw [if_neg cond]
        exact Finset.sum_eq_zero fun b _ => if_neg (fun h => cond ⟨h.1, h.2.1⟩)
    _ = _ := by
      have intervalA : (Finset.Icc 1 n).filter (fun a => cutoffU n < a ∧ a ≤ lowCut n) =
          Finset.Ioc (cutoffU n) (lowCut n) := by
        have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hBn : lowCut n ≤ n :=
          Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hnR (by norm_num))
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      have intervalB (a : ℕ) : (Finset.Icc 1 (n / a)).filter (fun b => cutoffU n < b) =
          Finset.Ioc (cutoffU n) (n / a) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [intervalA]
      apply Finset.sum_congr rfl
      intro a _ha
      rw [intervalB]
      dsimp [term]
      unfold dilatedUnitAtomWave
      rw [Finset.mul_sum]

/-- The reduced principal frequency coefficient is the explicit unit/divisor coefficient. -/
theorem dilatedModelReducedFrequencyCoeff_one (n m : ℕ) (hn : 0 < n)
    (hm : m ∈ Finset.range (n + 1)) :
    dilatedModelReducedFrequencyCoeff n 1 m = dilatedUnitFrequencyCoeff n m := by
  have hband : Finset.Icc (cutoffU n + 1) (lowCut n) =
      Finset.Ioc (cutoffU n) (lowCut n) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  apply plainPolynomial_coeff_eq_of_eq n _ _ ?_ hm
  intro t
  calc
    plainPolynomial n (dilatedModelReducedFrequencyCoeff n 1) t =
        dilatedPrimeModel n 1 1 t :=
      (dilatedPrimeModel_eq_plainPolynomial_frequencyCoeff n 1 1 hn (by omega) (by simp) t).symm
    _ = ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedUnitAtomWave n a t :=
      dilatedPrimeModel_one_eq_unitAtoms n 1 hn t
    _ = ∑ a ∈ Finset.Ioc (cutoffU n) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedUnitAtomWave n a t := by rw [hband]
    _ = plainPolynomial n (dilatedUnitFrequencyCoeff n) t :=
      (plainPolynomial_dilatedUnitFrequencyCoeff n hn t).symm

/-- Principal signed autocorrelation in the explicit unit/divisor coefficient. -/
theorem dilatedModelReducedAutocorrelation_one (n : ℕ) (hn : 0 < n) (d : ℤ) :
    plainPolynomialAnnulusAutocorrelation n (dilatedModelReducedFrequencyCoeff n 1) d =
      plainPolynomialAnnulusAutocorrelation n (dilatedUnitFrequencyCoeff n) d := by
  unfold plainPolynomialAnnulusAutocorrelation
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro l hl
  have hlrange := (Finset.mem_filter.mp hl).1
  by_cases hd : (m : ℤ) - (l : ℤ) = d
  · simp only [hd, if_pos]
    rw [dilatedModelReducedFrequencyCoeff_one n m hn hm,
      dilatedModelReducedFrequencyCoeff_one n l hn hlrange]
  · simp [hd]

/-- Principal off-diagonal annulus energy using only the unit/divisor coefficient. -/
theorem dilatedModelReducedOffDiagonalEnergy_one_eq_unit (n : ℕ) (hn : 0 < n) (ρ ρ₀ : ℝ) :
    plainPolynomialAnnulusOffDiagonalEnergy n (dilatedModelReducedFrequencyCoeff n 1) ρ ρ₀ =
      plainPolynomialAnnulusOffDiagonalEnergy n (dilatedUnitFrequencyCoeff n) ρ ρ₀ := by
  rw [plainPolynomialAnnulusOffDiagonalEnergy_eq_autocorrelation,
    plainPolynomialAnnulusOffDiagonalEnergy_eq_autocorrelation]
  simp_rw [dilatedModelReducedAutocorrelation_one n hn]

/-- Principal `q = 1` off-diagonal annulus energy in unit/divisor coordinates. -/
def dilatedModelPrincipalOffDiagonalAnnulusEnergy (n H₀ : ℕ) : ℝ :=
  plainPolynomialAnnulusOffDiagonalEnergy n (dilatedUnitFrequencyCoeff n)
    ((cutoffH n : ℝ) / ((1 : ℕ) * (n : ℝ))) (innerArcRadius n 1 H₀)

/-- Signed off-diagonal annulus energy from denominators at least two. -/
def dilatedModelHigherModulusOffDiagonalAnnulusEnergy (n R H₀ : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 2 (cutoffB n)).filter (fun q => q ≤ R),
    (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) *
      plainPolynomialAnnulusOffDiagonalEnergy n (dilatedModelReducedFrequencyCoeff n q)
        ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) (innerArcRadius n q H₀)

/-- Exact principal/higher-modulus split of signed off-diagonal model energy. -/
theorem dilatedModelOffDiagonalAnnulusEnergy_eq_principal_add_higher
    (n R H₀ : ℕ) (hn : 0 < n) (hR : 0 < R) (hB : 0 < cutoffB n) :
    dilatedModelOffDiagonalAnnulusEnergy n R H₀ =
      dilatedModelPrincipalOffDiagonalAnnulusEnergy n H₀ +
        dilatedModelHigherModulusOffDiagonalAnnulusEnergy n R H₀ := by
  classical
  have hQ : (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R) =
      insert 1 ((Finset.Icc 2 (cutoffB n)).filter (fun q => q ≤ R)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold dilatedModelOffDiagonalAnnulusEnergy
  rw [hQ, Finset.sum_insert (by simp)]
  rw [dilatedModelReducedOffDiagonalEnergy_one_eq_unit n hn]
  unfold dilatedModelPrincipalOffDiagonalAnnulusEnergy
    dilatedModelHigherModulusOffDiagonalAnnulusEnergy
  simp

/-! ### Milestone 177: the Dirichlet-kernel closed form of the dilated model

The archimedean factor of the model is a Dirichlet kernel.  The closed form proved
below gives, for each atom `a` and `N = n / a` (natural division),

```text
kernel N (a β) = phase (N a β / 2) * ( sin (π N a β) * cot (π a β) + cos (π N a β) ) .
```

**The factor is not literally independent of `a`.**  Since `n = a * (n / a) + n % a`,
the sine factor is `sin (π (n − n % a) β)` and the phase is `phase ((n − n % a) β / 2)`,
so the atoms differ by `(n % a) β ≤ a β`.  Coherence is therefore only *approximate*,
valid in the regime `a β → 0`, and **the resulting error is not estimated here**.

What this milestone proves is: the exact closed form, the exact termwise form of the
model, and the splitting of the cotangent sum into `θ_q / (π β)` plus an explicit
error term.  It proves **no** bound on the model energy, on `θ_q`, on `D`, or on the
off-diagonal annulus term; the M172/M175 inputs remain open. -/

/-- The major-arc library phase is the port phase. -/
theorem goldbachMajorArc_phase_eq (x : ℝ) : GoldbachMajorArc.phase x = phase x := rfl

/-- `phase x - 1` factors through the half phase and the sine. -/
theorem phase_sub_one_eq (x : ℝ) :
    phase x - 1 = phase (x / 2) * (2 * Complex.I * (Real.sin (Real.pi * x) : ℂ)) := by
  unfold phase
  have h2 : ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I
      = ((Real.pi * x : ℝ) : ℂ) * Complex.I + ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h1 : ((2 * Real.pi * (x / 2) : ℝ) : ℂ) * Complex.I = ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h2, h1]
  set u : ℂ := ((Real.pi * x : ℝ) : ℂ) * Complex.I with hu
  have hneg : Complex.exp u * Complex.exp (-u) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsplit : Complex.exp (u + u) - 1 = Complex.exp u * (Complex.exp u - Complex.exp (-u)) := by
    calc Complex.exp (u + u) - 1
        = Complex.exp u * Complex.exp u - Complex.exp u * Complex.exp (-u) := by
            rw [Complex.exp_add, hneg]
      _ = Complex.exp u * (Complex.exp u - Complex.exp (-u)) := by ring
  rw [hsplit]
  congr 1
  have hnu : -(((Real.pi * x : ℝ) : ℂ) * Complex.I) = ((-(Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hu, hnu, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Powers of the phase. -/
theorem phase_pow (k : ℕ) (θ : ℝ) : phase ((k : ℝ) * θ) = (phase θ) ^ k := by
  induction k with
  | zero => simp [phase]
  | succ k ih =>
    have hk : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    rw [hk, phase_add, ih, pow_succ]

/-- **Closed form of the library Dirichlet kernel**, stated with the natural-number
endpoint so that both sides of the proof carry the same atom. -/
theorem kernel_closed_form_nat (N : ℕ) (θ : ℝ) (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    GoldbachMajorArc.kernel N θ =
      phase ((N : ℝ) * θ / 2) *
        (Real.sin (Real.pi * (((N + 1 : ℕ) : ℝ) * θ)) : ℂ) /
        (Real.sin (Real.pi * θ) : ℂ) := by
  unfold GoldbachMajorArc.kernel
  simp_rw [goldbachMajorArc_phase_eq, phase_pow]
  have hz2 : phase (θ / 2) ≠ 0 := by unfold phase; exact Complex.exp_ne_zero _
  have hsinC : (Real.sin (Real.pi * θ) : ℂ) ≠ 0 := by exact_mod_cast hsin
  have hI2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hz : phase θ ≠ 1 := by
    intro h
    have h1 := phase_sub_one_eq θ
    rw [h, sub_self] at h1
    rcases mul_eq_zero.mp h1.symm with hbad | hbad
    · exact hz2 hbad
    · exact (mul_ne_zero hI2 hsinC) hbad
  rw [geom_sum_eq hz (N + 1), ← phase_pow (N + 1) θ,
    phase_sub_one_eq (((N + 1 : ℕ) : ℝ) * θ), phase_sub_one_eq θ]
  have hph : phase (((N + 1 : ℕ) : ℝ) * θ / 2) = phase ((N : ℝ) * θ / 2) * phase (θ / 2) := by
    have hx : ((N + 1 : ℕ) : ℝ) * θ / 2 = (N : ℝ) * θ / 2 + θ / 2 := by push_cast; ring
    rw [hx, phase_add]
  rw [hph]
  have hden1 : phase (θ / 2) * (2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ)) ≠ 0 :=
    mul_ne_zero hz2 (mul_ne_zero hI2 hsinC)
  rw [div_eq_div_iff hden1 hsinC]
  ring

/-- **Closed form of the library Dirichlet kernel.** -/
theorem kernel_closed_form (N : ℕ) (θ : ℝ) (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    GoldbachMajorArc.kernel N θ =
      phase ((N : ℝ) * θ / 2) * (Real.sin (Real.pi * ((N : ℝ) + 1) * θ) : ℂ) /
        (Real.sin (Real.pi * θ) : ℂ) := by
  rw [kernel_closed_form_nat N θ hsin]
  have harg : Real.pi * ((N : ℝ) + 1) * θ = Real.pi * (((N + 1 : ℕ) : ℝ) * θ) := by
    push_cast; ring
  rw [harg]

/-- **Dilated closed form.**  The common factor `sin (π N a β)` and the common phase
are now visible; the `a`-dependence sits in `cot (π a β)`. -/
theorem kernel_dilated_closed_form (N a : ℕ) (β : ℝ)
    (hsin : Real.sin (Real.pi * (a : ℝ) * β) ≠ 0) :
    GoldbachMajorArc.kernel N ((a : ℝ) * β) =
      phase ((N : ℝ) * (a : ℝ) * β / 2) *
        ((Real.sin (Real.pi * (N : ℝ) * (a : ℝ) * β) : ℂ) *
            (Real.cot (Real.pi * (a : ℝ) * β) : ℂ) +
          (Real.cos (Real.pi * (N : ℝ) * (a : ℝ) * β) : ℂ)) := by
  have hsin' : Real.sin (Real.pi * ((a : ℝ) * β)) ≠ 0 := by
    have hx : Real.pi * ((a : ℝ) * β) = Real.pi * (a : ℝ) * β := by ring
    rw [hx]; exact hsin
  rw [kernel_closed_form N ((a : ℝ) * β) hsin']
  have hP : phase ((N : ℝ) * ((a : ℝ) * β) / 2) = phase ((N : ℝ) * (a : ℝ) * β / 2) := by
    congr 1; ring
  have harg : Real.pi * ((N : ℝ) + 1) * ((a : ℝ) * β) =
      Real.pi * (N : ℝ) * (a : ℝ) * β + Real.pi * (a : ℝ) * β := by ring
  rw [hP, harg, Real.sin_add, Real.cot_eq_cos_div_sin]
  push_cast
  have hsinC : (Real.sin (Real.pi * (a : ℝ) * β) : ℂ) ≠ 0 := by exact_mod_cast hsin
  have hsinC2 : Complex.sin ((Real.pi : ℂ) * (a : ℂ) * (β : ℂ)) ≠ 0 := by
    intro h0
    have h1 : ((Real.sin (Real.pi * (a : ℝ) * β) : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_sin]
      push_cast
      exact h0
    exact hsinC (by exact_mod_cast h1)
  have hcancel : Complex.sin ((Real.pi : ℂ) * (a : ℂ) * (β : ℂ)) *
      (Complex.sin ((Real.pi : ℂ) * (a : ℂ) * (β : ℂ)))⁻¹ = 1 :=
    mul_inv_cancel₀ hsinC2
  field_simp
  all_goals (rw [hcancel]; ring)

/-- The cotangent-weighted atom sum: the coherent factor of the model on an arc. -/
def dilatedModelCotangentSum (n q h : ℕ) (β : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedLocalMean q a h *
      (Real.cot (Real.pi * (a : ℝ) * β) : ℂ)

/-- The local density sum `θ_q` of the dilated model. -/
def dilatedModelLocalDensitySum (n q h : ℕ) : ℂ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedLocalMean q a h / (a : ℂ)

/-- **Exact Dirichlet-kernel form of the dilated model.**  Atom `a` contributes the
factor `sin (π (n/a) a β)` and the phase `phase ((n/a) a β / 2)`; because
`n = a * (n/a) + n % a`, these depend on `a` through `n % a`, so the atoms are only
*approximately* coherent, with discrepancy `(n % a) β ≤ a β`.  The `a`-dependence in
the denominator is confined to `cot (π a β)`. -/
theorem dilatedPrimeModel_eq_coherent (n q h : ℕ) (β : ℝ)
    (hsin : ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      Real.sin (Real.pi * (a : ℝ) * β) ≠ 0) :
    dilatedPrimeModel n q h β =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedLocalMean q a h *
          (phase (((n / a : ℕ) : ℝ) * (a : ℝ) * β / 2) *
              ((Real.sin (Real.pi * ((n / a : ℕ) : ℝ) * (a : ℝ) * β) : ℂ) *
                (Real.cot (Real.pi * (a : ℝ) * β) : ℂ) +
               (Real.cos (Real.pi * ((n / a : ℕ) : ℝ) * (a : ℝ) * β) : ℂ)) -
           phase ((cutoffU n : ℝ) * (a : ℝ) * β / 2) *
              ((Real.sin (Real.pi * (cutoffU n : ℝ) * (a : ℝ) * β) : ℂ) *
                (Real.cot (Real.pi * (a : ℝ) * β) : ℂ) +
               (Real.cos (Real.pi * (cutoffU n : ℝ) * (a : ℝ) * β) : ℂ))) := by
  unfold dilatedPrimeModel
  apply Finset.sum_congr rfl
  intro a ha
  rw [kernel_dilated_closed_form (n / a) a β (hsin a ha),
    kernel_dilated_closed_form (cutoffU n) a β (hsin a ha)]
  ring

/-- The cotangent sum splits into the coherent density term `θ_q / (π β)` and an
explicit error which is `O(β)` on the skirt. -/
theorem dilatedModelCotangentSum_eq_localDensity_add_error (n q h : ℕ) (β : ℝ) :
    dilatedModelCotangentSum n q h β =
      dilatedModelLocalDensitySum n q h / ((Real.pi * β : ℝ) : ℂ) +
        ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          (lowMoebiusWeight (cutoffU n) a : ℂ) * dilatedLocalMean q a h *
            ((Real.cot (Real.pi * (a : ℝ) * β) : ℂ) -
              1 / ((a : ℂ) * ((Real.pi * β : ℝ) : ℂ))) := by
  unfold dilatedModelCotangentSum dilatedModelLocalDensitySum
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  simp only [div_eq_mul_inv]
  ring

/-! ### Milestone 178: exact convolution identities for the Möbius transfer

The M177 correction reduces the `θ` question to three targets:

```text
(T1)  |∑_{d≤x} μ(d)/d|        =  o(1/log x)
(T2)  ∑_{d≤x} μ(d) log d / d  =  −1 + o(1)
(T3)  the harmonic-floor error from H_x = log x + γ + ε_x  =  o(1)
```

Any transfer from a `ψ`-estimate to (T1)/(T2) has to pass through the exact convolution
identities proved here.  This milestone proves those identities and records (T1)/(T2)
as definitions.  **It proves no asymptotic estimate**, and it does not close the
M172/M175 inputs.

The immediate next lemma is `|(x:ℝ)/(d:ℝ) − ↑(x/d)| ≤ 1`, which turns
`mul_moebiusHarmonicSum_eq` into the classical elementary bound `|m(x)| ≤ 1 + 1/x`.  That
`O(1)` bound is exactly the barrier noted in the M177 review: neither Möbius inversion
of `1` nor partial summation reaches `o(1/log x)` without an additional argument. -/

/-- The Möbius harmonic sum `m(x) = ∑_{d≤x} μ(d)/d`. -/
def moebiusHarmonicSum (x : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)

/-- The weighted sum `L(x) = ∑_{d≤x} μ(d) log d / d`. -/
def moebiusLogHarmonicSum (x : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ)

/-- **Möbius inversion of the constant `1`**: `∑_{d≤x} μ(d)·⌊x/d⌋ = 1` for `x ≥ 1`. -/
theorem sum_moebius_mul_floor (x : ℕ) (hx : 1 ≤ x) :
    ∑ d ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius d : ℝ) * ((x / d : ℕ) : ℝ) = 1 := by
  have hfloor : ∀ d : ℕ, (ArithmeticFunction.moebius d : ℝ) * ((x / d : ℕ) : ℝ) =
      ∑ _k ∈ Finset.Icc 1 (x / d), (ArithmeticFunction.moebius d : ℝ) := by
    intro d
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
  calc ∑ d ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius d : ℝ) * ((x / d : ℕ) : ℝ)
      = ∑ d ∈ Finset.Icc 1 x, ∑ _k ∈ Finset.Icc 1 (x / d),
          (ArithmeticFunction.moebius d : ℝ) := by
        apply Finset.sum_congr rfl
        intro d _
        exact hfloor d
    _ = ∑ m ∈ Finset.Icc 1 x, ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) :=
        (DyadicMixedB4Arithmetic.finite_divisor_hyperbola x
          (fun d _k => (ArithmeticFunction.moebius d : ℝ))).symm
    _ = ∑ m ∈ Finset.Icc 1 x, (if m = 1 then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro m _
        exact sum_moebius_divisors_real m
    _ = 1 := by
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_Icc, hx]

/-- **The `Λ = μ * log` convolution**:
`∑_{n≤x} Λ(n) = ∑_{d≤x} μ(d)·∑_{k≤x/d} log k`.  This is the identity through which any
`ψ`-estimate reaches `m(x)` and `L(x)`. -/
theorem sum_vonMangoldt_eq_sum_moebius_mul_log (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℝ) =
      ∑ d ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius d : ℝ) *
        ∑ k ∈ Finset.Icc 1 (x / d), Real.log (k : ℝ) := by
  have hconv : ∀ n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) =
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
    intro n
    have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
      ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
    rw [ArithmeticFunction.mul_apply] at h
    simp only [ArithmeticFunction.log_apply, ArithmeticFunction.intCoe_apply] at h
    have h' : ∑ x ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℝ) * Real.log (x.2 : ℝ) =
        ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) :=
      Nat.sum_divisorsAntidiagonal
        (fun a b => (ArithmeticFunction.moebius a : ℝ) * Real.log (b : ℝ))
    rw [h'] at h
    exact h.symm
  calc ∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℝ)
      = ∑ n ∈ Finset.Icc 1 x, ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro n _
        exact hconv n
    _ = ∑ d ∈ Finset.Icc 1 x, ∑ k ∈ Finset.Icc 1 (x / d),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (k : ℝ) :=
        DyadicMixedB4Arithmetic.finite_divisor_hyperbola x
          (fun d k => (ArithmeticFunction.moebius d : ℝ) * Real.log (k : ℝ))
    _ = ∑ d ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius d : ℝ) *
          ∑ k ∈ Finset.Icc 1 (x / d), Real.log (k : ℝ) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.mul_sum]

/-- **Floor-fraction form**: `x · m(x) = 1 + ∑_{d≤x} μ(d)·{x/d}`. -/
theorem mul_moebiusHarmonicSum_eq (x : ℕ) (hx : 1 ≤ x) :
    (x : ℝ) * moebiusHarmonicSum x =
      1 + ∑ d ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius d : ℝ) *
        ((x : ℝ) / (d : ℝ) - ((x / d : ℕ) : ℝ)) := by
  unfold moebiusHarmonicSum
  rw [Finset.mul_sum]
  have hsplit :
      (∑ d ∈ Finset.Icc 1 x, (x : ℝ) * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))) =
        (∑ d ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius d : ℝ) * ((x / d : ℕ) : ℝ)) +
        (∑ d ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius d : ℝ) *
          ((x : ℝ) / (d : ℝ) - ((x / d : ℕ) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : (d : ℝ) ≠ 0 := by
      have hd1 : 0 < d := by simp only [Finset.mem_Icc] at hd; omega
      exact_mod_cast hd1.ne'
    field_simp
    ring
  rw [hsplit, sum_moebius_mul_floor x hx]

/-- **Target (T1)**: the reciprocal-Möbius sum is `o(1/log x)`.  Not proved here. -/
def MoebiusHarmonicSumSmall : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
    |moebiusHarmonicSum x| ≤ ε / Real.log (x : ℝ)

/-- **Target (T2)**: the weighted sum tends to `-1`.  Not proved here. -/
def MoebiusLogHarmonicSumLimit : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
    |moebiusLogHarmonicSum x + 1| ≤ ε

/-! ### Milestone 179: closing `hlong` by a weighted Cauchy–Schwarz

M120 recorded the per-atom estimate

```text
a · dilatedLongAtomArcEnergy n R a  ≤  R² · (n/a) / log(n/a)^B        (arbitrary B)
```

and concluded that the joint long-error skirt energy could not be closed, because an
**unweighted** Cauchy–Schwarz pays the full atom count `∑_a c_U(a)² ≈ n^{1/4}`.

That obstruction is an artifact of the weight.  With `w_a = a` the two Cauchy–Schwarz
factors both become `∑_a |c_U(a)| / a`, which is already bounded by `H(B₁)²`
(`sum_band_card_divisors_div_le_harmonic_sq`, M71), and the M120 statement is *already*
in the form `a · E_a ≤ …` that this weight consumes.  The resulting scale is
`4^B · n / log^{B−6} n = o(n)` for `B ≥ 8`.

Stage 1 (this block) proves the generic weighted inequality and the atom decomposition.
The assembly and the scalar estimate are the next step. -/

/-- **Weighted Cauchy–Schwarz** in the form needed here:
`(∑ ‖c‖‖e‖)² ≤ (∑ ‖c‖/w) · (∑ w‖c‖‖e‖²)`.  No square roots are involved: this is
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` with `r = ‖c‖‖e‖`, `f = ‖c‖/w`,
`g = w‖c‖‖e‖²`. -/
theorem sq_sum_norm_mul_le {ι : Type*} (s : Finset ι) (c e : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, ‖c i‖ * ‖e i‖) ^ 2 ≤
      (∑ i ∈ s, ‖c i‖ / w i) * (∑ i ∈ s, w i * ‖c i‖ * ‖e i‖ ^ 2) := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => ‖c i‖ * ‖e i‖)
    (f := fun i => ‖c i‖ / w i)
    (g := fun i => w i * ‖c i‖ * ‖e i‖ ^ 2)
    (fun i hi => div_nonneg (norm_nonneg _) (hw i hi).le)
    (fun i hi => mul_nonneg (mul_nonneg (hw i hi).le (norm_nonneg _)) (sq_nonneg _))
    (fun i hi => by
      have hwi : w i ≠ 0 := (hw i hi).ne'
      have h1 : (‖c i‖ * ‖e i‖) ^ 2 = ‖c i‖ ^ 2 * ‖e i‖ ^ 2 := by ring
      have h2 : ‖c i‖ / w i * (w i * ‖c i‖ * ‖e i‖ ^ 2) = ‖c i‖ ^ 2 * ‖e i‖ ^ 2 := by
        field_simp
      rw [h1]
      exact le_of_eq h2.symm)

/-- The long prime part minus its model is the weighted sum of the long atom errors. -/
theorem dilatedLongPrimePart_sub_model_eq_sum_atom (n q h : ℕ) (β : ℝ) :
    dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) - dilatedLongPrimeModel n q h β =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) *
          (primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
            dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β)) := by
  unfold dilatedLongPrimePart dilatedLongPrimeModel
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Continuity of one long atom error on the archimedean offset. -/
theorem continuous_dilatedLongAtomError (n q h a : ℕ) : Continuous (fun β : ℝ =>
    ‖primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
      dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β)‖ ^ 2) := by
  unfold primeSum dilatedLocalMean GoldbachMajorArc.unitMean GoldbachMajorArc.kernel
    GoldbachMajorArc.phase phase
  fun_prop

/-- **Pointwise weighted bound** for the long part: the squared norm of the joint
long error is controlled by the weighted sum of the per-atom squared errors, with
weight `a` on the atom index. -/
theorem norm_dilatedLongPrimePart_sub_model_sq_le (n q h : ℕ) (β : ℝ) :
    ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) - dilatedLongPrimeModel n q h β‖ ^ 2 ≤
      (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ / (a : ℝ)) *
      (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (a : ℝ) * ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ *
          ‖primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
            dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β)‖ ^ 2) := by
  rw [dilatedLongPrimePart_sub_model_eq_sum_atom n q h β]
  set S := Finset.Icc (cutoffU n + 1) (lowCut n)
  set c : ℕ → ℂ := fun a => (lowMoebiusWeight (cutoffU n) a : ℂ)
  set e : ℕ → ℂ := fun a =>
    primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
      dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β)
  have h1 : ‖∑ a ∈ S, c a * e a‖ ≤ ∑ a ∈ S, ‖c a‖ * ‖e a‖ := by
    calc ‖∑ a ∈ S, c a * e a‖ ≤ ∑ a ∈ S, ‖c a * e a‖ := norm_sum_le _ _
      _ = ∑ a ∈ S, ‖c a‖ * ‖e a‖ := by
          apply Finset.sum_congr rfl
          intro a _
          rw [norm_mul]
  have h2 : ‖∑ a ∈ S, c a * e a‖ ^ 2 ≤ (∑ a ∈ S, ‖c a‖ * ‖e a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine h2.trans ?_
  have hw : ∀ a ∈ S, 0 < (a : ℝ) := by
    intro a ha
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
    have ha2 : 0 < a := by omega
    exact_mod_cast ha2
  exact sq_sum_norm_mul_le S c e (fun a => (a : ℝ)) hw

/-- **The weighted assembly.**  The joint long-error skirt energy is bounded by the
weighted sum of the per-atom *full-arc* energies, with weight `a` on the atom index.
This is the step that defeats the M120 atom-count obstruction. -/
theorem dilatedLongErrorSkirtEnergy_le_weighted (n R H₀ : ℕ) :
    dilatedLongErrorSkirtEnergy n R H₀ ≤
      (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ / (a : ℝ)) *
      (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (a : ℝ) * ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ *
          dilatedLongAtomArcEnergy n R a) := by
  classical
  set S := Finset.Icc (cutoffU n + 1) (lowCut n)
  set c : ℕ → ℂ := fun a => (lowMoebiusWeight (cutoffU n) a : ℂ)
  set K : ℝ := ∑ a ∈ S, ‖c a‖ / (a : ℝ)
  set E : ℕ → ℕ → ℕ → ℝ → ℝ := fun q h a β =>
    ‖primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
      dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β)‖ ^ 2
  set ρ : ℕ → ℝ := fun q => (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))
  set T := (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ R)
  have hK : 0 ≤ K := Finset.sum_nonneg (fun a _ => div_nonneg (norm_nonneg _) (by positivity))
  -- continuity of the per-atom error and of the majorant
  have hEcont : ∀ q h a : ℕ, Continuous (E q h a) :=
    fun q h a => continuous_dilatedLongAtomError n q h a
  have hmaj : ∀ q h : ℕ, Continuous (fun β : ℝ => K * ∑ a ∈ S, (a : ℝ) * ‖c a‖ * E q h a β) := by
    intro q h
    dsimp only [E]
    unfold primeSum dilatedLocalMean GoldbachMajorArc.unitMean GoldbachMajorArc.kernel
      GoldbachMajorArc.phase phase
    fun_prop
  -- the majorant integrates termwise
  have hrw : ∀ q h : ℕ, ∀ u v : ℝ,
      (∫ β in u..v, K * ∑ a ∈ S, (a : ℝ) * ‖c a‖ * E q h a β) =
        K * ∑ a ∈ S, (a : ℝ) * ‖c a‖ * ∫ β in u..v, E q h a β := by
    intro q h u v
    have hint : ∀ a ∈ S, IntervalIntegrable
        (fun β : ℝ => (a : ℝ) * ‖c a‖ * E q h a β) volume u v := by
      intro a _
      exact ((hEcont q h a).const_mul ((a : ℝ) * ‖c a‖)).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [intervalIntegral.integral_const_mul]
  -- one cell
  have hcell : ∀ q h : ℕ,
      (∫ β in (-ρ q)..(-innerArcRadius n q H₀),
          ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
            dilatedLongPrimeModel n q h β‖ ^ 2) +
        (∫ β in innerArcRadius n q H₀..ρ q,
          ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
            dilatedLongPrimeModel n q h β‖ ^ 2) ≤
      K * ∑ a ∈ S, (a : ℝ) * ‖c a‖ *
        ((∫ β in (-ρ q)..(-innerArcRadius n q H₀), E q h a β) +
          (∫ β in innerArcRadius n q H₀..ρ q, E q h a β)) := by
    intro q h
    have hpt := norm_dilatedLongPrimePart_sub_model_sq_le n q h
    have hρ0 : 0 ≤ innerArcRadius n q H₀ := (innerArcRadius_nonneg_le n q H₀).1
    have hρ1 : innerArcRadius n q H₀ ≤ ρ q := (innerArcRadius_nonneg_le n q H₀).2
    have hF1 : IntervalIntegrable (fun β : ℝ =>
        ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
          dilatedLongPrimeModel n q h β‖ ^ 2)
        volume (-ρ q) (-innerArcRadius n q H₀) :=
      (continuous_dilated_long_error_energy n q h).intervalIntegrable _ _
    have hG1 : IntervalIntegrable (fun β : ℝ =>
        K * ∑ a ∈ S, (a : ℝ) * ‖c a‖ * E q h a β)
        volume (-ρ q) (-innerArcRadius n q H₀) :=
      (hmaj q h).intervalIntegrable _ _
    have hF2 : IntervalIntegrable (fun β : ℝ =>
        ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
          dilatedLongPrimeModel n q h β‖ ^ 2)
        volume (innerArcRadius n q H₀) (ρ q) :=
      (continuous_dilated_long_error_energy n q h).intervalIntegrable _ _
    have hG2 : IntervalIntegrable (fun β : ℝ =>
        K * ∑ a ∈ S, (a : ℝ) * ‖c a‖ * E q h a β)
        volume (innerArcRadius n q H₀) (ρ q) :=
      (hmaj q h).intervalIntegrable _ _
    have h1 := intervalIntegral.integral_mono_on (by linarith : -ρ q ≤ -innerArcRadius n q H₀)
      hF1 hG1 (fun β _ => hpt β)
    have h2 := intervalIntegral.integral_mono_on hρ1 hF2 hG2 (fun β _ => hpt β)
    rw [hrw q h (-ρ q) (-innerArcRadius n q H₀)] at h1
    rw [hrw q h (innerArcRadius n q H₀) (ρ q)] at h2
    calc _ ≤ K * (∑ a ∈ S, (a : ℝ) * ‖c a‖ *
            ∫ β in (-ρ q)..(-innerArcRadius n q H₀), E q h a β) +
          K * (∑ a ∈ S, (a : ℝ) * ‖c a‖ *
            ∫ β in innerArcRadius n q H₀..ρ q, E q h a β) := add_le_add h1 h2
      _ = K * ((∑ a ∈ S, (a : ℝ) * ‖c a‖ *
            ∫ β in (-ρ q)..(-innerArcRadius n q H₀), E q h a β) +
          (∑ a ∈ S, (a : ℝ) * ‖c a‖ *
            ∫ β in innerArcRadius n q H₀..ρ q, E q h a β)) := by ring
      _ = K * ∑ a ∈ S, (a : ℝ) * ‖c a‖ *
            ((∫ β in (-ρ q)..(-innerArcRadius n q H₀), E q h a β) +
              (∫ β in innerArcRadius n q H₀..ρ q, E q h a β)) := by
          rw [← Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          ring
  -- the skirt of one atom is bounded by its full arc
  have hskirt : ∀ q h a : ℕ,
      (∫ β in (-ρ q)..(-innerArcRadius n q H₀), E q h a β) +
        (∫ β in innerArcRadius n q H₀..ρ q, E q h a β) ≤
      ∫ β in (-ρ q)..ρ q, E q h a β :=
    fun q h a => interval_skirt_energy_le_full (E q h a) (hEcont q h a)
      (fun _ => sq_nonneg _) (ρ q) (innerArcRadius n q H₀)
      (innerArcRadius_nonneg_le n q H₀).1
  unfold dilatedLongErrorSkirtEnergy dilatedLongAtomArcEnergy
  calc ∑ q ∈ T, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
          ((∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..(-innerArcRadius n q H₀),
              ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
                dilatedLongPrimeModel n q h β‖ ^ 2) +
            (∫ β in innerArcRadius n q H₀..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
              ‖dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) -
                dilatedLongPrimeModel n q h β‖ ^ 2))
      ≤ ∑ q ∈ T, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
          K * ∑ a ∈ S, (a : ℝ) * ‖c a‖ *
            ((∫ β in (-ρ q)..(-innerArcRadius n q H₀), E q h a β) +
              (∫ β in innerArcRadius n q H₀..ρ q, E q h a β)) := by
        apply Finset.sum_le_sum
        intro q _
        apply Finset.sum_le_sum
        intro h _
        exact hcell q h
    _ = K * ∑ q ∈ T, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
          ∑ a ∈ S, (a : ℝ) * ‖c a‖ *
            ((∫ β in (-ρ q)..(-innerArcRadius n q H₀), E q h a β) +
              (∫ β in innerArcRadius n q H₀..ρ q, E q h a β)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.mul_sum]
    _ ≤ K * ∑ q ∈ T, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
          ∑ a ∈ S, (a : ℝ) * ‖c a‖ * ∫ β in (-ρ q)..ρ q, E q h a β := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply Finset.sum_le_sum
        intro q _
        apply Finset.sum_le_sum
        intro h _
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (hskirt q h a)
          (mul_nonneg (by positivity) (norm_nonneg _))
    _ ≤ K * ∑ a ∈ S, (a : ℝ) * ‖c a‖ *
          (∑ q ∈ Finset.Icc 1 R, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
            ∫ β in (-ρ q)..ρ q, E q h a β) := by
        have hsub : ∑ q ∈ T, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
              ∑ a ∈ S, (a : ℝ) * ‖c a‖ * ∫ β in (-ρ q)..ρ q, E q h a β ≤
            ∑ q ∈ Finset.Icc 1 R, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
              ∑ a ∈ S, (a : ℝ) * ‖c a‖ * ∫ β in (-ρ q)..ρ q, E q h a β := by
          set g : ℕ → ℝ := fun q =>
            ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
              ∑ a ∈ S, (a : ℝ) * ‖c a‖ * ∫ β in (-ρ q)..ρ q, E q h a β
          have hTsub : T ⊆ Finset.Icc 1 R := by
            intro q hq
            simp only [T, Finset.mem_filter, Finset.mem_Icc] at hq
            exact Finset.mem_Icc.mpr ⟨hq.1.1, hq.2⟩
          have hg : ∀ q : ℕ, 0 ≤ g q := by
            intro q
            apply Finset.sum_nonneg
            intro h _
            apply Finset.sum_nonneg
            intro a _
            apply mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
            have hρpos : 0 ≤ ρ q := by positivity
            have hle : -ρ q ≤ ρ q := by linarith
            have hz : (∫ _β in (-ρ q)..ρ q, (0 : ℝ)) = 0 := intervalIntegral.integral_zero
            have h0int : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume (-ρ q) (ρ q) :=
              continuous_const.intervalIntegrable _ _
            have hEint : IntervalIntegrable (E q h a) volume (-ρ q) (ρ q) :=
              (hEcont q h a).intervalIntegrable _ _
            rw [← hz]
            exact intervalIntegral.integral_mono hle h0int hEint
              (fun β => by dsimp only [E]; exact sq_nonneg _)
          calc ∑ q ∈ T, g q
              ≤ ∑ q ∈ T, g q + ∑ q ∈ Finset.Icc 1 R \ T, g q :=
                le_add_of_nonneg_right (Finset.sum_nonneg (fun q _ => hg q))
            _ = ∑ q ∈ Finset.Icc 1 R, g q := by
                rw [add_comm, Finset.sum_sdiff hTsub]
        have hswap : ∑ q ∈ Finset.Icc 1 R, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
              ∑ a ∈ S, (a : ℝ) * ‖c a‖ * ∫ β in (-ρ q)..ρ q, E q h a β =
            ∑ a ∈ S, (a : ℝ) * ‖c a‖ *
              ∑ q ∈ Finset.Icc 1 R, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
                ∫ β in (-ρ q)..ρ q, E q h a β := by
          calc ∑ q ∈ Finset.Icc 1 R, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
                ∑ a ∈ S, (a : ℝ) * ‖c a‖ * ∫ β in (-ρ q)..ρ q, E q h a β
              = ∑ q ∈ Finset.Icc 1 R, ∑ a ∈ S,
                  ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
                    (a : ℝ) * ‖c a‖ * ∫ β in (-ρ q)..ρ q, E q h a β := by
                apply Finset.sum_congr rfl
                intro q _
                exact Finset.sum_comm
            _ = ∑ a ∈ S, ∑ q ∈ Finset.Icc 1 R,
                  ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
                    (a : ℝ) * ‖c a‖ * ∫ β in (-ρ q)..ρ q, E q h a β := Finset.sum_comm
            _ = ∑ a ∈ S, (a : ℝ) * ‖c a‖ *
                  ∑ q ∈ Finset.Icc 1 R, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
                    ∫ β in (-ρ q)..ρ q, E q h a β := by
                apply Finset.sum_congr rfl
                intro a _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro q _
                rw [Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hsub hK).trans (le_of_eq (by rw [hswap]))
    _ = K * ∑ a ∈ S, (a : ℝ) * ‖c a‖ * dilatedLongAtomArcEnergy n R a := by
        rfl

/-! ### Milestone 180: the scalar estimate, closing `hlong`

M179 removed the M120 atom-count obstruction, leaving the scalar estimate.  This block
proves it, so that `hlong` becomes a theorem:

```text
dilatedLongErrorSkirtEnergy n R R
  ≤ (∑_a |c_U(a)|/a) · R² · ∑_a |c_U(a)| (n/a) / log^B(n/a)
  ≤ (∑_a |c_U(a)|/a)² · R² · n · (4 / log n)^B
  ≲ 64 · 4^B · n / log^{B−6} n  =  o(n)   for B = 8 .
``` -/

/-- The band reciprocal-weight sum is at most the square of the harmonic sum. -/
theorem sum_band_norm_lowMoebiusWeight_div_le (n : ℕ) :
    (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ / (a : ℝ)) ≤
    (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2 := by
  calc _ ≤ ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (a.divisors.card : ℝ) / (a : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_lowMoebiusWeight_le (cutoffU n) a
    _ ≤ _ := sum_band_card_divisors_div_le_harmonic_sq n

/-- The band reciprocal-weight sum is at most `(2 log n)²` for `n ≥ 3`. -/
theorem sum_band_norm_lowMoebiusWeight_div_le_two_log_sq (n : ℕ) (hn : 3 ≤ n) :
    (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ / (a : ℝ)) ≤ (2 * Real.log n) ^ 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hBn : lowCut n ≤ n := by
    unfold lowCut
    exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hnR (by norm_num))
  have hBpos : 0 < lowCut n := by
    unfold lowCut
    exact Nat.floor_pos.mpr (Real.one_le_rpow hnR (by norm_num))
  have hB0R : (0 : ℝ) < (lowCut n : ℝ) := by exact_mod_cast hBpos
  have hharm : (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ≤ 1 + Real.log n := by
    have h1 : (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) = (harmonic (lowCut n) : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [h1]
    calc (harmonic (lowCut n) : ℝ) ≤ 1 + Real.log (lowCut n) := harmonic_le_one_add_log _
      _ ≤ 1 + Real.log n := by
          have hlog : Real.log (lowCut n : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log hB0R (by exact_mod_cast hBn)
          linarith
  have hlog1 : 1 ≤ Real.log n := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have hle := Real.log_le_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at hle
    have hmono : Real.log 3 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith
  calc _ ≤ (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2 :=
        sum_band_norm_lowMoebiusWeight_div_le n
    _ ≤ (1 + Real.log n) ^ 2 := by
        have hnn : 0 ≤ ∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹ :=
          Finset.sum_nonneg (fun a _ => by positivity)
        exact pow_le_pow_left₀ hnn hharm 2
    _ ≤ (2 * Real.log n) ^ 2 := by
        have h12 : 1 + Real.log n ≤ 2 * Real.log n := by linarith
        exact pow_le_pow_left₀ (by positivity) h12 2

/-- **The M120 substitution.**  For every fixed `B`, eventually in `n` the joint
long-error skirt energy is bounded by the weighted sum with an explicit
`(4 / log n)^B` factor. -/
theorem dilatedLongErrorSkirtEnergy_le_scalar (B : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedLongErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ / (a : ℝ)) ^ 2 *
        (longModulusCutoff n : ℝ) ^ 2 * (n : ℝ) * (4 / Real.log n) ^ B := by
  filter_upwards [dilatedLongAtomArcEnergy_small_pow B, Filter.eventually_ge_atTop 16]
    with n hM hn
  set S := Finset.Icc (cutoffU n + 1) (lowCut n)
  set c : ℕ → ℂ := fun a => (lowMoebiusWeight (cutoffU n) a : ℂ)
  set R : ℕ := longModulusCutoff n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hBn : lowCut n ≤ n := by
    unfold lowCut
    exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hnR (by norm_num))
  have hlogpos : 0 < Real.log n := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have hle := Real.log_le_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at hle
    have hmono : Real.log 3 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n))
    linarith
  -- the per-atom log lower bound
  have hLN : ∀ a ∈ S, (1 / 4 : ℝ) * Real.log n ≤ Real.log ((n / a : ℕ) : ℝ) := by
    intro a ha
    obtain ⟨_, haB⟩ := Finset.mem_Icc.mp ha
    have ha0 : 0 < a := by
      have : cutoffU n + 1 ≤ a := (Finset.mem_Icc.mp ha).1
      omega
    have hdiv : n / lowCut n ≤ n / a := Nat.div_le_div_left haB ha0
    have hmono : Real.log ((n / lowCut n : ℕ) : ℝ) ≤ Real.log ((n / a : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (Nat.div_pos hBn (by omega))) (by exact_mod_cast hdiv)
    exact (log_n_div_lowCut_ge_quarter n (by omega)).trans hmono
  -- the pointwise factor bound
  have hfac : ∀ a ∈ S,
      ((n / a : ℕ) : ℝ) / (Real.log ((n / a : ℕ) : ℝ)) ^ B ≤
        ((n : ℝ) / (a : ℝ)) * (4 / Real.log n) ^ B := by
    intro a ha
    have ha0 : 0 < a := by
      have : cutoffU n + 1 ≤ a := (Finset.mem_Icc.mp ha).1
      omega
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
    have hNa : ((n / a : ℕ) : ℝ) ≤ (n : ℝ) / (a : ℝ) := by
      have h : a * (n / a) ≤ n := Nat.mul_div_le n a
      have hR : (a : ℝ) * ((n / a : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      rwa [le_div_iff₀ haR, mul_comm]
    have hlogge : (1 / 4 : ℝ) * Real.log n ≤ Real.log ((n / a : ℕ) : ℝ) := hLN a ha
    have hlogNa : 0 < Real.log ((n / a : ℕ) : ℝ) := by linarith
    have hpow : ((1 / 4 : ℝ) * Real.log n) ^ B ≤ (Real.log ((n / a : ℕ) : ℝ)) ^ B :=
      pow_le_pow_left₀ (by positivity) hlogge B
    have hinv : 1 / (Real.log ((n / a : ℕ) : ℝ)) ^ B ≤ (4 / Real.log n) ^ B := by
      have hpos : 0 < ((1 / 4 : ℝ) * Real.log n) ^ B :=
        pow_pos (mul_pos (by norm_num) hlogpos) B
      calc 1 / (Real.log ((n / a : ℕ) : ℝ)) ^ B
          ≤ 1 / ((1 / 4 : ℝ) * Real.log n) ^ B :=
            one_div_le_one_div_of_le hpos hpow
        _ = (4 / Real.log n) ^ B := by
            have hne : Real.log n ≠ 0 := hlogpos.ne'
            have hinv1 : 1 / ((1 / 4 : ℝ) * Real.log n) = 4 / Real.log n := by
              field_simp
              all_goals ring
            rw [← one_div_pow, hinv1]
    calc ((n / a : ℕ) : ℝ) / (Real.log ((n / a : ℕ) : ℝ)) ^ B
        = ((n / a : ℕ) : ℝ) * (1 / (Real.log ((n / a : ℕ) : ℝ)) ^ B) := by ring
      _ ≤ ((n : ℝ) / (a : ℝ)) * (1 / (Real.log ((n / a : ℕ) : ℝ)) ^ B) :=
          mul_le_mul_of_nonneg_right hNa (by positivity)
      _ ≤ ((n : ℝ) / (a : ℝ)) * (4 / Real.log n) ^ B :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
  -- the weighted atom sum
  have hsum : ∑ a ∈ S, (a : ℝ) * ‖c a‖ * dilatedLongAtomArcEnergy n R a ≤
      (R : ℝ) ^ 2 * (4 / Real.log n) ^ B * (n : ℝ) * ∑ a ∈ S, ‖c a‖ / (a : ℝ) := by
    calc ∑ a ∈ S, (a : ℝ) * ‖c a‖ * dilatedLongAtomArcEnergy n R a
        = ∑ a ∈ S, ‖c a‖ * ((a : ℝ) * dilatedLongAtomArcEnergy n R a) := by
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ ≤ ∑ a ∈ S, ‖c a‖ * ((R : ℝ) ^ 2 * (((n / a : ℕ) : ℝ) /
            (Real.log ((n / a : ℕ) : ℝ)) ^ B)) := by
          apply Finset.sum_le_sum
          intro a ha
          exact mul_le_mul_of_nonneg_left (hM a ha) (norm_nonneg _)
      _ = (R : ℝ) ^ 2 * ∑ a ∈ S, ‖c a‖ * (((n / a : ℕ) : ℝ) /
            (Real.log ((n / a : ℕ) : ℝ)) ^ B) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ ≤ (R : ℝ) ^ 2 * ∑ a ∈ S, ‖c a‖ * (((n : ℝ) / (a : ℝ)) * (4 / Real.log n) ^ B) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro a ha
          exact mul_le_mul_of_nonneg_left (hfac a ha) (norm_nonneg _)
      _ = (R : ℝ) ^ 2 * (4 / Real.log n) ^ B * (n : ℝ) * ∑ a ∈ S, ‖c a‖ / (a : ℝ) := by
          have : ∑ a ∈ S, ‖c a‖ * (((n : ℝ) / (a : ℝ)) * (4 / Real.log n) ^ B) =
              (4 / Real.log n) ^ B * (n : ℝ) * ∑ a ∈ S, ‖c a‖ / (a : ℝ) := by
            calc ∑ a ∈ S, ‖c a‖ * (((n : ℝ) / (a : ℝ)) * (4 / Real.log n) ^ B)
                = ∑ a ∈ S, ((4 / Real.log n) ^ B * (n : ℝ)) * (‖c a‖ / (a : ℝ)) := by
                  apply Finset.sum_congr rfl
                  intro a _
                  have ha0 : (a : ℝ) ≠ 0 := by
                    have : 0 < a := by
                      have : cutoffU n + 1 ≤ a := (Finset.mem_Icc.mp ‹a ∈ S›).1
                      omega
                    exact_mod_cast this.ne'
                  field_simp
              _ = (4 / Real.log n) ^ B * (n : ℝ) * ∑ a ∈ S, ‖c a‖ / (a : ℝ) := by
                  rw [← Finset.mul_sum]
          rw [this]
          ring
  -- assemble
  have hW := dilatedLongErrorSkirtEnergy_le_weighted n R R
  calc dilatedLongErrorSkirtEnergy n R R
      ≤ (∑ a ∈ S, ‖c a‖ / (a : ℝ)) * ∑ a ∈ S, (a : ℝ) * ‖c a‖ * dilatedLongAtomArcEnergy n R a := hW
    _ ≤ (∑ a ∈ S, ‖c a‖ / (a : ℝ)) *
          ((R : ℝ) ^ 2 * (4 / Real.log n) ^ B * (n : ℝ) * ∑ a ∈ S, ‖c a‖ / (a : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum
          (Finset.sum_nonneg (fun a _ => div_nonneg (norm_nonneg _) (by positivity)))
    _ = (∑ a ∈ S, ‖c a‖ / (a : ℝ)) ^ 2 * (R : ℝ) ^ 2 * (n : ℝ) * (4 / Real.log n) ^ B := by
        ring

/-- **`hlong` as a theorem.**  The joint long-error skirt energy is `o(n)`:
`∀ δ > 0, ∀ᶠ n, dilatedLongErrorSkirtEnergy n R R ≤ δ · n` at
`R = longModulusCutoff n`.  This discharges the `hlong` hypothesis of
`evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy`. -/
theorem dilatedLongErrorSkirtEnergy_small :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      dilatedLongErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        δ * (n : ℝ) := by
  intro δ hδ
  have hlog : ∀ᶠ n : ℕ in Filter.atTop,
      Real.sqrt (64 * (4 : ℝ) ^ 8 / δ) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [dilatedLongErrorSkirtEnergy_le_scalar 8, hlog,
    Filter.eventually_ge_atTop 3] with n hS hL hn3
  set R : ℕ := longModulusCutoff n
  set K : ℝ := ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ / (a : ℝ)
  have hBn : lowCut n ≤ n := by
    unfold lowCut
    exact Nat.floor_le_of_le
      (Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hR : (R : ℝ) ≤ 2 * Real.log n := by
    have hBpos : 0 < lowCut n := by
      unfold lowCut
      exact Nat.floor_pos.mpr
        (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
    have h1 : 1 ≤ n / lowCut n := by
      have := Nat.div_pos hBn hBpos
      omega
    exact longModulusCutoff_le_two_log n h1
  have hK : K ≤ (2 * Real.log n) ^ 2 := sum_band_norm_lowMoebiusWeight_div_le_two_log_sq n hn3
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun a _ => div_nonneg (norm_nonneg _) (by positivity))
  have hLpos : 0 < Real.log n := by
    have : 0 < Real.sqrt (64 * (4 : ℝ) ^ 8 / δ) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hE : dilatedLongErrorSkirtEnergy n R R ≤
      ((2 * Real.log n) ^ 2) ^ 2 * (2 * Real.log n) ^ 2 * (n : ℝ) *
        (4 / Real.log n) ^ 8 := by
    have h1 : K ^ 2 ≤ ((2 * Real.log n) ^ 2) ^ 2 := pow_le_pow_left₀ hK0 hK 2
    have h2 : (R : ℝ) ^ 2 ≤ (2 * Real.log n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hR 2
    calc dilatedLongErrorSkirtEnergy n R R
        ≤ K ^ 2 * (R : ℝ) ^ 2 * (n : ℝ) * (4 / Real.log n) ^ 8 := hS
      _ ≤ ((2 * Real.log n) ^ 2) ^ 2 * (R : ℝ) ^ 2 * (n : ℝ) *
            (4 / Real.log n) ^ 8 := by gcongr
      _ ≤ ((2 * Real.log n) ^ 2) ^ 2 * (2 * Real.log n) ^ 2 * (n : ℝ) *
            (4 / Real.log n) ^ 8 := by gcongr
  have hbound : ((2 * Real.log n) ^ 2) ^ 2 * (2 * Real.log n) ^ 2 *
      (4 / Real.log n) ^ 8 ≤ δ := by
    have hL2 : 64 * (4 : ℝ) ^ 8 / δ ≤ (Real.log n) ^ 2 := by
      have hsq : (Real.sqrt (64 * (4 : ℝ) ^ 8 / δ)) ^ 2 ≤ (Real.log n) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hL 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hrew : ((2 * Real.log n) ^ 2) ^ 2 * (2 * Real.log n) ^ 2 *
        (4 / Real.log n) ^ 8 = 64 * (4 : ℝ) ^ 8 / (Real.log n) ^ 2 := by
      have hne : Real.log n ≠ 0 := hLpos.ne'
      field_simp
      ring
    rw [hrew, div_le_iff₀ (by positivity)]
    have hmul : 64 * (4 : ℝ) ^ 8 ≤ (Real.log n) ^ 2 * δ := (div_le_iff₀ hδ).mp hL2
    linarith
  calc dilatedLongErrorSkirtEnergy n R R
      ≤ ((2 * Real.log n) ^ 2) ^ 2 * (2 * Real.log n) ^ 2 * (n : ℝ) *
          (4 / Real.log n) ^ 8 := hE
    _ = (((2 * Real.log n) ^ 2) ^ 2 * (2 * Real.log n) ^ 2 *
          (4 / Real.log n) ^ 8) * (n : ℝ) := by ring
    _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_right hbound (by positivity)

/-- **Capstone.**  With `hlong` discharged by `dilatedLongErrorSkirtEnergy_small`, the
top-level b1-b1 reduction has exactly three remaining hypotheses: the skirt model
energy, the large-modulus discrepancy, and the model main term. -/
theorem evenSmall_deepIntegral_of_modelEnergy_large_main
    (hmod : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      skirtModelEnergy n (longModulusCutoff n) (longModulusCutoff n)
        (dilatedPrimeModel n) ≤ C * (n : ℝ))
    (hlarge : LargeMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff)
    (hmain : ModelMainTerm dilatedPrimeModel) :
    EvenSmall deepIntegral :=
  evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy
    (fun δ hδ => dilatedLongErrorSkirtEnergy_small δ hδ) hmod hlarge hmain

/-! ### Milestone 182: the formal interface for the `hmain` route of M181

M181.1 recorded the reduction

```text
ModelMainTerm  ←  diagonalSum = o(n)  ∧  modeled wide-arc energy = o(n) ,
```

which avoids singular-series matching.  This block makes that reduction formal: it
defines the full-arc model energy, proves that the **signed** modeled wide-arc
contribution is bounded by it, and packages the two-input interface.

No analytic estimate is proved here: both inputs remain open. -/

/-- The full-arc model energy: the `L²` mass of the model over all wide arcs. -/
def wideArcModelEnergy (n : ℕ) (model : ℕ → ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 (cutoffB n),
    ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
      ∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖model n q h β‖ ^ 2

/-- **The signed modeled wide-arc contribution is bounded by its energy.**  This is the
step that replaces the singular-series matching by an `L²` estimate. -/
theorem norm_modeledShiftedArcSum_le_wideArcModelEnergy (n : ℕ)
    (model : ℕ → ℕ → ℕ → ℝ → ℂ)
    (hcont : ∀ q h : ℕ, Continuous (model n q h)) :
    ‖modeledShiftedArcSum n model‖ ≤ wideArcModelEnergy n model := by
  unfold modeledShiftedArcSum shiftedArcSum wideArcModelEnergy
  calc ‖∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
            phase (-(n : ℝ) * ((h : ℝ) / (q : ℝ))) *
              ∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
                model n q h β ^ 2 * phase (-(n : ℝ) * β)‖
      ≤ ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ‖∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
            phase (-(n : ℝ) * ((h : ℝ) / (q : ℝ))) *
              ∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
                model n q h β ^ 2 * phase (-(n : ℝ) * β)‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
            ‖phase (-(n : ℝ) * ((h : ℝ) / (q : ℝ))) *
              ∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
                model n q h β ^ 2 * phase (-(n : ℝ) * β)‖ := by
        apply Finset.sum_le_sum
        intro q _
        exact norm_sum_le _ _
    _ = ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
            ‖∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
                model n q h β ^ 2 * phase (-(n : ℝ) * β)‖ := by
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro h _
        rw [norm_mul, norm_phase, one_mul]
    _ ≤ ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
            ∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
              ‖model n q h β ^ 2 * phase (-(n : ℝ) * β)‖ := by
        apply Finset.sum_le_sum
        intro q _
        apply Finset.sum_le_sum
        intro h _
        have hph : Continuous (fun β : ℝ => phase (-(n : ℝ) * β)) := by
          unfold phase
          fun_prop
        have hab : -((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) ≤
            (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) := by
          have : (0 : ℝ) ≤ (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) := by positivity
          linarith
        haveI hint : IntervalIntegrable
            (fun β : ℝ => model n q h β ^ 2 * phase (-(n : ℝ) * β)) volume
            (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))
            ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) :=
          (((hcont q h).pow 2).mul hph).intervalIntegrable _ _
        exact intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∑ q ∈ Finset.Icc 1 (cutoffB n),
          ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
            ∫ β in (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))..((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))),
              ‖model n q h β‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro h _
        apply intervalIntegral.integral_congr
        intro β _
        dsimp only
        rw [norm_mul, norm_pow, norm_phase, mul_one]

/-- **The `hmain` interface.**  `ModelMainTerm` for the dilated prime model follows from
`diagonalSum = o(n)` together with `o(n)` full-arc model energy.  Both are still open. -/
theorem modelMainTerm_dilatedPrimeModel_of_diagonal_and_energy
    (hD : EvenSmall diagonalSum)
    (hE : EvenSmall (fun n => (wideArcModelEnergy n dilatedPrimeModel : ℂ))) :
    ModelMainTerm dilatedPrimeModel := by
  intro e he
  obtain ⟨N₁, h₁⟩ := hD (e / 2) (half_pos he)
  obtain ⟨N₂, h₂⟩ := hE (e / 2) (half_pos he)
  refine ⟨max N₁ N₂, fun n hn heven => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hD' : ‖diagonalSum n‖ ≤ (e / 2) * (n : ℝ) := h₁ n hn₁ heven
  have hE' : ‖(wideArcModelEnergy n dilatedPrimeModel : ℂ)‖ ≤ (e / 2) * (n : ℝ) :=
    h₂ n hn₂ heven
  have hM : ‖modeledShiftedArcSum n dilatedPrimeModel‖ ≤ (e / 2) * (n : ℝ) := by
    calc ‖modeledShiftedArcSum n dilatedPrimeModel‖
        ≤ wideArcModelEnergy n dilatedPrimeModel :=
          norm_modeledShiftedArcSum_le_wideArcModelEnergy n dilatedPrimeModel
            (fun q h => continuous_dilatedPrimeModel n q h)
      _ = ‖(wideArcModelEnergy n dilatedPrimeModel : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
          unfold wideArcModelEnergy
          apply Finset.sum_nonneg
          intro q _
          apply Finset.sum_nonneg
          intro h _
          have hab : -((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) ≤
              (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) := by
            have : (0 : ℝ) ≤ (cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ)) := by positivity
            linarith
          haveI hint : IntervalIntegrable
              (fun β : ℝ => ‖dilatedPrimeModel n q h β‖ ^ 2) volume
              (-((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))))
              ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) :=
            ((continuous_dilatedPrimeModel n q h).norm.pow 2).intervalIntegrable _ _
          exact intervalIntegral.integral_nonneg hab (fun β _ => sq_nonneg _)
      _ ≤ (e / 2) * (n : ℝ) := hE'
  calc ‖diagonalSum n - modeledShiftedArcSum n dilatedPrimeModel‖
      ≤ ‖diagonalSum n‖ + ‖modeledShiftedArcSum n dilatedPrimeModel‖ := norm_sub_le _ _
    _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) := add_le_add hD' hM
    _ = e * (n : ℝ) := by ring

/-- **The explicit rate behind `hlong`.**  M180's `B = 8` proof actually gives
`O(n / log²n)`, not merely `o(n)`.  This rate is what makes a polylogarithmic
`log log n` model-energy bound sufficient for the skirt (see
`skirtMajorArcDiscrepancy_of_rate_and_polylog`). -/
theorem dilatedLongErrorSkirtEnergy_le_log_rate :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedLongErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        64 * (4 : ℝ) ^ 8 * (n : ℝ) / (Real.log n) ^ 2 := by
  filter_upwards [dilatedLongErrorSkirtEnergy_le_scalar 8, Filter.eventually_ge_atTop 3]
    with n hS hn3
  set R : ℕ := longModulusCutoff n
  set K : ℝ := ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ / (a : ℝ)
  have hBn : lowCut n ≤ n := by
    unfold lowCut
    exact Nat.floor_le_of_le
      (Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hBpos : 0 < lowCut n := by
    unfold lowCut
    exact Nat.floor_pos.mpr
      (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hR : (R : ℝ) ≤ 2 * Real.log n := by
    have h1 : 1 ≤ n / lowCut n := by
      have := Nat.div_pos hBn hBpos
      omega
    exact longModulusCutoff_le_two_log n h1
  have hK : K ≤ (2 * Real.log n) ^ 2 := sum_band_norm_lowMoebiusWeight_div_le_two_log_sq n hn3
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun a _ => div_nonneg (norm_nonneg _) (by positivity))
  have hLpos : 0 < Real.log n := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have hle := Real.log_le_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at hle
    have hmono : Real.log 3 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n))
    linarith
  have hE : dilatedLongErrorSkirtEnergy n R R ≤
      ((2 * Real.log n) ^ 2) ^ 2 * (2 * Real.log n) ^ 2 * (n : ℝ) *
        (4 / Real.log n) ^ 8 := by
    have h1 : K ^ 2 ≤ ((2 * Real.log n) ^ 2) ^ 2 := pow_le_pow_left₀ hK0 hK 2
    have h2 : (R : ℝ) ^ 2 ≤ (2 * Real.log n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hR 2
    calc dilatedLongErrorSkirtEnergy n R R
        ≤ K ^ 2 * (R : ℝ) ^ 2 * (n : ℝ) * (4 / Real.log n) ^ 8 := hS
      _ ≤ ((2 * Real.log n) ^ 2) ^ 2 * (R : ℝ) ^ 2 * (n : ℝ) *
            (4 / Real.log n) ^ 8 := by gcongr
      _ ≤ ((2 * Real.log n) ^ 2) ^ 2 * (2 * Real.log n) ^ 2 * (n : ℝ) *
            (4 / Real.log n) ^ 8 := by gcongr
  have hrew : ((2 * Real.log n) ^ 2) ^ 2 * (2 * Real.log n) ^ 2 *
      (4 / Real.log n) ^ 8 = 64 * (4 : ℝ) ^ 8 / (Real.log n) ^ 2 := by
    have hne : Real.log n ≠ 0 := hLpos.ne'
    field_simp
    ring
  calc dilatedLongErrorSkirtEnergy n R R
      ≤ ((2 * Real.log n) ^ 2) ^ 2 * (2 * Real.log n) ^ 2 * (n : ℝ) *
          (4 / Real.log n) ^ 8 := hE
    _ = (((2 * Real.log n) ^ 2) ^ 2 * (2 * Real.log n) ^ 2 *
          (4 / Real.log n) ^ 8) * (n : ℝ) := by ring
    _ = (64 * (4 : ℝ) ^ 8 / (Real.log n) ^ 2) * (n : ℝ) := by rw [hrew]
    _ = 64 * (4 : ℝ) ^ 8 * (n : ℝ) / (Real.log n) ^ 2 := by ring

/-- **The skirt closes with a sub-`log²` model-energy growth.**  M73's inequality needs
`(1 + 1/η)·errorEnergy + η·modelEnergy ≤ e·n`, and `η` may depend on `n`.  With an error
rate `K·n/log²n` (which M180 actually provides) and model energy `C·n·g n` where
`g n = o(log²n)`, the choice `η = e/(2(C+1)(g n + 1))` closes it.

This is the constructive consequence of the M184 heuristic: the target for the skirt
model energy is `n · o(log²n)` — for instance `n·log log n` — **not** `O(n)`. -/
theorem skirtMajorArcDiscrepancy_of_errorRate_and_modelGrowth
    (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R H₀ : ℕ → ℕ)
    (hmodel : ∀ n q h : ℕ, Continuous (model n q h))
    (herr : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in Filter.atTop,
      skirtErrorEnergy n (R n) (H₀ n)
        (fun q a β => plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β)) (model n) ≤
          K * (n : ℝ) / (Real.log n) ^ 2)
    (hmod : ∃ C : ℝ, 0 ≤ C ∧ ∃ g : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ g n) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, g n ≤ δ * (Real.log n) ^ 2) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        skirtModelEnergy n (R n) (H₀ n) (model n) ≤ C * (n : ℝ) * g n)) :
    SkirtMajorArcDiscrepancy model R H₀ := by
  obtain ⟨K, hK0, herr⟩ := herr
  obtain ⟨C, hC0, g, hg0, hgsmall, hmod⟩ := hmod
  intro e he
  have hCp : 0 < C + 1 := by linarith
  -- `K (1 + 2(C+1)/e) ≤ (e/4) log² n` eventually
  have hlogbig : ∀ᶠ n : ℕ in Filter.atTop,
      K * (1 + 2 * (C + 1) / e) ≤ (e / 4) * (Real.log n) ^ 2 := by
    have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (Real.sqrt (4 * K * (1 + 2 * (C + 1) / e) / e))
    filter_upwards [ht] with n hn
    have hsq : (Real.sqrt (4 * K * (1 + 2 * (C + 1) / e) / e)) ^ 2 ≤ (Real.log n) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    calc K * (1 + 2 * (C + 1) / e)
        = (e / 4) * (4 * K * (1 + 2 * (C + 1) / e) / e) := by field_simp
      _ ≤ (e / 4) * (Real.log n) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ‖skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β =>
          plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β) ^ 2) -
        skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β => model n q a β ^ 2)‖ ≤
          e * (n : ℝ) := by
    let δg : ℝ := e ^ 2 / (8 * (C + 1) * (K + 1))
    have hδg : 0 < δg := by dsimp [δg]; positivity
    filter_upwards [herr, hmod, hg0, hgsmall δg hδg, hlogbig,
      Filter.eventually_ge_atTop 3] with n hEn hMn hgn hgs hlb hn3
    set gn : ℝ := g n
    have hgn1 : 0 < gn + 1 := by linarith
    let η : ℝ := e / (2 * (C + 1) * (gn + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    have hinv : 1 / η = 2 * (C + 1) * (gn + 1) / e := by
      dsimp [η]; field_simp
    have hE1 : (1 + 1 / η) * (K * (n : ℝ) / (Real.log n) ^ 2) ≤ (e / 2) * (n : ℝ) := by
      have hlogpos : 0 < Real.log n := by
        have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
        have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
        linarith [Real.log_three_gt_d9]
      have hsplit : (1 + 1 / η) * (K * (n : ℝ) / (Real.log n) ^ 2) =
          (K * (1 + 2 * (C + 1) / e)) * (n : ℝ) / (Real.log n) ^ 2 +
          (2 * (C + 1) * K / e) * gn * (n : ℝ) / (Real.log n) ^ 2 := by
        rw [hinv]; field_simp; ring
      rw [hsplit]
      have hpart1 : (K * (1 + 2 * (C + 1) / e)) * (n : ℝ) / (Real.log n) ^ 2 ≤
          (e / 4) * (n : ℝ) := by
        have h1 : (K * (1 + 2 * (C + 1) / e)) * (n : ℝ) / (Real.log n) ^ 2 ≤
            ((e / 4) * (Real.log n) ^ 2) * (n : ℝ) / (Real.log n) ^ 2 := by gcongr
        have hne : (Real.log n) ^ 2 ≠ 0 := by positivity
        have h2 : ((e / 4) * (Real.log n) ^ 2) * (n : ℝ) / (Real.log n) ^ 2 =
            (e / 4) * (n : ℝ) := by field_simp
        linarith
      have hpart2 : (2 * (C + 1) * K / e) * gn * (n : ℝ) / (Real.log n) ^ 2 ≤
          (e / 4) * (n : ℝ) := by
        have hgs' : gn ≤ δg * (Real.log n) ^ 2 := hgs
        have h1 : (2 * (C + 1) * K / e) * gn * (n : ℝ) / (Real.log n) ^ 2 ≤
            (2 * (C + 1) * K / e) * (δg * (Real.log n) ^ 2) * (n : ℝ) /
              (Real.log n) ^ 2 := by gcongr
        have hne : (Real.log n) ^ 2 ≠ 0 := by positivity
        have h2 : (2 * (C + 1) * K / e) * (δg * (Real.log n) ^ 2) * (n : ℝ) /
            (Real.log n) ^ 2 = (2 * (C + 1) * K * δg / e) * (n : ℝ) := by field_simp
        have h3 : 2 * (C + 1) * K * δg / e ≤ e / 4 := by
          have hK1 : 0 < K + 1 := by linarith
          have hcalc : 2 * (C + 1) * K * δg / e = e * K / (4 * (K + 1)) := by
            dsimp [δg]
            have hC1 : (C + 1 : ℝ) ≠ 0 := hCp.ne'
            have hK1' : (K + 1 : ℝ) ≠ 0 := hK1.ne'
            have he' : (e : ℝ) ≠ 0 := he.ne'
            field_simp
            all_goals ring
          rw [hcalc]
          have : e * K / (4 * (K + 1)) ≤ e / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          exact this
        have h4 : (2 * (C + 1) * K * δg / e) * (n : ℝ) ≤ (e / 4) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
        linarith
      linarith
    have hM1 : η * (C * (n : ℝ) * gn) ≤ (e / 2) * (n : ℝ) := by
      have h1 : η * (C * (n : ℝ) * gn) = e * C * gn * (n : ℝ) / (2 * (C + 1) * (gn + 1)) := by
        dsimp [η]; ring
      rw [h1]
      have hfrac : C * gn / ((C + 1) * (gn + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have h2 : e * C * gn * (n : ℝ) / (2 * (C + 1) * (gn + 1)) =
          (e / 2) * (n : ℝ) * (C * gn / ((C + 1) * (gn + 1))) := by field_simp
      rw [h2]
      have h3 : (e / 2) * (n : ℝ) * (C * gn / ((C + 1) * (gn + 1))) ≤
          (e / 2) * (n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      linarith
    calc ‖skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β =>
            plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β) ^ 2) -
          skirtSmallShiftedArcSum n (R n) (H₀ n) (fun q a β => model n q a β ^ 2)‖
        ≤ (1 + 1 / η) * skirtErrorEnergy n (R n) (H₀ n)
            (fun q a β => plainPolynomial n (tauCoeff n) ((a : ℝ) / (q : ℝ) + β)) (model n) +
            η * skirtModelEnergy n (R n) (H₀ n) (model n) :=
          skirtSmallShiftedArcSum_sub_norm_le_energy n (R n) (H₀ n) _ _
            (fun q a => continuous_actualArcAmplitude n q a) (hmodel n) hη
      _ ≤ (1 + 1 / η) * (K * (n : ℝ) / (Real.log n) ^ 2) + η * (C * (n : ℝ) * gn) := by
          gcongr
      _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) := add_le_add hE1 hM1
      _ = e * (n : ℝ) := by ring
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N, fun n hn _heven => hN n hn⟩

/-! ### Milestone 185: the complete skirt error rate -/

/-- **The proper-prime-power skirt energy has the explicit scale `108·n^{15/16}·(log n)²`.**
M171's proof reaches this bound and only then coarsens it to `ε·n`.  Keeping the sharp
form is what lets M184's variable-`η` criterion be fed a genuine `n/(log n)²` rate. -/
theorem dilatedPrimePowerSkirtEnergy_le_pow_log :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedPrimePowerSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        108 * (n : ℝ) ^ (15 / 16 : ℝ) * (Real.log n) ^ 2 := by
  obtain ⟨N, hcap⟩ := dilatedPrimePowerPart_fullCircle_cap (ε := 1 / 8) (by norm_num)
  have hmass := dilatedPrimePowerMassCap_eventually_le N
  filter_upwards [hmass, eventually_n_div_lowCut_ge 1, eventually_arc_cutoff_bound,
    Filter.eventually_ge_atTop 3] with n hmass hNmin hcut hn3
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hB1 : 1 ≤ cutoffB n := by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_rpow hnR1 (by norm_num)
  have hmainR : ((512 * (cutoffB n) ^ 2 * logSq n : ℕ) : ℝ) < n := by exact_mod_cast hcut
  have hHr : (cutoffH n : ℝ) / (n : ℝ) < 1 / (2 * (cutoffB n : ℝ)) := by
    have hmul : (cutoffH n : ℝ) * (2 * (cutoffB n : ℝ)) < n := by
      unfold cutoffH
      unfold logSq at hmainR
      convert hmainR using 1 <;> push_cast <;> ring
    have hlt : (cutoffH n : ℝ) < (n : ℝ) / (2 * (cutoffB n : ℝ)) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * cutoffB n)).mpr hmul
    calc
      _ < ((n : ℝ) / (2 * (cutoffB n : ℝ))) / (n : ℝ) :=
        div_lt_div_of_pos_right hlt hnR
      _ = _ := by field_simp
  have hhalf : 1 / (2 * (cutoffB n : ℝ)) ≤ 1 / 2 := by
    have hB : (1 : ℝ) ≤ cutoffB n := by exact_mod_cast hB1
    gcongr
    nlinarith
  have hHn : (cutoffH n : ℝ) / (n : ℝ) ≤ 1 / 2 := hHr.le.trans hhalf
  have hRle := longModulusCutoff_le_two_log n hNmin
  have hlog1 : (1 : ℝ) ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hRplus : ((longModulusCutoff n : ℝ) + 1) ≤ 3 * Real.log n := by nlinarith
  calc
    _ ≤ ((longModulusCutoff n : ℝ) + 1) ^ 2 *
        (∫ t in (0 : ℝ)..1, ‖dilatedPrimePowerPart n t‖ ^ 2) :=
      dilatedPrimePowerSkirtEnergy_le_fullCircle n (longModulusCutoff n)
        (longModulusCutoff n) hn0 hHn
    _ ≤ ((longModulusCutoff n : ℝ) + 1) ^ 2 *
        ((max (N : ℝ) ((lowCut n : ℝ) ^ (1 / 8 : ℝ))) ^ 2 * (Real.log n) ^ 2 *
          (((Nat.log 2 n + 1) * (lowCut n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (hcap n) (sq_nonneg _)
    _ ≤ ((longModulusCutoff n : ℝ) + 1) ^ 2 * (12 * (n : ℝ) ^ (15 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
    _ ≤ (3 * Real.log n) ^ 2 * (12 * (n : ℝ) ^ (15 / 16 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) hRplus 2
    _ = 108 * (n : ℝ) ^ (15 / 16 : ℝ) * (Real.log n) ^ 2 := by ring

/-- **The proper-prime-power skirt energy is `O(n / (log n)²)`.**  Since
`n^{15/16}·(log n)² = o(n/(log n)²)` — the missing factor is `n^{1/16}` against
`(log n)⁴` — M171's sharp scale gives the rate M184's variable-`η` criterion needs. -/
theorem dilatedPrimePowerSkirtEnergy_le_log_rate :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedPrimePowerSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        (n : ℝ) / (Real.log n) ^ 2 := by
  filter_upwards [dilatedPrimePowerSkirtEnergy_le_pow_log,
    GoldbachGRHBudget.eventually_log_pow_le 4 (1 / 16 : ℝ) (1 / 108 : ℝ)
      (by norm_num) (by norm_num),
    Filter.eventually_ge_atTop 3] with n hP hlog hn3
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlogpos : 0 < Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hne : (Real.log n) ^ 2 ≠ 0 := by positivity
  have h108 : 108 * (Real.log n) ^ 4 ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h1 : 108 * (Real.log n) ^ 4 ≤ 108 * ((1 / 108 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    linarith
  calc dilatedPrimePowerSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n)
      ≤ 108 * (n : ℝ) ^ (15 / 16 : ℝ) * (Real.log n) ^ 2 := hP
    _ = (108 * (Real.log n) ^ 4) * (n : ℝ) ^ (15 / 16 : ℝ) / (Real.log n) ^ 2 := by
        rw [eq_div_iff hne]; ring
    _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (15 / 16 : ℝ) / (Real.log n) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h108 (by positivity)) (by positivity)
    _ = (n : ℝ) / (Real.log n) ^ 2 := by
        rw [← Real.rpow_add hnR, show (1 / 16 : ℝ) + 15 / 16 = 1 by norm_num,
          Real.rpow_one]

/-- **The short-truncation full-circle error energy has the explicit scale
`256·n^{9/16}·(log n)⁷`.**  This is the sharp form of M125's `o(n)` statement. -/
theorem dilatedShortErrorFullCircleEnergy_le_pow_log :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedShortErrorFullCircleEnergy n (longModulusCutoff n) ≤
        256 * (n : ℝ) ^ (9 / 16 : ℝ) * (Real.log n) ^ 7 := by
  have htlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htU := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_n_div_lowCut_ge 1, Filter.eventually_ge_atTop 16,
    htlog.eventually_ge_atTop 1, htU.eventually_ge_atTop 2] with n hNmin hn hL1 hpU
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  change 1 ≤ Real.log (n : ℝ) at hL1
  have hU2 : 2 ≤ cutoffU n := Nat.le_floor hpU
  have hU1 : 1 ≤ cutoffU n := by omega
  have hA0 : 0 < lowCut n := by
    have hA1 : 1 ≤ lowCut n := (Nat.one_le_floor_iff _).mpr
      (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
    omega
  have hUleN : cutoffU n ≤ n := by
    unfold cutoffU
    exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le
      (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hAleN : lowCut n ≤ n := by
    unfold lowCut
    exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le
      (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hlogU0 : 0 ≤ Real.log (cutoffU n) := Real.log_nonneg (by exact_mod_cast hU1)
  have hlogU : Real.log (cutoffU n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < cutoffU n)) (by exact_mod_cast hUleN)
  have hlogA0 : 0 ≤ Real.log (lowCut n) := Real.log_nonneg (by exact_mod_cast hA0)
  have hlogA : Real.log (lowCut n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast hA0) (by exact_mod_cast hAleN)
  have hW := OAI.Problem337.DivisorSquareMean.sum_norm_sq_le_log_of_subset
    (fun a => (lowMoebiusWeight (cutoffU n) a : ℂ))
    (Finset.Icc (cutoffU n + 1) (lowCut n)) (lowCut n) 1 (by
      intro a ha
      exact Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp ha).1; omega,
        (Finset.mem_Icc.mp ha).2⟩) (by
      intro a _ha
      rw [Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact abs_lowMoebiusWeight_le (cutoffU n) a)
  simp only [one_pow, one_mul] at hW
  have hAcard : ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) ≤ (lowCut n : ℝ) := by
    have hc : (Finset.Icc (cutoffU n + 1) (lowCut n)).card ≤ lowCut n := by
      simp only [Nat.card_Icc]
      omega
    exact_mod_cast hc
  have hS : 2 * ((cutoffU n : ℝ) + 1) * ((Real.log (cutoffU n)) ^ 2 + 1) ≤
      8 * (cutoffU n : ℝ) * (Real.log n) ^ 2 := by
    have hUplus : (cutoffU n : ℝ) + 1 ≤ 2 * (cutoffU n : ℝ) := by
      have : (1 : ℝ) ≤ cutoffU n := by exact_mod_cast hU1
      linarith
    have hlogs : (Real.log (cutoffU n)) ^ 2 + 1 ≤ 2 * (Real.log n) ^ 2 := by
      have hsq := pow_le_pow_left₀ hlogU0 hlogU 2
      have hLsq : 1 ≤ (Real.log n) ^ 2 := by nlinarith
      nlinarith
    calc
      _ ≤ 2 * (2 * (cutoffU n : ℝ)) * (2 * (Real.log n) ^ 2) := by gcongr
      _ = _ := by ring
  have hmain := dilatedShortErrorFullCircleEnergy_le n (longModulusCutoff n)
    (by omega) hU2 hNmin
  have hRle : (longModulusCutoff n : ℝ) ≤ 2 * Real.log n :=
    longModulusCutoff_le_two_log n hNmin
  have hR2 : (longModulusCutoff n : ℝ) ^ 2 ≤ (2 * Real.log n) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hRle 2
  have hlogfactor : (1 + Real.log (lowCut n)) ^ 3 ≤ (2 * Real.log n) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hAPow : (lowCut n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hUPow : (cutoffU n : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ (longModulusCutoff n : ℝ) ^ 2 *
        ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) *
        (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2) *
        (2 * ((cutoffU n : ℝ) + 1) * ((Real.log (cutoffU n)) ^ 2 + 1)) := hmain
    _ ≤ (longModulusCutoff n : ℝ) ^ 2 *
        ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) *
        ((lowCut n : ℝ) * (1 + Real.log (lowCut n)) ^ 3) *
        (8 * (cutoffU n : ℝ) * (Real.log n) ^ 2) := by
      calc
        _ = ((longModulusCutoff n : ℝ) ^ 2 *
            ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ)) *
            ((∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
              ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ ^ 2) *
              (2 * ((cutoffU n : ℝ) + 1) * ((Real.log (cutoffU n)) ^ 2 + 1))) := by ring
        _ ≤ ((longModulusCutoff n : ℝ) ^ 2 *
            ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ)) *
            (((lowCut n : ℝ) * (1 + Real.log (lowCut n)) ^ 3) *
              (8 * (cutoffU n : ℝ) * (Real.log n) ^ 2)) := by
          gcongr
          all_goals push_cast
          all_goals ring
        _ = _ := by
          push_cast
          ring_nf
    _ ≤ (2 * Real.log n) ^ 2 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 *
        (2 * Real.log n) ^ 3 * (8 * (n : ℝ) ^ (1 / 16 : ℝ) * (Real.log n) ^ 2) := by
      have hAmul : ((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) * (lowCut n : ℝ) ≤
          (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul (hAcard.trans hAPow) hAPow (Nat.cast_nonneg _) (by positivity)
      calc
        _ = (longModulusCutoff n : ℝ) ^ 2 *
            (((Finset.Icc (cutoffU n + 1) (lowCut n)).card : ℝ) * (lowCut n : ℝ)) *
            (1 + Real.log (lowCut n)) ^ 3 *
            (8 * (cutoffU n : ℝ) * (Real.log n) ^ 2) := by ring
        _ ≤ (2 * Real.log n) ^ 2 *
            ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) * (2 * Real.log n) ^ 3 *
            (8 * (n : ℝ) ^ (1 / 16 : ℝ) * (Real.log n) ^ 2) := by gcongr
        _ = _ := by ring
    _ = 256 * (n : ℝ) ^ (9 / 16 : ℝ) * (Real.log n) ^ 7 := by
      rw [show (9 / 16 : ℝ) = 1 / 4 + 1 / 4 + 1 / 16 by norm_num]
      rw [Real.rpow_add hnR, Real.rpow_add hnR]
      ring

/-- **The short-truncation skirt energy is `O(n / (log n)²)`.**  M125's sharp scale
`256·n^{9/16}·(log n)⁷` has `n^{7/16}` to spare against `(log n)⁹`. -/
theorem dilatedShortErrorSkirtEnergy_le_log_rate :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedShortErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        (n : ℝ) / (Real.log n) ^ 2 := by
  filter_upwards [dilatedShortErrorFullCircleEnergy_le_pow_log,
    GoldbachGRHBudget.eventually_log_pow_le 9 (7 / 16 : ℝ) (1 / 256 : ℝ)
      (by norm_num) (by norm_num),
    eventually_arc_cutoff_bound, Filter.eventually_ge_atTop 3] with n hF hlog hcut hn3
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlogpos : 0 < Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hB1 : 1 ≤ cutoffB n := by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hmainR : ((512 * (cutoffB n) ^ 2 * logSq n : ℕ) : ℝ) < n := by exact_mod_cast hcut
  have hHr : (cutoffH n : ℝ) / (n : ℝ) < 1 / (2 * (cutoffB n : ℝ)) := by
    have hmul : (cutoffH n : ℝ) * (2 * (cutoffB n : ℝ)) < n := by
      unfold cutoffH
      unfold logSq at hmainR
      convert hmainR using 1 <;> push_cast <;> ring
    have hlt : (cutoffH n : ℝ) < (n : ℝ) / (2 * (cutoffB n : ℝ)) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * cutoffB n)).mpr hmul
    calc
      _ < ((n : ℝ) / (2 * (cutoffB n : ℝ))) / (n : ℝ) :=
        div_lt_div_of_pos_right hlt hnR
      _ = _ := by field_simp
  have hhalf : 1 / (2 * (cutoffB n : ℝ)) ≤ 1 / 2 := by
    have hB : (1 : ℝ) ≤ cutoffB n := by exact_mod_cast hB1
    gcongr
    nlinarith
  have hHn : (cutoffH n : ℝ) / (n : ℝ) ≤ 1 / 2 := hHr.le.trans hhalf
  have hne : (Real.log n) ^ 2 ≠ 0 := by positivity
  have h256 : 256 * (Real.log n) ^ 9 ≤ (n : ℝ) ^ (7 / 16 : ℝ) := by
    have h1 : 256 * (Real.log n) ^ 9 ≤ 256 * ((1 / 256 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    linarith
  calc dilatedShortErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n)
      ≤ dilatedShortErrorFullCircleEnergy n (longModulusCutoff n) :=
        dilatedShortErrorSkirtEnergy_le_fullCircle n (longModulusCutoff n)
          (longModulusCutoff n) hn0 hHn
    _ ≤ 256 * (n : ℝ) ^ (9 / 16 : ℝ) * (Real.log n) ^ 7 := hF
    _ = (256 * (Real.log n) ^ 9) * (n : ℝ) ^ (9 / 16 : ℝ) / (Real.log n) ^ 2 := by
        rw [eq_div_iff hne]; ring
    _ ≤ (n : ℝ) ^ (7 / 16 : ℝ) * (n : ℝ) ^ (9 / 16 : ℝ) / (Real.log n) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h256 (by positivity)) (by positivity)
    _ = (n : ℝ) / (Real.log n) ^ 2 := by
        rw [← Real.rpow_add hnR, show (7 / 16 : ℝ) + 9 / 16 = 1 by norm_num,
          Real.rpow_one]

/-- **The complete skirt error energy is `O(n / (log n)²)`.**  Combining M180's long rate
with the two rates above through M172's three-term inequality.  This discharges the error
hypothesis of `skirtMajorArcDiscrepancy_of_errorRate_and_modelGrowth` for the actual
`dilatedPrimeModel`. -/
theorem skirtErrorEnergy_dilatedPrimeModel_le_log_rate :
    ∀ᶠ n : ℕ in Filter.atTop,
      skirtErrorEnergy n (longModulusCutoff n) (longModulusCutoff n)
        (fun q h β => plainPolynomial n (tauCoeff n) ((h : ℝ) / (q : ℝ) + β))
        (dilatedPrimeModel n) ≤
      (3 * (64 * (4 : ℝ) ^ 8 + 2)) * (n : ℝ) / (Real.log n) ^ 2 := by
  filter_upwards [dilatedLongErrorSkirtEnergy_le_log_rate,
    dilatedShortErrorSkirtEnergy_le_log_rate,
    dilatedPrimePowerSkirtEnergy_le_log_rate,
    Filter.eventually_ge_atTop 1] with n hL hS hP hn1
  have hn0 : 0 < n := by omega
  calc
    _ ≤ 3 * dilatedLongErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) +
        3 * dilatedShortErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) +
        3 * dilatedPrimePowerSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) :=
      skirtErrorEnergy_dilatedPrimeModel_le_three n (longModulusCutoff n)
        (longModulusCutoff n) hn0
    _ ≤ 3 * (64 * (4 : ℝ) ^ 8 * (n : ℝ) / (Real.log n) ^ 2) +
        3 * ((n : ℝ) / (Real.log n) ^ 2) +
        3 * ((n : ℝ) / (Real.log n) ^ 2) := by gcongr
    _ = (3 * (64 * (4 : ℝ) ^ 8 + 2)) * (n : ℝ) / (Real.log n) ^ 2 := by ring

/-- **The skirt is reduced to a single model-growth input.**  With M185's complete error
rate, M184's variable-`η` criterion applies to the actual `dilatedPrimeModel`: the only
remaining hypothesis is a model-energy bound `C·n·g n` with `g n = o((log n)²)`. -/
theorem skirtMajorArcDiscrepancy_dilatedPrimeModel_of_modelGrowth
    (hmod : ∃ C : ℝ, 0 ≤ C ∧ ∃ g : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ g n) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, g n ≤ δ * (Real.log n) ^ 2) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        skirtModelEnergy n (longModulusCutoff n) (longModulusCutoff n)
          (dilatedPrimeModel n) ≤ C * (n : ℝ) * g n)) :
    SkirtMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff longModulusCutoff := by
  apply skirtMajorArcDiscrepancy_of_errorRate_and_modelGrowth dilatedPrimeModel
    longModulusCutoff longModulusCutoff
    (fun n q h => continuous_dilatedPrimeModel n q h) ?_ hmod
  exact ⟨3 * (64 * (4 : ℝ) ^ 8 + 2), by positivity,
    skirtErrorEnergy_dilatedPrimeModel_le_log_rate⟩

/-- **The strengthened top-level b1-b1 reduction.**  M180 closed `hlong` and M185 extracted
the rates for the two remaining error components, so `hlong` is no longer a hypothesis at
all; and M184's variable-`η` argument weakens the model-energy input from `O(n)` to
`C·n·g n` with `g n = o((log n)²)`.  This strictly dominates
`evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy`: any `O(n)` model bound instantiates
it with `g = 1`. -/
theorem evenSmall_deepIntegral_of_modelGrowth
    (hmod : ∃ C : ℝ, 0 ≤ C ∧ ∃ g : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ g n) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, g n ≤ δ * (Real.log n) ^ 2) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        skirtModelEnergy n (longModulusCutoff n) (longModulusCutoff n)
          (dilatedPrimeModel n) ≤ C * (n : ℝ) * g n))
    (hlarge : LargeMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff)
    (hmain : ModelMainTerm dilatedPrimeModel) :
    EvenSmall deepIntegral :=
  evenSmall_deepIntegral_of_skirt_large_model_dilatedPrimeModel
    (skirtMajorArcDiscrepancy_dilatedPrimeModel_of_modelGrowth hmod) hlarge hmain

/-- The old `O(n)` model-energy bridge is recovered from the new one by taking `g = 1`. -/
theorem evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy'
    (hmod : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      skirtModelEnergy n (longModulusCutoff n) (longModulusCutoff n)
        (dilatedPrimeModel n) ≤ C * (n : ℝ))
    (hlarge : LargeMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff)
    (hmain : ModelMainTerm dilatedPrimeModel) :
    EvenSmall deepIntegral := by
  apply evenSmall_deepIntegral_of_modelGrowth _ hlarge hmain
  obtain ⟨C, hC, hmod'⟩ := hmod
  refine ⟨C, hC, fun _ => 1, Filter.Eventually.of_forall fun _ => zero_le_one, ?_, ?_⟩
  · intro δ hδ
    have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (Real.sqrt (1 / δ))
    filter_upwards [ht] with n hn
    have hsq : (Real.sqrt (1 / δ)) ^ 2 ≤ (Real.log n) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have h1 : 1 ≤ δ * (Real.log n) ^ 2 := by
      have h2 : 1 ≤ (Real.log n) ^ 2 * δ := (div_le_iff₀ hδ).mp hsq
      linarith
    simpa using h1
  · filter_upwards [hmod'] with n hn
    simpa using hn

end B1B1Port


