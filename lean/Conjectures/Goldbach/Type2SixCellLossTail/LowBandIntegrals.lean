import Mathlib
import Conjectures.Goldbach.Type2SixCellLossTail.DyadicEnergy

/- Adapted from the project proof FrontierType2B3B4, including the mixed-band sieve of xuanyou-li, PR 2489 (Apache-2.0). The lower endpoint of the divisor band here is the Vaughan cutoff itself. -/

section

open Finset MeasureTheory DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters

namespace SixCellLowArcDecomposition

noncomputable section

/-- Adapted from the major-arc measurability proof in goldbach-proofs PR #2468,
revision 3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/
theorem wide_measurable (n B H : ℕ) : MeasurableSet (wide n B H) := by
  unfold wide
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases condition : 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q
  · obtain ⟨qPositive, qBound, aBound, coprime⟩ := condition
    simp only [qPositive, qBound, aBound, true_and]
    have equality : {x : ℝ | a.Coprime q ∧ |x - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)} =
        {x : ℝ | |x - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)} := by
      ext x
      exact ⟨And.right, And.intro coprime⟩
    rw [equality]
    exact measurableSet_le (f := fun t : ℝ => |t - (a : ℝ) / q|)
      (g := fun _ : ℝ => (H : ℝ) / ((q : ℝ) * n)) (by fun_prop) measurable_const
  · have empty : {t : ℝ | 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)} = ∅ := by
      ext t
      simp
      tauto
    rw [empty]
    exact MeasurableSet.empty

theorem indicator_intervalIntegrable {f : ℝ → ℂ} {s : Set ℝ} (continuous : Continuous f)
    (measurable : MeasurableSet s) : IntervalIntegrable (s.indicator f) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurable

def plainPolynomial (n : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ range (n + 1), a m * phase ((m : ℝ) * t)

def shiftedPolynomial (n : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ range (n + 1), a m * phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)

theorem shiftedPolynomial_eq (n : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    shiftedPolynomial n a t = plainPolynomial n a t * phase (-(n : ℝ) * t) := by
  rw [shiftedPolynomial, plainPolynomial, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_assoc, ← phase_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  congr 2
  ring

theorem shiftedPolynomial_continuous (n : ℕ) (a : ℕ → ℂ) : Continuous (shiftedPolynomial n a) := by
  unfold shiftedPolynomial phase
  fun_prop

theorem norm_shiftedPolynomial_eq (n : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖shiftedPolynomial n a t‖ = ‖plainPolynomial n a t‖ := by
  rw [shiftedPolynomial_eq, norm_mul, norm_phase', mul_one]

theorem shiftedPolynomial_parseval (n : ℕ) (a : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖shiftedPolynomial n a t‖ ^ 2) = ∑ m ∈ range (n + 1), ‖a m‖ ^ 2 := by
  have exactMode (m : ℕ) (t : ℝ) : phase ((m : ℝ) * t) = DyadicMixedB4Fourier.mode (m : ℤ) t := by
    rw [BombieriVinogradov.LargeSieve.mode_nat_additivePhase]
    simp only [phase, BombieriVinogradov.LargeSieve.additivePhase, circleMap_zero, Complex.ofReal_one, one_mul]
  simp only [norm_shiftedPolynomial_eq, plainPolynomial, exactMode]
  exact DyadicMixedB4Fourier.parseval_real (n + 1) a

theorem split_shifted_wave (n M B H R g l r : ℕ) (a : ℕ → ℂ)
    (nPositive : 0 < n) (gPositive : 0 < g) (gBound : g ≤ M) (Bbound : B ≤ M)
    (width : 4 * H * M ≤ n) (Rpositive : 1 ≤ R) (Rbound : R ≤ B)
    (cover : (R : ℝ) * n * radius M ≤ H) :
    (∫ t in (0 : ℝ)..1, (wide n B H)ᶜ.indicator (fun x => shiftedPolynomial n a x * wave g l r x) t) =
      (∫ t in (0 : ℝ)..1, (wide n B H)ᶜ.indicator
        (fun x => shiftedPolynomial n a x * offWave (radius M) g l r x) t) +
      ∑ q ∈ g.divisors.filter (fun q => R < q), ∑ m ∈ range (n + 1), a m * ramanujan q ((m : ℤ) - n) *
        ∫ t in window n M B H q, phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) * wave g l r t := by
  classical
  let near := gridNear (radius M) g
  let outside := (wide n B H)ᶜ
  let f (t : ℝ) := shiftedPolynomial n a t * wave g l r t
  let off (t : ℝ) := shiftedPolynomial n a t * offWave (radius M) g l r t
  let v (m : ℕ) (t : ℝ) := phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) * wave g l r t
  have waveContinuous : Continuous (wave g l r) := by unfold wave phase; fun_prop
  have fContinuous : Continuous f := (shiftedPolynomial_continuous n a).mul waveContinuous
  have nearMeasurable : MeasurableSet near := gridNear_measurable (radius M) g
  have outsideMeasurable : MeasurableSet outside := (wide_measurable n B H).compl
  have offEqual : outside.indicator off = (outside ∩ nearᶜ).indicator f := by
    funext t
    by_cases nearMem : t ∈ near <;> by_cases outsideMem : t ∈ outside <;>
      simp_all only [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_inter_iff, Set.mem_compl_iff,
        not_true_eq_false, not_false_eq_true, and_true, and_false, false_and, true_and, mul_zero, off, near, offWave, f]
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
    _ = (∫ t in (0 : ℝ)..1, outside.indicator off t) + ∫ t in (0 : ℝ)..1, (near ∩ outside).indicator f t :=
      intervalIntegral.integral_add offInt nearInt
    _ = _ := by
      congr 1
      simp_rw [expandNear]
      rw [intervalIntegral.integral_finsetSum (fun m _ => termInt m)]
      simp_rw [intervalIntegral.integral_const_mul]
      have identify (m : ℕ) : (∫ t in (0 : ℝ)..1, (near ∩ outside).indicator (v m) t) =
          ∑ q ∈ g.divisors.filter (fun q => R < q), ramanujan q ((m : ℤ) - n) *
            ∫ t in window n M B H q, v m t :=
        centered_deep_wave_integral n M B H R g l r ((m : ℤ) - n)
          nPositive gPositive gBound Bbound width Rpositive Rbound cover
      simp_rw [identify, mul_sum]
      rw [sum_comm]
      simp only [v, mul_assoc]


end
end SixCellLowArcDecomposition

end

section

open Finset ArithmeticFunction SixCellLowArithmetic SixCellLowScale
open SixCellLowArcDecomposition DyadicMixedB4Geometric DyadicMixedB4MoebiusGauss
open scoped ArithmeticFunction.Moebius

namespace SixCellLowHighAtoms

noncomputable section

def highCut (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊

def highBandCoefficient (n m : ℕ) : ℝ := upperBandWeight (cutoffU n) (highCut n)
  (fun d => (μ d : ℝ)) (fun b => Λ b) m

def highAtoms (n : ℕ) : Finset (ℕ × ℕ) := Icc 1 (cutoffU n) ×ˢ Ioc (cutoffU n) (cutoffB n)

def atomStep (atom : ℕ × ℕ) : ℕ := atom.1 * atom.2
def atomLower (n : ℕ) (atom : ℕ × ℕ) : ℕ := highCut n / atom.1
def atomUpper (n : ℕ) (atom : ℕ × ℕ) : ℕ := n / atomStep atom
def atomWeight (atom : ℕ × ℕ) : ℂ := (-(μ atom.1 : ℂ)) * (Λ atom.2 : ℂ)

theorem atomStep_range {n : ℕ} {atom : ℕ × ℕ} (membership : atom ∈ highAtoms n) :
    0 < atomStep atom ∧ atomStep atom ≤ maximumStep n := by
  obtain ⟨d, b⟩ := mem_product.mp membership
  obtain ⟨dPositive, dBound⟩ := mem_Icc.mp d
  obtain ⟨bLower, bBound⟩ := mem_Ioc.mp b
  exact ⟨Nat.mul_pos dPositive ((Nat.zero_le _).trans_lt bLower), Nat.mul_le_mul dBound bBound⟩

theorem highBandPolynomial_eq_atoms (n : ℕ) (nPositive : 0 < n) (t : ℝ) :
    plainPolynomial n (fun m => (highBandCoefficient n m : ℂ)) t =
      ∑ i ∈ highAtoms n, atomWeight i * wave (atomStep i) (atomLower n i) (atomUpper n i) t := by
  unfold plainPolynomial highAtoms
  have castWeight (m : ℕ) : (highBandCoefficient n m : ℂ) =
      upperBandWeight (R := ℂ) (cutoffU n) (highCut n)
        (fun d => ((μ d : ℝ) : ℂ)) (fun b => (Λ b : ℂ)) m := by
    unfold highBandCoefficient upperBandWeight
    push_cast
    rfl
  simp_rw [castWeight]
  have expansion := vaughan_high_factor_expansion n nPositive (fun j => phase ((j : ℝ) * t))
  dsimp only at expansion
  change (∑ m ∈ range (n + 1), upperBandWeight (R := ℂ) (cutoffU n) (highCut n)
      (fun d => ((μ d : ℝ) : ℂ)) (fun b => (Λ b : ℂ)) m * phase ((m : ℝ) * t)) =
    (∑ b ∈ Ioc (cutoffU n) (cutoffB n), ∑ d ∈ Icc 1 (min (cutoffU n) (n / b)),
      (-(μ d : ℂ)) * (Λ b : ℂ) * ∑ k ∈ Ioc (highCut n / d) (n / (d * b)),
        phase (((d * b * k : ℕ) : ℝ) * t)) at expansion
  rw [expansion]
  rw [Finset.sum_product, Finset.sum_comm]
  refine sum_congr rfl fun b bMember => ?_
  have bInterval : b ∈ Ioc (cutoffU n) (cutoffB n) := bMember
  have bPositive : 0 < b := (Nat.zero_le _).trans_lt (mem_Ioc.mp bInterval).1
  have full : cutoffU n ≤ n / b := by
    apply (Nat.le_div_iff_mul_le bPositive).mpr
    calc
      cutoffU n * b ≤ maximumStep n := Nat.mul_le_mul_left _ (mem_Ioc.mp bInterval).2
      _ ≤ n := (cutoffs_ordered n nPositive).2.2.2
  have minExact : min (cutoffU n) (n / b) = cutoffU n := min_eq_left full
  rw [minExact]
  rfl

theorem norm_atomWeight_le_log {n : ℕ} {i : ℕ × ℕ} (nPositive : 0 < n) (membership : i ∈ highAtoms n) :
    ‖atomWeight i‖ ≤ Real.log n := by
  obtain ⟨_, bMember⟩ := mem_product.mp membership
  obtain ⟨bLower, bUpper⟩ := mem_Ioc.mp bMember
  have bPositive : 0 < i.2 := (Nat.zero_le _).trans_lt bLower
  have nBound := (cutoffs_ordered n nPositive).2.2
  have bBound := bUpper.trans (nBound.1.trans nBound.2)
  have logBound : Λ i.2 ≤ Real.log n := vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast bPositive) (by exact_mod_cast bBound))
  unfold atomWeight
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact (mul_le_of_le_one_left vonMangoldt_nonneg (norm_moebiusComplex_le_one i.1)).trans logBound

theorem sum_atomWeight_fibre_le {n u : ℕ} (nPositive : 0 < n) (uPositive : 0 < u) :
    (∑ i ∈ (highAtoms n).filter (fun i => atomStep i = u), ‖atomWeight i‖) ≤
      (u.divisors.card : ℝ) * Real.log n := by
  classical
  let fibre := (highAtoms n).filter (fun i => atomStep i = u)
  have mapsTo : fibre.image Prod.fst ⊆ u.divisors := by
    intro d member
    obtain ⟨i, iMember, rfl⟩ := mem_image.mp member
    have same := (mem_filter.mp iMember).2
    exact Nat.mem_divisors.mpr ⟨⟨i.2, same.symm⟩, uPositive.ne'⟩
  have injOn : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) (fibre : Set (ℕ × ℕ)) := by
    intro i iMember j jMember equal
    have hi := (mem_filter.mp iMember).2
    have hj := (mem_filter.mp jMember).2
    have hiPos : 0 < i.1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp iMember).1).1).1
    have productEqual : i.1 * i.2 = i.1 * j.2 := hi.trans (by simpa only [atomStep, equal] using hj.symm)
    exact Prod.ext equal (Nat.eq_of_mul_eq_mul_left hiPos productEqual)
  have fibreBound : fibre.card ≤ u.divisors.card := (card_image_of_injOn injOn).symm.trans_le (card_le_card mapsTo)
  have logNonnegative : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast nPositive)
  change (∑ i ∈ fibre, ‖atomWeight i‖) ≤ _
  calc
    _ ≤ ∑ _ ∈ fibre, Real.log n := sum_le_sum fun i membership => norm_atomWeight_le_log nPositive (mem_filter.mp membership).1
    _ = (fibre.card : ℝ) * Real.log n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast fibreBound) logNonnegative


end
end SixCellLowHighAtoms

end

section

open Finset ArithmeticFunction SixCellLowArithmetic
open scoped ArithmeticFunction.Moebius

namespace SixCellLowLowBand

noncomputable section

def lowMoebiusWeight (U a : ℕ) : ℝ := ∑ d ∈ a.divisors.filter (fun d => U < d), (μ d : ℝ)

def lowBandCoefficient (U L B m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => L < a ∧ a ≤ B ∧ U < m / a), lowMoebiusWeight U a * Λ (m / a)

theorem abs_lowMoebiusWeight_le (U a : ℕ) : |lowMoebiusWeight U a| ≤ (a.divisors.card : ℝ) := by
  have bound : ‖lowMoebiusWeight U a‖ ≤ (a.divisors.card : ℝ) := by
    unfold lowMoebiusWeight
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ d ∈ a.divisors.filter (fun d => U < d), (1 : ℝ) := by
        refine sum_le_sum fun d _ => ?_
        rw [Real.norm_eq_abs]
        exact_mod_cast (abs_moebius_le_one (n := d))
      _ ≤ ∑ d ∈ a.divisors, (1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => zero_le_one)
      _ = _ := by simp
  simpa only [Real.norm_eq_abs] using bound

theorem abs_lowBandCoefficient_le (U B m n : ℕ) {L : ℕ} (mBound : m ≤ n) (nPositive : 0 < n) :
    |lowBandCoefficient U L B m| ≤ (m.divisors.card : ℝ) ^ 2 * Real.log n := by
  have nRealLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have logNonnegative : 0 ≤ Real.log n := Real.log_nonneg nRealLower
  have logLambda (a : ℕ) (member : a ∈ m.divisors) : Λ (m / a) ≤ Real.log n := by
    have aDivides := Nat.dvd_of_mem_divisors member
    have mPositive : 0 < m := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors member)
    have aPositive := Nat.pos_of_mem_divisors member
    have quotientPositive := Nat.div_pos (Nat.le_of_dvd mPositive aDivides) aPositive
    refine vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast quotientPositive) ?_)
    exact_mod_cast (Nat.div_le_self m a).trans mBound
  have tau (a : ℕ) (member : a ∈ m.divisors) : (a.divisors.card : ℝ) ≤ m.divisors.card := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro d dMember
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors dMember).trans (Nat.dvd_of_mem_divisors member),
      Nat.ne_zero_of_mem_divisors member⟩
  rw [← Real.norm_eq_abs, lowBandCoefficient]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ m.divisors.filter (fun a => L < a ∧ a ≤ B ∧ U < m / a), (m.divisors.card : ℝ) * Real.log n := by
      refine sum_le_sum fun a membership => ?_
      have divisor := (mem_filter.mp membership).1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul ((abs_lowMoebiusWeight_le U a).trans (tau a divisor)) (logLambda a divisor)
        vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ ≤ ∑ _ ∈ m.divisors, (m.divisors.card : ℝ) * Real.log n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) logNonnegative)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem low_band_hyperbola (n U L B : ℕ) (Bbound : B ≤ n) (f : ℕ → ℂ) :
    (∑ m ∈ range (n + 1), (lowBandCoefficient U L B m : ℂ) * f m) =
      ∑ a ∈ Ioc L B, (lowMoebiusWeight U a : ℂ) *
        ∑ b ∈ Ioc U (n / a), (Λ b : ℂ) * f (a * b) := by
  let term (a b : ℕ) : ℂ := (lowMoebiusWeight U a : ℂ) * ((Λ b : ℂ) * f (a * b))
  let supported (a b : ℕ) : ℂ := if L < a ∧ a ≤ B ∧ U < b then term a b else 0
  have partition : range (n + 1) = insert 0 (Icc 1 n) := by ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [partition, sum_insert (by simp)]
  simp only [lowBandCoefficient, Nat.divisors_zero, filter_empty, sum_empty, Complex.ofReal_zero, zero_mul, zero_add]
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors, supported a (m / a) := by
      refine sum_congr rfl fun m _ => ?_
      rw [Complex.ofReal_sum, sum_mul, sum_filter]
      refine sum_congr rfl fun a aMember => ?_
      by_cases cond : L < a ∧ a ≤ B ∧ U < m / a
      · simp only [supported, term, if_pos cond, Complex.ofReal_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors aMember)]
        ring
      · simp [supported, cond]
    _ = ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n / a), supported a b := finite_divisor_hyperbola n supported
    _ = ∑ a ∈ (Icc 1 n).filter (fun a => L < a ∧ a ≤ B),
        ∑ b ∈ (Icc 1 (n / a)).filter (fun b => U < b), term a b := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases cond : L < a ∧ a ≤ B
      · rw [if_pos cond, sum_filter]
        exact sum_congr rfl fun b _ => by simp [supported, cond.1, cond.2]
      · rw [if_neg cond]
        exact sum_eq_zero fun b _ => if_neg (fun h => cond ⟨h.1, h.2.1⟩)
    _ = _ := by
      have intervalA : (Icc 1 n).filter (fun a => L < a ∧ a ≤ B) = Ioc L B := by
        ext a
        simp only [mem_filter, mem_Icc, mem_Ioc]
        omega
      have intervalB (a : ℕ) : (Icc 1 (n / a)).filter (fun b => U < b) = Ioc U (n / a) := by
        ext b
        simp only [mem_filter, mem_Icc, mem_Ioc]
        omega
      simp_rw [intervalA, intervalB, term, ← mul_sum]


end
end SixCellLowLowBand

end

section

open Finset MeasureTheory DyadicMixedB4Geometric

namespace SixCellLowOffWaveMoment

noncomputable section

theorem wave_continuous (g l r : ℕ) : Continuous (wave g l r) := by unfold wave phase; fun_prop

theorem offWave_measurable (b : ℝ) (g l r : ℕ) : Measurable (offWave b g l r) :=
  (wave_continuous g l r).measurable.indicator (gridNear_measurable b g).compl

theorem norm_offWave_le (b : ℝ) (g l r : ℕ) (t : ℝ) : ‖offWave b g l r t‖ ≤ r := by
  unfold offWave
  by_cases outside : t ∈ (gridNear b g)ᶜ
  · rw [Set.indicator_of_mem outside]
    exact wave_cap g l r t
  · rw [Set.indicator_of_notMem outside, norm_zero]
    exact Nat.cast_nonneg _

theorem intervalIntegrable_offWave_norm_sq {ι : Type*} (items : Finset ι) (b : ℝ)
    (g l r : ι → ℕ) (c : ι → ℂ) :
    IntervalIntegrable (fun t => ‖∑ i ∈ items, c i * offWave b (g i) (l i) (r i) t‖ ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have measurable : Measurable (fun t => ∑ i ∈ items, c i * offWave b (g i) (l i) (r i) t) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (offWave_measurable b (g i) (l i) (r i)))
  apply Integrable.of_bound (measurable.norm.pow_const 2).aestronglyMeasurable
    ((∑ i ∈ items, ‖c i‖ * (r i : ℝ)) ^ 2)
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_offWave_le b (g i) (l i) (r i) t) (norm_nonneg _)

theorem offWave_mass_le_pairwise {ι : Type*} (items : Finset ι) (n : ℕ) (b : ℝ)
    (bPositive : 0 < b) (g l r : ι → ℕ) (c : ι → ℂ)
    (gRange : ∀ i ∈ items, 0 < g i ∧ g i ≤ n) (rRange : ∀ i ∈ items, r i ≤ n / g i) :
    (∫ t in (0 : ℝ)..1, ‖∑ i ∈ items, c i * offWave b (g i) (l i) (r i) t‖ ^ 2) ≤
      ∑ i ∈ items, ∑ j ∈ items, (‖c i‖ * ‖c j‖) * (128 * ((1 + Real.log ((n : ℝ) + 2)) ^ 2 +
        ((g i).gcd (g j) : ℝ) / ((g i : ℝ) * (g j : ℝ) * b))) := by
  let H (i j : ι) : ℝ → ℝ := (gridNear b ((g i).gcd (g j)))ᶜ.indicator
    (fun t => ‖wave (g i) (l i) (r i) t * wave (g j) (l j) (r j) t‖)
  let P (i j : ι) (t : ℝ) : ℝ := (‖c i‖ * ‖c j‖) * H i j t
  let f (t : ℝ) : ℝ := ‖∑ i ∈ items, c i * offWave b (g i) (l i) (r i) t‖ ^ 2
  have fIntegrable : IntervalIntegrable f volume 0 1 := intervalIntegrable_offWave_norm_sq items b g l r c
  have HIntegrable (i j : ι) : IntervalIntegrable (H i j) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have continuous : Continuous (fun t => ‖wave (g i) (l i) (r i) t * wave (g j) (l j) (r j) t‖) :=
      ((wave_continuous _ _ _).mul (wave_continuous _ _ _)).norm
    exact (continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
      (gridNear_measurable b ((g i).gcd (g j))).compl
  have pairIntegrable (i j : ι) : IntervalIntegrable (P i j) volume 0 1 :=
    (HIntegrable i j).const_mul (‖c i‖ * ‖c j‖)
  have rowIntegrable (i : ι) : IntervalIntegrable (fun t => ∑ j ∈ items, P i j t) volume 0 1 := by
    have integrated := IntervalIntegrable.sum items (fun j _ => pairIntegrable i j)
    convert integrated using 1
    funext t
    simp only [Finset.sum_apply]
  have sumIntegrable : IntervalIntegrable (fun t => ∑ i ∈ items, ∑ j ∈ items, P i j t) volume 0 1 := by
    have integrated := IntervalIntegrable.sum items (fun i _ => rowIntegrable i)
    convert integrated using 1
    funext t
    simp only [Finset.sum_apply]
  have pointwise (t : ℝ) : f t ≤ ∑ i ∈ items, ∑ j ∈ items, P i j t := by
    calc
      _ ≤ (∑ i ∈ items, ‖c i * offWave b (g i) (l i) (r i) t‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = ∑ i ∈ items, ∑ j ∈ items, (‖c i‖ * ‖c j‖) *
          ‖offWave b (g i) (l i) (r i) t * offWave b (g j) (l j) (r j) t‖ := by
        rw [pow_two, sum_mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [norm_mul]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun i iMember => sum_le_sum fun j jMember => ?_
        exact mul_le_mul_of_nonneg_left
          (norm_offWave_mul_le b (gRange i iMember).1 (gRange j jMember).1 _ _ _ _ t)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change (∫ t in (0 : ℝ)..1, f t) ≤ _
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ∑ i ∈ items, ∑ j ∈ items, P i j t :=
      intervalIntegral.integral_mono_on zero_le_one fIntegrable sumIntegrable (fun t _ => pointwise t)
    _ = ∑ i ∈ items, ∑ j ∈ items, (‖c i‖ * ‖c j‖) * ∫ t in (0 : ℝ)..1, H i j t := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => rowIntegrable i)]
      refine sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun j _ => pairIntegrable i j)]
      exact sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      refine sum_le_sum fun i iMember => sum_le_sum fun j jMember => ?_
      exact mul_le_mul_of_nonneg_left (awayBound n (g i) (g j) (l i) (r i) (l j) (r j) b bPositive
        (gRange i iMember).1 (gRange j jMember).1 (gRange i iMember).2 (gRange j jMember).2
        (rRange i iMember) (rRange j jMember)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem sum_step_pairs {ι : Type*} (items : Finset ι) (steps : Finset ℕ)
    (g : ι → ℕ) (weight : ι → ℝ) (F : ℕ → ℕ → ℝ) (mapsInto : ∀ i ∈ items, g i ∈ steps) :
    (∑ i ∈ items, ∑ j ∈ items, weight i * weight j * F (g i) (g j)) =
      ∑ u ∈ steps, ∑ v ∈ steps, (∑ i ∈ items.filter (fun i => g i = u), weight i) *
        (∑ j ∈ items.filter (fun j => g j = v), weight j) * F u v := by
  calc
    _ = ∑ u ∈ steps, ∑ i ∈ items.filter (fun i => g i = u), ∑ j ∈ items, weight i * weight j * F (g i) (g j) :=
      (sum_fiberwise_of_maps_to mapsInto _).symm
    _ = ∑ u ∈ steps, ∑ v ∈ steps, ∑ i ∈ items.filter (fun i => g i = u),
        ∑ j ∈ items.filter (fun j => g j = v), weight i * weight j * F (g i) (g j) := by
      refine sum_congr rfl fun u _ => ?_
      have inner (i : ι) : (∑ j ∈ items, weight i * weight j * F (g i) (g j)) =
          ∑ v ∈ steps, ∑ j ∈ items.filter (fun j => g j = v), weight i * weight j * F (g i) (g j) :=
        (sum_fiberwise_of_maps_to mapsInto _).symm
      simp_rw [inner]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      rw [sum_mul_sum, sum_mul]
      refine sum_congr rfl fun i iMember => ?_
      rw [sum_mul]
      refine sum_congr rfl fun j jMember => ?_
      rw [(mem_filter.mp iMember).2, (mem_filter.mp jMember).2]

theorem offWave_mass_le_weighted {ι : Type*} (items : Finset ι) (n M : ℕ) (b W : ℝ)
    (MPositive : 0 < M) (MBound : M ≤ n) (bPositive : 0 < b) (WNonnegative : 0 ≤ W)
    (g l r : ι → ℕ) (c : ι → ℂ) (gRange : ∀ i ∈ items, 0 < g i ∧ g i ≤ M)
    (rRange : ∀ i ∈ items, r i ≤ n / g i)
    (weightBound : ∀ u ∈ Icc 1 M, (∑ i ∈ items.filter (fun i => g i = u), ‖c i‖) ≤ W) :
    (∫ t in (0 : ℝ)..1, ‖∑ i ∈ items, c i * offWave b (g i) (l i) (r i) t‖ ^ 2) ≤
      128 * W ^ 2 * ((M : ℝ) ^ 2 * (1 + Real.log ((n : ℝ) + 2)) ^ 2 +
        b⁻¹ * (1 + Real.log (M : ℝ)) ^ 3) := by
  let J := (1 + Real.log ((n : ℝ) + 2)) ^ 2
  let F (u v : ℕ) : ℝ := 128 * (J + (u.gcd v : ℝ) / ((u : ℝ) * (v : ℝ) * b))
  have mapsInto (i : ι) (member : i ∈ items) : g i ∈ Icc 1 M := mem_Icc.mpr (gRange i member)
  have first := offWave_mass_le_pairwise items n b bPositive g l r c
    (fun i member => ⟨(gRange i member).1, (gRange i member).2.trans MBound⟩) rRange
  change _ ≤ ∑ i ∈ items, ∑ j ∈ items, ‖c i‖ * ‖c j‖ * F (g i) (g j) at first
  rw [sum_step_pairs items (Icc 1 M) g (fun i => ‖c i‖) F mapsInto] at first
  have positiveF (u v : ℕ) : 0 ≤ F u v := by unfold F J; positivity
  have pairBound : (∑ u ∈ Icc 1 M, ∑ v ∈ Icc 1 M,
      (∑ i ∈ items.filter (fun i => g i = u), ‖c i‖) *
        (∑ j ∈ items.filter (fun j => g j = v), ‖c j‖) * F u v) ≤
      ∑ u ∈ Icc 1 M, ∑ v ∈ Icc 1 M, W ^ 2 * F u v := by
    refine sum_le_sum fun u uMember => sum_le_sum fun v vMember => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (weightBound u uMember) (weightBound v vMember)
        (sum_nonneg (fun _ _ => norm_nonneg _)) WNonnegative) (positiveF u v)
  refine (first.trans pairBound).trans ?_
  have expand (u v : ℕ) : W ^ 2 * F u v =
      128 * W ^ 2 * (J + b⁻¹ * ((u.gcd v : ℝ) / ((u : ℝ) * (v : ℝ)))) := by
    unfold F
    ring
  simp_rw [expand, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have cardinality : (Icc 1 M).card = M := by simp
  simp only [sum_add_distrib, sum_const, cardinality, nsmul_eq_mul, ← mul_sum]
  have gcdBound := DyadicMixedB4GcdHarmonic.gcd_reciprocal_sum_le M MPositive
  have constantTerm : (M : ℝ) * ((M : ℝ) * J) = (M : ℝ) ^ 2 * J := by ring
  rw [constantTerm]
  exact add_le_add_right (mul_le_mul_of_nonneg_left gcdBound (by positivity)) _


end
end SixCellLowOffWaveMoment

end

section

open MeasureTheory

namespace SixCellLowYoungIntegral

theorem scaled_young {s x y : ℝ} (sPositive : 0 < s) :
    x * y ≤ (1 / 2) * (s * x ^ 2 + s⁻¹ * y ^ 2) := by
  have multiplied : (2 * x * y - s * x ^ 2) * s ≤ y ^ 2 := by
    nlinarith only [sq_nonneg (s * x - y)]
  have divided := (le_div_iff₀ sPositive).mpr multiplied
  rw [inv_mul_eq_div]
  linarith only [divided]

theorem norm_indicator_product_le {f g : ℝ → ℂ} {s : Set ℝ} {scale : ℝ}
    (scalePositive : 0 < scale) (sMeasurable : MeasurableSet s) (fMeasurable : Measurable f)
    (gMeasurable : Measurable g)
    (fSquareIntegrable : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume 0 1)
    (gSquareIntegrable : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume 0 1) :
    ‖∫ t in (0 : ℝ)..1, s.indicator (fun x => f x * g x) t‖ ≤
      (1 / 2) * (scale * (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) +
        scale⁻¹ * (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2)) := by
  let product := s.indicator (fun t => f t * g t)
  let bound (t : ℝ) := (1 / 2) * (scale * ‖f t‖ ^ 2 + scale⁻¹ * ‖g t‖ ^ 2)
  have productMeasurable : Measurable product := (fMeasurable.mul gMeasurable).indicator sMeasurable
  have firstIntegrable : IntervalIntegrable (fun t => scale * ‖f t‖ ^ 2) volume 0 1 :=
    fSquareIntegrable.const_mul scale
  have secondIntegrable : IntervalIntegrable (fun t => scale⁻¹ * ‖g t‖ ^ 2) volume 0 1 :=
    gSquareIntegrable.const_mul scale⁻¹
  have sumIntegrable : IntervalIntegrable (fun t => scale * ‖f t‖ ^ 2 + scale⁻¹ * ‖g t‖ ^ 2) volume 0 1 :=
    firstIntegrable.add secondIntegrable
  have boundIntegrable : IntervalIntegrable bound volume 0 1 := sumIntegrable.const_mul (1 / 2)
  have pointwise (t : ℝ) : ‖product t‖ ≤ bound t := by
    unfold product bound
    by_cases member : t ∈ s
    · rw [Set.indicator_of_mem member, norm_mul]
      exact scaled_young scalePositive
    · rw [Set.indicator_of_notMem member, norm_zero]
      positivity
  have productIntegrable : IntervalIntegrable product volume 0 1 := boundIntegrable.mono_fun'
    productMeasurable.aestronglyMeasurable (Filter.Eventually.of_forall pointwise)
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖product t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, bound t := intervalIntegral.integral_mono_on zero_le_one productIntegrable.norm
      boundIntegrable (fun t _ => pointwise t)
    _ = _ := by
      unfold bound
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add firstIntegrable secondIntegrable,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]


end SixCellLowYoungIntegral

end

section

open Finset MeasureTheory DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters DyadicMixedB4Geometric
open SixCellLowScale SixCellLowHighAtoms SixCellLowLowBand SixCellLowArcDecomposition

namespace SixCellLowPairIntegral

noncomputable section

def lowCut (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (55 / 96 : ℝ)⌋₊

def lowCoefficients (n m : ℕ) : ℂ := (lowBandCoefficient (cutoffU n) (cutoffU n) (lowCut n) m : ℂ)

def deepPairIntegral (n : ℕ) : ℂ := ∫ t in (0 : ℝ)..1, (wide n (cutoffB n) (cutoffH n))ᶜ.indicator
  (fun x => plainPolynomial n (lowCoefficients n) x *
    plainPolynomial n (fun m => (highBandCoefficient n m : ℂ)) x * phase (-(n : ℝ) * x)) t

def outsidePolynomial (n : ℕ) (t : ℝ) : ℂ := ∑ i ∈ highAtoms n,
  atomWeight i * offWave (radius (maximumStep n)) (atomStep i) (atomLower n i) (atomUpper n i) t

def outsidePairIntegral (n : ℕ) : ℂ := ∫ t in (0 : ℝ)..1, (wide n (cutoffB n) (cutoffH n))ᶜ.indicator
  (fun x => shiftedPolynomial n (lowCoefficients n) x * outsidePolynomial n x) t

def exactNearAtom (n : ℕ) (i : ℕ × ℕ) (q : ℕ) : ℂ :=
  ∑ m ∈ range (n + 1), lowCoefficients n m * ramanujan q ((m : ℤ) - n) *
    ∫ t in window n (maximumStep n) (cutoffB n) (cutoffH n) q,
      phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) * wave (atomStep i) (atomLower n i) (atomUpper n i) t

def exactNearPair (n : ℕ) : ℂ := ∑ i ∈ highAtoms n, atomWeight i *
  ∑ q ∈ (atomStep i).divisors.filter (fun q => cutoffR n < q), exactNearAtom n i q

theorem deepPairIntegral_split (n : ℕ) (nPositive : 0 < n) (width : 4 * cutoffH n * maximumStep n ≤ n) :
    deepPairIntegral n = outsidePairIntegral n + exactNearPair n := by
  classical
  let outside := (wide n (cutoffB n) (cutoffH n))ᶜ
  let F := shiftedPolynomial n (lowCoefficients n)
  let W (i : ℕ × ℕ) := wave (atomStep i) (atomLower n i) (atomUpper n i)
  let O (i : ℕ × ℕ) := offWave (radius (maximumStep n)) (atomStep i) (atomLower n i) (atomUpper n i)
  have FContinuous : Continuous F := shiftedPolynomial_continuous n _
  have WContinuous (i : ℕ × ℕ) : Continuous (W i) := by unfold W wave phase; fun_prop
  have sMeasurable : MeasurableSet outside := (wide_measurable n (cutoffB n) (cutoffH n)).compl
  have usualIntegral (i : ℕ × ℕ) : IntervalIntegrable (outside.indicator (fun t => F t * W i t)) volume 0 1 :=
    indicator_intervalIntegrable (FContinuous.mul (WContinuous i)) sMeasurable
  have outsideIntegral (i : ℕ × ℕ) : IntervalIntegrable (outside.indicator (fun t => F t * O i t)) volume 0 1 := by
    let grid := gridNear (radius (maximumStep n)) (atomStep i)
    have equivalent : outside.indicator (fun t => F t * O i t) =
        (outside ∩ gridᶜ).indicator (fun t => F t * W i t) := by
      funext t
      by_cases onGrid : t ∈ grid <;> by_cases onOutside : t ∈ outside <;>
        simp_all only [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_inter_iff, Set.mem_compl_iff,
          not_true_eq_false, not_false_eq_true, and_true, and_false, mul_zero, O, W, grid, offWave]
    rw [equivalent]
    exact indicator_intervalIntegrable (FContinuous.mul (WContinuous i))
      (sMeasurable.inter (gridNear_measurable (radius (maximumStep n)) (atomStep i)).compl)
  have originalPointwise (t : ℝ) : outside.indicator (fun x => plainPolynomial n (lowCoefficients n) x *
        plainPolynomial n (fun m => (highBandCoefficient n m : ℂ)) x * phase (-(n : ℝ) * x)) t =
      ∑ i ∈ highAtoms n, atomWeight i * outside.indicator (fun x => F x * W i x) t := by
    by_cases membership : t ∈ outside
    · simp only [Set.indicator_of_mem membership, highBandPolynomial_eq_atoms n nPositive, F, shiftedPolynomial_eq,
        mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      unfold W
      ring
    · simp [membership]
  have outsidePointwise (t : ℝ) : outside.indicator (fun x => F x * outsidePolynomial n x) t =
      ∑ i ∈ highAtoms n, atomWeight i * outside.indicator (fun x => F x * O i x) t := by
    by_cases membership : t ∈ outside
    · simp only [Set.indicator_of_mem membership, outsidePolynomial, mul_sum, O]
      exact sum_congr rfl fun _ _ => by ring
    · simp [membership]
  have cutoffs := cutoffs_ordered n nPositive
  have each (i : ℕ × ℕ) (iMember : i ∈ highAtoms n) :
      (∫ t in (0 : ℝ)..1, outside.indicator (fun x => F x * W i x) t) =
        (∫ t in (0 : ℝ)..1, outside.indicator (fun x => F x * O i x) t) +
          ∑ q ∈ (atomStep i).divisors.filter (fun q => cutoffR n < q), exactNearAtom n i q :=
    split_shifted_wave n (maximumStep n) (cutoffB n) (cutoffH n) (cutoffR n)
      (atomStep i) (atomLower n i) (atomUpper n i) (lowCoefficients n) nPositive
      (atomStep_range iMember).1 (atomStep_range iMember).2 cutoffs.2.2.1
      width cutoffs.1 cutoffs.2.1 (cutoffR_covered n nPositive)
  unfold deepPairIntegral outsidePairIntegral exactNearPair
  change (∫ t in (0 : ℝ)..1, outside.indicator (fun x => plainPolynomial n (lowCoefficients n) x *
      plainPolynomial n (fun m => (highBandCoefficient n m : ℂ)) x * phase (-(n : ℝ) * x)) t) =
    (∫ t in (0 : ℝ)..1, outside.indicator (fun x => F x * outsidePolynomial n x) t) + _
  simp_rw [originalPointwise, outsidePointwise]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (usualIntegral i).const_mul (atomWeight i)),
    intervalIntegral.integral_finsetSum (fun i _ => (outsideIntegral i).const_mul (atomWeight i))]
  simp_rw [intervalIntegral.integral_const_mul, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl (fun i iMember => congrArg (fun z : ℂ => atomWeight i * z) (each i iMember))

theorem norm_outsidePairIntegral_le (n : ℕ) (nPositive : 0 < n) {S A W : ℝ} (SPositive : 0 < S)
    (ANonnegative : 0 ≤ A) (WNonnegative : 0 ≤ W)
    (aBound : ∀ m ∈ range (n + 1), ‖lowCoefficients n m‖ ≤ A)
    (wBound : ∀ u ∈ Icc 1 (maximumStep n),
      (∑ i ∈ (highAtoms n).filter (fun i => atomStep i = u), ‖atomWeight i‖) ≤ W) :
    ‖outsidePairIntegral n‖ ≤ (1 / 2) * (S * (((n : ℝ) + 1) * A ^ 2) +
      S⁻¹ * (128 * W ^ 2 * ((maximumStep n : ℝ) ^ 2 * (1 + Real.log ((n : ℝ) + 2)) ^ 2 +
        (radius (maximumStep n))⁻¹ * (1 + Real.log (maximumStep n : ℝ)) ^ 3))) := by
  let F := shiftedPolynomial n (lowCoefficients n)
  let G := outsidePolynomial n
  have cutoffs := cutoffs_ordered n nPositive
  have MPositive : 0 < maximumStep n := cutoffs.1.trans (cutoffs.2.1.trans cutoffs.2.2.1)
  have bPositive : 0 < radius (maximumStep n) := by unfold radius; positivity
  have FContinuous : Continuous F := shiftedPolynomial_continuous n _
  have GMeasurable : Measurable G :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (SixCellLowOffWaveMoment.offWave_measurable _ _ _ _))
  have Fint : IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume 0 1 := (FContinuous.norm.pow 2).intervalIntegrable 0 1
  have Gint : IntervalIntegrable (fun t => ‖G t‖ ^ 2) volume 0 1 :=
    SixCellLowOffWaveMoment.intervalIntegrable_offWave_norm_sq (highAtoms n) _ atomStep (atomLower n) (atomUpper n) atomWeight
  have Fbound : (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2) ≤ ((n : ℝ) + 1) * A ^ 2 := by
    rw [shiftedPolynomial_parseval]
    calc
      _ ≤ ∑ _ ∈ range (n + 1), A ^ 2 := sum_le_sum fun m member => pow_le_pow_left₀ (norm_nonneg _) (aBound m member) 2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
  have Gbound := SixCellLowOffWaveMoment.offWave_mass_le_weighted (highAtoms n) n (maximumStep n)
    (radius (maximumStep n)) W MPositive cutoffs.2.2.2 bPositive WNonnegative atomStep (atomLower n) (atomUpper n)
    atomWeight (fun _ member => atomStep_range member) (fun _ _ => le_rfl) wBound
  have productBound := SixCellLowYoungIntegral.norm_indicator_product_le SPositive
    (wide_measurable n (cutoffB n) (cutoffH n)).compl FContinuous.measurable GMeasurable Fint Gint
  refine productBound.trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left Fbound SPositive.le)
      (mul_le_mul_of_nonneg_left Gbound (inv_nonneg.mpr SPositive.le))) (by norm_num)


end
end SixCellLowPairIntegral

end

section

open Finset MeasureTheory DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters DyadicMixedB4Geometric
open DyadicMixedB4ProgressionApprox DyadicMixedB4WindowKernel DyadicMixedB4KernelControl DyadicMixedB4Ramanujan

namespace SixCellLowNearReplacement

noncomputable section

theorem norm_windowKernel_difference_le (n M B H q g l r : ℕ) (s : ℝ)
    (gPositive : 0 < g) (radiusBound : (g : ℝ) * radius M ≤ 1 / 2) :
    ‖(∫ t in window n M B H q, phase (s * t) * wave g l r t) -
      (windowKernel n M B H q g l r s : ℂ)‖ ≤ 2 * Real.pi * (2 * radius M) := by
  have phaseContinuous : Continuous (fun t => phase (s * t)) := by unfold phase; fun_prop
  have waveContinuous : Continuous (wave g l r) := by unfold wave phase; fun_prop
  have waveIntegrable : IntegrableOn (fun t => phase (s * t) * wave g l r t) (window n M B H q) :=
    ((phaseContinuous.mul waveContinuous).continuousOn.integrableOn_Icc).mono_set (window_subset_interval n M B H q)
  have averageIntegrable : IntegrableOn (fun t => phase (s * t) * progressionAverage g l r t) (window n M B H q) :=
    ((phaseContinuous.mul (progressionAverage_continuous g l r)).continuousOn.integrableOn_Icc).mono_set
      (window_subset_interval n M B H q)
  change ‖(∫ t in window n M B H q, phase (s * t) * wave g l r t) -
    Complex.ofReal (scalarKernel g l r (radius M) s -
      if q ≤ B then scalarKernel g l r (innerRadius n M H q) s else 0)‖ ≤ _
  rw [← integral_progression_window, ← integral_sub waveIntegrable averageIntegrable]
  simp only [← mul_sub]
  exact norm_window_replacement_le n M B H q g l r s gPositive radiusBound

theorem norm_sum_windowKernel_difference_le (n M B H q g l r : ℕ) [NeZero q] (a : ℕ → ℂ)
    (qLower : 1 < q) (gPositive : 0 < g) (radiusBound : (g : ℝ) * radius M ≤ 1 / 2)
    {A : ℝ} (aBound : ∀ m ∈ range (n + 1), ‖a m‖ ≤ A) (ANonnegative : 0 ≤ A) :
    ‖(∑ m ∈ range (n + 1), a m * ramanujan q ((m : ℤ) - n) *
        ∫ t in window n M B H q, phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) * wave g l r t) -
      ∑ m ∈ range (n + 1), a m * ramanujan q ((m : ℤ) - n) *
        (windowKernel n M B H q g l r (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) : ℂ)‖ ≤
      (A * (2 * Real.pi * (2 * radius M))) * ((q.divisors.card : ℝ) * ((n : ℝ) + q)) := by
  let C := 2 * Real.pi * (2 * radius M)
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ range (n + 1), (A * C) * ‖ramanujan q ((m : ℤ) - n)‖ := by
      refine sum_le_sum fun m membership => ?_
      simp only [norm_mul]
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (aBound m membership)
          (norm_windowKernel_difference_le n M B H q g l r (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) gPositive radiusBound)
          (norm_nonneg _) ANonnegative) (norm_nonneg _)
    _ = (A * C) * ∑ m ∈ range (n + 1), ‖ramanujan q ((m : ℤ) - n)‖ := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_norm_shifted_ramanujan_le qLower n)
      (mul_nonneg ANonnegative (by dsimp [C]; exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (radius_nonnegative M))))


end
end SixCellLowNearReplacement

end

section

open Finset ArithmeticFunction DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters DyadicMixedB4Geometric
open SixCellLowScale SixCellLowHighAtoms SixCellLowLowBand SixCellLowPairIntegral
open DyadicMixedB4KernelControl SixCellLowNearReplacement

namespace SixCellLowNearPair

noncomputable section

def smoothKernelFactor (n : ℕ) (i : ℕ × ℕ) (q m : ℕ) : ℂ :=
  ramanujan q ((m : ℤ) - n) *
    (windowKernel n (maximumStep n) (cutoffB n) (cutoffH n) q (atomStep i) (atomLower n i) (atomUpper n i)
      (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) : ℂ)

def smoothedNearAtom (n : ℕ) (i : ℕ × ℕ) (q : ℕ) : ℂ :=
  ∑ m ∈ range (n + 1), lowCoefficients n m * smoothKernelFactor n i q m

def smoothedNearPair (n : ℕ) : ℂ := ∑ i ∈ highAtoms n, atomWeight i *
  ∑ q ∈ (atomStep i).divisors.filter (fun q => cutoffR n < q), smoothedNearAtom n i q

theorem smoothedNearAtom_hyperbola (n : ℕ) (i : ℕ × ℕ) (q : ℕ) (nPositive : 0 < n) :
    smoothedNearAtom n i q = ∑ a ∈ Ioc (cutoffU n) (lowCut n), (lowMoebiusWeight (cutoffU n) a : ℂ) *
      ∑ b ∈ Ioc (cutoffU n) (n / a), (Λ b : ℂ) * smoothKernelFactor n i q (a * b) := by
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have Bbound : lowCut n ≤ n := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le nLower (by norm_num))
  exact low_band_hyperbola n (cutoffU n) (cutoffU n) (lowCut n) Bbound (smoothKernelFactor n i q)

theorem sum_atomWeight_le (n : ℕ) {W : ℝ}
    (wBound : ∀ u ∈ Icc 1 (maximumStep n),
      (∑ i ∈ (highAtoms n).filter (fun i => atomStep i = u), ‖atomWeight i‖) ≤ W) :
    (∑ i ∈ highAtoms n, ‖atomWeight i‖) ≤ (maximumStep n : ℝ) * W := by
  have mapsInto (i : ℕ × ℕ) (member : i ∈ highAtoms n) : atomStep i ∈ Icc 1 (maximumStep n) :=
    mem_Icc.mpr (atomStep_range member)
  calc
    _ = ∑ u ∈ Icc 1 (maximumStep n), ∑ i ∈ (highAtoms n).filter (fun i => atomStep i = u), ‖atomWeight i‖ :=
      (sum_fiberwise_of_maps_to mapsInto _).symm
    _ ≤ ∑ _ ∈ Icc 1 (maximumStep n), W := sum_le_sum wBound
    _ = _ := by simp [nsmul_eq_mul]

theorem norm_nearPair_replacement_le (n : ℕ) (nPositive : 0 < n) {A T W : ℝ}
    (ANonnegative : 0 ≤ A) (TNonnegative : 0 ≤ T)
    (aBound : ∀ m ∈ range (n + 1), ‖lowCoefficients n m‖ ≤ A)
    (tBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (wBound : ∀ u ∈ Icc 1 (maximumStep n),
      (∑ i ∈ (highAtoms n).filter (fun i => atomStep i = u), ‖atomWeight i‖) ≤ W) :
    ‖exactNearPair n - smoothedNearPair n‖ ≤
      (A * (2 * Real.pi * (2 * radius (maximumStep n))) * T ^ 2 * (2 * (n : ℝ))) *
        ((maximumStep n : ℝ) * W) := by
  let radiusError := 2 * Real.pi * (2 * radius (maximumStep n))
  let C := A * radiusError * T * (2 * (n : ℝ))
  let moduli (i : ℕ × ℕ) := (atomStep i).divisors.filter (fun q => cutoffR n < q)
  have radiusNonnegative : 0 ≤ radiusError := by
    unfold radiusError
    exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (DyadicMixedB4WindowKernel.radius_nonnegative _))
  have CNonnegative : 0 ≤ C := by unfold C; positivity
  have cuts := cutoffs_ordered n nPositive
  have MPositive : 0 < maximumStep n := cuts.1.trans (cuts.2.1.trans cuts.2.2.1)
  have individual (i : ℕ × ℕ) (iMember : i ∈ highAtoms n) (q : ℕ) (qMember : q ∈ moduli i) :
      ‖exactNearAtom n i q - smoothedNearAtom n i q‖ ≤ C := by
    obtain ⟨gPositive, gBound⟩ := atomStep_range iMember
    obtain ⟨divisor, qAbove⟩ := mem_filter.mp qMember
    have qLower := cuts.1.trans_lt qAbove
    letI : NeZero q := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors divisor)⟩
    have qBound := (Nat.le_of_dvd gPositive (Nat.dvd_of_mem_divisors divisor)).trans (gBound.trans cuts.2.2.2)
    have radiusBound : (atomStep i : ℝ) * radius (maximumStep n) ≤ 1 / 2 := by
      have upper := radius_le_product (q := atomStep i) (r := 1) gPositive (by decide) gBound MPositive
      have gRealPositive : (0 : ℝ) < atomStep i := by exact_mod_cast gPositive
      calc
        _ ≤ (atomStep i : ℝ) * (1 / (4 * (atomStep i : ℝ) * (1 : ℕ))) :=
          mul_le_mul_of_nonneg_left upper gRealPositive.le
        _ = (1 : ℝ) / 4 := by simp only [Nat.cast_one, mul_one]; field_simp
        _ ≤ _ := by norm_num
    have actual := norm_sum_windowKernel_difference_le n (maximumStep n) (cutoffB n) (cutoffH n) q
      (atomStep i) (atomLower n i) (atomUpper n i) (lowCoefficients n) qLower gPositive radiusBound aBound ANonnegative
    have normalized : ‖exactNearAtom n i q - smoothedNearAtom n i q‖ ≤
        (A * radiusError) * ((q.divisors.card : ℝ) * ((n : ℝ) + q)) := by
      unfold exactNearAtom smoothedNearAtom smoothKernelFactor radiusError
      simpa only [mul_assoc] using actual
    refine normalized.trans ?_
    unfold C
    rw [mul_assoc (A * radiusError) T (2 * (n : ℝ))]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ANonnegative radiusNonnegative)
    refine mul_le_mul (tBound q qBound) ?_ (by positivity) TNonnegative
    have qReal : (q : ℝ) ≤ n := by exact_mod_cast qBound
    linarith only [qReal]
  have inner (i : ℕ × ℕ) (iMember : i ∈ highAtoms n) :
      ‖∑ q ∈ moduli i, (exactNearAtom n i q - smoothedNearAtom n i q)‖ ≤ T * C := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ moduli i, C := sum_le_sum (individual i iMember)
      _ ≤ ∑ _ ∈ (atomStep i).divisors, C :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => CNonnegative)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (tBound _ ((atomStep_range iMember).2.trans cuts.2.2.2)) CNonnegative
  unfold exactNearPair smoothedNearPair
  rw [← sum_sub_distrib]
  simp only [← mul_sub, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ highAtoms n, ‖atomWeight i‖ * (T * C) := by
      refine sum_le_sum fun i membership => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (inner i membership) (norm_nonneg _)
    _ = (∑ i ∈ highAtoms n, ‖atomWeight i‖) * (T * C) := (sum_mul _ _ _).symm
    _ ≤ ((maximumStep n : ℝ) * W) * (T * C) :=
      mul_le_mul_of_nonneg_right (sum_atomWeight_le n wBound) (mul_nonneg TNonnegative CNonnegative)
    _ = _ := by unfold C radiusError; ring


end
end SixCellLowNearPair

end

section

open Finset ArithmeticFunction DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters DyadicMixedB4Geometric
open SixCellLowScale SixCellLowHighAtoms SixCellLowLowBand SixCellLowPairIntegral
open DyadicMixedB4KernelControl SixCellLowNearPair DyadicMixedB4PrimitiveAt

namespace SixCellLowPrimitiveNearPair

noncomputable section

def primitiveNearAtom (n : ℕ) (i : ℕ × ℕ) (q : ℕ) : ℂ := ∑ a ∈ Ioc (cutoffU n) (lowCut n),
  (lowMoebiusWeight (cutoffU n) a : ℂ) *
    ∑ b ∈ Ioc (cutoffU n) (n / a), (Λ b : ℂ) * (primitiveAt q n a b *
      (windowKernel n (maximumStep n) (cutoffB n) (cutoffH n) q (atomStep i) (atomLower n i) (atomUpper n i)
        (((((a * b : ℕ) : ℤ) - (n : ℤ)) : ℝ)) : ℂ))

def primitiveNearPair (n : ℕ) : ℂ := ∑ i ∈ highAtoms n, atomWeight i *
  ∑ q ∈ (atomStep i).divisors.filter (fun q => cutoffR n < q), primitiveNearAtom n i q

set_option maxHeartbeats 800000 in
theorem norm_smoothedNearAtom_sub_primitive_le (n : ℕ) (i : ℕ × ℕ) (q : ℕ) (nPositive : 0 < n)
    (qLower : 1 < q) (qBound : q ≤ n) {T : ℝ} (TNonnegative : 0 ≤ T)
    (tBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖smoothedNearAtom n i q - primitiveNearAtom n i q‖ ≤
      (16 * (lowCut n : ℝ) * T ^ 2 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n) / (atomStep i : ℝ) * q := by
  let V : ℝ := 16 / (atomStep i : ℝ)
  let E : ℝ := (V * ((q : ℝ) * (1 + T))) * (T * (Nat.log 2 n : ℝ) * Real.log n)
  have logNonnegative : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast nPositive)
  have VNonnegative : 0 ≤ V := by unfold V; positivity
  have ENonnegative : 0 ≤ E := by unfold E; positivity
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have lowBound : lowCut n ≤ n := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le nLower (by norm_num))
  let K (a b : ℕ) := (windowKernel n (maximumStep n) (cutoffB n) (cutoffH n) q
    (atomStep i) (atomLower n i) (atomUpper n i) (((((a * b : ℕ) : ℤ) - (n : ℤ)) : ℝ)) : ℂ)
  have boundAt (a : ℕ) : ‖∑ b ∈ Ioc (cutoffU n) (n / a), (Λ b : ℂ) *
      ((ramanujan q (((a * b : ℕ) : ℤ) - (n : ℤ)) - primitiveAt q n a b) * K a b)‖ ≤ E := by
    have within : Ioc (cutoffU n) (n / a) ⊆ Icc 1 n := by
      intro b member
      obtain ⟨lower, upper⟩ := mem_Ioc.mp member
      exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt lower, upper.trans (Nat.div_le_self n a)⟩
    have kernelBound (b : ℕ) (_ : b ∈ Ioc (cutoffU n) (n / a)) : ‖K a b‖ ≤ V := by
      unfold K V
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_windowKernel_le _ _ _ _ _ _ _ _ _
    have estimate := norm_mangoldt_replacement_le qLower nPositive a _ within (K a) VNonnegative kernelBound
    refine estimate.trans ?_
    unfold E
    have rBound : reducedModulus q a ≤ n := (Nat.div_le_self q (a.gcd q)).trans qBound
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_right (tBound n le_rfl) 1) (Nat.cast_nonneg _)) VNonnegative
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (tBound _ rBound) (Nat.cast_nonneg _)) logNonnegative
    · positivity
    · positivity
  rw [smoothedNearAtom_hyperbola n i q nPositive]
  unfold primitiveNearAtom smoothKernelFactor
  rw [← sum_sub_distrib]
  simp only [← mul_sub, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Ioc (cutoffU n) (lowCut n), T * E := by
      refine sum_le_sum fun a member => ?_
      have within := (mem_Ioc.mp member).2.trans lowBound
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((abs_lowMoebiusWeight_le (cutoffU n) a).trans (tBound a within))
        (by simpa only [Int.cast_sub, sub_mul, K] using boundAt a) (norm_nonneg _) TNonnegative
    _ ≤ ∑ _ ∈ Icc 1 (lowCut n), T * E := by
      refine sum_le_sum_of_subset_of_nonneg (fun a member => ?_) (fun _ _ _ => mul_nonneg TNonnegative ENonnegative)
      obtain ⟨lower, upper⟩ := mem_Ioc.mp member
      exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt lower, upper⟩
    _ = _ := by unfold E V; rw [sum_const, nsmul_eq_mul]; simp; ring

theorem norm_smoothedNearPair_sub_primitive_le (n : ℕ) (nPositive : 0 < n) {T W : ℝ}
    (TNonnegative : 0 ≤ T) (tBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (wBound : ∀ u ∈ Icc 1 (maximumStep n),
      (∑ i ∈ (highAtoms n).filter (fun i => atomStep i = u), ‖atomWeight i‖) ≤ W) :
    ‖smoothedNearPair n - primitiveNearPair n‖ ≤
      (16 * (lowCut n : ℝ) * T ^ 3 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n) *
        ((maximumStep n : ℝ) * W) := by
  let C : ℝ := 16 * (lowCut n : ℝ) * T ^ 2 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n
  let moduli (i : ℕ × ℕ) := (atomStep i).divisors.filter (fun q => cutoffR n < q)
  have logNonnegative : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast nPositive)
  have CNonnegative : 0 ≤ C := by unfold C; positivity
  have cutoffs := cutoffs_ordered n nPositive
  have inner (i : ℕ × ℕ) (membership : i ∈ highAtoms n) :
      ‖∑ q ∈ moduli i, (smoothedNearAtom n i q - primitiveNearAtom n i q)‖ ≤ C * T := by
    obtain ⟨positive, upper⟩ := atomStep_range membership
    have within : atomStep i ≤ n := upper.trans cutoffs.2.2.2
    have stepPositive : (0 : ℝ) < atomStep i := by exact_mod_cast positive
    have qBound (q : ℕ) (member : q ∈ moduli i) : q ≤ atomStep i :=
      Nat.le_of_dvd positive (Nat.dvd_of_mem_divisors (mem_filter.mp member).1)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ q ∈ moduli i, C / (atomStep i : ℝ) * (q : ℝ) := by
        exact sum_le_sum fun q member => norm_smoothedNearAtom_sub_primitive_le n i q nPositive
          (cutoffs.1.trans_lt (mem_filter.mp member).2) ((qBound q member).trans within) TNonnegative tBound
      _ ≤ ∑ _ ∈ moduli i, C := by
        refine sum_le_sum fun q member => ?_
        calc
          _ ≤ C / (atomStep i : ℝ) * (atomStep i : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast qBound q member) (by positivity)
          _ = _ := div_mul_cancel₀ _ stepPositive.ne'
      _ ≤ ∑ _ ∈ (atomStep i).divisors, C :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => CNonnegative)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_right (tBound _ within) CNonnegative
  unfold smoothedNearPair primitiveNearPair
  rw [← sum_sub_distrib]
  simp only [← mul_sub, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ highAtoms n, ‖atomWeight i‖ * (C * T) := by
      refine sum_le_sum fun i member => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (inner i member) (norm_nonneg _)
    _ = (∑ i ∈ highAtoms n, ‖atomWeight i‖) * (C * T) := (sum_mul _ _ _).symm
    _ ≤ ((maximumStep n : ℝ) * W) * (C * T) :=
      mul_le_mul_of_nonneg_right (sum_atomWeight_le n wBound) (mul_nonneg CNonnegative TNonnegative)
    _ = _ := by unfold C; ring


end
end SixCellLowPrimitiveNearPair

end

section

open Finset SixCellLowScale DyadicMixedB4ArcGeometry
open DyadicMixedB4BilinearEnergy DyadicMixedB4BilinearBlock DyadicMixedB4BlockModulus
open SixCellLowHighAtoms SixCellLowLowBand SixCellLowPairIntegral SixCellLowPrimitiveNearPair
open DyadicMixedB4ModulusAggregate SixCellLowDyadicPartition SixCellLowGcdSeries
open SixCellLowEnergyTail SixCellLowTailScale SixCellLowTailAggregate

namespace SixCellLowNearMain

noncomputable section

def shortIndices (n k : ℕ) : Finset ℕ :=
  (Ioc (cutoffU n) (lowCut n)).filter (fun a => Nat.log 2 a = k)

def primitiveDyadPair (n k : ℕ) : ℂ :=
  ∑ i ∈ highAtoms n, atomWeight i * ∑ q ∈ (atomStep i).divisors.filter (fun q => cutoffR n < q),
    primitiveBlock n (maximumStep n) (cutoffB n) (cutoffH n) q (atomStep i) (atomLower n i) (atomUpper n i)
      (cutoffU n) (shortIndices n k) (fun a => (lowMoebiusWeight (cutoffU n) a : ℂ))

theorem lowCut_le (n : ℕ) (nPositive : 0 < n) : lowCut n ≤ n :=
  Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast nPositive) (by norm_num))

theorem primitiveNearPair_eq_sum_dyads (n : ℕ) (nPositive : 0 < n) :
    primitiveNearPair n = ∑ k ∈ dyadicIndices n, primitiveDyadPair n k := by
  let Q (i : ℕ × ℕ) := (atomStep i).divisors.filter (fun q => cutoffR n < q)
  let F (i : ℕ × ℕ) (q k : ℕ) := primitiveBlock n (maximumStep n) (cutoffB n) (cutoffH n) q
    (atomStep i) (atomLower n i) (atomUpper n i) (cutoffU n) (shortIndices n k)
    (fun a => (lowMoebiusWeight (cutoffU n) a : ℂ))
  have each (i : ℕ × ℕ) (q : ℕ) : primitiveNearAtom n i q = ∑ k ∈ dyadicIndices n, F i q k := by
    unfold primitiveNearAtom F shortIndices primitiveBlock
    exact dyadic_sum_partition _ n (fun a member => (mem_Ioc.mp member).2.trans (lowCut_le n nPositive)) _
  calc
    _ = ∑ i ∈ highAtoms n, atomWeight i * ∑ q ∈ Q i, ∑ k ∈ dyadicIndices n, F i q k := by
      unfold primitiveNearPair
      simp only [each, Q]
    _ = ∑ i ∈ highAtoms n, ∑ k ∈ dyadicIndices n, atomWeight i * ∑ q ∈ Q i, F i q k := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm, mul_sum]
    _ = _ := sum_comm

theorem atomWeight_bound (n : ℕ) (nPositive : 0 < n) {T : ℝ} (TNonnegative : 0 ≤ T)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ∀ u ∈ Icc 1 (maximumStep n),
      (∑ i ∈ (highAtoms n).filter (fun i => atomStep i = u), ‖atomWeight i‖) ≤ T * logBudget n := by
  intro u member
  have nonnegativeLog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast nPositive)
  have uWithin : u ≤ n := (mem_Icc.mp member).2.trans (cutoffs_ordered n nPositive).2.2.2
  exact (sum_atomWeight_fibre_le nPositive (mem_Icc.mp member).1).trans
    (mul_le_mul (divisorBound u uWithin) (log_le_logBudget nPositive le_rfl) nonnegativeLog TNonnegative)

set_option maxHeartbeats 900000 in
theorem norm_primitiveDyadPair_le (n k : ℕ) (nLower : 2 ≤ n) {T : ℝ} (TNonnegative : 0 ≤ T)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖primitiveDyadPair n k‖ ≤
      2457600 * gcdSeriesConstant * T ^ 5 * logBudget n ^ 6 * (n : ℝ) ^ (63 / 64 : ℝ) := by
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have constantNonnegative : 0 ≤ 2457600 * gcdSeriesConstant * T ^ 5 * logBudget n ^ 6 *
      (n : ℝ) ^ (63 / 64 : ℝ) := by
    have := gcdSeriesConstant_nonnegative
    positivity
  by_cases nonempty : (shortIndices n k).Nonempty
  · let A := dyadicBase k
    let U := cutoffU n
    let M := maximumStep n
    let R := cutoffR n
    let G := Icc 1 (2 * A)
    let D := Icc 1 M
    let energy := blockEnergy n A U
    let w (a : ℕ) := (lowMoebiusWeight U a : ℂ)
    let C := T ^ 2 * (16 + 24 * Real.log ((n : ℝ) + 1))
    let Q (i : ℕ × ℕ) := (atomStep i).divisors.filter (fun q => R < q)
    let cost := conductorCost G D n.divisors energy
    let W := T * logBudget n
    have nPositive : 0 < n := by omega
    have aPositive := dyadicBase_positive k
    have CNonnegative : 0 ≤ C := by
      unfold C
      have := Real.log_nonneg (show 1 ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n])
      positivity
    have indicesRange : shortIndices n k ⊆ Ico A (2 * A) := by
      intro a member
      obtain ⟨within, equality⟩ := mem_filter.mp member
      exact mem_dyadicInterval ((Nat.zero_le _).trans_lt (mem_Ioc.mp within).1) equality
    have aUpper : A ≤ lowCut n := by
      obtain ⟨a, member⟩ := nonempty
      exact (mem_Ico.mp (indicesRange member)).1.trans (mem_Ioc.mp (mem_filter.mp member).1).2
    have uLower : U < 2 * A := by
      obtain ⟨a, member⟩ := nonempty
      exact (mem_Ioc.mp (mem_filter.mp member).1).1.trans (mem_Ico.mp (indicesRange member)).2
    obtain ⟨rPositive, rB, bM, mN⟩ := cutoffs_ordered n nPositive
    have mPositive : 0 < M := rPositive.trans (rB.trans bM)
    have radiusUpper : radius M ≤ 1 := by
      have mReal : (1 : ℝ) ≤ M := by exact_mod_cast mPositive
      unfold radius
      apply (div_le_one (by positivity)).mpr
      exact (one_le_pow₀ mReal).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    have wBound (a : ℕ) (member : a ∈ shortIndices n k) : ‖w a‖ ≤ T := by
      unfold w
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_lowMoebiusWeight_le U a).trans
        (divisorBound a ((mem_Ioc.mp (mem_filter.mp member).1).2.trans (lowCut_le n nPositive)))
    have each (i : ℕ × ℕ) (iMember : i ∈ highAtoms n) (q : ℕ) (qMember : q ∈ Q i) :
        ‖primitiveBlock n M (cutoffB n) (cutoffH n) q (atomStep i) (atomLower n i) (atomUpper n i)
          U (shortIndices n k) w‖ ≤ C / (atomStep i : ℝ) * cost q := by
      obtain ⟨divisor, _⟩ := mem_filter.mp qMember
      obtain ⟨positive, bound⟩ := atomStep_range iMember
      exact norm_primitiveBlock_le n M (cutoffB n) (cutoffH n) q (atomStep i) (atomLower n i) (atomUpper n i)
        U A nPositive aPositive (Nat.pos_of_mem_divisors divisor)
        ((Nat.le_of_dvd positive (Nat.dvd_of_mem_divisors divisor)).trans bound) mN
        radiusUpper (shortIndices n k) indicesRange w TNonnegative wBound divisorBound
    have WNonnegative : 0 ≤ W := mul_nonneg TNonnegative BNonnegative
    have weightBound := atomWeight_bound n nPositive TNonnegative divisorBound
    have mainBound := sum_weighted_moduli_le (highAtoms n) atomStep (fun i => ‖atomWeight i‖)
      R M mPositive WNonnegative (fun _ member => mem_Icc.mpr (atomStep_range member)) weightBound
      G D n.divisors energy (fun _ member => (mem_Icc.mp member).1) (fun _ member => (mem_Icc.mp member).1)
      (fun _ member => Nat.pos_of_mem_divisors member) (fun g _ d _ => blockEnergy_nonnegative n A U g d)
    have tailBound := sum_energy_tails_le nLower aPositive aUpper uLower TNonnegative divisorBound
    let tail := ∑ g ∈ G, ∑ d ∈ D, ∑ f ∈ n.divisors, tailWeight R g f d * energy g d
    have logPlus : Real.log ((n : ℝ) + 1) ≤ logBudget n :=
      (Real.log_le_log (by positivity) (by linarith)).trans (le_add_of_nonneg_left zero_le_one)
    have CBound : C ≤ 40 * T ^ 2 * logBudget n := by
      unfold C
      calc
        _ ≤ T ^ 2 * (40 * logBudget n) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          linarith only [logPlus, one_le_logBudget n]
        _ = _ := by ring
    have mLogNonnegative : 0 ≤ 1 + Real.log (M : ℝ) :=
      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast mPositive)))
    have tailNonnegative : 0 ≤ tail :=
      sum_nonneg fun g _ => sum_nonneg fun d _ => sum_nonneg fun f _ =>
        mul_nonneg (tailWeight_nonnegative _ _ _ _) (blockEnergy_nonnegative _ _ _ _ _)
    unfold primitiveDyadPair
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ highAtoms n, ‖atomWeight i‖ * ∑ q ∈ Q i, C / (atomStep i : ℝ) * cost q := by
        refine sum_le_sum fun i member => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum (each i member))) (norm_nonneg _)
      _ = C * (∑ i ∈ highAtoms n, (‖atomWeight i‖ / (atomStep i : ℝ)) * ∑ q ∈ Q i, cost q) := by
        conv_rhs => rw [mul_sum]
        refine sum_congr rfl fun _ _ => ?_
        rw [← mul_sum]
        ring
      _ ≤ C * ((W * (1 + Real.log (M : ℝ))) * tail) :=
        mul_le_mul_of_nonneg_left mainBound CNonnegative
      _ ≤ (40 * T ^ 2 * logBudget n) * ((W * logBudget n) *
          (61440 * gcdSeriesConstant * T ^ 2 * logBudget n ^ 3 * (n : ℝ) ^ (63 / 64 : ℝ))) := by
        apply mul_le_mul CBound _ (mul_nonneg (mul_nonneg WNonnegative mLogNonnegative) tailNonnegative)
          (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (one_add_log_step_le n nPositive) WNonnegative)
          tailBound tailNonnegative (mul_nonneg WNonnegative BNonnegative)
      _ = _ := by unfold W; ring
  · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
    simp [primitiveDyadPair, empty, primitiveBlock, constantNonnegative]

theorem norm_primitiveNearPair_le (n : ℕ) (nLower : 2 ≤ n) {T : ℝ} (TNonnegative : 0 ≤ T)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖primitiveNearPair n‖ ≤
      12288000 * gcdSeriesConstant * T ^ 5 * logBudget n ^ 7 * (n : ℝ) ^ (63 / 64 : ℝ) := by
  let C := 2457600 * gcdSeriesConstant * T ^ 5 * logBudget n ^ 6 * (n : ℝ) ^ (63 / 64 : ℝ)
  have logNonnegative : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have CNonnegative : 0 ≤ C := by unfold C; have := gcdSeriesConstant_nonnegative; positivity
  rw [primitiveNearPair_eq_sum_dyads n (by omega)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ dyadicIndices n, C :=
      sum_le_sum fun k _ => norm_primitiveDyadPair_le n k nLower TNonnegative divisorBound
    _ = ((Nat.log 2 n : ℝ) + 1) * C := by simp [dyadicIndices, nsmul_eq_mul]
    _ ≤ (5 * logBudget n) * C := mul_le_mul_of_nonneg_right (natLog_succ_le nLower le_rfl) CNonnegative
    _ = _ := by unfold C; ring


end
end SixCellLowNearMain

end
