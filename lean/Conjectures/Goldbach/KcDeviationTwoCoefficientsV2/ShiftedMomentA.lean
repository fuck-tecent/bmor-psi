import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationTwoCoefficientsV2.ShiftedSobolevAB

namespace KcTwoCoeff

open scoped BigOperators Classical
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

lemma intervalIntegrable_shifted_S_AB {N σ a b η : ℝ} {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hNA : 3 ≤ N / (A : ℝ)) (hNB : 3 ≤ N / (B : ℝ)) (n : ℕ) :
    IntervalIntegrable (fun y : ℝ => smoothBoxHat σ a b y *
      ∫ x : AddCircle (1 : ℝ),
        positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
          positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) *
          fourier (-(n : ℤ)) x ∂haarAddCircle)
      volume (-η) η := by
  have hc : Continuous (fun y : ℝ => ∫ x : AddCircle (1 : ℝ),
      positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
        positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) *
        fourier (-(n : ℤ)) x ∂haarAddCircle) := by
    have heq : (fun y : ℝ => ∫ x : AddCircle (1 : ℝ),
        positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
          positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) *
          fourier (-(n : ℤ)) x ∂haarAddCircle) =
        fun y : ℝ => ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          if A * p + B * q = n then
            mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) q *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ))
          else 0 := funext (shifted_mangoldt_fourier_coeff_AB hA hB hNA hNB n)
    rw [heq]
    have hcsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ), (∀ i ∈ s, Continuous (f i)) →
        Continuous (fun y => ∑ i ∈ s, f i y) := fun s f hf => by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine hcsum _ _ fun p _ => hcsum _ _ fun q _ => ?_
    by_cases h : A * p + B * q = n
    · simp only [h, ↓reduceIte]; fun_prop
    · simp only [h, ↓reduceIte]; exact continuous_const
  exact (smoothBoxHat_continuous.mul hc).intervalIntegrable _ _

lemma intervalIntegrable_shifted_Jcore_AB {N σ a b : ℝ} {A B Q0 Q_A Q_B n : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hAB : Nat.Coprime A B) (hAn : Nat.Coprime A n) (hBn : Nat.Coprime B n)
    (hN : 3000 ≤ N) (hQ0 : 1 ≤ Q0) (hQ0A : Q0 ≤ Q_A) (hQ0B : Q0 ≤ Q_B)
    (h3A : 3 * (A : ℝ) * (Q_A : ℝ) ^ 2 ≤ N) (h3B : 3 * (B : ℝ) * (Q_B : ℝ) ^ 2 ≤ N)
    (h4A : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (Q_B : ℝ))
    (hNA_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_A : ℝ) * ((max Q_A Q_B : ℕ) : ℝ))
    (hNB_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_B : ℝ) * ((max Q_A Q_B : ℕ) : ℝ)) :
    let Qmax := max Q_A Q_B
    let η1 := 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ))
    let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
    IntervalIntegrable (fun y : ℝ => smoothBoxHat σ a b y *
      ∫ x : AddCircle (1 : ℝ),
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcCore (N / (B : ℝ)) Q0 wB (B • x) * fourier (-(n : ℤ)) x ∂haarAddCircle)
      volume (-η1) η1 := by
  dsimp only
  set Qmax := max Q_A Q_B
  set η1 : ℝ := 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ))
  let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
  let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
  have hN0 : 0 < N := by linarith
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have hQmax_pos : (0 : ℝ) < (Qmax : ℝ) := by
    have : (1 : ℝ) ≤ (Q_B : ℝ) := by exact_mod_cast (hQ0.trans hQ0B)
    have : (Q_B : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast le_max_right Q_A Q_B
    linarith
  have hη1_pos : 0 < η1 := by dsimp [η1]; positivity
  let condS : Finset ℕ → Prop := fun s =>
    modulusOf s / Nat.gcd (modulusOf s) A ≤ Q0 ∧ modulusOf s / Nat.gcd (modulusOf s) B ≤ Q0
  have hsum_ii : IntervalIntegrable (∑ s ∈ (primesThrough Q0).powerset, fun y : ℝ =>
      if condS s then
        ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) * (localProduct (A * B * n) s : ℂ) *
          (smoothBoxHat σ a b y *
            shiftedArcIntegral2 N (wA (modulusOf s / Nat.gcd (modulusOf s) A) / (A : ℝ))
              (wB (modulusOf s / Nat.gcd (modulusOf s) B) / (B : ℝ)) n y)
      else 0) volume (-η1) η1 := by
    refine IntervalIntegrable.sum _ fun s _ => ?_
    split_ifs with hcs
    · have hh2_nn : 0 ≤ wB (modulusOf s / Nat.gcd (modulusOf s) B) / (B : ℝ) := by dsimp [wB]; positivity
      have hdom : IntervalIntegrable (fun y : ℝ =>
          (1 / ((A : ℝ) * (B : ℝ))) * |localProduct (A * B * n) s| * (Real.pi * N) *
            ‖smoothBoxHat σ a b y‖) volume (-η1) η1 :=
        (smoothBoxHat_continuous.norm.intervalIntegrable (-η1) η1).const_mul _
      refine hdom.mono_fun'
        ((aestronglyMeasurable_const.mul
          (smoothBoxHat_continuous.aestronglyMeasurable.mul
            (shiftedArcIntegral2_aestronglyMeasurable hh2_nn))).restrict)
        (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / ((A : ℝ) * (B : ℝ)))]
      have h1 := norm_shiftedArcIntegral2_le (h1 := wA (modulusOf s / Nat.gcd (modulusOf s) A) / (A : ℝ)) (n := n) hN0 hh2_nn y
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (smoothBoxHat σ a b y))
      have h3 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (by positivity : 0 ≤ 1 / ((A : ℝ) * (B : ℝ))) (abs_nonneg (localProduct (A * B * n) s)))
      linarith
    · exact intervalIntegrable_const
  refine hsum_ii.congr fun y hy => ?_
  rw [Finset.sum_apply]
  rw [Set.uIoc_of_le (by linarith : -η1 ≤ η1)] at hy
  have hy_abs : |y| ≤ η1 := abs_le.mpr ⟨hy.1.le, hy.2⟩
  rw [integral_arcCore_shifted_AB_fourier hA hB hAB hAn hBn hN hQ0 hQ0A hQ0B h3A h3B h4A hNA_w hNB_w hy_abs]
  rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by dsimp only [condS, wA, wB]; split_ifs <;> ring

lemma integral_shifted_sub_fourier_AB {N : ℝ} {A B Q0 n : ℕ} {wA wB : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hNA : 3 ≤ N / (A : ℝ)) (hNB : 3 ≤ N / (B : ℝ)) (y : ℝ) :
    (∫ x : AddCircle (1 : ℝ),
      (positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
          positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcCore (N / (B : ℝ)) Q0 wB (B • x)) * fourier (-(n : ℤ)) x ∂haarAddCircle) =
    (∫ x : AddCircle (1 : ℝ),
      positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
        positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) *
        fourier (-(n : ℤ)) x ∂haarAddCircle) -
    (∫ x : AddCircle (1 : ℝ),
      arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
        arcCore (N / (B : ℝ)) Q0 wB (B • x) * fourier (-(n : ℤ)) x ∂haarAddCircle) := by
  have hNA0 : 0 < N / (A : ℝ) := by linarith
  have hNB0 : 0 < N / (B : ℝ) := by linarith
  have hSA_cont : Continuous (positiveFrequencySeries (mangoldtWeight (N / (A : ℝ)))) :=
    series_continuous (mangoldtWeight_summable (by linarith))
  have hSB_cont : Continuous (positiveFrequencySeries (mangoldtWeight (N / (B : ℝ)))) :=
    series_continuous (mangoldtWeight_summable (by linarith))
  have hSA2 : MemLp (fun x : AddCircle (1 : ℝ) =>
      positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ))))) 2 haarAddCircle := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hSA_cont.continuousOn
    exact ((MemLp.of_bound hSA_cont.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => hM x (Set.mem_univ x))).comp_measurePreserving
      (measurePreserving_nsmul_haarAddCircle hA)).comp_measurePreserving
      (MeasureTheory.measurePreserving_add_right haarAddCircle _)
  have hSB2 : MemLp (fun x : AddCircle (1 : ℝ) =>
      positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x)) 2 haarAddCircle := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hSB_cont.continuousOn
    exact (MemLp.of_bound hSB_cont.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => hM x (Set.mem_univ x))).comp_measurePreserving
      (measurePreserving_nsmul_haarAddCircle hB)
  have hJA2 : MemLp (fun x : AddCircle (1 : ℝ) =>
      arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ))))) 2 haarAddCircle :=
    ((arcCore_memLp hNA0 Q0 wA 2).comp_measurePreserving
      (measurePreserving_nsmul_haarAddCircle hA)).comp_measurePreserving
      (MeasureTheory.measurePreserving_add_right haarAddCircle _)
  have hJB2 : MemLp (fun x : AddCircle (1 : ℝ) =>
      arcCore (N / (B : ℝ)) Q0 wB (B • x)) 2 haarAddCircle :=
    (arcCore_memLp hNB0 Q0 wB 2).comp_measurePreserving (measurePreserving_nsmul_haarAddCircle hB)
  have hSS_int : Integrable (fun x : AddCircle (1 : ℝ) =>
      positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
        positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) *
        fourier (-(n : ℤ)) x) haarAddCircle := by
    have hp1 := hSA2.integrable_mul hSB2
    refine hp1.norm.mono' (hp1.aestronglyMeasurable.mul (fourier (-(n : ℤ))).continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.mul_apply]; rw [norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one]
  have hJJ_int : Integrable (fun x : AddCircle (1 : ℝ) =>
      arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
        arcCore (N / (B : ℝ)) Q0 wB (B • x) * fourier (-(n : ℤ)) x) haarAddCircle := by
    have hp1 := hJA2.integrable_mul hJB2
    refine hp1.norm.mono' (hp1.aestronglyMeasurable.mul (fourier (-(n : ℤ))).continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.mul_apply]; rw [norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one]
  have hrew : (fun x : AddCircle (1 : ℝ) =>
      (positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
          positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcCore (N / (B : ℝ)) Q0 wB (B • x)) * fourier (-(n : ℤ)) x) =
      fun x =>
        positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
          positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) * fourier (-(n : ℤ)) x -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcCore (N / (B : ℝ)) Q0 wB (B • x) * fourier (-(n : ℤ)) x := by ext x; ring
  rw [hrew, integral_sub hSS_int hJJ_int]

lemma intervalIntegrable_shifted_diff_term_AB {N σ a b c : ℝ} {A B Q0 Q_A Q_B n : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hAB : Nat.Coprime A B) (hAn : Nat.Coprime A n) (hBn : Nat.Coprime B n)
    (hNA : 3 ≤ N / (A : ℝ)) (hNB : 3 ≤ N / (B : ℝ))
    (hN : 3000 ≤ N) (hQ0 : 1 ≤ Q0) (hQ0A : Q0 ≤ Q_A) (hQ0B : Q0 ≤ Q_B)
    (h3A : 3 * (A : ℝ) * (Q_A : ℝ) ^ 2 ≤ N) (h3B : 3 * (B : ℝ) * (Q_B : ℝ) ^ 2 ≤ N)
    (h4A : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (Q_B : ℝ))
    (hNA_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_A : ℝ) * ((max Q_A Q_B : ℕ) : ℝ))
    (hNB_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_B : ℝ) * ((max Q_A Q_B : ℕ) : ℝ)) :
    let Qmax := max Q_A Q_B
    let η1 := 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ))
    let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
    IntervalIntegrable (fun y : ℝ =>
      (c : ℂ) * (smoothBoxHat σ a b y *
        ∫ x : AddCircle (1 : ℝ),
          (positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
              positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) -
            arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
              arcCore (N / (B : ℝ)) Q0 wB (B • x)) * fourier (-(n : ℤ)) x ∂haarAddCircle))
      volume (-η1) η1 := by
  dsimp only
  set Qmax := max Q_A Q_B
  set η1 : ℝ := 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ))
  let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
  let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
  have hS := intervalIntegrable_shifted_S_AB (σ := σ) (a := a) (b := b) (η := η1) hA hB hNA hNB n
  have hJ := intervalIntegrable_shifted_Jcore_AB (σ := σ) (a := a) (b := b) (n := n)
    hA hB hAB hAn hBn hN hQ0 hQ0A hQ0B h3A h3B h4A hNA_w hNB_w
  refine ((hS.sub hJ).const_mul (c : ℂ)).congr fun y _ => ?_
  change (c : ℂ) * (_ - _) = _
  rw [← mul_sub, ← integral_shifted_sub_fourier_AB (Q0 := Q0) (wA := wA) (wB := wB) hA hB hNA hNB y]

private lemma q0_sigma_eta_ge_sqrtL {K_err N ϑ : ℝ} {A B Q0 Qmax m : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hAB_le : (A : ℝ) * (B : ℝ) ≤ N ^ (1 / 50 : ℝ))
    (hK_pos : 10 ^ 6 ≤ K_err) (hN_ge : max (10 ^ 30 : ℝ) (K_err ^ (64 : ℕ)) ≤ N)
    (hϑ0 : N ^ (-1 / 10 : ℝ) ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (hm_pos_r : (0 : ℝ) < (m : ℝ))
    (hQ0_pos : (0 : ℝ) < (Q0 : ℝ)) (hQmax_pos : (0 : ℝ) < (Qmax : ℝ))
    (hQmax_le_sqN : (Qmax : ℝ) ≤ Real.sqrt N)
    (hm14_gt : (10 ^ 6 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 * (1 / ϑ) * Real.log (2 / ϑ) *
      (Real.log (3 * N)) ^ (3 / 2 : ℝ) < (m : ℝ) ^ (1 / 4 : ℝ))
    (hQ0_ub : (Q0 : ℝ) ≤ N ^ (1 / 4 : ℝ) ∨
      (Q0 : ℝ) ≤ 2 * ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))) :
    let R := Real.sqrt (2 * Real.log (64 / ϑ))
    let σ := ϑ * N / (64 * R)
    let η1 := 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ))
    Real.sqrt (Real.log (3 * N)) ≤ σ * η1 := by
  intro R σ η1
  have hN1030 : (10 ^ 30 : ℝ) ≤ N := (le_max_left _ _).trans hN_ge
  have hN0 : 0 < N := by linarith
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hϑ0
  have hL_ge1 : 1 ≤ Real.log (3 * N) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hLϑ : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ_pos hϑ1
  have hR_ge1 : 1 ≤ R := by
    have h64 : (2 : ℝ) ≤ 64 / ϑ := by rw [le_div_iff₀ hϑ_pos]; linarith
    have hlg : (1 / 2 : ℝ) ≤ Real.log (64 / ϑ) := by linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h64]
    exact Real.le_sqrt (by norm_num) (by linarith) |>.mpr (by linarith)
  have hR_pos : 0 < R := by linarith
  have hR_le_5 : R ≤ 5 * Real.sqrt (Real.log (2 / ϑ)) := sqrt_log64_le hϑ_pos hϑ1
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  rcases hQ0_ub with h1 | h2
  · have hden_le : 128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ) ≤
        128 * ((A : ℝ) * (B : ℝ)) ^ 2 * N ^ (3 / 4 : ℝ) := by
      calc 128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ)
          ≤ 128 * ((A : ℝ) * (B : ℝ)) ^ 2 * N ^ (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            have ha : 128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) ≤ 128 * ((A : ℝ) * (B : ℝ)) ^ 2 * N ^ (1 / 4 : ℝ) := by
              have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 128 * ((A : ℝ) * (B : ℝ)) ^ 2); linarith
            exact mul_le_mul ha hQmax_le_sqN (Nat.cast_nonneg Qmax) (by positivity)
        _ = 128 * ((A : ℝ) * (B : ℝ)) ^ 2 * N ^ (3 / 4 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hN0]; norm_num
    have hR_le_2L : R ≤ 2 * Real.log (3 * N) := by
      have h64 : 64 / ϑ ≤ 3 * N := by
        have h1' : 64 / ϑ ≤ 64 * N ^ (1 / 10 : ℝ) := by
          rw [div_le_iff₀ hϑ_pos]
          have := mul_le_mul_of_nonneg_left hϑ0 (by positivity : 0 ≤ 64 * N ^ (1 / 10 : ℝ))
          have hm : 64 * N ^ (1 / 10 : ℝ) * N ^ (-1 / 10 : ℝ) = 64 := by
            rw [mul_assoc, ← Real.rpow_add hN0]; norm_num
          linarith
        have hN910 : (64 : ℝ) ≤ N ^ (9 / 10 : ℝ) := by
          have h10 : (64 : ℝ) ^ (10 : ℝ) ≤ N ^ (9 : ℝ) := by
            rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have h64_10 : (64 : ℝ) ^ (10 : ℕ) ≤ (10 ^ 30 : ℝ) := by norm_num
            have hN9 : (10 ^ 30 : ℝ) ≤ N ^ (9 : ℕ) := hN1030.trans (le_self_pow₀ (by linarith) (by omega))
            linarith
          calc (64 : ℝ) = ((64 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (N ^ (9 : ℝ)) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
            _ = N ^ (9 / 10 : ℝ) := by rw [← Real.rpow_mul hN0.le]; norm_num
        have hmul := mul_le_mul_of_nonneg_right hN910 (Real.rpow_nonneg hN0.le (1 / 10 : ℝ))
        rw [← Real.rpow_add hN0] at hmul; norm_num at hmul; linarith
      have hlg : Real.log (64 / ϑ) ≤ Real.log (3 * N) := Real.log_le_log (by positivity) h64
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hlg, hL_ge1]⟩
    have hL_N164 : Real.log (3 * N) ≤ 128 * N ^ (1 / 64 : ℝ) := by
      have h1' := log_le_rpow_div (x := 3 * N) (ε := 1 / 64) (by positivity) (by norm_num)
      have h3 : (3 : ℝ) ^ (1 / 64 : ℝ) ≤ 2 := by
        have : (3 : ℝ) ≤ (2 : ℝ) ^ (64 : ℝ) := by
          rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        calc (3 : ℝ) ^ (1 / 64 : ℝ) ≤ ((2 : ℝ) ^ (64 : ℝ)) ^ (1 / 64 : ℝ) := Real.rpow_le_rpow (by norm_num) this (by norm_num)
          _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      rw [Real.mul_rpow (by norm_num) hN0.le] at h1'
      nlinarith only [h1', h3, Real.rpow_nonneg hN0.le (1 / 64 : ℝ)]
    have hAB2 : ((A : ℝ) * (B : ℝ)) ^ 2 ≤ N ^ (1 / 25 : ℝ) := by
      calc ((A : ℝ) * (B : ℝ)) ^ 2 ≤ (N ^ (1 / 50 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hAB_le 2
        _ = N ^ (1 / 25 : ℝ) := by rw [← Real.rpow_natCast (N ^ (1 / 50 : ℝ)) 2, ← Real.rpow_mul hN0.le]; norm_num
    have hK_le : K_err ≤ N ^ (1 / 64 : ℝ) := by
      have h1' : K_err ^ (64 : ℝ) ≤ N := by
        rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (le_max_right _ _).trans hN_ge
      calc K_err = (K_err ^ (64 : ℝ)) ^ (1 / 64 : ℝ) := by rw [← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ N ^ (1 / 64 : ℝ) := Real.rpow_le_rpow (by positivity) h1' (by norm_num)
    have hconst : (64 * 2 * 128 * 128 ^ 2 : ℝ) ≤ N ^ (1 / 32 : ℝ) := by
      have h1' : (64 * 2 * 128 * 128 ^ 2 : ℝ) ≤ K_err ^ (2 : ℕ) :=
        (by norm_num : (64 * 2 * 128 * 128 ^ 2 : ℝ) ≤ (10 ^ 6 : ℝ) ^ (2 : ℕ)).trans
          (pow_le_pow_left₀ (by positivity) hK_pos 2)
      have h2' : K_err ^ (2 : ℕ) ≤ N ^ (1 / 32 : ℝ) := by
        calc K_err ^ (2 : ℕ) ≤ (N ^ (1 / 64 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) hK_le 2
          _ = N ^ (1 / 32 : ℝ) := by rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 2, ← Real.rpow_mul hN0.le]; norm_num
      exact h1'.trans h2'
    have hsqrt_le : Real.sqrt (Real.log (3 * N)) ≤ Real.log (3 * N) :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hL_ge1]⟩
    have hL2_bd : (Real.log (3 * N)) ^ 2 ≤ 128 ^ 2 * N ^ (1 / 32 : ℝ) := by
      calc (Real.log (3 * N)) ^ 2 ≤ (128 * N ^ (1 / 64 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hL_N164 2
        _ = 128 ^ 2 * (N ^ (1 / 64 : ℝ)) ^ (2 : ℕ) := by ring
        _ = 128 ^ 2 * N ^ (1 / 32 : ℝ) := by rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 2, ← Real.rpow_mul hN0.le]; norm_num
    have hϑN : N ^ (9 / 10 : ℝ) ≤ ϑ * N := by
      calc N ^ (9 / 10 : ℝ) = N ^ (-1 / 10 : ℝ) * N ^ (1 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
        _ = N ^ (-1 / 10 : ℝ) * N := by rw [Real.rpow_one]
        _ ≤ ϑ * N := mul_le_mul_of_nonneg_right hϑ0 hN0.le
    dsimp only [σ, η1]
    rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
    calc Real.sqrt (Real.log (3 * N)) * (64 * R * (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ)))
        ≤ Real.log (3 * N) * (64 * (2 * Real.log (3 * N)) * (128 * ((A : ℝ) * (B : ℝ)) ^ 2 * N ^ (3 / 4 : ℝ))) := by
          have ha : 64 * R * (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ)) ≤
              64 * (2 * Real.log (3 * N)) * (128 * ((A : ℝ) * (B : ℝ)) ^ 2 * N ^ (3 / 4 : ℝ)) :=
            mul_le_mul (by linarith) hden_le (by positivity) (by positivity)
          exact mul_le_mul hsqrt_le ha (by positivity) (by linarith)
      _ = 64 * 2 * 128 * (Real.log (3 * N)) ^ 2 * ((A : ℝ) * (B : ℝ)) ^ 2 * N ^ (3 / 4 : ℝ) := by ring
      _ ≤ 64 * 2 * 128 * (128 ^ 2 * N ^ (1 / 32 : ℝ)) * N ^ (1 / 25 : ℝ) * N ^ (3 / 4 : ℝ) := by gcongr
      _ = (64 * 2 * 128 * 128 ^ 2) * N ^ (1 / 32 : ℝ) * N ^ (1 / 25 : ℝ) * N ^ (3 / 4 : ℝ) := by ring
      _ ≤ N ^ (1 / 32 : ℝ) * N ^ (1 / 32 : ℝ) * N ^ (1 / 25 : ℝ) * N ^ (3 / 4 : ℝ) := by gcongr
      _ = N ^ (1 / 32 + 1 / 32 + 1 / 25 + 3 / 4 : ℝ) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      _ ≤ N ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ ϑ * N := hϑN
  · have hm_pos : (0 : ℝ) < (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hm_pos_r _
    have hden_le : 128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ) ≤
        256 * ((A : ℝ) * (B : ℝ)) ^ 4 * N / (m : ℝ) ^ (1 / 4 : ℝ) := by
      calc 128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ)
          ≤ 128 * ((A : ℝ) * (B : ℝ)) ^ 2 * (2 * ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))) * Real.sqrt N := by
            have ha : 128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) ≤
                128 * ((A : ℝ) * (B : ℝ)) ^ 2 * (2 * ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))) := by
              have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 128 * ((A : ℝ) * (B : ℝ)) ^ 2); linarith
            exact mul_le_mul ha hQmax_le_sqN (Nat.cast_nonneg Qmax) (by positivity)
        _ = 256 * ((A : ℝ) * (B : ℝ)) ^ 4 * (Real.sqrt N * Real.sqrt N) / (m : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ = 256 * ((A : ℝ) * (B : ℝ)) ^ 4 * N / (m : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.mul_self_sqrt hN0.le]
    have hsqrt_le : Real.sqrt (Real.log (3 * N)) ≤ (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
    have hLϑ_sq : Real.sqrt (Real.log (2 / ϑ)) ≤ 2 * Real.log (2 / ϑ) :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hLϑ]⟩
    have hR_bd : R ≤ 10 * Real.log (2 / ϑ) := by linarith only [hR_le_5, hLϑ_sq]
    have hnum_gt : (10 ^ 6 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) ≤
        ϑ * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h1' := mul_le_mul_of_nonneg_left hm14_gt.le hϑ_pos.le
      have h2' : ϑ * ((10 ^ 6 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 * (1 / ϑ) * Real.log (2 / ϑ) *
          (Real.log (3 * N)) ^ (3 / 2 : ℝ)) =
          (10 ^ 6 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by
        field_simp [hϑ_pos.ne']
      linarith only [h1', h2']
    dsimp only [σ, η1]
    rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
    have h1' : Real.sqrt (Real.log (3 * N)) * (64 * R * (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ))) ≤
        (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (64 * (10 * Real.log (2 / ϑ)) * (256 * ((A : ℝ) * (B : ℝ)) ^ 4 * N / (m : ℝ) ^ (1 / 4 : ℝ))) := by
      have ha := mul_le_mul (by linarith : 64 * R ≤ 64 * (10 * Real.log (2 / ϑ))) hden_le (by positivity) (by positivity)
      exact mul_le_mul hsqrt_le ha (by positivity) (by positivity)
    refine h1'.trans ?_
    rw [show (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (64 * (10 * Real.log (2 / ϑ)) *
        (256 * ((A : ℝ) * (B : ℝ)) ^ 4 * N / (m : ℝ) ^ (1 / 4 : ℝ))) =
        ((163840 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ)) * N / (m : ℝ) ^ (1 / 4 : ℝ) by ring]
    rw [div_le_iff₀ hm_pos]
    have h2' : (163840 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) ≤
        ϑ * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hpos : 0 ≤ ((A : ℝ) * (B : ℝ)) ^ 4 * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by positivity
      linarith only [hnum_gt, hpos]
    have h3 := mul_le_mul_of_nonneg_right h2' hN0.le
    linarith only [h3]

private lemma q0_ann_L4_le {N : ℝ} {A B Q0 Qmax m : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hAB_le : (A : ℝ) * (B : ℝ) ≤ N ^ (1 / 50 : ℝ))
    (hN1030 : (10 ^ 30 : ℝ) ≤ N) (hm_pos_r : (0 : ℝ) < (m : ℝ))
    (hQmax_le_sqN : (Qmax : ℝ) ≤ Real.sqrt N)
    (hm14_ge_AB4 : (5 * 10 ^ 5 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 ≤ (m : ℝ) ^ (1 / 4 : ℝ))
    (hQ0_ub : (Q0 : ℝ) ≤ N ^ (1 / 4 : ℝ) ∨
      (Q0 : ℝ) ≤ 2 * ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))) :
    8 * (64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ)) ^ 3 * (Q0 : ℝ) ≤
      32 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hAB1 : (1 : ℝ) ≤ (A : ℝ) * (B : ℝ) := by nlinarith only [hA1, hB1]
  have hQm3 : (Qmax : ℝ) ^ 3 ≤ N ^ (3 / 2 : ℝ) := by
    calc (Qmax : ℝ) ^ 3 ≤ (Real.sqrt N) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg Qmax) hQmax_le_sqN 3
      _ = N ^ (3 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hAB5 : ((A : ℝ) * (B : ℝ)) ^ 5 ≤ N ^ (1 / 10 : ℝ) := by
    calc ((A : ℝ) * (B : ℝ)) ^ 5 ≤ (N ^ (1 / 50 : ℝ)) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) hAB_le 5
      _ = N ^ (1 / 10 : ℝ) := by rw [← Real.rpow_natCast (N ^ (1 / 50 : ℝ)) 5, ← Real.rpow_mul hN0.le]; norm_num
  have h12 : (m : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (m : ℝ) := (Real.sqrt_eq_rpow (m : ℝ)).symm
  have hm14_pos : 0 < (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hm_pos_r _
  have hm34 : (5 * 10 ^ 5 : ℝ) ^ 3 * ((A : ℝ) * (B : ℝ)) ^ 12 ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hm14_ge_AB4 3
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul (Nat.cast_nonneg m)] at h1
    simpa only [show (1 / 4 : ℝ) * (3 : ℕ) = 3 / 4 by norm_num] using h1
  have h65536_le_sqrtm : (65536 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have hm1 : (256 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
      have : (1 : ℝ) ≤ ((A : ℝ) * (B : ℝ)) ^ 4 := one_le_pow₀ hAB1
      linarith only [hm14_ge_AB4, this]
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 256) hm1 2
    rw [← Real.rpow_natCast ((m : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg m),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, h12] at h2
    linarith only [h2]
  rcases hQ0_ub with h1 | h2
  · have hLHS : 8 * (64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ)) ^ 3 * (Q0 : ℝ) ≤
        32 * (65536 * ((A : ℝ) * (B : ℝ)) ^ 3 * N ^ (7 / 4 : ℝ)) := by
      have hmul : (Qmax : ℝ) ^ 3 * (Q0 : ℝ) ≤ N ^ (3 / 2 : ℝ) * N ^ (1 / 4 : ℝ) :=
        mul_le_mul hQm3 h1 (Nat.cast_nonneg Q0) (by positivity)
      rw [← Real.rpow_add hN0, show (3 / 2 : ℝ) + 1 / 4 = 7 / 4 by norm_num] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 8 * 64 ^ 3 * ((A : ℝ) * (B : ℝ)) ^ 3)
      linarith
    refine hLHS.trans ?_
    rw [div_pow, show 32 * (N ^ 2 / ((A : ℝ) * (B : ℝ)) ^ 2) * Real.sqrt (m : ℝ) =
        32 * (N ^ 2 * Real.sqrt (m : ℝ) / ((A : ℝ) * (B : ℝ)) ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    calc 65536 * ((A : ℝ) * (B : ℝ)) ^ 3 * N ^ (7 / 4 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 2
        = 65536 * (((A : ℝ) * (B : ℝ)) ^ 5 * N ^ (7 / 4 : ℝ)) := by ring
      _ ≤ Real.sqrt (m : ℝ) * (N ^ (1 / 10 : ℝ) * N ^ (7 / 4 : ℝ)) := by gcongr
      _ = Real.sqrt (m : ℝ) * N ^ (37 / 20 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
      _ ≤ Real.sqrt (m : ℝ) * N ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (Real.sqrt_nonneg _)
      _ = N ^ 2 * Real.sqrt (m : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]
  · have hLHS : 8 * (64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ)) ^ 3 * (Q0 : ℝ) ≤
        32 * ((131072 * ((A : ℝ) * (B : ℝ)) ^ 5 / (m : ℝ) ^ (1 / 4 : ℝ)) * N ^ 2) := by
      have hmul : (Qmax : ℝ) ^ 3 * (Q0 : ℝ) ≤ N ^ (3 / 2 : ℝ) * (2 * ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))) :=
        mul_le_mul hQm3 h2 (Nat.cast_nonneg Q0) (by positivity)
      have hN2 : N ^ (3 / 2 : ℝ) * Real.sqrt N = N ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN0, show (3 / 2 : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 8 * 64 ^ 3 * ((A : ℝ) * (B : ℝ)) ^ 3)
      have hrew : 8 * 64 ^ 3 * ((A : ℝ) * (B : ℝ)) ^ 3 *
          (N ^ (3 / 2 : ℝ) * (2 * ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)))) =
          32 * ((131072 * ((A : ℝ) * (B : ℝ)) ^ 5 / (m : ℝ) ^ (1 / 4 : ℝ)) * (N ^ (3 / 2 : ℝ) * Real.sqrt N)) := by ring
      rw [hrew, hN2] at hmul2
      linarith
    refine hLHS.trans ?_
    rw [div_pow, show 32 * (N ^ 2 / ((A : ℝ) * (B : ℝ)) ^ 2) * Real.sqrt (m : ℝ) =
        32 * ((Real.sqrt (m : ℝ) / ((A : ℝ) * (B : ℝ)) ^ 2) * N ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg N)) (by norm_num)
    rw [div_le_div_iff₀ hm14_pos (by positivity)]
    have hm34_eq : Real.sqrt (m : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = (m : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos_r]; norm_num
    rw [hm34_eq]
    have h712 : ((A : ℝ) * (B : ℝ)) ^ 7 ≤ ((A : ℝ) * (B : ℝ)) ^ 12 := pow_le_pow_right₀ hAB1 (by omega)
    have h131 : (131072 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 7 ≤ (5 * 10 ^ 5 : ℝ) ^ 3 * ((A : ℝ) * (B : ℝ)) ^ 12 :=
      mul_le_mul (by norm_num : (131072 : ℝ) ≤ (5 * 10 ^ 5 : ℝ) ^ 3) h712 (by positivity) (by positivity)
    linarith only [h131, hm34, show 131072 * ((A : ℝ) * (B : ℝ)) ^ 5 * ((A : ℝ) * (B : ℝ)) ^ 2 =
      131072 * ((A : ℝ) * (B : ℝ)) ^ 7 by ring]

private lemma q0_arc_bounds_AB {N : ℝ} {A B Q0 Q_A Q_B Qmax m : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hAB_le : (A : ℝ) * (B : ℝ) ≤ N ^ (1 / 50 : ℝ))
    (hN1030 : (10 ^ 30 : ℝ) ≤ N) (hm_pos_r : (0 : ℝ) < (m : ℝ))
    (hQA_ge : Real.sqrt (N / (A : ℝ) / 3) / 2 ≤ (Q_A : ℝ))
    (hQB_ge : Real.sqrt (N / (B : ℝ) / 3) / 2 ≤ (Q_B : ℝ))
    (hQmax_le_sqN : (Qmax : ℝ) ≤ Real.sqrt N)
    (hQ0_pos : (0 : ℝ) < (Q0 : ℝ))
    (hQ0_ge_N14_half : N ^ (1 / 4 : ℝ) / 2 ≤ (Q0 : ℝ))
    (hm14_ge_AB4 : (5 * 10 ^ 5 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 ≤ (m : ℝ) ^ (1 / 4 : ℝ))
    (hQ0_ub : (Q0 : ℝ) ≤ N ^ (1 / 4 : ℝ) ∨
      (Q0 : ℝ) ≤ 2 * ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))) :
    4 * (A : ℝ) * (Q0 : ℝ) ≤ (Q_B : ℝ) ∧ 4 * (B : ℝ) * (Q0 : ℝ) ≤ (Q_A : ℝ) ∧
    Q0 ≤ Q_A ∧ Q0 ≤ Q_B ∧
    16 * (A : ℝ) * (B : ℝ) * (Q0 : ℝ) * (Qmax : ℝ) ≤ N ∧
    2 * (A : ℝ) * (B : ℝ) * N ≤ (Q0 : ℝ) ^ 6 := by
  have hN0 : 0 < N := by linarith
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hAB1 : (1 : ℝ) ≤ (A : ℝ) * (B : ℝ) := by nlinarith only [hA1, hB1]
  have hN14_big : (1000 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 2 ≤ N ^ (1 / 4 : ℝ) := by
    have hAB2 : ((A : ℝ) * (B : ℝ)) ^ 2 ≤ N ^ (1 / 25 : ℝ) := by
      calc ((A : ℝ) * (B : ℝ)) ^ 2 ≤ (N ^ (1 / 50 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hAB_le 2
        _ = N ^ (1 / 25 : ℝ) := by rw [← Real.rpow_natCast (N ^ (1 / 50 : ℝ)) 2, ← Real.rpow_mul hN0.le]; norm_num
    have h1000 : (1000 : ℝ) ≤ N ^ (21 / 100 : ℝ) := by
      have h1 : (1000 : ℝ) ^ (100 : ℕ) ≤ (10 ^ 30 : ℝ) ^ (21 : ℕ) := by norm_num
      have h2 : (1000 : ℝ) ^ (100 : ℝ) ≤ N ^ (21 : ℝ) := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h1.trans (pow_le_pow_left₀ (by positivity) hN1030 21)
      calc (1000 : ℝ) = ((1000 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (N ^ (21 : ℝ)) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        _ = N ^ (21 / 100 : ℝ) := by rw [← Real.rpow_mul hN0.le]; norm_num
    calc (1000 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 2 ≤ N ^ (21 / 100 : ℝ) * N ^ (1 / 25 : ℝ) :=
          mul_le_mul h1000 hAB2 (by positivity) (by positivity)
      _ = N ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
  have h16Q0_sqN : 16 * ((A : ℝ) * (B : ℝ)) * (Q0 : ℝ) ≤ Real.sqrt N := by
    have hAB_le_sq : ((A : ℝ) * (B : ℝ)) ≤ ((A : ℝ) * (B : ℝ)) ^ 2 := by nlinarith only [hAB1]
    rcases hQ0_ub with h1 | h2
    · calc 16 * ((A : ℝ) * (B : ℝ)) * (Q0 : ℝ)
          ≤ 16 * ((A : ℝ) * (B : ℝ)) * N ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ N ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ) := by
            have h16 : 16 * ((A : ℝ) * (B : ℝ)) ≤ N ^ (1 / 4 : ℝ) := by linarith only [hN14_big, hAB_le_sq, hAB1]
            exact mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = Real.sqrt N := by
            rw [← Real.rpow_add hN0, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    · have hm_pos : (0 : ℝ) < (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hm_pos_r _
      calc 16 * ((A : ℝ) * (B : ℝ)) * (Q0 : ℝ)
          ≤ 16 * ((A : ℝ) * (B : ℝ)) * (2 * ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (32 * ((A : ℝ) * (B : ℝ)) ^ 3 / (m : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt N := by ring
        _ ≤ 1 * Real.sqrt N := by
            refine mul_le_mul_of_nonneg_right ((div_le_one hm_pos).mpr ?_) (Real.sqrt_nonneg _)
            have h34 : ((A : ℝ) * (B : ℝ)) ^ 3 ≤ ((A : ℝ) * (B : ℝ)) ^ 4 := by
              have : ((A : ℝ) * (B : ℝ)) ^ 4 = ((A : ℝ) * (B : ℝ)) ^ 3 * ((A : ℝ) * (B : ℝ)) := by ring
              nlinarith only [this, hAB1, pow_nonneg (by linarith : 0 ≤ (A : ℝ) * (B : ℝ)) 3]
            have h4pos : 0 ≤ ((A : ℝ) * (B : ℝ)) ^ 4 := by positivity
            linarith only [hm14_ge_AB4, h34, h4pos]
        _ = Real.sqrt N := one_mul _
  have h4A : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (Q_B : ℝ) := by
    have hQB_lb : Real.sqrt N / (4 * (B : ℝ)) ≤ (Q_B : ℝ) := by
      have h1 : Real.sqrt N / (4 * (B : ℝ)) ≤ Real.sqrt (N / (B : ℝ) / 3) / 2 := by
        have hsq : (Real.sqrt N / (4 * (B : ℝ))) ^ 2 ≤ (Real.sqrt (N / (B : ℝ) / 3) / 2) ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt hN0.le, Real.sq_sqrt (by positivity), mul_pow]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : N / (B : ℝ) / 3 * (16 * (B : ℝ) ^ 2) = (16 / 3 : ℝ) * N * (B : ℝ) := by
            field_simp [(by linarith : (B : ℝ) ≠ 0)]
          nlinarith only [this, hB1, hN0]
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      exact h1.trans hQB_ge
    refine le_trans ?_ hQB_lb
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (B : ℝ))]
    linarith only [h16Q0_sqN, show 4 * (A : ℝ) * (Q0 : ℝ) * (4 * (B : ℝ)) = 16 * ((A : ℝ) * (B : ℝ)) * (Q0 : ℝ) by ring]
  have h4B : 4 * (B : ℝ) * (Q0 : ℝ) ≤ (Q_A : ℝ) := by
    have hQA_lb : Real.sqrt N / (4 * (A : ℝ)) ≤ (Q_A : ℝ) := by
      have h1 : Real.sqrt N / (4 * (A : ℝ)) ≤ Real.sqrt (N / (A : ℝ) / 3) / 2 := by
        have hsq : (Real.sqrt N / (4 * (A : ℝ))) ^ 2 ≤ (Real.sqrt (N / (A : ℝ) / 3) / 2) ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt hN0.le, Real.sq_sqrt (by positivity), mul_pow]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : N / (A : ℝ) / 3 * (16 * (A : ℝ) ^ 2) = (16 / 3 : ℝ) * N * (A : ℝ) := by
            field_simp [(by linarith : (A : ℝ) ≠ 0)]
          nlinarith only [this, hA1, hN0]
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      exact h1.trans hQA_ge
    refine le_trans ?_ hQA_lb
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (A : ℝ))]
    linarith only [h16Q0_sqN, show 4 * (B : ℝ) * (Q0 : ℝ) * (4 * (A : ℝ)) = 16 * ((A : ℝ) * (B : ℝ)) * (Q0 : ℝ) by ring]
  have hQ0A : Q0 ≤ Q_A := by exact_mod_cast (by nlinarith only [h4B, hB1, hQ0_pos] : (Q0 : ℝ) ≤ (Q_A : ℝ))
  have hQ0B : Q0 ≤ Q_B := by exact_mod_cast (by nlinarith only [h4A, hA1, hQ0_pos] : (Q0 : ℝ) ≤ (Q_B : ℝ))
  have hABQ0Q : 16 * (A : ℝ) * (B : ℝ) * (Q0 : ℝ) * (Qmax : ℝ) ≤ N := by
    calc 16 * (A : ℝ) * (B : ℝ) * (Q0 : ℝ) * (Qmax : ℝ)
        = (16 * ((A : ℝ) * (B : ℝ)) * (Q0 : ℝ)) * (Qmax : ℝ) := by ring
      _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul h16Q0_sqN hQmax_le_sqN (Nat.cast_nonneg Qmax) (Real.sqrt_nonneg N)
      _ = N := Real.mul_self_sqrt hN0.le
  have h2ABN_le_Q06 : 2 * (A : ℝ) * (B : ℝ) * N ≤ (Q0 : ℝ) ^ 6 := by
    have hpow : (N ^ (1 / 4 : ℝ) / 2) ^ 6 ≤ (Q0 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) hQ0_ge_N14_half 6
    have heq : (N ^ (1 / 4 : ℝ) / 2) ^ 6 = N * N ^ (1 / 2 : ℝ) / 64 := by
      rw [div_pow, ← Real.rpow_natCast (N ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul hN0.le,
        show (1 / 4 : ℝ) * (6 : ℕ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN0, Real.rpow_one]; norm_num
    have h128AB : 128 * (A : ℝ) * (B : ℝ) ≤ N ^ (1 / 2 : ℝ) := by
      have h1 : 128 * (A : ℝ) * (B : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
        have hAB_le_sq : (A : ℝ) * (B : ℝ) ≤ ((A : ℝ) * (B : ℝ)) ^ 2 := by nlinarith only [hAB1]
        rw [mul_assoc]; linarith only [hN14_big, hAB_le_sq, hAB1]
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have : 2 * (A : ℝ) * (B : ℝ) * N ≤ N * N ^ (1 / 2 : ℝ) / 64 := by nlinarith only [h128AB, hN0]
    linarith only [hpow, heq, this]
  exact ⟨h4A, h4B, hQ0A, hQ0B, hABQ0Q, h2ABN_le_Q06⟩

/-- Dynamic `Q0`, `Q_A`, `Q_B`, `η1`, `σ * η1`, and `L^4` annulus-dominance bounds for `(A, B)`. -/
lemma q0_params_ok_AB {K_err N ϑ : ℝ} {A B m : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hAB_le : (A : ℝ) * (B : ℝ) ≤ N ^ (1 / 50 : ℝ))
    (hK_pos : 10 ^ 6 ≤ K_err) (hN_ge : max (10 ^ 30 : ℝ) (K_err ^ (64 : ℕ)) ≤ N)
    (hϑ0 : N ^ (-1 / 10 : ℝ) ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (hm_big : (10 ^ 6 : ℝ) ^ 4 * ((A : ℝ) * (B : ℝ)) ^ 16 * (1 / ϑ) ^ 4 *
      (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 < (m : ℝ)) :
    let Q_A := arcQ (N / (A : ℝ))
    let Q_B := arcQ (N / (B : ℝ))
    let Qmax := max Q_A Q_B
    let R := Real.sqrt (2 * Real.log (64 / ϑ))
    let σ := ϑ * N / (64 * R)
    let Q0 := max (Nat.floor (N ^ (1 / 4 : ℝ)))
      (Nat.ceil ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)))
    let η1 := 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ))
    3000 ≤ N / (A : ℝ) ∧ 3000 ≤ N / (B : ℝ) ∧
    0 < R ∧ 0 < σ ∧ σ ≤ N ∧ 16 ≤ Q0 ∧ Q0 ≤ Q_A ∧ Q0 ≤ Q_B ∧
    3 * (A : ℝ) * (Q_A : ℝ) ^ 2 ≤ N ∧ 3 * (B : ℝ) * (Q_B : ℝ) ^ 2 ≤ N ∧
    4 * (A : ℝ) * (Q0 : ℝ) ≤ (Q_B : ℝ) ∧ 4 * (B : ℝ) * (Q0 : ℝ) ≤ (Q_A : ℝ) ∧
    N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_A : ℝ) * (Qmax : ℝ) ∧
    N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_B : ℝ) * (Qmax : ℝ) ∧
    16 * (A : ℝ) * (B : ℝ) * (Q0 : ℝ) * (Qmax : ℝ) ≤ N ∧
    N ^ (1 / 4 : ℝ) / 2 ≤ (Q0 : ℝ) ∧
    (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ (Q0 : ℝ) ∧
    2 * (A : ℝ) * (B : ℝ) * N ≤ (Q0 : ℝ) ^ 6 ∧
    Real.sqrt (Real.log (3 * N)) ≤ σ * η1 ∧ 1 ≤ σ * η1 ∧
    8 * (64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ)) ^ 3 * (Q0 : ℝ) ≤
      32 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) ∧
    A ≤ m - 1 ∧ B ≤ m - 1 := by
  dsimp only
  have hN1030 : (10 ^ 30 : ℝ) ≤ N := (le_max_left _ _).trans hN_ge
  have hN0 : 0 < N := by linarith
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hAB1 : (1 : ℝ) ≤ (A : ℝ) * (B : ℝ) := by nlinarith only [hA1, hB1]
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by
    have hϑp : 0 < ϑ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hϑ0
    have hL1 : 1 ≤ Real.log (3 * N) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    have hLϑ : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑp hϑ1
    exact lt_of_le_of_lt (by positivity) hm_big
  have hA_le : (A : ℝ) ≤ N ^ (1 / 50 : ℝ) := le_trans (by nlinarith only [hA1, hB1]) hAB_le
  have hB_le : (B : ℝ) ≤ N ^ (1 / 50 : ℝ) := le_trans (by nlinarith only [hA1, hB1]) hAB_le
  have hN150_le : (3000 : ℝ) * N ^ (1 / 50 : ℝ) ≤ N := by
    have h3000 : (3000 : ℝ) ≤ N ^ (49 / 50 : ℝ) := by
      have h1 : (3000 : ℝ) ^ (50 : ℕ) ≤ (10 ^ 30 : ℝ) ^ (49 : ℕ) := by norm_num
      have h2 : (3000 : ℝ) ^ (50 : ℝ) ≤ N ^ (49 : ℝ) := by
        rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (49 : ℝ) = ((49 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h1.trans (pow_le_pow_left₀ (by positivity) hN1030 49)
      calc (3000 : ℝ) = ((3000 : ℝ) ^ (50 : ℝ)) ^ (1 / 50 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (N ^ (49 : ℝ)) ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        _ = N ^ (49 / 50 : ℝ) := by rw [← Real.rpow_mul hN0.le]; norm_num
    calc (3000 : ℝ) * N ^ (1 / 50 : ℝ) ≤ N ^ (49 / 50 : ℝ) * N ^ (1 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_right h3000 (by positivity)
      _ = N := by rw [← Real.rpow_add hN0]; norm_num
  have hNA3000 : 3000 ≤ N / (A : ℝ) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hA_le, hN150_le])
  have hNB3000 : 3000 ≤ N / (B : ℝ) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hB_le, hN150_le])
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hϑ0
  have hL_ge1 : 1 ≤ Real.log (3 * N) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hLϑ : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ_pos hϑ1
  set Q_A := arcQ (N / (A : ℝ))
  set Q_B := arcQ (N / (B : ℝ))
  set Qmax := max Q_A Q_B
  set R := Real.sqrt (2 * Real.log (64 / ϑ))
  set σ := ϑ * N / (64 * R)
  set Q0 := max (Nat.floor (N ^ (1 / 4 : ℝ)))
    (Nat.ceil ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)))
  set η1 := 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ))
  have hR_ge1 : (1 : ℝ) ≤ R := by
    have h2 : (2 : ℝ) ≤ 64 / ϑ := by rw [le_div_iff₀ hϑ_pos]; linarith
    have hlg : (1 / 2 : ℝ) ≤ Real.log (64 / ϑ) := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hR_pos : 0 < R := by linarith
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hσ_le_N : σ ≤ N := by dsimp [σ]; rw [div_le_iff₀ (by positivity)]; nlinarith only [hR_ge1, hϑ1, hN0]
  have hQA_le : (Q_A : ℝ) ≤ Real.sqrt (N / (A : ℝ) / 3) := arcQ_le_sqrt (by linarith)
  have hQB_le : (Q_B : ℝ) ≤ Real.sqrt (N / (B : ℝ) / 3) := arcQ_le_sqrt (by linarith)
  have hQA_ge : Real.sqrt (N / (A : ℝ) / 3) / 2 ≤ (Q_A : ℝ) := sqrt_div_two_le_arcQ (by linarith)
  have hQB_ge : Real.sqrt (N / (B : ℝ) / 3) / 2 ≤ (Q_B : ℝ) := sqrt_div_two_le_arcQ (by linarith)
  have h3A : 3 * (A : ℝ) * (Q_A : ℝ) ^ 2 ≤ N := by
    have hsq : (Q_A : ℝ) ^ 2 ≤ N / (A : ℝ) / 3 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg Q_A) hQA_le 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h1 : 3 * (Q_A : ℝ) ^ 2 ≤ N / (A : ℝ) := by linarith
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (A : ℝ))).mp h1
    linarith
  have h3B : 3 * (B : ℝ) * (Q_B : ℝ) ^ 2 ≤ N := by
    have hsq : (Q_B : ℝ) ^ 2 ≤ N / (B : ℝ) / 3 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg Q_B) hQB_le 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h1 : 3 * (Q_B : ℝ) ^ 2 ≤ N / (B : ℝ) := by linarith
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))).mp h1
    linarith
  have hQmax_le_sqN : (Qmax : ℝ) ≤ Real.sqrt N := by
    have h1 : (Q_A : ℝ) ≤ Real.sqrt N := hQA_le.trans (Real.sqrt_le_sqrt (by
      have := div_le_self hN0.le hA1; linarith))
    have h2 : (Q_B : ℝ) ≤ Real.sqrt N := hQB_le.trans (Real.sqrt_le_sqrt (by
      have := div_le_self hN0.le hB1; linarith))
    rw [show (Qmax : ℝ) = max (Q_A : ℝ) (Q_B : ℝ) by exact_mod_cast rfl]
    exact max_le h1 h2
  have hNA_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_A : ℝ) * (Qmax : ℝ) := by
    have hQA_le_max : (Q_A : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast le_max_left Q_A Q_B
    have hsq : N / (A : ℝ) / 12 ≤ (Q_A : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hQA_ge 2
      rw [div_pow, Real.sq_sqrt (by positivity)] at this; linarith
    have h1 : N ≤ 12 * (A : ℝ) * (Q_A : ℝ) ^ 2 := by
      have h12 : N / (A : ℝ) ≤ 12 * (Q_A : ℝ) ^ 2 := by linarith
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (A : ℝ))).mp h12; linarith
    have h2 : (Q_A : ℝ) ^ 2 ≤ (Q_A : ℝ) * (Qmax : ℝ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hQA_le_max (Nat.cast_nonneg Q_A)
    have h3 : 12 * (A : ℝ) * (Q_A : ℝ) ^ 2 ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_A : ℝ) * (Qmax : ℝ) := by
      have ha : 12 * (A : ℝ) ≤ 16 * (A : ℝ) * (B : ℝ) := by nlinarith only [hA1, hB1]
      have hm := mul_le_mul ha h2 (sq_nonneg (Q_A : ℝ)) (by positivity)
      linarith only [hm]
    linarith only [h1, h3]
  have hNB_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_B : ℝ) * (Qmax : ℝ) := by
    have hQB_le_max : (Q_B : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast le_max_right Q_A Q_B
    have hsq : N / (B : ℝ) / 12 ≤ (Q_B : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hQB_ge 2
      rw [div_pow, Real.sq_sqrt (by positivity)] at this; linarith
    have h1 : N ≤ 12 * (B : ℝ) * (Q_B : ℝ) ^ 2 := by
      have h12 : N / (B : ℝ) ≤ 12 * (Q_B : ℝ) ^ 2 := by linarith
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))).mp h12; linarith
    have h2 : (Q_B : ℝ) ^ 2 ≤ (Q_B : ℝ) * (Qmax : ℝ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hQB_le_max (Nat.cast_nonneg Q_B)
    have h3 : 12 * (B : ℝ) * (Q_B : ℝ) ^ 2 ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_B : ℝ) * (Qmax : ℝ) := by
      have ha : 12 * (B : ℝ) ≤ 16 * (A : ℝ) * (B : ℝ) := by nlinarith only [hA1, hB1]
      have hm := mul_le_mul ha h2 (sq_nonneg (Q_B : ℝ)) (by positivity)
      linarith only [hm]
    linarith only [h1, h3]
  have hN14_ge17 : (17 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    have h1 : (17 : ℝ) ^ (4 : ℝ) ≤ N := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; linarith
    calc (17 : ℝ) = ((17 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ N ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hQ0_ge16 : 16 ≤ Q0 := by
    have h17 : 17 ≤ Nat.floor (N ^ (1 / 4 : ℝ)) := Nat.le_floor hN14_ge17
    exact le_trans (by decide : 16 ≤ 17) (h17.trans (le_max_left _ _))
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (by omega : 0 < Q0)
  have hQ0_ge_N14_half : N ^ (1 / 4 : ℝ) / 2 ≤ (Q0 : ℝ) := by
    have hfl : N ^ (1 / 4 : ℝ) - 1 ≤ (Nat.floor (N ^ (1 / 4 : ℝ)) : ℝ) := (Nat.sub_one_lt_floor _).le
    have hle : (Nat.floor (N ^ (1 / 4 : ℝ)) : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast le_max_left _ _
    linarith
  have hQ0_ge_ratio : (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ (Q0 : ℝ) := by
    have hle : (Nat.ceil ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)) : ℝ) ≤ (Q0 : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    exact (Nat.le_ceil _).trans hle
  have hm14_gt : (10 ^ 6 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 * (1 / ϑ) * Real.log (2 / ϑ) *
      (Real.log (3 * N)) ^ (3 / 2 : ℝ) < (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow4 : ((10 ^ 6 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 * (1 / ϑ) * Real.log (2 / ϑ) *
        (Real.log (3 * N)) ^ (3 / 2 : ℝ)) ^ (4 : ℝ) =
        (10 ^ 6 : ℝ) ^ 4 * ((A : ℝ) * (B : ℝ)) ^ 16 * (1 / ϑ) ^ 4 *
          (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((A : ℝ) * (B : ℝ)) 4, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by linarith)]
      norm_num
    have hlt : ((10 ^ 6 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 * (1 / ϑ) * Real.log (2 / ϑ) *
        (Real.log (3 * N)) ^ (3 / 2 : ℝ)) ^ (4 : ℝ) < (m : ℝ) := by rwa [hpow4]
    calc _ = (((10 ^ 6 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 * (1 / ϑ) * Real.log (2 / ϑ) *
            (Real.log (3 * N)) ^ (3 / 2 : ℝ)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ < (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow (by positivity) hlt (by norm_num)
  have hm14_ge_AB4 : (5 * 10 ^ 5 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (1 : ℝ) ≤ 1 / ϑ := (one_le_div hϑ_pos).mpr hϑ1
    have h2 : (1 : ℝ) ≤ (Real.log (3 * N)) ^ (3 / 2 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    have h3 : (1 / 2 : ℝ) ≤ (1 / ϑ) * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by
      have h12 : (1 / 2 : ℝ) ≤ (1 / ϑ) * Real.log (2 / ϑ) := by nlinarith only [h1, hLϑ]
      nlinarith only [h12, h2]
    have h4 : (5 * 10 ^ 5 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 ≤
        (10 ^ 6 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4 * ((1 / ϑ) * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (10 ^ 6 : ℝ) * ((A : ℝ) * (B : ℝ)) ^ 4)
      linarith
    linarith only [h4, hm14_gt]
  have hQ0_ub : (Q0 : ℝ) ≤ N ^ (1 / 4 : ℝ) ∨
      (Q0 : ℝ) ≤ 2 * ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)) := by
    rcases le_total (Nat.floor (N ^ (1 / 4 : ℝ)))
        (Nat.ceil ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))) with hbr | hbr
    · right
      have hQ0_eq : Q0 = Nat.ceil ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)) := max_eq_right hbr
      have hfl : (17 : ℝ) ≤ (Nat.floor (N ^ (1 / 4 : ℝ)) : ℝ) := by exact_mod_cast Nat.le_floor hN14_ge17
      have hce : (17 : ℝ) ≤ (Q0 : ℝ) := hfl.trans (by exact_mod_cast (hQ0_eq ▸ hbr))
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))
      rw [hQ0_eq] at hce ⊢; linarith only [hce, hlt]
    · left
      dsimp only [Q0]; rw [max_eq_left hbr]; exact Nat.floor_le (by positivity)
  obtain ⟨h4A, h4B, hQ0A, hQ0B, hABQ0Q, h2ABN_le_Q06⟩ :=
    q0_arc_bounds_AB hA hB hAB_le hN1030 hm_pos_r hQA_ge hQB_ge hQmax_le_sqN
      hQ0_pos hQ0_ge_N14_half hm14_ge_AB4 hQ0_ub
  have hQmax_pos : (0 : ℝ) < (Qmax : ℝ) :=
    lt_of_lt_of_le hQ0_pos (Nat.cast_le.mpr (hQ0A.trans (le_max_left _ _)))
  have hση_ge_sqrtL : Real.sqrt (Real.log (3 * N)) ≤ σ * η1 :=
    q0_sigma_eta_ge_sqrtL hA hB hAB_le hK_pos hN_ge hϑ0 hϑ1 hm_pos_r hQ0_pos hQmax_pos hQmax_le_sqN hm14_gt hQ0_ub
  have hση_ge1 : 1 ≤ σ * η1 := le_trans (by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith) hση_ge_sqrtL
  have hann_L4 : 8 * (64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ)) ^ 3 * (Q0 : ℝ) ≤
      32 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) :=
    q0_ann_L4_le hA hB hAB_le hN1030 hm_pos_r hQmax_le_sqN hm14_ge_AB4 hQ0_ub
  have hm_ge_AB : A ≤ m - 1 ∧ B ≤ m - 1 := by
    have hm_gt : (10 : ℝ) * (A : ℝ) * (B : ℝ) < (m : ℝ) := by
      have h1 : (1 : ℝ) ≤ (1 / ϑ) ^ 4 := one_le_pow₀ ((one_le_div hϑ_pos).mpr hϑ1)
      have h2 : (1 / 16 : ℝ) ≤ (Real.log (2 / ϑ)) ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num) hLϑ 4; norm_num at this; exact this
      have h3 : (1 : ℝ) ≤ (Real.log (3 * N)) ^ 6 := one_le_pow₀ hL_ge1
      have h4 : (A : ℝ) * (B : ℝ) ≤ ((A : ℝ) * (B : ℝ)) ^ 16 := le_self_pow₀ hAB1 (by omega)
      have h5 : (10 ^ 6 : ℝ) ^ 4 * (1 / 16 : ℝ) * ((A : ℝ) * (B : ℝ)) ≤
          (10 ^ 6 : ℝ) ^ 4 * ((A : ℝ) * (B : ℝ)) ^ 16 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 := by
        have ha : (1 / 16 : ℝ) ≤ (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 := by
          have h12 : (1 / 16 : ℝ) ≤ (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 := by nlinarith only [h1, h2]
          nlinarith only [h12, h3]
        have hb := mul_le_mul h4 ha (by norm_num) (by positivity)
        have hc := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (10 ^ 6 : ℝ) ^ 4)
        linarith
      linarith only [h5, hm_big, hAB1]
    have hm_nat : 10 * A * B < m := by exact_mod_cast hm_gt
    have hAm : A < m := lt_of_le_of_lt (by nlinarith only [hB] : A ≤ 10 * A * B) hm_nat
    have hBm : B < m := lt_of_le_of_lt (by nlinarith only [hA] : B ≤ 10 * A * B) hm_nat
    exact ⟨by omega, by omega⟩
  exact ⟨hNA3000, hNB3000, hR_pos, hσ_pos, hσ_le_N, hQ0_ge16, hQ0A, hQ0B,
    h3A, h3B, h4A, h4B, hNA_w, hNB_w, hABQ0Q, hQ0_ge_N14_half, hQ0_ge_ratio,
    h2ABN_le_Q06, hση_ge_sqrtL, hση_ge1, hann_L4, hm_ge_AB.1, hm_ge_AB.2⟩

/-- Absorbs prime-power, `|y| > η1` tail, and `majorArcCore_shifted_AB_main_term_error` into
`(1 / 16) * exp(-2) * ϑ * (N / (A * B))`. -/
lemma per_element_err_le_AB {C_main N ϑ σ η1 : ℝ} {A B Q0 Qmax n : ℕ}
    (hC_main : 0 < C_main) (hA : 0 < A) (hB : 0 < B)
    (hAB_le : (A : ℝ) * (B : ℝ) ≤ N ^ (1 / 50 : ℝ))
    (hN_ge : max (10 ^ 30 : ℝ) ((max (10 ^ 6) (10 ^ 6 * (C_main + 1))) ^ (64 : ℕ)) ≤ N)
    (hϑ0 : N ^ (-1 / 10 : ℝ) ≤ ϑ)
    (hQmax_le : (Qmax : ℝ) ≤ Real.sqrt N)
    (hQ0_ge_N14_half : N ^ (1 / 4 : ℝ) / 2 ≤ (Q0 : ℝ)) (hQ0_le_Qmax : Q0 ≤ Qmax)
    (hση_ge_sqrtL : Real.sqrt (Real.log (3 * N)) ≤ σ * η1)
    (hn_lo : N ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ 2 * N) :
    2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 +
    400 * N * Real.log (3 * N) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
    C_main * (
      (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) *
        Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
      (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) *
        (Real.log (3 * N)) ^ 2 +
      (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) /
        (Q0 : ℝ) ^ (3 / 4 : ℝ)) ≤
    (1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ))) := by
  let K_err : ℝ := max (10 ^ 6) (10 ^ 6 * (C_main + 1))
  have hK_pos : 10 ^ 6 ≤ K_err := le_max_left _ _
  have hN1030 : (10 ^ 30 : ℝ) ≤ N := (le_max_left _ _).trans hN_ge
  have hN0 : 0 < N := by linarith
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hAB1 : (1 : ℝ) ≤ (A : ℝ) * (B : ℝ) := by nlinarith only [hA1, hB1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hL_ge1 : 1 ≤ Real.log (3 * N) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := lt_of_lt_of_le (by positivity) hQ0_ge_N14_half
  have hgauss_tail : Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) ≤ (3 * N) ^ (-9 : ℝ) := by
    have hsq : Real.log (3 * N) ≤ (σ * η1) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hση_ge_sqrtL 2
      rwa [Real.sq_sqrt (by linarith)] at this
    have hpi9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
    calc Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2))
        ≤ Real.exp (-9 * Real.log (3 * N)) := Real.exp_le_exp.mpr (by nlinarith only [hpi9, hsq, hL_ge1])
      _ = (3 * N) ^ (-9 : ℝ) := by rw [Real.rpow_def_of_pos (by positivity)]; ring_nf
  have hexp2_ge : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 2)]
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h1]; nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hK_le : K_err ≤ N ^ (1 / 64 : ℝ) := by
    have h1 : K_err ^ (64 : ℝ) ≤ N := by
      rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (le_max_right _ _).trans hN_ge
    calc K_err = (K_err ^ (64 : ℝ)) ^ (1 / 64 : ℝ) := by rw [← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ N ^ (1 / 64 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3_164 : (3 : ℝ) ^ (1 / 64 : ℝ) ≤ 2 := by
    have : (3 : ℝ) ≤ (2 : ℝ) ^ (64 : ℝ) := by rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    calc (3 : ℝ) ^ (1 / 64 : ℝ) ≤ ((2 : ℝ) ^ (64 : ℝ)) ^ (1 / 64 : ℝ) := Real.rpow_le_rpow (by norm_num) this (by norm_num)
      _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hL_N164 : Real.log (3 * N) ≤ 128 * N ^ (1 / 64 : ℝ) := by
    have h1 := log_le_rpow_div (x := 3 * N) (ε := 1 / 64) (by positivity) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hN0.le] at h1
    nlinarith only [h1, h3_164, Real.rpow_nonneg hN0.le (1 / 64 : ℝ)]
  have hABn_164 : ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) ≤ 2 * N ^ (2 / 64 : ℝ) := by
    have hle : ((A * B * n : ℕ) : ℝ) ≤ 2 * N ^ (51 / 50 : ℝ) := by
      push_cast
      calc (A : ℝ) * (B : ℝ) * (n : ℝ) ≤ N ^ (1 / 50 : ℝ) * (2 * N) := mul_le_mul hAB_le hn_hi hn_pos.le (by positivity)
        _ = 2 * (N ^ (1 / 50 : ℝ) * N ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * N ^ (51 / 50 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
    have h2_164 : (2 : ℝ) ^ (1 / 64 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) (by norm_num)).trans h3_164
    calc ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ)
        ≤ (2 * N ^ (51 / 50 : ℝ)) ^ (1 / 64 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num)
      _ = (2 : ℝ) ^ (1 / 64 : ℝ) * N ^ (51 / 3200 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN0.le]; norm_num
      _ ≤ 2 * N ^ (2 / 64 : ℝ) :=
          mul_le_mul h2_164 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity) (by norm_num)
  -- Target lower bound: `N^(22/25) = N^(9/10 - 1/50) ≤ ϑ * (N / (A * B))`
  have htarget_lb : N ^ (22 / 25 : ℝ) ≤ ϑ * (N / ((A : ℝ) * (B : ℝ))) := by
    have h1 : N ^ (49 / 50 : ℝ) ≤ N / ((A : ℝ) * (B : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc N ^ (49 / 50 : ℝ) * ((A : ℝ) * (B : ℝ)) ≤ N ^ (49 / 50 : ℝ) * N ^ (1 / 50 : ℝ) :=
            mul_le_mul_of_nonneg_left hAB_le (by positivity)
        _ = N := by rw [← Real.rpow_add hN0]; norm_num
    calc N ^ (22 / 25 : ℝ) = N ^ (-1 / 10 : ℝ) * N ^ (49 / 50 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
      _ ≤ ϑ * (N / ((A : ℝ) * (B : ℝ))) := mul_le_mul hϑ0 h1 (by positivity) (lt_of_lt_of_le (by positivity) hϑ0).le
  -- Bound each of the 4 terms by `(1 / 512) * N^(22/25)`!
  have hT1 : 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
      (1 / 512 : ℝ) * N ^ (22 / 25 : ℝ) := by
    have hsq : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 4 * N ^ (1 / 2 : ℝ) := by
      have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le, sq]; exact_mod_cast Nat.sqrt_le n
      have h2 : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt hn_hi
      have h3 : Real.sqrt (2 * N) ≤ 2 * N ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow N]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        nlinarith only [this, Real.rpow_nonneg hN0.le (1 / 2 : ℝ)]
      have h4 : (1 : ℝ) ≤ 2 * N ^ (1 / 2 : ℝ) := by
        have := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ N) (by norm_num : (0 : ℝ) ≤ 1 / 2); linarith
      push_cast; linarith
    have hlog2 : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log (3 * N) := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by exact_mod_cast hn_pos.ne' : n ≠ 0)
      have h2 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        calc (Nat.log 2 n : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Nat.log 2 n)) := (Real.log_pow 2 _).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h1
      have h3 : Real.log (n : ℝ) ≤ Real.log (3 * N) := Real.log_le_log hn_pos (by linarith)
      have h4 : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (3 * N) := by
        nlinarith only [h2, h3, Nat.cast_nonneg (α := ℝ) (Nat.log 2 n), Real.log_two_gt_d9]
      push_cast; linarith
    have hlogn : Real.log (n : ℝ) ≤ Real.log (3 * N) := Real.log_le_log hn_pos (by linarith)
    have hL3 : (Real.log (3 * N)) ^ 3 ≤ 128 ^ 3 * N ^ (3 / 64 : ℝ) := by
      calc (Real.log (3 * N)) ^ 3 ≤ (128 * N ^ (1 / 64 : ℝ)) ^ 3 := pow_le_pow_left₀ (by linarith) hL_N164 3
        _ = 128 ^ 3 * (N ^ (1 / 64 : ℝ)) ^ (3 : ℕ) := by ring
        _ = 128 ^ 3 * N ^ (3 / 64 : ℝ) := by rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 3, ← Real.rpow_mul hN0.le]; norm_num
    have hpow_le : (24 * 128 ^ 3 * 512 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
      have h1 : (24 * 128 ^ 3 * 512 : ℝ) ≤ K_err ^ (2 : ℕ) :=
        (by norm_num : (24 * 128 ^ 3 * 512 : ℝ) ≤ (10 ^ 6 : ℝ) ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by positivity) hK_pos 2)
      have h2 : K_err ^ (2 : ℕ) ≤ N ^ (2 / 64 : ℝ) := by
        calc K_err ^ (2 : ℕ) ≤ (N ^ (1 / 64 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) hK_le 2
          _ = N ^ (2 / 64 : ℝ) := by rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 2, ← Real.rpow_mul hN0.le]; norm_num
      exact h1.trans (h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
    have hcomb : 24 * 128 ^ 3 * N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ) ≤ (1 / 512 : ℝ) * N ^ (22 / 25 : ℝ) := by
      have h1 : 512 * (24 * 128 ^ 3 * N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ)) ≤
          N ^ (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ) := by
        have : 512 * (24 * 128 ^ 3 * N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ)) =
            (24 * 128 ^ 3 * 512) * (N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ)) := by ring
        rw [this, mul_assoc (N ^ (1 / 4 : ℝ))]; exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      have h2 : N ^ (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ) ≤ N ^ (22 / 25 : ℝ) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    calc 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2
        ≤ 2 * (4 * N ^ (1 / 2 : ℝ)) * (3 * Real.log (3 * N)) * (Real.log (3 * N)) ^ 2 := by
          have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith); gcongr
      _ = 24 * N ^ (1 / 2 : ℝ) * (Real.log (3 * N)) ^ 3 := by ring
      _ ≤ 24 * N ^ (1 / 2 : ℝ) * (128 ^ 3 * N ^ (3 / 64 : ℝ)) := by gcongr
      _ = 24 * 128 ^ 3 * N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ) := by ring
      _ ≤ (1 / 512 : ℝ) * N ^ (22 / 25 : ℝ) := hcomb
  have hT2 : (400 * N * Real.log (3 * N) + C_main * (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ)) *
        Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) ≤ (1 / 512 : ℝ) * N ^ (22 / 25 : ℝ) := by
    have hcoeff : 400 * N * Real.log (3 * N) + C_main * (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) ≤
        K_err * N * N ^ (2 / 64 : ℝ) := by
      have hK1 : 400 * 128 + 2 * C_main ≤ K_err := by
        have : 10 ^ 6 * (C_main + 1) ≤ K_err := le_max_right _ _; linarith
      have hN12 : N ^ (1 / 64 : ℝ) ≤ N ^ (2 / 64 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hdiv_le : N / ((A : ℝ) * (B : ℝ)) ≤ N := div_le_self hN0.le hAB1
      calc 400 * N * Real.log (3 * N) + C_main * (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ)
          ≤ 400 * N * (128 * N ^ (2 / 64 : ℝ)) + C_main * N * (2 * N ^ (2 / 64 : ℝ)) := by
            gcongr; exact hL_N164.trans (mul_le_mul_of_nonneg_left hN12 (by norm_num))
        _ = (400 * 128 + 2 * C_main) * (N * N ^ (2 / 64 : ℝ)) := by ring
        _ ≤ K_err * (N * N ^ (2 / 64 : ℝ)) := mul_le_mul_of_nonneg_right hK1 (by positivity)
        _ = K_err * N * N ^ (2 / 64 : ℝ) := by ring
    have h3N9 : (3 * N) ^ (-9 : ℝ) ≤ N ^ (-9 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hN0.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hN0.le (by linarith) (by norm_num))
    calc _ ≤ (K_err * N * N ^ (2 / 64 : ℝ)) * N ^ (-9 : ℝ) :=
          mul_le_mul hcoeff (hgauss_tail.trans h3N9) (Real.exp_nonneg _) (by positivity)
      _ ≤ (N ^ (1 / 64 : ℝ) * N * N ^ (2 / 64 : ℝ)) * N ^ (-9 : ℝ) := by gcongr
      _ = N ^ (1 / 64 + 1 + 2 / 64 + (-9) : ℝ) := by
          rw [show (N ^ (1 / 64 : ℝ) * N * N ^ (2 / 64 : ℝ)) * N ^ (-9 : ℝ) =
              N ^ (1 / 64 : ℝ) * N ^ (1 : ℝ) * N ^ (2 / 64 : ℝ) * N ^ (-9 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      _ ≤ N ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ (1 / 512 : ℝ) * N ^ (22 / 25 : ℝ) := by
          have h1 : N ^ (-1 : ℝ) ≤ 1 / 512 := by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
          have h2 : (1 : ℝ) ≤ N ^ (22 / 25 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          nlinarith only [h1, h2]
  have hT3 : C_main * ((Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) *
        (Real.log (3 * N)) ^ 2) ≤ (1 / 512 : ℝ) * N ^ (22 / 25 : ℝ) := by
    have hQm : (Qmax : ℝ) ≤ N ^ (1 / 2 : ℝ) := by rwa [← Real.sqrt_eq_rpow]
    have hQ0_14 : (Q0 : ℝ) ^ (1 / 4 : ℝ) ≤ N ^ (1 / 8 : ℝ) := by
      have h1 : (Q0 : ℝ) ≤ N ^ (1 / 2 : ℝ) := (by exact_mod_cast hQ0_le_Qmax : (Q0 : ℝ) ≤ (Qmax : ℝ)).trans hQm
      calc (Q0 : ℝ) ^ (1 / 4 : ℝ) ≤ (N ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hQ0_pos.le h1 (by norm_num)
        _ = N ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul hN0.le]; norm_num
    have hL2 : (Real.log (3 * N)) ^ 2 ≤ 128 ^ 2 * N ^ (2 / 64 : ℝ) := by
      calc (Real.log (3 * N)) ^ 2 ≤ (128 * N ^ (1 / 64 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hL_N164 2
        _ = 128 ^ 2 * (N ^ (1 / 64 : ℝ)) ^ (2 : ℕ) := by ring
        _ = 128 ^ 2 * N ^ (2 / 64 : ℝ) := by rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 2, ← Real.rpow_mul hN0.le]; norm_num
    have hC_le : 512 * (2 * 128 ^ 2 * C_main) ≤ N ^ (2 / 64 : ℝ) := by
      have h1 : 512 * (2 * 128 ^ 2 * C_main) ≤ K_err ^ (2 : ℕ) := by
        have hKm : 10 ^ 6 * (C_main + 1) ≤ K_err := le_max_right _ _; nlinarith only [hKm, hK_pos, hC_main]
      have h2 : K_err ^ (2 : ℕ) ≤ N ^ (2 / 64 : ℝ) := by
        calc K_err ^ (2 : ℕ) ≤ (N ^ (1 / 64 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) hK_le 2
          _ = N ^ (2 / 64 : ℝ) := by rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 2, ← Real.rpow_mul hN0.le]; norm_num
      exact h1.trans h2
    have hmul_bd : (2 * 128 ^ 2 * C_main) * N ^ (1 / 2 : ℝ) * N ^ (1 / 8 : ℝ) * N ^ (2 / 64 : ℝ) * N ^ (2 / 64 : ℝ) ≤
        (1 / 512 : ℝ) * N ^ (22 / 25 : ℝ) := by
      have h1 : 512 * ((2 * 128 ^ 2 * C_main) * N ^ (1 / 2 : ℝ) * N ^ (1 / 8 : ℝ) * N ^ (2 / 64 : ℝ) * N ^ (2 / 64 : ℝ)) ≤
          N ^ (2 / 64 : ℝ) * (N ^ (1 / 2 : ℝ) * N ^ (1 / 8 : ℝ) * N ^ (2 / 64 : ℝ) * N ^ (2 / 64 : ℝ)) := by
        rw [show 512 * ((2 * 128 ^ 2 * C_main) * N ^ (1 / 2 : ℝ) * N ^ (1 / 8 : ℝ) * N ^ (2 / 64 : ℝ) * N ^ (2 / 64 : ℝ)) =
            (512 * (2 * 128 ^ 2 * C_main)) * (N ^ (1 / 2 : ℝ) * N ^ (1 / 8 : ℝ) * N ^ (2 / 64 : ℝ) * N ^ (2 / 64 : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right hC_le (by positivity)
      have h2 : N ^ (2 / 64 : ℝ) * (N ^ (1 / 2 : ℝ) * N ^ (1 / 8 : ℝ) * N ^ (2 / 64 : ℝ) * N ^ (2 / 64 : ℝ)) ≤ N ^ (22 / 25 : ℝ) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    calc C_main * ((Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2)
        ≤ C_main * (N ^ (1 / 2 : ℝ) * N ^ (1 / 8 : ℝ) * (2 * N ^ (2 / 64 : ℝ)) * (128 ^ 2 * N ^ (2 / 64 : ℝ))) := by gcongr
      _ = (2 * 128 ^ 2 * C_main) * N ^ (1 / 2 : ℝ) * N ^ (1 / 8 : ℝ) * N ^ (2 / 64 : ℝ) * N ^ (2 / 64 : ℝ) := by ring
      _ ≤ (1 / 512 : ℝ) * N ^ (22 / 25 : ℝ) := hmul_bd
  have hT4 : C_main * ((N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) ≤
      (1 / 512 : ℝ) * N ^ (22 / 25 : ℝ) := by
    have hQ0_34 : N ^ (3 / 16 : ℝ) / 2 ≤ (Q0 : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (N ^ (1 / 4 : ℝ) / 2) ^ (3 / 4 : ℝ) ≤ (Q0 : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hQ0_ge_N14_half (by norm_num)
      have h2 : (N ^ (1 / 4 : ℝ) / 2) ^ (3 / 4 : ℝ) = N ^ (3 / 16 : ℝ) / (2 : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hN0.le]; norm_num
      have h2_le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h3 : N ^ (3 / 16 : ℝ) / 2 ≤ N ^ (3 / 16 : ℝ) / (2 : ℝ) ^ (3 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2_le
      linarith
    have hC4 : 512 * (4 * C_main) ≤ N ^ (1 / 64 : ℝ) := by
      have h1 : 512 * (4 * C_main) ≤ K_err := by
        have : 10 ^ 6 * (C_main + 1) ≤ K_err := le_max_right _ _; linarith
      exact h1.trans hK_le
    have hdiv_le : N / ((A : ℝ) * (B : ℝ)) ≤ N := div_le_self hN0.le hAB1
    calc C_main * ((N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ))
        ≤ C_main * (N * (2 * N ^ (2 / 64 : ℝ)) / (N ^ (3 / 16 : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
            (mul_le_mul hdiv_le hABn_164 (by positivity) hN0.le) (by positivity) hQ0_34) hC_main.le
      _ = (4 * C_main) * (N ^ (1 : ℝ) * N ^ (2 / 64 : ℝ) / N ^ (3 / 16 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = (4 * C_main) * N ^ (1 + 2 / 64 - 3 / 16 : ℝ) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_sub hN0]
      _ ≤ (1 / 512 : ℝ) * N ^ (22 / 25 : ℝ) := by
          have h1 : 512 * ((4 * C_main) * N ^ (1 + 2 / 64 - 3 / 16 : ℝ)) ≤
              N ^ (1 / 64 : ℝ) * N ^ (1 + 2 / 64 - 3 / 16 : ℝ) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC4 (by positivity)
          have h2 : N ^ (1 / 64 : ℝ) * N ^ (1 + 2 / 64 - 3 / 16 : ℝ) ≤ N ^ (22 / 25 : ℝ) := by
            rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith
  have hsum4 : 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 +
      400 * N * Real.log (3 * N) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
      C_main * ((N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) *
          Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
        (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2 +
        (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) ≤
      (1 / 128 : ℝ) * N ^ (22 / 25 : ℝ) := by
    have hrearr : 400 * N * Real.log (3 * N) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
        C_main * ((N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) *
            Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
          (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2 +
          (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) =
        (400 * N * Real.log (3 * N) + C_main * (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ)) *
          Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
        C_main * ((Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2) +
        C_main * ((N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) := by ring
    linarith only [hrearr, hT1, hT2, hT3, hT4]
  calc _ ≤ (1 / 128 : ℝ) * N ^ (22 / 25 : ℝ) := hsum4
    _ ≤ (1 / 16 : ℝ) * Real.exp (-2) * (ϑ * (N / ((A : ℝ) * (B : ℝ)))) := by
        nlinarith only [hexp2_ge, htarget_lb, Real.rpow_nonneg hN0.le (22 / 25 : ℝ)]
    _ = (1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ))) := by ring

end

end KcTwoCoeff
