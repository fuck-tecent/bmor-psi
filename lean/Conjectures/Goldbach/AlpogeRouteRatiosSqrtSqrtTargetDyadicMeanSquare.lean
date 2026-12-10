import Mathlib
import Conjectures.Goldbach.VinogradovThreePrimes
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtWeightedMajorArcBeta
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanWeightedMajorant

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtSqrtTargetDyadicMeanSquare_aux

open Finset Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology
open GoldbachMajorArc
open GoldbachBlockGeometry (arcs width center majorContribution)

noncomputable section

/-! ## Section 1: Weights, phases, exact Fourier extraction, and Riemann sum -/

def sqrtWt (X k : ℕ) : ℝ := Real.sqrt ((k : ℝ) / (X : ℝ))
def wtPrime (X k : ℕ) : ℝ := sqrtWt X k * primeWeight k
def S_wt (X : ℕ) (t : ℝ) : ℂ := ∑ k ∈ range (2 * X + 1), (wtPrime X k : ℂ) * phase ((k : ℝ) * t)
def K_wt (X : ℕ) (β : ℝ) : ℂ := ∑ k ∈ range (2 * X + 1), (sqrtWt X k : ℂ) * phase ((k : ℝ) * β)
def F_wt (X N : ℕ) (t : ℝ) : ℂ := (S_wt X t) ^ 2 * phase (-(N : ℝ) * t)
def K2_wt (X N : ℕ) (β : ℝ) : ℂ := (K_wt X β) ^ 2 * phase (-(N : ℝ) * β)

def Up (N : ℕ) : ℝ :=
  ∑ n ∈ range (N + 1),
    Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) ^ 2 * primeWeight n * primeWeight (N - n)

private lemma sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  have h1 : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

lemma phase_add' (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_phase' (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_int' (m : ℤ) : phase (m : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma phase_conj' (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma continuous_phase' : Continuous phase := by unfold phase; fun_prop

lemma continuous_S_wt (X : ℕ) : Continuous (S_wt X) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_phase'.comp (continuous_const.mul continuous_id))

lemma continuous_K_wt (X : ℕ) : Continuous (K_wt X) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_phase'.comp (continuous_const.mul continuous_id))

lemma continuous_F_wt (X N : ℕ) : Continuous (F_wt X N) :=
  ((continuous_S_wt X).pow 2).mul (continuous_phase'.comp (continuous_const.mul continuous_id))

lemma continuous_K2_wt (X N : ℕ) : Continuous (K2_wt X N) :=
  ((continuous_K_wt X).pow 2).mul (continuous_phase'.comp (continuous_const.mul continuous_id))

lemma sqrtWt_nonneg (X k : ℕ) : 0 ≤ sqrtWt X k := Real.sqrt_nonneg _
lemma sqrtWt_zero (X : ℕ) : sqrtWt X 0 = 0 := by simp [sqrtWt]

lemma sqrtWt_mono (X : ℕ) {j k : ℕ} (hjk : j ≤ k) : sqrtWt X j ≤ sqrtWt X k :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast hjk) (Nat.cast_nonneg X))

lemma sqrtWt_top {X : ℕ} (hX : 1 ≤ X) : sqrtWt X (2 * X) = Real.sqrt 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  unfold sqrtWt; congr 1; push_cast; field_simp [hXpos.ne']

lemma sqrtWt_le_sqrt_two {X k : ℕ} (hX : 1 ≤ X) (hk : k ≤ 2 * X) : sqrtWt X k ≤ Real.sqrt 2 :=
  (sqrtWt_mono X hk).trans_eq (sqrtWt_top hX)

lemma integral_phase_int (a : ℝ) (m : ℤ) :
    (∫ t in a..(a + 1), phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  have hrew : (∫ t in a..(a + 1), phase ((m : ℝ) * t)) =
      ∫ t in a..(a + 1), Complex.exp (((2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I) * (t : ℂ)) :=
    intervalIntegral.integral_congr fun t _ => by unfold phase; congr 1; push_cast; ring
  rw [hrew]
  by_cases hm : m = 0
  · subst hm; simp
  · have hc : (2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        (by exact_mod_cast hm)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hper : Complex.exp ((2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I * ((a + 1 : ℝ) : ℂ)) =
        Complex.exp ((2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I * (a : ℂ)) := by
      have harg : (2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I * ((a + 1 : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I * (a : ℂ) +
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div, ite_eq_right hm]

lemma integral_sq_phase_eq (X N : ℕ) (hN : N ≤ 2 * X) (u : ℕ → ℝ) (a : ℝ) :
    (∫ t in a..(a + 1),
        (∑ k ∈ range (2 * X + 1), (u k : ℂ) * phase ((k : ℝ) * t)) ^ 2 *
          phase (-(N : ℝ) * t)) =
      ((∑ n ∈ range (N + 1), u n * u (N - n) : ℝ) : ℂ) := by
  let R := range (2 * X + 1)
  let term : ℕ → ℕ → ℝ → ℂ := fun k j t =>
    ((u k * u j : ℝ) : ℂ) * phase (((((k : ℤ) + j - N : ℤ) : ℝ)) * t)
  have hcont (k j : ℕ) : Continuous (term k j) :=
    continuous_const.mul (continuous_phase'.comp (continuous_const.mul continuous_id))
  have hpoint (t : ℝ) :
      (∑ k ∈ R, (u k : ℂ) * phase ((k : ℝ) * t)) ^ 2 * phase (-(N : ℝ) * t) =
        ∑ k ∈ R, ∑ j ∈ R, term k j t := by
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [term]
    have hph : phase ((k : ℝ) * t) * phase ((j : ℝ) * t) * phase (-(N : ℝ) * t) =
        phase (((((k : ℤ) + j - N : ℤ) : ℝ)) * t) := by
      rw [← phase_add', ← phase_add']; congr 1; push_cast; ring
    rw [Complex.ofReal_mul, ← hph]; ring
  change (∫ t in a..(a + 1),
      (∑ k ∈ R, (u k : ℂ) * phase ((k : ℝ) * t)) ^ 2 * phase (-(N : ℝ) * t)) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (continuous_finsetSum R fun j _ => hcont k j).intervalIntegrable _ _]
  have houter :
      (∑ k ∈ R, ∫ t in a..(a + 1), ∑ j ∈ R, term k j t) =
        ∑ k ∈ R, if k ≤ N then ((u k * u (N - k) : ℝ) : ℂ) else 0 := by
    refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (hcont k j).intervalIntegrable _ _]
    have hinner :
        (∑ j ∈ R, ∫ t in a..(a + 1), term k j t) =
          ∑ j ∈ R, if k + j = N then ((u k * u j : ℝ) : ℂ) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      dsimp only [term]
      rw [intervalIntegral.integral_const_mul, integral_phase_int a ((k : ℤ) + j - N)]
      by_cases heq : k + j = N
      · have hz : (k : ℤ) + j - N = 0 := by omega
        rw [ite_eq_left hz, ite_eq_left heq, mul_one]
      · have hz : (k : ℤ) + j - N ≠ 0 := by omega
        rw [ite_eq_right hz, ite_eq_right heq, mul_zero]
    rw [hinner]
    by_cases hk : k ≤ N
    · rw [ite_eq_left hk, sum_eq_single_of_mem (N - k) (mem_range.mpr (by omega))]
      · rw [ite_eq_left (by omega)]
      · intro j _ hne; rw [ite_eq_right (by omega)]
    · rw [ite_eq_right hk]
      exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  rw [houter, ← sum_filter]
  have hfilt : R.filter (fun k => k ≤ N) = range (N + 1) := by
    ext k; simp only [R, mem_filter, mem_range]; omega
  rw [hfilt, Complex.ofReal_sum]

lemma integral_F_wt_eq {X N : ℕ} (hX : 1 ≤ X) (hN : N ≤ 2 * X) :
    (∫ t in (0 : ℝ)..1, F_wt X N t) = (((N : ℝ) ^ 2 / (X : ℝ) * Up N : ℝ) : ℂ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have h := integral_sq_phase_eq X N hN (wtPrime X) 0
  simp only [zero_add] at h
  change (∫ t in (0 : ℝ)..1,
      (∑ k ∈ range (2 * X + 1), (wtPrime X k : ℂ) * phase ((k : ℝ) * t)) ^ 2 *
        phase (-(N : ℝ) * t)) = _
  rw [h]; congr 1; unfold Up; rw [Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  unfold wtPrime sqrtWt
  have hsq : Real.sqrt ((n : ℝ) / (X : ℝ)) * Real.sqrt (((N - n : ℕ) : ℝ) / (X : ℝ)) =
      Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (X : ℝ) := by
    rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg n) hXpos.le), div_mul_div_comm, ← sq,
      Real.sqrt_div (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg (N - n))),
      Real.sqrt_sq hXpos.le]
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
    calc Real.sqrt ((n : ℝ) / (X : ℝ)) * primeWeight n *
            (Real.sqrt (((N - n : ℕ) : ℝ) / (X : ℝ)) * primeWeight (N - n))
        = (Real.sqrt ((n : ℝ) / (X : ℝ)) * Real.sqrt (((N - n : ℕ) : ℝ) / (X : ℝ))) *
            primeWeight n * primeWeight (N - n) := by ring
      _ = Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (X : ℝ) *
            primeWeight n * primeWeight (N - n) := by rw [hsq]
      _ = (N : ℝ) ^ 2 / (X : ℝ) *
            (Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) ^ 2 *
              primeWeight n * primeWeight (N - n)) := by field_simp [hNpos.ne', hXpos.ne']

lemma integral_K2_wt_full {X N : ℕ} (hX : 1 ≤ X) (hN : N ≤ 2 * X) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), K2_wt X N β) =
      (((∑ n ∈ range (N + 1), Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ))) / (X : ℝ) : ℝ) : ℂ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have h := integral_sq_phase_eq X N hN (sqrtWt X) (-(1 / 2 : ℝ))
  rw [show (-(1 / 2 : ℝ)) + 1 = (1 / 2 : ℝ) by norm_num] at h
  change (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
      (∑ k ∈ range (2 * X + 1), (sqrtWt X k : ℂ) * phase ((k : ℝ) * β)) ^ 2 *
        phase (-(N : ℝ) * β)) = _
  rw [h]; congr 1; rw [Finset.sum_div]
  refine sum_congr rfl fun n _ => ?_
  unfold sqrtWt
  rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg n) hXpos.le), div_mul_div_comm, ← sq,
    Real.sqrt_div (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg (N - n))),
    Real.sqrt_sq hXpos.le]

lemma parseval_K_wt (X : ℕ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖K_wt X β‖ ^ 2) =
      ∑ k ∈ range (2 * X + 1), (sqrtWt X k) ^ 2 := by
  let R := range (2 * X + 1)
  let term : ℕ → ℕ → ℝ → ℂ := fun k j β =>
    ((sqrtWt X k : ℂ) * (sqrtWt X j : ℂ)) * phase (((((j : ℤ) - (k : ℤ) : ℤ) : ℝ)) * β)
  let z : ℝ → ℂ := fun β => ∑ k ∈ R, ∑ j ∈ R, term k j β
  have hcont (k j : ℕ) : Continuous (term k j) :=
    continuous_const.mul (continuous_phase'.comp (continuous_const.mul continuous_id))
  have hpoint (β : ℝ) : (‖K_wt X β‖ ^ 2 : ℝ) = (z β).re := by
    have hns : (Complex.normSq (K_wt X β) : ℂ) = z β := by
      rw [Complex.normSq_eq_conj_mul_self]; unfold K_wt; rw [map_sum, sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      simp only [map_mul, Complex.conj_ofReal, phase_conj']
      have hmul : phase (-((k : ℝ) * β)) * phase ((j : ℝ) * β) =
          phase (((((j : ℤ) - (k : ℤ) : ℤ) : ℝ)) * β) := by
        rw [← phase_add']; congr 1; push_cast; ring
      dsimp only [term]; rw [← hmul]; ring
    simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using congrArg Complex.re hns
  have h12 : (-(1 / 2 : ℝ)) + 1 = (1 / 2 : ℝ) := by norm_num
  have hmain : (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), z β) =
      ((∑ k ∈ R, (sqrtWt X k) ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (continuous_finsetSum R fun j _ => hcont k j).intervalIntegrable _ _]
    have hstep : ∀ k ∈ R, (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ∑ j ∈ R, term k j β) =
        ((sqrtWt X k) ^ 2 : ℂ) := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum fun j _ => (hcont k j).intervalIntegrable _ _]
      have hinner : (∑ j ∈ R, ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), term k j β) =
          ∑ j ∈ R, if j = k then ((sqrtWt X k : ℂ) * (sqrtWt X j : ℂ)) else 0 := by
        refine sum_congr rfl fun j _ => ?_
        dsimp only [term]; rw [intervalIntegral.integral_const_mul]
        have hint := integral_phase_int (-(1 / 2 : ℝ)) ((j : ℤ) - (k : ℤ))
        rw [h12] at hint; rw [hint]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
          rw [ite_eq_right hne, ite_eq_right hjk, mul_zero]
      rw [hinner, sum_ite_eq' R k, ite_eq_left hk, sq]
    rw [sum_congr rfl hstep]; push_cast; rfl
  have hcont_z : Continuous z := continuous_finsetSum R fun k _ =>
    continuous_finsetSum R fun j _ => hcont k j
  calc (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖K_wt X β‖ ^ 2)
      = ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (z β).re :=
        intervalIntegral.integral_congr fun β _ => hpoint β
    _ = (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), z β).re :=
        intervalIntegral.intervalIntegral_re (hcont_z.intervalIntegrable _ _)
    _ = ∑ k ∈ R, (sqrtWt X k) ^ 2 := by rw [hmain]; exact Complex.ofReal_re _

lemma norm_K2_wt_integral_le {X N : ℕ} (hX : 1 ≤ X) {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) :
    ‖∫ β in (-w)..w, K2_wt X N β‖ ≤ 6 * (X : ℝ) := by
  have hcont : Continuous (fun β : ℝ => ‖K_wt X β‖ ^ 2) := (continuous_K_wt X).norm.pow 2
  have hnorm_eq (β : ℝ) : ‖K2_wt X N β‖ = ‖K_wt X β‖ ^ 2 := by
    unfold K2_wt; rw [norm_mul, norm_pow, norm_phase', mul_one]
  calc ‖∫ β in (-w)..w, K2_wt X N β‖
      ≤ ∫ β in (-w)..w, ‖K2_wt X N β‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ = ∫ β in (-w)..w, ‖K_wt X β‖ ^ 2 :=
        intervalIntegral.integral_congr fun β _ => hnorm_eq β
    _ ≤ ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖K_wt X β‖ ^ 2 :=
        intervalIntegral.integral_mono_interval (by linarith) (by linarith) hw
          (Eventually.of_forall fun _ => sq_nonneg _) (hcont.intervalIntegrable _ _)
    _ = ∑ k ∈ range (2 * X + 1), (sqrtWt X k) ^ 2 := parseval_K_wt X
    _ ≤ ∑ _k ∈ range (2 * X + 1), (2 : ℝ) := by
        refine sum_le_sum fun k hk => ?_
        have h1 := pow_le_pow_left₀ (sqrtWt_nonneg X k)
          (sqrtWt_le_sqrt_two hX (Nat.lt_succ_iff.mp (mem_range.mp hk))) 2
        rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    _ = (2 * (X : ℝ) + 1) * 2 := by simp
    _ ≤ 6 * (X : ℝ) := by
        have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        linarith

private lemma sqrt_prod_le_half (N : ℕ) (x : ℝ) :
    Real.sqrt (x * ((N : ℝ) - x)) ≤ (N : ℝ) / 2 := by
  calc Real.sqrt (x * ((N : ℝ) - x))
      ≤ Real.sqrt (((N : ℝ) / 2) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - (N : ℝ) / 2)])
    _ = (N : ℝ) / 2 := Real.sqrt_sq (by positivity)

private lemma integral_nat_split (f : ℝ → ℝ) (hf : Continuous f) :
    ∀ k : ℕ, (∫ x in (0 : ℝ)..(k : ℝ), f x) =
      ∑ n ∈ range k, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih, intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

private lemma integral_unit_bounds {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) {lo hi : ℝ}
    (hlo : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), lo ≤ f x)
    (hhi : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), f x ≤ hi) :
    lo ≤ (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x) ∧
      (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x) ≤ hi := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hc (c : ℝ) : (∫ _x in (n : ℝ)..((n + 1 : ℕ) : ℝ), c) = c := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  exact ⟨(hc lo).symm.trans_le (intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hf.intervalIntegrable _ _) hlo),
    (intervalIntegral.integral_mono_on hle (hf.intervalIntegrable _ _)
      intervalIntegrable_const hhi).trans_eq (hc hi)⟩

lemma riemann_sqrt_beta_error {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ range (N + 1), Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ))) -
      Real.pi * (N : ℝ) ^ 2 / 8| ≤ 2 * (N : ℝ) := by
  let f : ℝ → ℝ := fun x => Real.sqrt (x * ((N : ℝ) - x))
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hbeta : (∫ x in (0 : ℝ)..(N : ℝ), f x) = Real.pi * (N : ℝ) ^ 2 / 8 :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtWeightedMajorArcBeta (N : ℝ) (Nat.cast_nonneg N)
  have hsum_eq : (∑ n ∈ range (N + 1), Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ))) =
      ∑ n ∈ range N, f (n : ℝ) := by
    rw [sum_range_succ, show Real.sqrt ((N : ℝ) * ((N - N : ℕ) : ℝ)) = 0 by simp, add_zero]
    refine sum_congr rfl fun n hn => ?_
    dsimp only [f]; rw [Nat.cast_sub (le_of_lt (mem_range.mp hn))]
  rw [hsum_eq, ← hbeta, integral_nat_split f hf_cont N]
  let m : ℕ := N / 2
  have hm_lt : m < N := by dsimp only [m]; omega
  have hm_le : m + 1 ≤ N := by omega
  have h2m_le : (2 * m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * m ≤ N by dsimp only [m]; omega)
  have hN_le_2m1 : (N : ℝ) ≤ (2 * m + 1 : ℝ) := by
    exact_mod_cast (show N ≤ 2 * m + 1 by dsimp only [m]; omega)
  have hsplit_sum (g : ℕ → ℝ) :
      (∑ n ∈ range N, g n) = (∑ n ∈ range m, g n) + g m + ∑ n ∈ Ico (m + 1) N, g n := by
    have h1 : range N = range (m + 1) ∪ Ico (m + 1) N := by
      ext k; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range (m + 1)) (Ico (m + 1) N) := by
      rw [disjoint_left]; intro k hk1 hk2; simp only [mem_range, mem_Ico] at hk1 hk2; omega
    rw [h1, sum_union hdisj, sum_range_succ]
  rw [hsplit_sum (fun n => f (n : ℝ)), hsplit_sum (fun n => ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x)]
  let dL := (∑ n ∈ range m, f (n : ℝ)) - ∑ n ∈ range m, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x
  let dM := f (m : ℝ) - ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), f x
  let dR := (∑ n ∈ Ico (m + 1) N, f (n : ℝ)) -
    ∑ n ∈ Ico (m + 1) N, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x
  have hrearr :
      ((∑ n ∈ range m, f (n : ℝ)) + f (m : ℝ) + ∑ n ∈ Ico (m + 1) N, f (n : ℝ)) -
        ((∑ n ∈ range m, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x) +
          (∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), f x) +
          ∑ n ∈ Ico (m + 1) N, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x) = dL + dM + dR := by
    dsimp only [dL, dM, dR]; ring
  rw [hrearr]
  have hleft : |dL| ≤ (N : ℝ) / 2 := by
    have hstep (n : ℕ) (hn : n ∈ range m) :=
      integral_unit_bounds hf_cont n (lo := f (n : ℝ)) (hi := f ((n + 1 : ℕ) : ℝ))
        (fun x hx => Real.sqrt_le_sqrt (by
          have hn1 : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_range.mp hn)
          nlinarith [hx.1, hx.2, hn1, h2m_le]))
        (fun x hx => Real.sqrt_le_sqrt (by
          have hn1 : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_range.mp hn)
          nlinarith [hx.1, hx.2, hn1, h2m_le]))
    have hlo : ∑ n ∈ range m, f (n : ℝ) ≤
        ∑ n ∈ range m, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x := sum_le_sum fun n hn => (hstep n hn).1
    have hhi : ∑ n ∈ range m, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x ≤
        ∑ n ∈ range m, f ((n + 1 : ℕ) : ℝ) := sum_le_sum fun n hn => (hstep n hn).2
    have htele : (∑ n ∈ range m, f ((n + 1 : ℕ) : ℝ)) - (∑ n ∈ range m, f (n : ℝ)) =
        f (m : ℝ) - f 0 := by
      rw [← sum_sub_distrib, sum_range_sub (fun k => f (k : ℝ)) m, Nat.cast_zero]
    have hf0 : f 0 = 0 := by simp [f]
    have hfm : f (m : ℝ) ≤ (N : ℝ) / 2 := sqrt_prod_le_half N (m : ℝ)
    dsimp only [dL]; rw [abs_le]; constructor <;> linarith
  have hmid : |dM| ≤ (N : ℝ) / 2 := by
    have hb := integral_unit_bounds hf_cont m (lo := 0) (hi := (N : ℝ) / 2)
      (fun _ _ => Real.sqrt_nonneg _) (fun x _ => sqrt_prod_le_half N x)
    have hf_nn : 0 ≤ f (m : ℝ) := Real.sqrt_nonneg _
    have hf_le : f (m : ℝ) ≤ (N : ℝ) / 2 := sqrt_prod_le_half N (m : ℝ)
    dsimp only [dM]; rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
  have hright : |dR| ≤ (N : ℝ) / 2 := by
    have hstep (n : ℕ) (hn : n ∈ Ico (m + 1) N) :=
      integral_unit_bounds hf_cont n (lo := f ((n + 1 : ℕ) : ℝ)) (hi := f (n : ℝ))
        (fun x hx => Real.sqrt_le_sqrt (by
          have hn_ge : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Ico.mp hn).1
          push_cast at hn_ge; nlinarith [hx.1, hx.2, hn_ge, hN_le_2m1]))
        (fun x hx => Real.sqrt_le_sqrt (by
          have hn_ge : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Ico.mp hn).1
          push_cast at hn_ge; nlinarith [hx.1, hx.2, hn_ge, hN_le_2m1]))
    have hlo : ∑ n ∈ Ico (m + 1) N, f ((n + 1 : ℕ) : ℝ) ≤
        ∑ n ∈ Ico (m + 1) N, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x :=
      sum_le_sum fun n hn => (hstep n hn).1
    have hhi : ∑ n ∈ Ico (m + 1) N, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x ≤
        ∑ n ∈ Ico (m + 1) N, f (n : ℝ) := sum_le_sum fun n hn => (hstep n hn).2
    have htele : (∑ n ∈ Ico (m + 1) N, f (n : ℝ)) - (∑ n ∈ Ico (m + 1) N, f ((n + 1 : ℕ) : ℝ)) =
        f ((m + 1 : ℕ) : ℝ) - f (N : ℝ) := by
      have hsub := sum_Ico_sub (f := fun k => f (k : ℝ)) hm_le
      have hneg : (∑ n ∈ Ico (m + 1) N, f (n : ℝ)) -
          (∑ n ∈ Ico (m + 1) N, f ((n + 1 : ℕ) : ℝ)) =
          -(∑ n ∈ Ico (m + 1) N, (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))) := by rw [sum_sub_distrib]; ring
      rw [hneg, hsub]; ring
    have hfN : f (N : ℝ) = 0 := by simp [f]
    have hfm1 : f ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := sqrt_prod_le_half N ((m + 1 : ℕ) : ℝ)
    dsimp only [dR]; rw [abs_le]; constructor <;> linarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith [abs_add_le (dL + dM) dR, abs_add_le dL dM]

/-! ## Section 2: General Abel summation for `sqrtWt` and kernel tail decay -/

lemma norm_sum_sqrtWt_mul_le {X : ℕ} (hX : 1 ≤ X) (g : ℕ → ℂ) {B : ℝ}
    (hinit : ∀ m : ℕ, m ≤ 2 * X → ‖∑ k ∈ range (m + 1), g k‖ ≤ B) :
    ‖∑ k ∈ range (2 * X + 1), (sqrtWt X k : ℂ) * g k‖ ≤ 2 * Real.sqrt 2 * B := by
  let v : ℕ → ℂ := fun k => (sqrtWt X k : ℂ)
  have habel := Finset.sum_range_by_parts (M := ℂ) v g (2 * X + 1)
  simp only [Nat.add_sub_cancel, smul_eq_mul] at habel
  have hfirst : ‖v (2 * X) * ∑ k ∈ range (2 * X + 1), g k‖ ≤ Real.sqrt 2 * B := by
    rw [norm_mul, show ‖v (2 * X)‖ = Real.sqrt 2 by
      dsimp only [v]; rw [Complex.norm_real, Real.norm_eq_abs, sqrtWt_top hX,
        abs_of_nonneg (Real.sqrt_nonneg _)]]
    exact mul_le_mul_of_nonneg_left (hinit (2 * X) le_rfl) (Real.sqrt_nonneg _)
  have htail : ‖∑ i ∈ range (2 * X), (v (i + 1) - v i) * ∑ k ∈ range (i + 1), g k‖ ≤
      Real.sqrt 2 * B := by
    calc ‖∑ i ∈ range (2 * X), (v (i + 1) - v i) * ∑ k ∈ range (i + 1), g k‖
        ≤ ∑ i ∈ range (2 * X), ‖(v (i + 1) - v i) * ∑ k ∈ range (i + 1), g k‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range (2 * X), (sqrtWt X (i + 1) - sqrtWt X i) * B := by
          refine sum_le_sum fun i hi => ?_
          rw [norm_mul, show ‖v (i + 1) - v i‖ = sqrtWt X (i + 1) - sqrtWt X i by
            dsimp only [v]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr (sqrtWt_mono X (Nat.le_succ i)))]]
          exact mul_le_mul_of_nonneg_left (hinit i (le_of_lt (mem_range.mp hi)))
            (sub_nonneg.mpr (sqrtWt_mono X (Nat.le_succ i)))
      _ = (∑ i ∈ range (2 * X), (sqrtWt X (i + 1) - sqrtWt X i)) * B := (Finset.sum_mul _ _ _).symm
      _ = (sqrtWt X (2 * X) - sqrtWt X 0) * B := by rw [sum_range_sub (sqrtWt X) (2 * X)]
      _ = Real.sqrt 2 * B := by rw [sqrtWt_top hX, sqrtWt_zero, sub_zero]
  change ‖∑ k ∈ range (2 * X + 1), v k * g k‖ ≤ _
  rw [habel]
  calc ‖v (2 * X) * ∑ k ∈ range (2 * X + 1), g k -
          ∑ i ∈ range (2 * X), (v (i + 1) - v i) * ∑ k ∈ range (i + 1), g k‖
      ≤ ‖v (2 * X) * ∑ k ∈ range (2 * X + 1), g k‖ +
        ‖∑ i ∈ range (2 * X), (v (i + 1) - v i) * ∑ k ∈ range (i + 1), g k‖ := norm_sub_le _ _
    _ ≤ Real.sqrt 2 * B + Real.sqrt 2 * B := add_le_add hfirst htail
    _ = 2 * Real.sqrt 2 * B := by ring

lemma norm_kernel_le_inv_two_abs (m : ℕ) {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖kernel m β‖ ≤ 1 / (2 * |β|) := by
  have hpi_abs_nn : 0 ≤ Real.pi * |β| := mul_nonneg Real.pi_pos.le (abs_nonneg β)
  have hsin_lower : 2 * |β| ≤ |Real.sin (Real.pi * β)| := by
    have h1 := Real.mul_le_sin hpi_abs_nn (by nlinarith [Real.pi_pos] : Real.pi * |β| ≤ Real.pi / 2)
    rw [show 2 / Real.pi * (Real.pi * |β|) = 2 * |β| by field_simp [Real.pi_ne_zero]] at h1
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |β|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hpi_abs_nn (by nlinarith [Real.pi_pos, hβ])
    have habs_sin : Real.sin (Real.pi * |β|) = |Real.sin (Real.pi * β)| := by
      rcases le_total 0 β with h0 | h0
      · rw [abs_of_nonneg h0] at hsin_nn ⊢; exact (abs_of_nonneg hsin_nn).symm
      · rw [abs_of_nonpos h0, mul_neg, Real.sin_neg] at hsin_nn ⊢
        exact (abs_of_nonpos (by linarith)).symm
    linarith
  have habs_pos : 0 < |β| := abs_pos.mpr hβ0
  let z : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ))
  have hk_eq : kernel m β = ∑ j ∈ range (m + 1), z ^ j := by
    unfold kernel phase
    refine sum_congr rfl fun j _ => ?_
    dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal (2 * Real.pi * β)
  have hz_sub : ‖z - 1‖ = 2 * |Real.sin (Real.pi * β)| := by
    dsimp only [z]; rw [Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * Real.pi * β / 2 = Real.pi * β by ring, Real.norm_eq_abs, abs_mul]; norm_num
  have hprod : ‖∑ j ∈ range (m + 1), z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul z (m + 1)]
    calc ‖z ^ (m + 1) - 1‖ ≤ ‖z ^ (m + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, hz_norm]; norm_num
  rw [hk_eq]
  calc ‖∑ j ∈ range (m + 1), z ^ j‖
      ≤ 2 / ‖z - 1‖ := (le_div_iff₀ (by linarith)).mpr hprod
    _ ≤ 2 / (4 * |β|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _ = 1 / (2 * |β|) := by field_simp [habs_pos.ne']; ring

lemma norm_K_wt_le_inv_abs {X : ℕ} (hX : 1 ≤ X) {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖K_wt X β‖ ≤ Real.sqrt 2 / |β| := by
  have habs_pos : 0 < |β| := abs_pos.mpr hβ0
  have h := norm_sum_sqrtWt_mul_le hX (fun k => phase ((k : ℝ) * β))
    (B := 1 / (2 * |β|)) (fun m _ => norm_kernel_le_inv_two_abs m hβ0 hβ)
  exact h.trans_eq (by field_simp [habs_pos.ne'])

lemma norm_K2_wt_tail_le {X N : ℕ} (hX : 1 ≤ X) {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    ‖(∫ β in (-w)..w, K2_wt X N β) - (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), K2_wt X N β)‖ ≤
      4 / w := by
  let g : ℝ → ℂ := K2_wt X N
  have hg_cont : Continuous g := continuous_K2_wt X N
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (-w))
    (hg_cont.intervalIntegrable (μ := volume) (-w) w)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) w)
    (hg_cont.intervalIntegrable (μ := volume) w (1 / 2 : ℝ))
  have hdiff : (∫ β in (-w)..w, g β) - (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), g β) =
      -((∫ β in (-(1 / 2 : ℝ))..(-w), g β) + (∫ β in w..(1 / 2 : ℝ), g β)) := by
    rw [← hsplit2, ← hsplit1]; ring
  have hnorm_g : ∀ β : ℝ, β ≠ 0 → |β| ≤ 1 / 2 → ‖g β‖ ≤ 2 * |β| ^ (-(2 : ℝ)) := by
    intro β hβ0 hβ
    dsimp only [g, K2_wt]; rw [norm_mul, norm_pow, norm_phase', mul_one]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_K_wt_le_inv_abs hX hβ0 hβ) 2
    refine h1.trans_eq ?_
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (abs_nonneg β)]
    norm_cast
  have h0_nmem : (0 : ℝ) ∉ Set.uIcc w (1 / 2 : ℝ) := by
    rw [Set.uIcc_of_le hw]; intro h0; linarith [h0.1]
  have hpow_int : (∫ u in w..(1 / 2 : ℝ), (2 : ℝ) * u ^ (-(2 : ℝ))) ≤ 2 / w := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0_nmem⟩),
      show -(2 : ℝ) + 1 = -(1 : ℝ) by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    have h1 : (2 : ℝ) * (((1 / 2 : ℝ)⁻¹ - w⁻¹) / -(1 : ℝ)) = 2 / w - 4 := by
      field_simp [hw0.ne']; ring
    linarith
  have hrpow_intble : IntervalIntegrable (fun u : ℝ => (2 : ℝ) * u ^ (-(2 : ℝ))) volume w (1 / 2 : ℝ) :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr h0_nmem)).const_mul _
  have hright : ‖∫ β in w..(1 / 2 : ℝ), g β‖ ≤ 2 / w := by
    refine (intervalIntegral.norm_integral_le_integral_norm hw).trans
      ((intervalIntegral.integral_mono_on hw (hg_cont.norm.intervalIntegrable _ _) hrpow_intble ?_).trans hpow_int)
    intro β hβ
    have hβp : 0 < β := hw0.trans_le hβ.1
    simpa only [abs_of_pos hβp] using hnorm_g β hβp.ne' (by rw [abs_of_pos hβp]; exact hβ.2)
  have hleft : ‖∫ β in (-(1 / 2 : ℝ))..(-w), g β‖ ≤ 2 / w := by
    have hcomp : (∫ β in (-(1 / 2 : ℝ))..(-w), ‖g β‖) = ∫ u in w..(1 / 2 : ℝ), ‖g (-u)‖ := by
      simpa using (intervalIntegral.integral_comp_neg (f := fun β : ℝ => ‖g β‖) (a := w) (b := 1 / 2)).symm
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    rw [hcomp]
    refine (intervalIntegral.integral_mono_on hw
      ((hg_cont.comp continuous_neg).norm.intervalIntegrable _ _) hrpow_intble ?_).trans hpow_int
    intro u hu
    have hup : 0 < u := hw0.trans_le hu.1
    change ‖g (-u)‖ ≤ (2 : ℝ) * u ^ (-(2 : ℝ))
    simpa only [abs_neg, abs_of_pos hup] using
      hnorm_g (-u) (neg_ne_zero.mpr hup.ne') (by rw [abs_neg, abs_of_pos hup]; exact hu.2)
  rw [hdiff, norm_neg]
  calc ‖(∫ β in (-(1 / 2 : ℝ))..(-w), g β) + (∫ β in w..(1 / 2 : ℝ), g β)‖
      ≤ ‖∫ β in (-(1 / 2 : ℝ))..(-w), g β‖ + ‖∫ β in w..(1 / 2 : ℝ), g β‖ := norm_add_le _ _
    _ ≤ 2 / w + 2 / w := add_le_add hleft hright
    _ = 4 / w := by ring

lemma norm_K2_wt_sub_main_le {X N : ℕ} (hX : 1 ≤ X) (hN1 : 1 ≤ N) (hN : N ≤ 2 * X)
    {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    ‖(∫ β in (-w)..w, K2_wt X N β) -
      ((((N : ℝ) ^ 2 / (X : ℝ) * (Real.pi / 8) : ℝ) : ℂ))‖ ≤ 4 / w + 4 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have htail := norm_K2_wt_tail_le (N := N) hX hw0 hw
  have hfull := integral_K2_wt_full hX hN
  have hriem : ‖(((∑ n ∈ range (N + 1), Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ))) / (X : ℝ) : ℝ) : ℂ) -
      ((((N : ℝ) ^ 2 / (X : ℝ) * (Real.pi / 8) : ℝ) : ℂ))‖ ≤ 4 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have halg : (∑ n ∈ range (N + 1), Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ))) / (X : ℝ) -
        (N : ℝ) ^ 2 / (X : ℝ) * (Real.pi / 8) =
        ((∑ n ∈ range (N + 1), Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ))) -
          Real.pi * (N : ℝ) ^ 2 / 8) / (X : ℝ) := by ring
    rw [halg, abs_div, abs_of_pos hXpos]
    have hNle : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN
    calc |(∑ n ∈ range (N + 1), Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ))) -
            Real.pi * (N : ℝ) ^ 2 / 8| / (X : ℝ)
        ≤ (2 * (N : ℝ)) / (X : ℝ) := div_le_div_of_nonneg_right (riemann_sqrt_beta_error hN1) hXpos.le
      _ ≤ (2 * (2 * (X : ℝ))) / (X : ℝ) := div_le_div_of_nonneg_right (by linarith) hXpos.le
      _ = 4 := by field_simp [hXpos.ne']; norm_num
  calc ‖(∫ β in (-w)..w, K2_wt X N β) - ((((N : ℝ) ^ 2 / (X : ℝ) * (Real.pi / 8) : ℝ) : ℂ))‖
      ≤ ‖(∫ β in (-w)..w, K2_wt X N β) - (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), K2_wt X N β)‖ +
        ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), K2_wt X N β) -
          ((((N : ℝ) ^ 2 / (X : ℝ) * (Real.pi / 8) : ℝ) : ℂ))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4 / w + 4 := by rw [hfull] at htail ⊢; exact add_le_add htail hriem

/-! ## Section 3: Major-arc approximation for `S_wt` and `F_wt` -/

lemma norm_S_wt_le {X : ℕ} (hX : 1 ≤ X) (t : ℝ) : ‖S_wt X t‖ ≤ 8 * (X : ℝ) := by
  have hsum : ∑ k ∈ range (2 * X + 1), primeWeight k = Chebyshev.theta ((2 * X : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, sum_filter]; rfl
  have h4 : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  unfold S_wt
  calc ‖∑ k ∈ range (2 * X + 1), (wtPrime X k : ℂ) * phase ((k : ℝ) * t)‖
      ≤ ∑ k ∈ range (2 * X + 1), ‖(wtPrime X k : ℂ) * phase ((k : ℝ) * t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ range (2 * X + 1), wtPrime X k := by
        refine sum_congr rfl fun k _ => ?_
        have hnn : 0 ≤ wtPrime X k := mul_nonneg (sqrtWt_nonneg X k) (BulkCircle.pw_pos k)
        rw [norm_mul, norm_phase', mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    _ ≤ ∑ k ∈ range (2 * X + 1), 2 * primeWeight k := by
        refine sum_le_sum fun k hk => ?_
        exact mul_le_mul_of_nonneg_right
          ((sqrtWt_le_sqrt_two hX (Nat.lt_succ_iff.mp (mem_range.mp hk))).trans sqrt_two_le_two)
          (BulkCircle.pw_pos k)
    _ = 2 * Chebyshev.theta ((2 * X : ℕ) : ℝ) := by rw [← mul_sum, hsum]
    _ ≤ 2 * (Real.log 4 * ((2 * X : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (2 * X))) (by norm_num)
    _ ≤ 2 * (2 * ((2 * X : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (2 * X))) (by norm_num)
    _ = 8 * (X : ℝ) := by push_cast; ring

lemma norm_K_wt_le {X : ℕ} (hX : 1 ≤ X) (β : ℝ) : ‖K_wt X β‖ ≤ 6 * (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  unfold K_wt
  calc ‖∑ k ∈ range (2 * X + 1), (sqrtWt X k : ℂ) * phase ((k : ℝ) * β)‖
      ≤ ∑ k ∈ range (2 * X + 1), ‖(sqrtWt X k : ℂ) * phase ((k : ℝ) * β)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (2 * X + 1), (2 : ℝ) := by
        refine sum_le_sum fun k hk => ?_
        rw [norm_mul, norm_phase', mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sqrtWt_nonneg X k)]
        exact (sqrtWt_le_sqrt_two hX (Nat.lt_succ_iff.mp (mem_range.mp hk))).trans sqrt_two_le_two
    _ = (2 * (X : ℝ) + 1) * 2 := by simp
    _ ≤ 6 * (X : ℝ) := by linarith

lemma S_wt_arc_approx {X Q q a : ℕ} {β E : ℝ} (hX : 1 ≤ X) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hβ : |β| ≤ width Q (2 * X) q) (hE : 0 ≤ E)
    (hpref : prefixError (2 * X) ((a : ℝ) / q) (unitMean q a) ≤ (q : ℝ) * E) :
    ‖S_wt X ((a : ℝ) / q + β) - unitMean q a * K_wt X β‖ ≤ 32 * (Q : ℝ) * E := by
  let r : ℝ := (a : ℝ) / q
  let A : ℂ := unitMean q a
  let g : ℕ → ℂ := fun k => centerErrorTerm r A k * phase ((k : ℝ) * β)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (hq.trans hqQ)
  have hqR : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
  have heq : S_wt X (r + β) - A * K_wt X β =
      ∑ k ∈ range (2 * X + 1), (sqrtWt X k : ℂ) * g k := by
    unfold S_wt K_wt wtPrime; rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [g, centerErrorTerm]; rw [mul_add, phase_add', Complex.ofReal_mul]; ring
  have hinit : ∀ m : ℕ, m ≤ 2 * X → ‖∑ k ∈ range (m + 1), g k‖ ≤ 8 * (Q : ℝ) * E := by
    intro m hm
    have hsum_m : ∑ k ∈ range (m + 1), g k = primeSum m (r + β) - A * kernel m β := by
      unfold primeSum kernel; rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [g, centerErrorTerm]; rw [mul_add, phase_add']; ring
    rw [hsum_m]
    have hpref_m : prefixError m r A ≤ (q : ℝ) * E := (BulkCircle.pref_mono hm r A).trans hpref
    have hbeta_scale : (m : ℝ) * |β| ≤ (Q : ℝ) / (q : ℝ) := by
      have h1 : (m : ℝ) * |β| ≤ (2 * (X : ℝ)) * width Q (2 * X) q :=
        mul_le_mul (by exact_mod_cast hm) hβ (abs_nonneg β) (by positivity)
      exact h1.trans_eq (by unfold width; push_cast; field_simp [hqpos.ne', hXpos.ne'])
    have hpi : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    calc ‖primeSum m (r + β) - A * kernel m β‖
        ≤ prefixError m r A * (1 + 2 * Real.pi * (m : ℝ) * |β|) := shifted_sum_error m r β A
      _ ≤ ((q : ℝ) * E) * (1 + 2 * Real.pi * ((Q : ℝ) / (q : ℝ))) := by
          refine mul_le_mul hpref_m ?_ (by positivity) (by positivity)
          rw [show 2 * Real.pi * (m : ℝ) * |β| = 2 * Real.pi * ((m : ℝ) * |β|) by ring]
          nlinarith [Real.pi_pos]
      _ = E * ((q : ℝ) + 2 * Real.pi * (Q : ℝ)) := by field_simp [hqpos.ne']
      _ ≤ E * (8 * (Q : ℝ)) := mul_le_mul_of_nonneg_left (by nlinarith [hQpos]) hE
      _ = 8 * (Q : ℝ) * E := by ring
  rw [heq]
  calc ‖∑ k ∈ range (2 * X + 1), (sqrtWt X k : ℂ) * g k‖
      ≤ 2 * Real.sqrt 2 * (8 * (Q : ℝ) * E) := norm_sum_sqrtWt_mul_le hX g hinit
    _ ≤ 2 * 2 * (8 * (Q : ℝ) * E) :=
        mul_le_mul_of_nonneg_right (by linarith [sqrt_two_le_two]) (by positivity)
    _ = 32 * (Q : ℝ) * E := by ring

lemma major_arc_approx_wt {X Q N : ℕ} {E : ℝ} (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hsep : 2 * Q ^ 2 < 2 * X)
    (hE : 0 ≤ E)
    (hpref : ∀ q a : ℕ, 0 < q → q ≤ Q →
      prefixError (2 * X) ((a : ℝ) / q) (unitMean q a) ≤ (q : ℝ) * E) :
    ‖majorContribution Q (2 * X) (F_wt X N) -
      ∑ q ∈ Icc 1 Q, coefficient q N *
        ∫ β in -(width Q (2 * X) q)..(width Q (2 * X) q), K2_wt X N β‖ ≤
      896 * (Q : ℝ) ^ 3 * E := by
  let C : ℕ → ℕ → ℂ := fun q a => (unitMean q a) ^ 2 * phase (-(N : ℝ) * ((a : ℝ) / q))
  have hC1 : C 1 0 = C 1 1 := by
    have hu0 : unitMean 1 0 = 1 := by rw [unitMean_eq_ram (by decide : Nat.Coprime 0 1), ram_one]; simp
    have hu1 : unitMean 1 1 = 1 := by rw [unitMean_eq_ram (by decide : Nat.Coprime 1 1), ram_one]; simp
    dsimp only [C]; rw [hu0, hu1]; simp only [Nat.cast_zero, Nat.cast_one, mul_zero, div_one, mul_one]
    rw [show phase (-(N : ℝ)) = 1 by simpa using phase_int' (-(N : ℤ))]; simp [phase]
  have hmaj := GoldbachBlockGeometry.major_error (Q := Q) (F_wt X N) (K2_wt X N)
    (continuous_F_wt X N) (continuous_K2_wt X N) C hC1 hsep
  simp_rw [show ∀ q, (∑ a ∈ (range q).filter (fun a => a.Coprime q), C q a) = coefficient q N from
    fun q => sum_centers_eq_coefficient q N] at hmaj
  refine hmaj.trans ?_
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hq_bound : ∀ q ∈ Icc 1 Q,
      (∑ a ∈ range (q + 1), ∫ β in -(width Q (2 * X) q)..(width Q (2 * X) q),
        ‖F_wt X N (center q a + β) - C q a * K2_wt X N β‖) ≤ 896 * (Q : ℝ) ^ 2 * E := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (mem_Icc.mp hq).2
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hw_nn : 0 ≤ width Q (2 * X) q := GoldbachBlockGeometry.width_nonneg (2 * X) q
    have ha_bound : ∀ a ∈ range (q + 1),
        (∫ β in -(width Q (2 * X) q)..(width Q (2 * X) q),
          ‖F_wt X N (center q a + β) - C q a * K2_wt X N β‖) ≤ 448 * (Q : ℝ) ^ 2 * E / (q : ℝ) := by
      intro a _
      have hpt : ∀ β ∈ Set.Icc (-(width Q (2 * X) q)) (width Q (2 * X) q),
          ‖F_wt X N (center q a + β) - C q a * K2_wt X N β‖ ≤ 448 * (Q : ℝ) * (X : ℝ) * E := by
        intro β hβ
        let r : ℝ := (a : ℝ) / q
        have heq_f : F_wt X N (center q a + β) - C q a * K2_wt X N β =
            ((S_wt X (r + β)) ^ 2 - (unitMean q a * K_wt X β) ^ 2) * phase (-(N : ℝ) * (r + β)) := by
          dsimp only [F_wt, C, K2_wt, center, r]
          rw [show phase (-(N : ℝ) * (r + β)) = phase (-(N : ℝ) * r) * phase (-(N : ℝ) * β) by
            rw [← phase_add']; congr 1; ring, mul_pow]; ring
        rw [heq_f, norm_mul, norm_phase', mul_one, sq_sub_sq, mul_comm (S_wt X (r + β) + _), norm_mul]
        have hdiff := S_wt_arc_approx hX hq1 hqQ (abs_le.mpr hβ) hE (hpref q a hq1 hqQ)
        have hsum_le : ‖S_wt X (r + β) + unitMean q a * K_wt X β‖ ≤ 14 * (X : ℝ) := by
          calc ‖S_wt X (r + β) + unitMean q a * K_wt X β‖
              ≤ ‖S_wt X (r + β)‖ + ‖unitMean q a‖ * ‖K_wt X β‖ := by
                rw [← norm_mul]; exact norm_add_le _ _
            _ ≤ 8 * (X : ℝ) + 1 * (6 * (X : ℝ)) := add_le_add (norm_S_wt_le hX (r + β))
                  (mul_le_mul (BulkCircle.unitMean_norm q a hq1) (norm_K_wt_le hX β)
                    (norm_nonneg _) zero_le_one)
            _ = 14 * (X : ℝ) := by ring
        calc ‖S_wt X (r + β) - unitMean q a * K_wt X β‖ *
                ‖S_wt X (r + β) + unitMean q a * K_wt X β‖
            ≤ (32 * (Q : ℝ) * E) * (14 * (X : ℝ)) :=
              mul_le_mul hdiff hsum_le (norm_nonneg _) (by positivity)
          _ = 448 * (Q : ℝ) * (X : ℝ) * E := by ring
      have hcont_diff : Continuous (fun β => ‖F_wt X N (center q a + β) - C q a * K2_wt X N β‖) :=
        (((continuous_F_wt X N).comp (continuous_const.add continuous_id)).sub
          (continuous_const.mul (continuous_K2_wt X N))).norm
      calc (∫ β in -(width Q (2 * X) q)..(width Q (2 * X) q),
              ‖F_wt X N (center q a + β) - C q a * K2_wt X N β‖)
          ≤ ∫ _β in -(width Q (2 * X) q)..(width Q (2 * X) q), (448 * (Q : ℝ) * (X : ℝ) * E) :=
            intervalIntegral.integral_mono_on (by linarith)
              (hcont_diff.intervalIntegrable _ _) intervalIntegrable_const hpt
        _ = (2 * width Q (2 * X) q) * (448 * (Q : ℝ) * (X : ℝ) * E) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ = 448 * (Q : ℝ) ^ 2 * E / (q : ℝ) := by
            unfold width; push_cast; field_simp [hqpos.ne', hXpos.ne']
    calc (∑ a ∈ range (q + 1), ∫ β in -(width Q (2 * X) q)..(width Q (2 * X) q),
            ‖F_wt X N (center q a + β) - C q a * K2_wt X N β‖)
        ≤ ∑ _a ∈ range (q + 1), (448 * (Q : ℝ) ^ 2 * E / (q : ℝ)) := sum_le_sum ha_bound
      _ = ((q : ℝ) + 1) * (448 * (Q : ℝ) ^ 2 * E / (q : ℝ)) := by simp
      _ ≤ (2 * (q : ℝ)) * (448 * (Q : ℝ) ^ 2 * E / (q : ℝ)) := by
          have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 896 * (Q : ℝ) ^ 2 * E := by field_simp [hqpos.ne']; ring
  calc (∑ q ∈ Icc 1 Q, ∑ a ∈ range (q + 1), ∫ β in -(width Q (2 * X) q)..(width Q (2 * X) q),
          ‖F_wt X N (center q a + β) - C q a * K2_wt X N β‖)
      ≤ ∑ _q ∈ Icc 1 Q, (896 * (Q : ℝ) ^ 2 * E) := sum_le_sum hq_bound
    _ = (Q : ℝ) * (896 * (Q : ℝ) ^ 2 * E) := by simp [Nat.card_Icc]
    _ = 896 * (Q : ℝ) ^ 3 * E := by ring

/-! ## Section 4: Minor-arc sup bound and Bessel fourth-moment bound -/

private lemma nat_log_two_ge_half_log {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) / 2 ≤ (Nat.log 2 (n + 2) : ℝ) := by
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  have hlog_le := Real.log_le_log (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < (n : ℝ))
    (by exact_mod_cast (show n ≤ 2 ^ (Nat.log 2 (n + 2) + 1) by omega) :
      (n : ℝ) ≤ ((2 ^ (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ))
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le
  have hk1R : (1 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by
    exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ n + 2)
  push_cast at hlog_le
  have hstep : ((Nat.log 2 (n + 2) : ℝ) + 1) * Real.log 2 ≤ (2 * (Nat.log 2 (n + 2) : ℝ)) * 1 :=
    mul_le_mul (by linarith) (by linarith [Real.log_two_lt_d9])
      (Real.log_nonneg (by norm_num)) (by linarith)
  linarith

lemma minor_arc_S_wt_sup_eventually :
    ∀ᶠ X : ℕ in atTop,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        t ∉ arcs (Polylog.cutoff 26 (2 * X)) (2 * X) →
        ‖S_wt X t‖ ≤ 256 * (X : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ 3 := by
  obtain ⟨N_min, hN_min⟩ := GoldbachEstermann.uniformMinorSum 3 (by norm_num)
  have h2X_top : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun X hX => by omega⟩
  have hsqrt_top : Tendsto (fun X : ℕ => Real.sqrt ((2 * X : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp h2X_top)
  have hlog4_over_sqrt : Tendsto (fun X : ℕ =>
      (4 * Real.log ((2 * X : ℕ) : ℝ)) ^ 4 / Real.sqrt ((2 * X : ℕ) : ℝ)) atTop (nhds 0) := by
    have h := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp h2X_top)).const_mul ((4 : ℝ) ^ 4)
    rw [mul_zero] at h
    refine h.congr fun X => ?_
    simp only [Function.comp_apply, Real.rpow_ofNat, ← Real.sqrt_eq_rpow]; ring
  filter_upwards [eventually_ge_atTop (8 : ℕ),
    hsqrt_top.eventually_ge_atTop ((N_min : ℝ) + 2),
    hlog4_over_sqrt.eventually_lt_const zero_lt_one] with X hX8 hsqrt_ge hq4_lt
  intro t ht hnot
  have hX1 : 1 ≤ X := by omega
  have h2X2 : 2 ≤ 2 * X := by omega
  have h2X_pos : (0 : ℝ) < ((2 * X : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * X by omega)
  have hlog_ge1 : 1 ≤ Real.log ((2 * X : ℕ) : ℝ) := by
    have h16 : (16 : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (show 16 ≤ 2 * X by omega)
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_pos : 0 < Real.log ((2 * X : ℕ) : ℝ) := by linarith
  let L : ℕ := Nat.log 2 (2 * X + 2)
  have hL_pos : 0 < L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  let Q4 : ℕ := L ^ 4
  have hQ4_pos : 0 < Q4 := pow_pos hL_pos 4
  let M0 : ℕ := (2 * X) / Q4
  have hQ4_le_sqrt : (Q4 : ℝ) ≤ Real.sqrt ((2 * X : ℕ) : ℝ) :=
    (Polylog.cutoff_le_log 4 h2X2).trans
      ((div_lt_one (Real.sqrt_pos.mpr h2X_pos)).mp hq4_lt).le
  have hinit : ∀ m : ℕ, m ≤ 2 * X →
      ‖primeSum m t‖ ≤ 64 * (X : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ 3 := by
    intro m hm
    by_cases hsmall : m ≤ M0
    · have hm_le_div : (m : ℝ) ≤ ((2 * X : ℕ) : ℝ) / (Q4 : ℝ) :=
        (le_div_iff₀ (by exact_mod_cast hQ4_pos)).mpr (by
          exact_mod_cast (Nat.mul_le_mul_right Q4 hsmall).trans (Nat.div_mul_le_self (2 * X) Q4))
      have hQ4_low : (Real.log ((2 * X : ℕ) : ℝ)) ^ 4 / 16 ≤ (Q4 : ℝ) := by
        have hpow := pow_le_pow_left₀ (by positivity) (nat_log_two_ge_half_log h2X2) 4
        refine le_trans ?_ (by simpa only [Q4, Nat.cast_pow] using hpow)
        rw [div_pow]; norm_num
      calc ‖primeSum m t‖ ≤ 2 * (m : ℝ) := BulkCircle.norm_primeSum_le m t
        _ ≤ 2 * (((2 * X : ℕ) : ℝ) / (Q4 : ℝ)) := mul_le_mul_of_nonneg_left hm_le_div (by norm_num)
        _ ≤ 2 * (((2 * X : ℕ) : ℝ) / ((Real.log ((2 * X : ℕ) : ℝ)) ^ 4 / 16)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left h2X_pos.le (by positivity) hQ4_low) (by norm_num)
        _ = 64 * (X : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ 4 := by
            push_cast; field_simp [hlog_pos.ne']; ring
        _ ≤ 64 * (X : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ 3 := by
            refine div_le_div_of_nonneg_left (by positivity) (pow_pos hlog_pos 3) ?_
            have := mul_le_mul_of_nonneg_left hlog_ge1 (pow_nonneg hlog_pos.le 3)
            linarith [show (Real.log ((2 * X : ℕ) : ℝ)) ^ 4 =
              (Real.log ((2 * X : ℕ) : ℝ)) ^ 3 * Real.log ((2 * X : ℕ) : ℝ) by ring]
    · have h2X_lt : 2 * X < m * Q4 := (Nat.div_lt_iff_lt_mul hQ4_pos).mp (not_le.mp hsmall)
      have hm_ge_sqrt : Real.sqrt ((2 * X : ℕ) : ℝ) ≤ (m : ℝ) := by
        have hsqrt_pos := Real.sqrt_pos.mpr h2X_pos
        have h1 : ((2 * X : ℕ) : ℝ) ≤ (m : ℝ) * (Q4 : ℝ) := by exact_mod_cast h2X_lt.le
        have h3 : Real.sqrt ((2 * X : ℕ) : ℝ) * Real.sqrt ((2 * X : ℕ) : ℝ) ≤
            (m : ℝ) * Real.sqrt ((2 * X : ℕ) : ℝ) := by
          rw [Real.mul_self_sqrt h2X_pos.le]
          exact h1.trans (mul_le_mul_of_nonneg_left hQ4_le_sqrt (Nat.cast_nonneg m))
        exact le_of_mul_le_mul_right h3 hsqrt_pos
      have hm_ge_Nmin : N_min ≤ m := by exact_mod_cast (by linarith : (N_min : ℝ) ≤ (m : ℝ))
      have hm_pos : 0 < m := by
        exact_mod_cast lt_of_lt_of_le (Real.sqrt_pos.mpr h2X_pos) hm_ge_sqrt
      have hnot_m : t ∉ arcs (Polylog.cutoff 22 m) m := by
        intro hmem; apply hnot
        rcases hmem with ⟨q, a, hq1, hq_le, ha_le, hcop, habs⟩
        have hlogm_le : Nat.log 2 (m + 2) ≤ L := Nat.log_mono_right (by omega)
        have hq_le26 : q ≤ Polylog.cutoff 26 (2 * X) := by
          unfold Polylog.cutoff at hq_le ⊢
          exact hq_le.trans ((Nat.pow_le_pow_left hlogm_le 22).trans (Nat.pow_le_pow_right hL_pos (by decide)))
        refine ⟨q, a, hq1, hq_le26, ha_le, hcop, habs.trans ?_⟩
        unfold width Polylog.cutoff
        have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        rw [div_le_div_iff₀ (mul_pos hqR_pos hmR_pos) (mul_pos hqR_pos h2X_pos)]
        have hnat : (Nat.log 2 (m + 2)) ^ 22 * (2 * X) ≤ L ^ 26 * m := by
          calc (Nat.log 2 (m + 2)) ^ 22 * (2 * X)
              ≤ L ^ 22 * (2 * X) := Nat.mul_le_mul_right (2 * X) (Nat.pow_le_pow_left hlogm_le 22)
            _ ≤ L ^ 22 * (m * Q4) := Nat.mul_le_mul_left (L ^ 22) h2X_lt.le
            _ = L ^ 26 * m := by dsimp only [Q4]; ring
        have hmul := mul_le_mul_of_nonneg_left
          (by exact_mod_cast hnat : ((Nat.log 2 (m + 2) : ℝ) ^ 22) * ((2 * X : ℕ) : ℝ) ≤
            ((L : ℝ) ^ 26) * (m : ℝ)) hqR_pos.le
        push_cast at hmul ⊢; linarith
      have hceil3 : 2 * ⌈(3 : ℝ)⌉₊ + 16 = 22 := by norm_num
      have hbound_m := (hN_min m hm_ge_Nmin t ht (by
        simpa only [hceil3, arcs, width, Polylog.cutoff] using hnot_m)).2
      have hlogm_ge : Real.log ((2 * X : ℕ) : ℝ) / 2 ≤ Real.log (m : ℝ) := by
        have h1 := Real.log_le_log (Real.sqrt_pos.mpr h2X_pos) hm_ge_sqrt
        rwa [Real.log_sqrt h2X_pos.le] at h1
      have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
      have hpow_le : (Real.log ((2 * X : ℕ) : ℝ)) ^ 3 / 8 ≤ (Real.log (m : ℝ)) ^ 3 := by
        have h1 := pow_le_pow_left₀ (by positivity) hlogm_ge 3
        rw [div_pow, show (2 : ℝ) ^ 3 = 8 by norm_num] at h1
        exact h1
      have hdiv_le : 1 / (Real.log (m : ℝ)) ^ 3 ≤ 8 / (Real.log ((2 * X : ℕ) : ℝ)) ^ 3 :=
        (one_div_le_one_div_of_le (by positivity) hpow_le).trans_eq (by field_simp [hlog_pos.ne'])
      change ‖primeSum m t‖ ≤ (m : ℝ) * (Real.log (m : ℝ)) ^ (-(3 : ℝ)) at hbound_m
      rw [Real.rpow_neg hlogm_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← one_div] at hbound_m
      calc ‖primeSum m t‖
          ≤ (m : ℝ) * (1 / (Real.log (m : ℝ)) ^ 3) := hbound_m
        _ ≤ (2 * (X : ℝ)) * (8 / (Real.log ((2 * X : ℕ) : ℝ)) ^ 3) :=
            mul_le_mul (by exact_mod_cast hm) hdiv_le (by positivity) (by positivity)
        _ = 16 * (X : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ 3 := by ring
        _ ≤ 64 * (X : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ 3 :=
            div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (X : ℝ) by positivity])
              (pow_nonneg hlog_pos.le 3)
  have habel := norm_sum_sqrtWt_mul_le hX1
    (fun k => (primeWeight k : ℂ) * phase ((k : ℝ) * t))
    (B := 64 * (X : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ 3)
    (fun m hm => by simpa only [primeSum] using hinit m hm)
  have hS_eq : S_wt X t =
      ∑ k ∈ range (2 * X + 1), (sqrtWt X k : ℂ) * ((primeWeight k : ℂ) * phase ((k : ℝ) * t)) :=
    sum_congr rfl fun k _ => by unfold wtPrime; rw [Complex.ofReal_mul, mul_assoc]
  rw [hS_eq]
  calc ‖∑ k ∈ range (2 * X + 1), (sqrtWt X k : ℂ) * ((primeWeight k : ℂ) * phase ((k : ℝ) * t))‖
      ≤ 2 * Real.sqrt 2 * (64 * (X : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ 3) := habel
    _ ≤ 2 * 2 * (64 * (X : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_right (by linarith [sqrt_two_le_two]) (by positivity)
    _ = 256 * (X : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ 3 := by ring

lemma sum_wtPrime_sq_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ k ∈ range (2 * X + 1), (wtPrime X k) ^ 2 ≤
      6 * (X : ℝ) * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog_nn : 0 ≤ Real.log ((2 * X : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega))
  calc ∑ k ∈ range (2 * X + 1), (wtPrime X k) ^ 2
      ≤ ∑ _k ∈ range (2 * X + 1), 2 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 := by
        refine sum_le_sum fun k hk => ?_
        have hk' : k ≤ 2 * X := Nat.lt_succ_iff.mp (mem_range.mp hk)
        unfold wtPrime; rw [mul_pow]
        have h1 : (sqrtWt X k) ^ 2 ≤ 2 := by
          have := pow_le_pow_left₀ (sqrtWt_nonneg X k) (sqrtWt_le_sqrt_two hX hk') 2
          rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
        have h2 : (primeWeight k) ^ 2 ≤ (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 := by
          unfold primeWeight; split_ifs with hpr
          · exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hpr.one_le))
              (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hk')) 2
          · simp [sq_nonneg]
        exact mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
    _ = (2 * (X : ℝ) + 1) * (2 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2) := by simp
    _ ≤ (3 * (X : ℝ)) * (2 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 6 * (X : ℝ) * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 := by ring

/-! ## Section 5: Singular series Euler product and Ramanujan column mean square -/

def twinFactor (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
def twinDiff (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then -(1 / ((p : ℝ) - 1) ^ 2) else 0
def C0_val : ℝ := ∏' p : ℕ, twinFactor p
def SS_val (N : ℕ) : ℝ :=
  2 * C0_val * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
def sigmaDiv (q : ℕ) : ℝ := ∑ d ∈ q.divisors, (d : ℝ)
def ramanujanWt (q : ℕ) : ℝ :=
  if 1 ≤ q ∧ Squarefree q then Real.sqrt (sigmaDiv q) / (q.totient : ℝ) ^ 2 else 0

lemma ramanujanWt_nonneg (q : ℕ) : 0 ≤ ramanujanWt q := by unfold ramanujanWt; split_ifs <;> positivity

private lemma sigmaDiv_ge_one {q : ℕ} (hq : 1 ≤ q) : 1 ≤ sigmaDiv q := by
  have h1 := Finset.single_le_sum (f := fun d : ℕ => (d : ℝ))
    (fun d _ => Nat.cast_nonneg d) (Nat.one_mem_divisors.mpr (by omega : q ≠ 0))
  simpa only [Nat.cast_one, sigmaDiv] using h1

lemma summable_ramanujanWt : Summable ramanujanWt := by
  have hmaj := Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanWeightedMajorant
  dsimp only at hmaj
  rw [← summable_nat_add_iff 1]
  refine hmaj.of_nonneg_of_le (fun k => ramanujanWt_nonneg (k + 1)) fun k => ?_
  unfold ramanujanWt sigmaDiv
  have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
  by_cases hsq : Squarefree (k + 1)
  · simp only [hk1, hsq, and_self, ↓reduceIte]
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num)
    exact div_le_div_of_nonneg_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (sq_nonneg _)
  · simp only [hsq, and_false, ↓reduceIte, le_rfl]

lemma coefficient_eq_zero_of_not_squarefree {q : ℕ} (hq : 1 ≤ q) (hns : ¬ Squarefree q) (N : ℕ) :
    coefficient q N = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hns squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hns (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j N
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hns ((Nat.squarefree_mul hab).mpr ⟨h, h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

lemma coefficient_prime_prod (N : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) N = ((∏ p ∈ s, localCoefficient p N : ℝ) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hpr := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hpr (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [prod_insert hp, prod_insert hp,
      coefficient_mul hpr.pos (prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hpr, ih hs', Complex.ofReal_mul]

private lemma gcd_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) (N : ℕ) :
    (a * b).gcd N = a.gcd N * b.gcd N := by
  have h1 : (a.gcd N).Coprime (b.gcd N) :=
    (hab.coprime_dvd_left (Nat.gcd_dvd_left a N)).coprime_dvd_right (Nat.gcd_dvd_left b N)
  refine Nat.dvd_antisymm ?_
    (Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left a N) (Nat.gcd_dvd_left b N))
      (h1.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right a N) (Nat.gcd_dvd_right b N)))
  let d := (a * b).gcd N
  have hdab : d ∣ a * b := Nat.gcd_dvd_left _ _
  have hdN : d ∣ N := Nat.gcd_dvd_right _ _
  by_cases ha0 : a = 0
  · subst ha0; rw [Nat.coprime_zero_left] at hab; subst hab; simp
  · let g1 := d.gcd a
    have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0)
    have hcop_div : (d / g1).Coprime (a / g1) := Nat.coprime_div_gcd_div_gcd hg1_pos
    have hmul_dvd : g1 * (d / g1) ∣ g1 * ((a / g1) * b) := by
      have hd_eq : g1 * (d / g1) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
      have ha_eq : g1 * (a / g1) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)
      rw [hd_eq, ← mul_assoc, ha_eq]; exact hdab
    have hdb : d / g1 ∣ b := hcop_div.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg1_pos hmul_dvd)
    have hd1 : g1 ∣ a.gcd N := Nat.dvd_gcd (Nat.gcd_dvd_right d a) ((Nat.gcd_dvd_left d a).trans hdN)
    have hd2 : d / g1 ∣ b.gcd N := Nat.dvd_gcd hdb ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)).trans hdN)
    change d ∣ a.gcd N * b.gcd N
    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)]
    exact Nat.mul_dvd_mul hd1 hd2

lemma norm_coefficient_le_gcd_div_totient_sq {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ‖coefficient q N‖ ≤ (q.gcd N : ℝ) / (q.totient : ℝ) ^ 2 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [coefficient_one]
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        rw [pow_one, coefficient_prime hp, Complex.norm_real, Real.norm_eq_abs, Nat.totient_prime hp]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hp1 : 0 < (p : ℝ) - 1 := by linarith
        rw [Nat.cast_sub hp.one_le, Nat.cast_one]; unfold localCoefficient
        by_cases hd : p ∣ N
        · rw [ite_eq_left hd, abs_of_nonneg (by positivity), Nat.gcd_eq_left hd,
            div_le_div_iff₀ hp1 (sq_pos_of_pos hp1)]
          nlinarith
        · rw [ite_eq_right hd, abs_neg, abs_of_nonneg (by positivity),
            (hp.coprime_iff_not_dvd.mpr hd).gcd_eq_one, Nat.cast_one]
      | succ j => rw [coefficient_higher_power hp j N, norm_zero]; positivity
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab, norm_mul, gcd_mul_of_coprime hab N,
      Nat.totient_mul hab, Nat.cast_mul, Nat.cast_mul, mul_pow, ← div_mul_div_comm]
    exact mul_le_mul (ia (by omega)) (ib (by omega)) (norm_nonneg _) (by positivity)

lemma sum_gcd_sq_le {q : ℕ} (hq : 1 ≤ q) (H : ℕ) :
    ∑ N ∈ Icc 1 H, ((q.gcd N : ℝ)) ^ 2 ≤ (H : ℝ) * sigmaDiv q := by
  have hset : Icc 1 H = Ioc 0 H := by ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [hset, sigmaDiv, Finset.mul_sum]
  calc ∑ N ∈ Ioc 0 H, ((q.gcd N : ℝ)) ^ 2
      ≤ ∑ N ∈ Ioc 0 H, ∑ d ∈ q.divisors, (if d ∣ N then (d : ℝ) ^ 2 else 0) := by
        refine sum_le_sum fun N _ => ?_
        have hg : q.gcd N ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q N, by omega⟩
        have hh := Finset.single_le_sum (f := fun d : ℕ => if d ∣ N then (d : ℝ) ^ 2 else 0)
          (fun d _ => ite_nonneg (sq_nonneg _) le_rfl) hg
        rwa [ite_eq_left (Nat.gcd_dvd_right q N)] at hh
    _ = ∑ d ∈ q.divisors, ∑ N ∈ Ioc 0 H, (if d ∣ N then (d : ℝ) ^ 2 else 0) := sum_comm
    _ ≤ ∑ d ∈ q.divisors, (H : ℝ) * (d : ℝ) := by
        refine sum_le_sum fun d _ => ?_
        rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
        have h : ((H / d : ℕ) : ℝ) * (d : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.div_mul_le_self H d
        nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) d)]

lemma sum_sq_sum_norm_coeff_le (H : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, 1 ≤ q) :
    ∑ N ∈ Icc 1 H, (∑ q ∈ S, ‖coefficient q N‖) ^ 2 ≤
      (H : ℝ) * (∑ q ∈ S, ramanujanWt q) ^ 2 := by
  classical
  let S' := S.filter Squarefree
  have hsum_coeff (N : ℕ) : (∑ q ∈ S, ‖coefficient q N‖) = ∑ q ∈ S', ‖coefficient q N‖ := by
    symm; refine sum_subset (filter_subset _ _) fun q hq hnot => ?_
    rw [coefficient_eq_zero_of_not_squarefree (hS q hq) (fun hsq => hnot (mem_filter.mpr ⟨hq, hsq⟩)) N,
      norm_zero]
  have hsum_wt : (∑ q ∈ S, ramanujanWt q) = ∑ q ∈ S', ramanujanWt q := by
    symm; refine sum_subset (filter_subset _ _) fun q hq hnot => ?_
    simp [ramanujanWt, show ¬ Squarefree q from fun hsq => hnot (mem_filter.mpr ⟨hq, hsq⟩)]
  simp_rw [hsum_coeff]; rw [hsum_wt]
  have hwt_pos : ∀ q ∈ S', 0 < ramanujanWt q := by
    intro q hq
    have hq1 := hS q (mem_filter.mp hq).1
    have hsig_pos : 0 < sigmaDiv q := lt_of_lt_of_le zero_lt_one (sigmaDiv_ge_one hq1)
    have hphi_pos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    simp only [ramanujanWt, hq1, (mem_filter.mp hq).2, and_self, ↓reduceIte]; positivity
  have hcs (N : ℕ) :
      (∑ q ∈ S', ‖coefficient q N‖) ^ 2 ≤
        (∑ q ∈ S', ramanujanWt q) * (∑ q ∈ S', ‖coefficient q N‖ ^ 2 / ramanujanWt q) := by
    have hrew : (∑ q ∈ S', ‖coefficient q N‖) =
        ∑ q ∈ S', Real.sqrt (ramanujanWt q) * (‖coefficient q N‖ / Real.sqrt (ramanujanWt q)) :=
      sum_congr rfl fun q hq => by
        have hpos := Real.sqrt_pos.mpr (hwt_pos q hq); field_simp [hpos.ne']
    rw [hrew]
    refine (Finset.sum_mul_sq_le_sq_mul_sq S' (fun q => Real.sqrt (ramanujanWt q))
      (fun q => ‖coefficient q N‖ / Real.sqrt (ramanujanWt q))).trans_eq ?_
    congr 1
    · exact sum_congr rfl fun q hq => Real.sq_sqrt (hwt_pos q hq).le
    · exact sum_congr rfl fun q hq => by rw [div_pow, Real.sq_sqrt (hwt_pos q hq).le]
  calc ∑ N ∈ Icc 1 H, (∑ q ∈ S', ‖coefficient q N‖) ^ 2
      ≤ ∑ N ∈ Icc 1 H,
          (∑ q ∈ S', ramanujanWt q) * (∑ q ∈ S', ‖coefficient q N‖ ^ 2 / ramanujanWt q) :=
        sum_le_sum fun N _ => hcs N
    _ = (∑ q ∈ S', ramanujanWt q) *
          ∑ q ∈ S', (∑ N ∈ Icc 1 H, ‖coefficient q N‖ ^ 2) / ramanujanWt q := by
        rw [← mul_sum, sum_comm]; congr 1; exact sum_congr rfl fun q _ => (Finset.sum_div _ _ _).symm
    _ ≤ (∑ q ∈ S', ramanujanWt q) * ∑ q ∈ S', (H : ℝ) * ramanujanWt q := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun q hq => ?_)
          (sum_nonneg fun q _ => ramanujanWt_nonneg q)
        have hq1 := hS q (mem_filter.mp hq).1
        have hphi_pos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have hsig_pos : 0 < sigmaDiv q := lt_of_lt_of_le zero_lt_one (sigmaDiv_ge_one hq1)
        have hcol : ∑ N ∈ Icc 1 H, ‖coefficient q N‖ ^ 2 ≤
            (H : ℝ) * sigmaDiv q / (q.totient : ℝ) ^ 4 := by
          calc ∑ N ∈ Icc 1 H, ‖coefficient q N‖ ^ 2
              ≤ ∑ N ∈ Icc 1 H, ((q.gcd N : ℝ) / (q.totient : ℝ) ^ 2) ^ 2 :=
                sum_le_sum fun N _ =>
                  pow_le_pow_left₀ (norm_nonneg _) (norm_coefficient_le_gcd_div_totient_sq hq1 N) 2
            _ = (∑ N ∈ Icc 1 H, ((q.gcd N : ℝ)) ^ 2) / (q.totient : ℝ) ^ 4 := by
                rw [Finset.sum_div]; exact sum_congr rfl fun N _ => by rw [div_pow, ← pow_mul]
            _ ≤ (H : ℝ) * sigmaDiv q / (q.totient : ℝ) ^ 4 :=
                div_le_div_of_nonneg_right (sum_gcd_sq_le hq1 H) (by positivity)
        refine (div_le_div_of_nonneg_right hcol (hwt_pos q hq).le).trans_eq ?_
        simp only [ramanujanWt, hq1, (mem_filter.mp hq).2, and_self, ↓reduceIte]
        have hs_ne : Real.sqrt (sigmaDiv q) ≠ 0 := (Real.sqrt_pos.mpr hsig_pos).ne'
        field_simp [hphi_pos.ne', hs_ne]
        nlinarith only [Real.mul_self_sqrt hsig_pos.le]
    _ = (H : ℝ) * (∑ q ∈ S', ramanujanWt q) ^ 2 := by rw [← mul_sum]; ring

lemma summable_norm_coefficient {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun q : ℕ => if 1 ≤ q then ‖coefficient q N‖ else 0) := by
  refine (summable_ramanujanWt.mul_left (N : ℝ)).of_nonneg_of_le
    (fun q => by split_ifs <;> positivity) fun q => ?_
  by_cases hq : 1 ≤ q
  · rw [ite_eq_left hq]
    by_cases hsq : Squarefree q
    · have hsqrt_ge1 : 1 ≤ Real.sqrt (sigmaDiv q) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (sigmaDiv_ge_one hq)
      have hgcd_le : (q.gcd N : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.gcd_le_right q hN
      simp only [ramanujanWt, hq, hsq, and_self, ↓reduceIte]
      calc ‖coefficient q N‖
          ≤ (q.gcd N : ℝ) / (q.totient : ℝ) ^ 2 := norm_coefficient_le_gcd_div_totient_sq hq N
        _ ≤ (N : ℝ) * Real.sqrt (sigmaDiv q) / (q.totient : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right
              (by nlinarith only [hgcd_le, hsqrt_ge1, Nat.cast_nonneg (α := ℝ) N]) (sq_nonneg _)
        _ = (N : ℝ) * (Real.sqrt (sigmaDiv q) / (q.totient : ℝ) ^ 2) := by ring
    · rw [coefficient_eq_zero_of_not_squarefree hq hsq N, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg N) (ramanujanWt_nonneg q)
  · rw [ite_eq_right hq]; exact mul_nonneg (Nat.cast_nonneg N) (ramanujanWt_nonneg q)

private lemma summable_norm_twinDiff : Summable (fun p : ℕ => ‖twinDiff p‖) := by
  have hsq : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun p : ℕ => if 2 ≤ p then (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) else 0) := by
    rw [← summable_nat_add_iff 2]
    exact ((summable_nat_add_iff 1).mpr hsq).congr fun k => by simp
  refine hshift.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  unfold twinDiff
  by_cases hp : p.Prime ∧ 2 < p
  · rw [ite_eq_left hp, ite_eq_left (show 2 ≤ p by omega), Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity), Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  · rw [ite_eq_right hp, norm_zero]; split_ifs <;> positivity

lemma hasProd_twinFactor : HasProd twinFactor C0_val := by
  have hsum_fin : Summable (fun s : Finset ℕ => ∏ p ∈ s, twinDiff p) :=
    Summable.of_norm (by
      simpa only [norm_prod] using
        summable_finsetProd_of_summable_nonneg (fun _ => norm_nonneg _) summable_norm_twinDiff)
  have hprod := hasProd_one_add_of_hasSum_prod hsum_fin.hasSum
  rw [show (fun p => 1 + twinDiff p) = twinFactor from
    funext fun p => by unfold twinDiff twinFactor; split_ifs <;> ring] at hprod
  have hmult : Multipliable twinFactor := ⟨_, hprod⟩
  exact hmult.hasProd

lemma hasSum_coefficient_re_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N) :
    HasSum (fun q : ℕ => if 1 ≤ q then (coefficient q N).re else 0) (SS_val N) := by
  classical
  let f : ℕ → ℝ := fun p => if p.Prime then localCoefficient p N else 0
  have hf_norm : Summable (fun p : ℕ => ‖f p‖) := by
    let g1 : ℕ → ℝ := fun p => if p ∈ N.primeFactors then 1 else 0
    have hg1 : Summable g1 :=
      summable_of_ne_finset_zero (s := N.primeFactors) fun p hp => by dsimp only [g1]; rw [ite_eq_right hp]
    refine (hg1.add summable_norm_twinDiff).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    dsimp only [f, g1]
    by_cases hpr : p.Prime
    · rw [ite_eq_left hpr]
      by_cases hd : p ∣ N
      · have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hp1 : 0 < (p : ℝ) - 1 := by linarith
        rw [ite_eq_left hmem, localCoefficient, ite_eq_left hd, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        have hle1 : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one hp1).mpr (by linarith)
        linarith [norm_nonneg (twinDiff p)]
      · have hne2 : 2 ≠ p := fun h2 => hd (h2 ▸ even_iff_two_dvd.mp heven)
        have hp3 : 2 < p := lt_of_le_of_ne hpr.two_le hne2
        have hnot : p ∉ N.primeFactors := fun h => hd (Nat.mem_primeFactors.mp h).2.1
        rw [ite_eq_right hnot, zero_add, localCoefficient, ite_eq_right hd]
        simp [twinDiff, hpr, hp3]
    · rw [ite_eq_right hpr, norm_zero]
      exact add_nonneg (by split_ifs <;> norm_num) (norm_nonneg _)
  have hfin_sum : Summable (fun s : Finset ℕ => ∏ p ∈ s, f p) :=
    Summable.of_norm (by
      simpa only [norm_prod] using
        summable_finsetProd_of_summable_nonneg (fun _ => norm_nonneg _) hf_norm)
  let z : ℝ := ∑' s : Finset ℕ, ∏ p ∈ s, f p
  have hprod_z : HasProd (fun p => 1 + f p) z := hasProd_one_add_of_hasSum_prod hfin_sum.hasSum
  let ratio : ℕ → ℝ := fun p =>
    if p = 2 then 2
    else if p ∈ N.primeFactors.filter (fun p => 2 < p) then ((p : ℝ) - 1) / ((p : ℝ) - 2)
    else 1
  have hratio_prod : HasProd ratio
      (2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    let S := insert 2 (N.primeFactors.filter (fun p => 2 < p))
    have hnot2 : (2 : ℕ) ∉ N.primeFactors.filter (fun p => 2 < p) := by simp
    have hprod_S : (∏ p ∈ S, ratio p) =
        2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      dsimp only [S]; rw [prod_insert hnot2, show ratio 2 = 2 by simp [ratio]]
      congr 1; refine prod_congr rfl fun p hp => ?_
      have hne2 : p ≠ 2 := by have := (mem_filter.mp hp).2; omega
      dsimp only [ratio]; rw [ite_eq_right hne2, ite_eq_left hp]
    rw [← hprod_S, HasProd]
    refine tendsto_atTop_of_eventually_const (i₀ := S) fun t ht => ?_
    symm
    refine prod_subset ht fun p _ hpS => ?_
    have hne2 : p ≠ 2 := fun h => hpS (h ▸ mem_insert_self 2 _)
    have hnotf : p ∉ N.primeFactors.filter (fun p => 2 < p) := fun h => hpS (mem_insert_of_mem h)
    dsimp only [ratio]; rw [ite_eq_right hne2, ite_eq_right hnotf]
  have hprod_SS : HasProd (fun p => 1 + f p) (SS_val N) := by
    have hmul := hasProd_twinFactor.mul hratio_prod
    rw [show C0_val * (2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) = SS_val N by unfold SS_val; ring] at hmul
    refine hmul.congr_fun fun p => ?_
    by_cases hp2 : p = 2
    · subst hp2
      simp [twinFactor, ratio, f, Nat.prime_two, localCoefficient, even_iff_two_dvd.mp heven]
      norm_num
    · by_cases hmem : p ∈ N.primeFactors.filter (fun p => 2 < p)
      · have hpr : p.Prime := (Nat.mem_primeFactors.mp (mem_filter.mp hmem).1).1
        have hd : p ∣ N := (Nat.mem_primeFactors.mp (mem_filter.mp hmem).1).2.1
        have hgt2 : 2 < p := (mem_filter.mp hmem).2
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        simp only [twinFactor, ratio, f, hpr, hgt2, and_self, ↓reduceIte, hp2, hmem,
          localCoefficient, hd]
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]; ring
      · by_cases hpr : p.Prime
        · have hgt2 : 2 < p := lt_of_le_of_ne hpr.two_le (Ne.symm hp2)
          have hnd : ¬ p ∣ N := fun hd =>
            hmem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩, hgt2⟩)
          simp only [twinFactor, ratio, f, hpr, hgt2, and_self, ↓reduceIte, hp2, hmem,
            localCoefficient, hnd, mul_one]; ring
        · simp [twinFactor, ratio, f, hpr, hp2]
  rw [← hprod_z.unique hprod_SS]
  let PrimeSets := {s : Finset ℕ // ∀ p ∈ s, p.Prime}
  let decode : PrimeSets → ℕ := fun s => ∏ p ∈ s.val, p
  have hdec_inj : Function.Injective decode := fun s t h => Subtype.ext (by
    have hs := Nat.primeFactors_prod s.property
    have ht := Nat.primeFactors_prod t.property
    change (decode s).primeFactors = s.val at hs
    change (decode t).primeFactors = t.val at ht
    rw [← hs, ← ht, h])
  have hs_sub : HasSum (fun s : PrimeSets => ∏ p ∈ s.val, f p) z := by
    refine (Subtype.val_injective.hasSum_iff (g := fun s : PrimeSets => s.val)
      (f := fun s : Finset ℕ => ∏ p ∈ s, f p) ?_).mpr hfin_sum.hasSum
    intro s hs
    have hnot : ¬ ∀ p ∈ s, p.Prime := fun hall => hs ⟨⟨s, hall⟩, rfl⟩
    push Not at hnot; obtain ⟨p, hp, hnp⟩ := hnot
    exact prod_eq_zero hp (by simp [f, hnp])
  refine (hdec_inj.hasSum_iff
    (f := fun q : ℕ => if 1 ≤ q then (coefficient q N).re else 0) ?_).mp ?_
  · intro q hq
    by_cases hq1 : 1 ≤ q
    · rw [ite_eq_left hq1]
      by_cases hsq : Squarefree q
      · exfalso; exact hq ⟨⟨q.primeFactors, fun p hp => Nat.prime_of_mem_primeFactors hp⟩,
          Nat.prod_primeFactors_of_squarefree hsq⟩
      · rw [coefficient_eq_zero_of_not_squarefree hq1 hsq N, Complex.zero_re]
    · rw [ite_eq_right hq1]
  · refine hs_sub.congr_fun fun s => ?_
    dsimp only [Function.comp_apply]
    have hpos : 1 ≤ decode s := prod_pos fun p hp => (s.property p hp).pos
    rw [ite_eq_left hpos]
    dsimp only [decode]
    rw [coefficient_prime_prod N s.val s.property, Complex.ofReal_re]
    exact prod_congr rfl fun p hp => by simp [f, s.property p hp]

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ) (L : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (g i) atTop (nhds (L i))) :
    Tendsto (fun M => ∑ i ∈ s, g i M) atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa only [sum_insert ha] using
      (h a (mem_insert_self _ _)).add (ih fun x hx => h x (mem_insert_of_mem hx))

lemma sum_sq_tsum_tail_coeff_le (H Q : ℕ) :
    ∑ N ∈ Icc 1 H, (∑' k : ℕ, ‖coefficient (k + Q + 1) N‖) ^ 2 ≤
      (H : ℝ) * (∑' k : ℕ, ramanujanWt (k + Q + 1)) ^ 2 := by
  have hwt_shift : Summable (fun k : ℕ => ramanujanWt (k + Q + 1)) :=
    ((summable_nat_add_iff (Q + 1)).mpr summable_ramanujanWt).congr fun k => by rw [Nat.add_assoc]
  have hlim : Tendsto (fun M : ℕ =>
      ∑ N ∈ Icc 1 H, (∑ k ∈ range M, ‖coefficient (k + Q + 1) N‖) ^ 2) atTop
      (nhds (∑ N ∈ Icc 1 H, (∑' k : ℕ, ‖coefficient (k + Q + 1) N‖) ^ 2)) := by
    refine tendsto_sum_finset (Icc 1 H) _ _ fun N hN => ?_
    have hsumN : Summable (fun k : ℕ => ‖coefficient (k + Q + 1) N‖) :=
      ((summable_nat_add_iff (Q + 1)).mpr (summable_norm_coefficient (mem_Icc.mp hN).1)).congr
        fun k => by rw [ite_eq_left (show 1 ≤ k + (Q + 1) by omega), Nat.add_assoc]
    exact (hsumN.hasSum.tendsto_sum_nat).pow 2
  refine le_of_tendsto hlim (Eventually.of_forall fun M => ?_)
  let S : Finset ℕ := Ioc Q (Q + M)
  have hS : ∀ q ∈ S, 1 ≤ q := fun q hq => by have := (mem_Ioc.mp hq).1; omega
  have hbij (u : ℕ → ℝ) :
      (∑ k ∈ range M, u (k + Q + 1)) = ∑ q ∈ S, u q :=
    sum_nbij (fun k => k + Q + 1)
      (fun k hk => mem_Ioc.mpr (by have := mem_range.mp hk; omega))
      (fun a _ b _ hab => by dsimp only at hab; omega)
      (fun q hq => ⟨q - Q - 1, mem_range.mpr (by have := mem_Ioc.mp hq; omega), by
        dsimp only; have := mem_Ioc.mp hq; omega⟩)
      (fun _ _ => rfl)
  have hrew (N : ℕ) : (∑ k ∈ range M, ‖coefficient (k + Q + 1) N‖) = ∑ q ∈ S, ‖coefficient q N‖ :=
    hbij (fun q => ‖coefficient q N‖)
  simp_rw [hrew]
  calc ∑ N ∈ Icc 1 H, (∑ q ∈ S, ‖coefficient q N‖) ^ 2
      ≤ (H : ℝ) * (∑ q ∈ S, ramanujanWt q) ^ 2 := sum_sq_sum_norm_coeff_le H S hS
    _ = (H : ℝ) * (∑ k ∈ range M, ramanujanWt (k + Q + 1)) ^ 2 := by rw [← hbij ramanujanWt]
    _ ≤ (H : ℝ) * (∑' k : ℕ, ramanujanWt (k + Q + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun _ _ => ramanujanWt_nonneg _)
            (hwt_shift.sum_le_tsum (range M) fun _ _ => ramanujanWt_nonneg _) 2) (Nat.cast_nonneg H)

lemma norm_trunc_sub_SS_le {Q N : ℕ} (hN : 2 ≤ N) (heven : Even N) :
    ‖(∑ q ∈ Icc 1 Q, coefficient q N) - (SS_val N : ℂ)‖ ≤
      ∑' k : ℕ, ‖coefficient (k + Q + 1) N‖ := by
  have hsum_re : (∑ q ∈ Icc 1 Q, coefficient q N) =
      ((∑ q ∈ Icc 1 Q, (coefficient q N).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun q hq => Complex.ext rfl (by simpa using coefficient_im_zero N (mem_Icc.mp hq).1)
  rw [hsum_re, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hhas := hasSum_coefficient_re_even hN heven
  have hinit : ∑ q ∈ range (Q + 1), (if 1 ≤ q then (coefficient q N).re else 0) =
      ∑ q ∈ Icc 1 Q, (coefficient q N).re := by
    rw [show range (Q + 1) = insert 0 (Icc 1 Q) by ext x; simp only [mem_range, mem_insert, mem_Icc]; omega,
      sum_insert (by simp)]
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_add]
    exact sum_congr rfl fun q hq => ite_eq_left (mem_Icc.mp hq).1
  have htail : SS_val N - ∑ q ∈ Icc 1 Q, (coefficient q N).re =
      ∑' k : ℕ, (coefficient (k + Q + 1) N).re := by
    have hsplit := hhas.summable.sum_add_tsum_nat_add (Q + 1)
    rw [hhas.tsum_eq, hinit] at hsplit
    have hshift : (∑' k : ℕ, if 1 ≤ k + (Q + 1) then (coefficient (k + (Q + 1)) N).re else 0) =
        ∑' k : ℕ, (coefficient (k + Q + 1) N).re :=
      tsum_congr fun k => by rw [ite_eq_left (show 1 ≤ k + (Q + 1) by omega), ← Nat.add_assoc]
    rw [hshift] at hsplit
    linarith
  rw [abs_sub_comm, htail]
  have hnorm_shift : Summable (fun k : ℕ => ‖coefficient (k + Q + 1) N‖) :=
    ((summable_nat_add_iff (Q + 1)).mpr (summable_norm_coefficient (by omega : 1 ≤ N))).congr
      fun k => by rw [ite_eq_left (show 1 ≤ k + (Q + 1) by omega), Nat.add_assoc]
  have hre_norm : Summable (fun k : ℕ => ‖(coefficient (k + Q + 1) N).re‖) :=
    hnorm_shift.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
  calc |∑' k : ℕ, (coefficient (k + Q + 1) N).re|
      = ‖∑' k : ℕ, (coefficient (k + Q + 1) N).re‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖(coefficient (k + Q + 1) N).re‖ := norm_tsum_le_tsum_norm hre_norm
    _ ≤ ∑' k : ℕ, ‖coefficient (k + Q + 1) N‖ :=
        hre_norm.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _) hnorm_shift

/-! ## Section 6: Final assembly and main dyadic mean-square limit -/

private lemma five_sum_sq_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
    sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]

lemma tendsto_ramanujan_tail :
    Tendsto (fun X : ℕ => ∑' k : ℕ, ramanujanWt (k + Polylog.cutoff 4 (2 * X) + 1)) atTop (nhds 0) := by
  have hQ_tail : Tendsto (fun Q : ℕ => ∑' k : ℕ, ramanujanWt (k + Q + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun Q : ℕ => (∑' k : ℕ, ramanujanWt k) -
        ∑ k ∈ range (Q + 1), ramanujanWt k) atTop (nhds 0) := by
      have hsub := tendsto_const_nhds (x := ∑' k : ℕ, ramanujanWt k) |>.sub
        ((summable_ramanujanWt.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
      simpa only [sub_self, Function.comp_def] using hsub
    refine h1.congr fun Q => ?_
    have hsplit := summable_ramanujanWt.sum_add_tsum_nat_add (Q + 1)
    have hshift : (∑' k : ℕ, ramanujanWt (k + (Q + 1))) = ∑' k : ℕ, ramanujanWt (k + Q + 1) :=
      tsum_congr fun k => by rw [← Nat.add_assoc]
    rw [hshift] at hsplit
    linarith
  have hQ4_top : Tendsto (fun X : ℕ => Polylog.cutoff 4 (2 * X)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    have hlog_top : Tendsto (fun X : ℕ => Real.log ((2 * X : ℕ) : ℝ) / 2) atTop atTop :=
      (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.mpr fun m => ⟨m, fun x hx => by omega⟩))).atTop_div_const
        (by norm_num : (0 : ℝ) < 2)
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hlog_top.eventually_ge_atTop (b : ℝ))
    refine ⟨max X₀ 1, fun X hX => ?_⟩
    have hbL : b ≤ Nat.log 2 (2 * X + 2) := by
      exact_mod_cast (hX₀ X ((le_max_left _ _).trans hX)).trans
        (nat_log_two_ge_half_log (by have := le_max_right X₀ 1; omega))
    exact hbL.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  exact hQ_tail.comp hQ4_top

lemma dyadic_mean_square_Up :
    Tendsto (fun X : ℕ =>
      (∑ N ∈ (Icc X (2 * X)).filter (fun N => Even N),
        (Up N - SS_val N * (Real.pi / 8)) ^ 2) / (X : ℝ))
      atTop (nhds 0) := by
  obtain ⟨M, hM_pos, hpref_ev⟩ := Polylog.uniform_prefix_error 26 78 (by decide)
  have h2X_top : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun X hX => by omega⟩
  have hlog2X_top : Tendsto (fun X : ℕ => Real.log ((2 * X : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h2X_top)
  let b1 : ℕ → ℝ := fun X => (256 : ℝ) ^ 2 * 6 / (Real.log ((2 * X : ℕ) : ℝ)) ^ 4
  let b2 : ℕ → ℝ := fun X =>
    2 * ((1792 * (4 : ℝ) ^ 78) *
      ((Real.log ((2 * X : ℕ) : ℝ)) ^ 78 * Polylog.errorEnvelope 26 78 M (2 * X) / ((2 * X : ℕ) : ℝ))) ^ 2
  let b3 : ℕ → ℝ := fun X => 72 * (∑' k : ℕ, ramanujanWt (k + Polylog.cutoff 4 (2 * X) + 1)) ^ 2
  let b4 : ℕ → ℝ := fun X =>
    2 * (32 / ((Nat.log 2 (2 * X + 2) : ℝ) ^ 20) + 16 * ((Nat.log 2 (2 * X + 2) : ℝ) ^ 2) / (X : ℝ)) ^ 2
  let b5 : ℕ → ℝ := fun X => 2 * (∑' k : ℕ, ramanujanWt (k + Polylog.cutoff 4 (2 * X) + 1)) ^ 2
  have hb1 : Tendsto b1 atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hlog2X_top)
  have hb2 : Tendsto b2 atTop (nhds 0) := by
    have h1 := ((((Polylog.envelope_saving 26 78 M).comp h2X_top).const_mul (1792 * (4 : ℝ) ^ 78)).pow 2).const_mul 2
    simpa only [b2, Function.comp_def, mul_zero, zero_pow (by decide : 2 ≠ 0)] using h1
  have hb3 : Tendsto b3 atTop (nhds 0) := by
    simpa only [b3, mul_zero, zero_pow (by decide : 2 ≠ 0)] using (tendsto_ramanujan_tail.pow 2).const_mul 72
  have hb4 : Tendsto b4 atTop (nhds 0) := by
    have hL_top : Tendsto (fun X : ℕ => (Nat.log 2 (2 * X + 2) : ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop (by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX; exact nat_log_two_ge_half_log (by omega))
        (hlog2X_top.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have ht1 : Tendsto (fun X : ℕ => 32 / ((Nat.log 2 (2 * X + 2) : ℝ) ^ 20)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 20 ≠ 0)).comp hL_top)
    have ht2 : Tendsto (fun X : ℕ => 16 * ((Nat.log 2 (2 * X + 2) : ℝ) ^ 2) / (X : ℝ)) atTop (nhds 0) := by
      have hlog_sq : Tendsto (fun X : ℕ =>
          (512 : ℝ) * ((Real.log ((2 * X : ℕ) : ℝ)) ^ 2 / ((2 * X : ℕ) : ℝ))) atTop (nhds 0) := by
        have h := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp h2X_top)).const_mul (512 : ℝ)
        simpa only [Function.comp_def, Real.rpow_ofNat, Real.rpow_one, mul_zero] using h
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hlog_sq
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
      have hL_le : (Nat.log 2 (2 * X + 2) : ℝ) ≤ 4 * Real.log ((2 * X : ℕ) : ℝ) := by
        simpa only [Polylog.cutoff, pow_one] using Polylog.cutoff_le_log 1 (by omega : 2 ≤ 2 * X)
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le 2
      rw [show (4 * Real.log ((2 * X : ℕ) : ℝ)) ^ 2 = 16 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 by ring] at hsq
      calc 16 * (Nat.log 2 (2 * X + 2) : ℝ) ^ 2 / (X : ℝ)
          ≤ 256 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 / (X : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hXpos.le
        _ = 512 * ((Real.log ((2 * X : ℕ) : ℝ)) ^ 2 / ((2 * X : ℕ) : ℝ)) := by
            push_cast; field_simp [hXpos.ne']; ring
    simpa only [b4, add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0)] using ((ht1.add ht2).pow 2).const_mul 2
  have hb5 : Tendsto b5 atTop (nhds 0) := by
    simpa only [b5, mul_zero, zero_pow (by decide : 2 ≠ 0)] using (tendsto_ramanujan_tail.pow 2).const_mul 2
  have htot_lim : Tendsto (fun X : ℕ => 5 * (b1 X + b2 X + b3 X + b4 X + b5 X)) atTop (nhds 0) := by
    simpa only [add_zero, mul_zero] using ((((hb1.add hb2).add hb3).add hb4).add hb5).const_mul 5
  have hsep_ev : ∀ᶠ X : ℕ in atTop, 2 * (Polylog.cutoff 26 (2 * X)) ^ 2 < 2 * X := by
    have hlim : Tendsto (fun X : ℕ =>
        (2 * (4 : ℝ) ^ 52) * ((Real.log ((2 * X : ℕ) : ℝ)) ^ 52 / ((2 * X : ℕ) : ℝ))) atTop (nhds 0) := by
      have h := ((isLittleO_log_rpow_rpow_atTop (52 : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp h2X_top)).const_mul (2 * (4 : ℝ) ^ 52)
      simpa only [Function.comp_def, Real.rpow_ofNat, Real.rpow_one, mul_zero] using h
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_lt_const zero_lt_one] with X hX hlt
    have h2X_pos : (0 : ℝ) < ((2 * X : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * X by omega)
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (Polylog.cutoff_le_log 26 (by omega : 2 ≤ 2 * X)) 2
    rw [show ((4 * Real.log ((2 * X : ℕ) : ℝ)) ^ 26) ^ 2 =
      (4 : ℝ) ^ 52 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 52 by rw [← pow_mul, mul_pow]] at hsq
    have h2 : (2 * (4 : ℝ) ^ 52) * (Real.log ((2 * X : ℕ) : ℝ)) ^ 52 < ((2 * X : ℕ) : ℝ) := by
      rw [← mul_div_assoc, div_lt_one h2X_pos] at hlt; exact hlt
    have hcast : ((2 * (Polylog.cutoff 26 (2 * X)) ^ 2 : ℕ) : ℝ) < ((2 * X : ℕ) : ℝ) := by
      push_cast at hsq h2 ⊢; linarith
    exact_mod_cast hcast
  refine squeeze_zero'
    (Eventually.of_forall fun X => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg X))
    ?_ htot_lim
  filter_upwards [eventually_ge_atTop (8 : ℕ), minor_arc_S_wt_sup_eventually,
    h2X_top.eventually hpref_ev, hsep_ev] with X hX8 hsup hpref hsep
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have h2X2 : 2 ≤ 2 * X := by omega
  have hlog_pos : 0 < Real.log ((2 * X : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * X by omega))
  let L : ℕ := Nat.log 2 (2 * X + 2)
  have hL_ge1 : 1 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  let Qs : ℕ := Polylog.cutoff 4 (2 * X)
  let Qb : ℕ := Polylog.cutoff 26 (2 * X)
  have hQs1 : 1 ≤ Qs := pow_pos (by omega : 0 < L) 4
  have hQb1 : 1 ≤ Qb := pow_pos (by omega : 0 < L) 26
  have hQs_le_Qb : Qs ≤ Qb := Nat.pow_le_pow_right (by omega : 0 < L) (by decide)
  have hsep' : 2 * Qb ^ 2 < 2 * X := hsep
  have hw_half : ∀ q : ℕ, 1 ≤ q → width Qb (2 * X) q ≤ 1 / 2 := by
    intro q hq1
    unfold width
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have h2XR : (0 : ℝ) < ((2 * X : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * X by omega)
    rw [div_le_div_iff₀ (mul_pos hqR h2XR) (by norm_num)]
    have hQb_le : Qb ≤ Qb ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) Qb
    have hmul : 2 * X ≤ q * (2 * X) := Nat.le_mul_of_pos_left (2 * X) hq1
    have hnat : Qb * 2 ≤ 1 * (q * (2 * X)) := by omega
    exact_mod_cast hnat
  let E_env : ℝ := Polylog.errorEnvelope 26 78 M (2 * X)
  have hE_nn : 0 ≤ E_env := by
    dsimp only [E_env]; unfold Polylog.errorEnvelope
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity
  let A_set : Set ℝ := arcs Qb (2 * X)
  have hA_meas : MeasurableSet A_set := GoldbachEstermann.measurable_block_arcs Qb (2 * X)
  let D : Finset ℕ := (Icc X (2 * X)).filter (fun N => Even N)
  have hD_card : (D.card : ℝ) ≤ 2 * (X : ℝ) := by
    have h1 := card_filter_le (Icc X (2 * X)) (fun N => Even N)
    have h2 : (Icc X (2 * X)).card ≤ 2 * X := by rw [Nat.card_Icc]; omega
    exact_mod_cast (h1.trans h2)
  have hD_sub : D ⊆ Icc 1 (2 * X) := fun N hN => by
    have h1 := mem_Icc.mp (mem_filter.mp hN).1; exact mem_Icc.mpr ⟨by omega, h1.2⟩
  let J : ℕ → ℕ → ℂ := fun q N => ∫ β in -(width Qb (2 * X) q)..(width Qb (2 * X) q), K2_wt X N β
  let Jmain : ℕ → ℂ := fun N => (((N : ℝ) ^ 2 / (X : ℝ) * (Real.pi / 8) : ℝ) : ℂ)
  let E1 : ℕ → ℂ := fun N => ∫ t in (0 : ℝ)..1, A_setᶜ.indicator (F_wt X N) t
  let E2 : ℕ → ℂ := fun N => majorContribution Qb (2 * X) (F_wt X N) - ∑ q ∈ Icc 1 Qb, coefficient q N * J q N
  let E3 : ℕ → ℂ := fun N => ∑ q ∈ Ioc Qs Qb, coefficient q N * J q N
  let E4 : ℕ → ℂ := fun N => ∑ q ∈ Icc 1 Qs, coefficient q N * (J q N - Jmain N)
  let E5 : ℕ → ℂ := fun N => ((∑ q ∈ Icc 1 Qs, coefficient q N) - (SS_val N : ℂ)) * Jmain N
  have hpoint_sq : ∀ N ∈ D,
      (Up N - SS_val N * (Real.pi / 8)) ^ 2 ≤
        5 * (((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E1 N‖ ^ 2 + ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E2 N‖ ^ 2 +
          ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E3 N‖ ^ 2 + ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E4 N‖ ^ 2 +
          ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E5 N‖ ^ 2) := by
    intro N hN
    have hNX : X ≤ N := (mem_Icc.mp (mem_filter.mp hN).1).1
    have hN2X : N ≤ 2 * X := (mem_Icc.mp (mem_filter.mp hN).1).2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hsplit := WindowBessel.ExceptionalCoefficients.indicator_integral_split hA_meas
      ((continuous_F_wt X N).intervalIntegrable 0 1)
    have hIcc_split : (∑ q ∈ Icc 1 Qb, coefficient q N * J q N) =
        (∑ q ∈ Icc 1 Qs, coefficient q N * J q N) + ∑ q ∈ Ioc Qs Qb, coefficient q N * J q N := by
      rw [show Icc 1 Qb = Icc 1 Qs ∪ Ioc Qs Qb by ext q; simp only [mem_Icc, mem_union, mem_Ioc]; omega,
        sum_union (disjoint_left.mpr fun q h1 h2 => by simp only [mem_Icc, mem_Ioc] at h1 h2; omega)]
    have hsum_id : ((((N : ℝ) ^ 2 / (X : ℝ) * Up N : ℝ) : ℂ) - (SS_val N : ℂ) * Jmain N) =
        E1 N + E2 N + E3 N + E4 N + E5 N := by
      have hmaj_def : majorContribution Qb (2 * X) (F_wt X N) =
          ∫ t in (0 : ℝ)..1, A_set.indicator (F_wt X N) t := rfl
      have hE4_exp : E4 N = (∑ q ∈ Icc 1 Qs, coefficient q N * J q N) -
          (∑ q ∈ Icc 1 Qs, coefficient q N) * Jmain N := by
        dsimp only [E4]; simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      dsimp only [E1, E2, E3, E5]
      rw [hmaj_def, hE4_exp, hIcc_split, ← integral_F_wt_eq hX1 hN2X, ← hsplit]; ring
    have hscale : Up N - SS_val N * (Real.pi / 8) = ((X : ℝ) / (N : ℝ) ^ 2) *
        (((N : ℝ) ^ 2 / (X : ℝ) * Up N) - SS_val N * ((N : ℝ) ^ 2 / (X : ℝ) * (Real.pi / 8))) := by
      field_simp [hXpos.ne', hNpos.ne']
    have habs : |Up N - SS_val N * (Real.pi / 8)| ≤
        ((X : ℝ) / (N : ℝ) ^ 2) * ‖E1 N‖ + ((X : ℝ) / (N : ℝ) ^ 2) * ‖E2 N‖ +
        ((X : ℝ) / (N : ℝ) ^ 2) * ‖E3 N‖ + ((X : ℝ) / (N : ℝ) ^ 2) * ‖E4 N‖ +
        ((X : ℝ) / (N : ℝ) ^ 2) * ‖E5 N‖ := by
      have hnorm_lhs : |((N : ℝ) ^ 2 / (X : ℝ) * Up N) -
            SS_val N * ((N : ℝ) ^ 2 / (X : ℝ) * (Real.pi / 8))| =
          ‖E1 N + E2 N + E3 N + E4 N + E5 N‖ := by
        rw [← hsum_id]; dsimp only [Jmain]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have htri : ‖E1 N + E2 N + E3 N + E4 N + E5 N‖ ≤
          ‖E1 N‖ + ‖E2 N‖ + ‖E3 N‖ + ‖E4 N‖ + ‖E5 N‖ := by
        linarith only [norm_add_le (E1 N + E2 N + E3 N + E4 N) (E5 N),
          norm_add_le (E1 N + E2 N + E3 N) (E4 N),
          norm_add_le (E1 N + E2 N) (E3 N), norm_add_le (E1 N) (E2 N)]
      rw [hscale, abs_mul, abs_of_nonneg (by positivity), hnorm_lhs]
      linarith only [mul_le_mul_of_nonneg_left htri (show 0 ≤ (X : ℝ) / (N : ℝ) ^ 2 by positivity)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    exact (hsq.trans (five_sum_sq_le _ _ _ _ _)).trans_eq (by ring)
  have hinv_sq : ∀ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 ≤ 1 / (X : ℝ) ^ 2 := by
    intro N hN
    have hNX : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hN).1).1
    have hN2 : (X : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hXpos.le hNX 2
    have h1 : (X : ℝ) / (N : ℝ) ^ 2 ≤ 1 / (X : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos (hXpos.trans_le hNX) 2) hXpos]; nlinarith only [hN2]
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by rw [div_pow, one_pow])
  have havg1 : (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E1 N‖ ^ 2) / (X : ℝ) ≤ b1 X := by
    have hsub : D ⊆ range (2 * X + 1) := fun N hN =>
      mem_range.mpr (by have := (mem_Icc.mp (mem_filter.mp hN).1).2; omega)
    let U : ℝ := 256 * (X : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ 3
    have hbess := WindowBessel.minorFourthMoment (2 * X) (2 * X + 1) (wtPrime X) A_set U
      hA_meas (by dsimp only [U]; positivity) hsup
    have hsum_le : ∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E1 N‖ ^ 2 ≤
        (1 / (X : ℝ) ^ 2) * ∑ N ∈ range (2 * X + 1), ‖E1 N‖ ^ 2 := by
      calc ∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E1 N‖ ^ 2
          ≤ (1 / (X : ℝ) ^ 2) * ∑ N ∈ D, ‖E1 N‖ ^ 2 := by
            rw [mul_sum]; exact sum_le_sum fun N hN => mul_le_mul_of_nonneg_right (hinv_sq N hN) (sq_nonneg _)
        _ ≤ (1 / (X : ℝ) ^ 2) * ∑ N ∈ range (2 * X + 1), ‖E1 N‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) (by positivity)
    have hE1_le : ∑ N ∈ range (2 * X + 1), ‖E1 N‖ ^ 2 ≤
        U ^ 2 * (6 * (X : ℝ) * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2) :=
      hbess.trans (mul_le_mul_of_nonneg_left (sum_wtPrime_sq_le hX1) (sq_nonneg U))
    calc (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E1 N‖ ^ 2) / (X : ℝ)
        ≤ ((1 / (X : ℝ) ^ 2) * (U ^ 2 * (6 * (X : ℝ) * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2))) / (X : ℝ) :=
          div_le_div_of_nonneg_right
            (hsum_le.trans (mul_le_mul_of_nonneg_left hE1_le (by positivity))) hXpos.le
      _ = b1 X := by dsimp only [U, b1]; field_simp [hXpos.ne', hlog_pos.ne']
  have havg2 : (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E2 N‖ ^ 2) / (X : ℝ) ≤ b2 X := by
    let δ2 : ℝ := (1792 * (4 : ℝ) ^ 78) * ((Real.log ((2 * X : ℕ) : ℝ)) ^ 78 * E_env / ((2 * X : ℕ) : ℝ))
    have hQb3 : (Qb : ℝ) ^ 3 ≤ (4 : ℝ) ^ 78 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 78 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Qb) (Polylog.cutoff_le_log 26 h2X2) 3
      rwa [show ((4 * Real.log ((2 * X : ℕ) : ℝ)) ^ 26) ^ 3 =
        (4 : ℝ) ^ 78 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 78 by rw [← pow_mul, mul_pow]] at h1
    have hpt : ∀ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E2 N‖ ^ 2 ≤ δ2 ^ 2 := by
      intro N hN
      have hE2_le : ‖E2 N‖ / (X : ℝ) ≤ δ2 := by
        calc ‖E2 N‖ / (X : ℝ)
            ≤ (896 * (Qb : ℝ) ^ 3 * E_env) / (X : ℝ) :=
              div_le_div_of_nonneg_right (major_arc_approx_wt (N := N) hX1 hQb1 hsep' hE_nn hpref) hXpos.le
          _ ≤ (896 * ((4 : ℝ) ^ 78 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 78) * E_env) / (X : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQb3 (by norm_num)) hE_nn) hXpos.le
          _ = δ2 := by dsimp only [δ2]; push_cast; field_simp [hXpos.ne']; ring
      calc ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E2 N‖ ^ 2
          ≤ (1 / (X : ℝ) ^ 2) * ‖E2 N‖ ^ 2 := mul_le_mul_of_nonneg_right (hinv_sq N hN) (sq_nonneg _)
        _ = (‖E2 N‖ / (X : ℝ)) ^ 2 := by rw [div_pow]; ring
        _ ≤ δ2 ^ 2 := pow_le_pow_left₀ (by positivity) hE2_le 2
    calc (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E2 N‖ ^ 2) / (X : ℝ)
        ≤ (D.card : ℝ) * δ2 ^ 2 / (X : ℝ) := by
          simpa using div_le_div_of_nonneg_right (sum_le_sum hpt) hXpos.le
      _ ≤ (2 * (X : ℝ)) * δ2 ^ 2 / (X : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD_card (sq_nonneg _)) hXpos.le
      _ = b2 X := by dsimp only [b2, δ2, E_env]; field_simp [hXpos.ne']
  have havg3 : (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E3 N‖ ^ 2) / (X : ℝ) ≤ b3 X := by
    have hE3_pt : ∀ N ∈ D, ‖E3 N‖ ≤ 6 * (X : ℝ) * ∑ q ∈ Ioc Qs Qb, ‖coefficient q N‖ := fun N _ => by
      calc ‖E3 N‖ ≤ ∑ q ∈ Ioc Qs Qb, ‖coefficient q N * J q N‖ := norm_sum_le _ _
        _ ≤ ∑ q ∈ Ioc Qs Qb, ‖coefficient q N‖ * (6 * (X : ℝ)) := by
            refine sum_le_sum fun q hq => ?_
            have hq1 : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (norm_K2_wt_integral_le hX1 (GoldbachBlockGeometry.width_nonneg (2 * X) q) (hw_half q hq1))
              (norm_nonneg _)
        _ = 6 * (X : ℝ) * ∑ q ∈ Ioc Qs Qb, ‖coefficient q N‖ := by rw [← sum_mul]; ring
    have hcol := sum_sq_sum_norm_coeff_le (2 * X) (Ioc Qs Qb) (fun q hq => by have := (mem_Ioc.mp hq).1; omega)
    have hwt_tail : ∑ q ∈ Ioc Qs Qb, ramanujanWt q ≤ ∑' k : ℕ, ramanujanWt (k + Qs + 1) := by
      have hwt_shift : Summable (fun k : ℕ => ramanujanWt (k + Qs + 1)) :=
        ((summable_nat_add_iff (Qs + 1)).mpr summable_ramanujanWt).congr fun k => by rw [Nat.add_assoc]
      have hrew : (∑ q ∈ Ioc Qs Qb, ramanujanWt q) = ∑ k ∈ range (Qb - Qs), ramanujanWt (k + Qs + 1) := by
        symm
        exact sum_nbij (fun k => k + Qs + 1)
          (fun k hk => mem_Ioc.mpr (by have := mem_range.mp hk; omega))
          (fun a _ b _ hab => by dsimp only at hab; omega)
          (fun q hq => ⟨q - Qs - 1, mem_range.mpr (by have := mem_Ioc.mp hq; omega), by
            dsimp only; have := mem_Ioc.mp hq; omega⟩)
          (fun _ _ => rfl)
      rw [hrew]; exact hwt_shift.sum_le_tsum (range (Qb - Qs)) fun _ _ => ramanujanWt_nonneg _
    calc (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E3 N‖ ^ 2) / (X : ℝ)
        ≤ (∑ N ∈ D, (1 / (X : ℝ) ^ 2) * (6 * (X : ℝ) * ∑ q ∈ Ioc Qs Qb, ‖coefficient q N‖) ^ 2) / (X : ℝ) :=
          div_le_div_of_nonneg_right (sum_le_sum fun N hN =>
            mul_le_mul (hinv_sq N hN) (pow_le_pow_left₀ (norm_nonneg _) (hE3_pt N hN) 2)
              (sq_nonneg _) (by positivity)) hXpos.le
      _ = (36 * ∑ N ∈ D, (∑ q ∈ Ioc Qs Qb, ‖coefficient q N‖) ^ 2) / (X : ℝ) := by
          simp_rw [show ∀ N, (1 / (X : ℝ) ^ 2) * (6 * (X : ℝ) * ∑ q ∈ Ioc Qs Qb, ‖coefficient q N‖) ^ 2 =
            36 * (∑ q ∈ Ioc Qs Qb, ‖coefficient q N‖) ^ 2 from fun N => by field_simp [hXpos.ne']; ring,
            ← mul_sum]
      _ ≤ (36 * ∑ N ∈ Icc 1 (2 * X), (∑ q ∈ Ioc Qs Qb, ‖coefficient q N‖) ^ 2) / (X : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg hD_sub fun _ _ _ => sq_nonneg _) (by norm_num)) hXpos.le
      _ ≤ (36 * (((2 * X : ℕ) : ℝ) * (∑ q ∈ Ioc Qs Qb, ramanujanWt q) ^ 2)) / (X : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcol (by norm_num)) hXpos.le
      _ ≤ (36 * (((2 * X : ℕ) : ℝ) * (∑' k : ℕ, ramanujanWt (k + Qs + 1)) ^ 2)) / (X : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sum_nonneg fun _ _ => ramanujanWt_nonneg _) hwt_tail 2) (by positivity))
            (by norm_num)) hXpos.le
      _ = b3 X := by dsimp only [b3, Qs]; push_cast; field_simp [hXpos.ne']; ring
  have havg4 : (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E4 N‖ ^ 2) / (X : ℝ) ≤ b4 X := by
    let δ4 : ℝ := 32 / ((L : ℝ) ^ 20) + 16 * ((L : ℝ) ^ 2) / (X : ℝ)
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hsqrtQs : Real.sqrt (Qs : ℝ) = (L : ℝ) ^ 2 := by
      rw [show (Qs : ℝ) = ((L : ℝ) ^ 2) ^ 2 by dsimp only [Qs, Polylog.cutoff, L]; rw [Nat.cast_pow, ← pow_mul],
        Real.sqrt_sq (by positivity)]
    have hpt : ∀ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E4 N‖ ^ 2 ≤ δ4 ^ 2 := by
      intro N hN
      have hNX : X ≤ N := (mem_Icc.mp (mem_filter.mp hN).1).1
      have hN2X : N ≤ 2 * X := (mem_Icc.mp (mem_filter.mp hN).1).2
      have hE4_le : ‖E4 N‖ ≤ 4 * Real.sqrt (Qs : ℝ) * (8 * (Qs : ℝ) * (X : ℝ) / (Qb : ℝ) + 4) := by
        calc ‖E4 N‖ ≤ ∑ q ∈ Icc 1 Qs, ‖coefficient q N * (J q N - Jmain N)‖ := norm_sum_le _ _
          _ ≤ ∑ q ∈ Icc 1 Qs, ‖coefficient q N‖ * (8 * (Qs : ℝ) * (X : ℝ) / (Qb : ℝ) + 4) := by
              refine sum_le_sum fun q hq => ?_
              have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
              have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
              have hQbR : (0 : ℝ) < (Qb : ℝ) := by exact_mod_cast hQb1
              have hJdiff := norm_K2_wt_sub_main_le hX1 (by omega : 1 ≤ N) hN2X
                (by unfold width; positivity) (hw_half q hq1)
              have h4w : 4 / width Qb (2 * X) q ≤ 8 * (Qs : ℝ) * (X : ℝ) / (Qb : ℝ) := by
                rw [show 4 / width Qb (2 * X) q = 8 * (q : ℝ) * (X : ℝ) / (Qb : ℝ) by
                  unfold width; push_cast; field_simp [hqR.ne', hXpos.ne', hQbR.ne']; ring]
                have hq_le : (q : ℝ) ≤ (Qs : ℝ) := by exact_mod_cast (mem_Icc.mp hq).2
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith only [hq_le]) hXpos.le) hQbR.le
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hJdiff.trans (by linarith only [h4w])) (norm_nonneg _)
          _ = (∑ q ∈ Icc 1 Qs, ‖coefficient q N‖) * (8 * (Qs : ℝ) * (X : ℝ) / (Qb : ℝ) + 4) :=
              (sum_mul _ _ _).symm
          _ ≤ 4 * Real.sqrt (Qs : ℝ) * (8 * (Qs : ℝ) * (X : ℝ) / (Qb : ℝ) + 4) :=
              mul_le_mul_of_nonneg_right (sum_norm_coefficient_le_sqrt Qs N) (by positivity)
      have hdiv_le : ‖E4 N‖ / (X : ℝ) ≤ δ4 := by
        refine (div_le_div_of_nonneg_right hE4_le hXpos.le).trans_eq ?_
        rw [hsqrtQs]; dsimp only [δ4, Qs, Qb, Polylog.cutoff, L]; push_cast
        field_simp [hXpos.ne', hLpos.ne']; ring
      calc ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E4 N‖ ^ 2
          ≤ (1 / (X : ℝ) ^ 2) * ‖E4 N‖ ^ 2 := mul_le_mul_of_nonneg_right (hinv_sq N hN) (sq_nonneg _)
        _ = (‖E4 N‖ / (X : ℝ)) ^ 2 := by rw [div_pow]; ring
        _ ≤ δ4 ^ 2 := pow_le_pow_left₀ (by positivity) hdiv_le 2
    calc (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E4 N‖ ^ 2) / (X : ℝ)
        ≤ (D.card : ℝ) * δ4 ^ 2 / (X : ℝ) := by
          simpa using div_le_div_of_nonneg_right (sum_le_sum hpt) hXpos.le
      _ ≤ (2 * (X : ℝ)) * δ4 ^ 2 / (X : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD_card (sq_nonneg _)) hXpos.le
      _ = b4 X := by dsimp only [b4, δ4, L]; field_simp [hXpos.ne']
  have havg5 : (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E5 N‖ ^ 2) / (X : ℝ) ≤ b5 X := by
    have hpi8 : (Real.pi / 8) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ Real.pi / 8 := by positivity
      have h2 : Real.pi / 8 ≤ 1 := by linarith only [Real.pi_lt_four]
      nlinarith only [h1, h2]
    have hpt : ∀ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E5 N‖ ^ 2 ≤
        (∑' k : ℕ, ‖coefficient (k + Qs + 1) N‖) ^ 2 := by
      intro N hN
      have hNX : X ≤ N := (mem_Icc.mp (mem_filter.mp hN).1).1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hnormE5 : ((X : ℝ) / (N : ℝ) ^ 2) * ‖E5 N‖ =
          (Real.pi / 8) * ‖(∑ q ∈ Icc 1 Qs, coefficient q N) - (SS_val N : ℂ)‖ := by
        dsimp only [E5, Jmain]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        field_simp [hXpos.ne', hNpos.ne']
      calc ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E5 N‖ ^ 2
          = (Real.pi / 8) ^ 2 * ‖(∑ q ∈ Icc 1 Qs, coefficient q N) - (SS_val N : ℂ)‖ ^ 2 := by
            rw [← mul_pow, hnormE5, mul_pow]
        _ ≤ 1 * (∑' k : ℕ, ‖coefficient (k + Qs + 1) N‖) ^ 2 :=
            mul_le_mul hpi8
              (pow_le_pow_left₀ (norm_nonneg _) (norm_trunc_sub_SS_le (by omega) (mem_filter.mp hN).2) 2)
              (sq_nonneg _) zero_le_one
        _ = (∑' k : ℕ, ‖coefficient (k + Qs + 1) N‖) ^ 2 := one_mul _
    calc (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E5 N‖ ^ 2) / (X : ℝ)
        ≤ (∑ N ∈ D, (∑' k : ℕ, ‖coefficient (k + Qs + 1) N‖) ^ 2) / (X : ℝ) :=
          div_le_div_of_nonneg_right (sum_le_sum hpt) hXpos.le
      _ ≤ (∑ N ∈ Icc 1 (2 * X), (∑' k : ℕ, ‖coefficient (k + Qs + 1) N‖) ^ 2) / (X : ℝ) :=
          div_le_div_of_nonneg_right
            (sum_le_sum_of_subset_of_nonneg hD_sub fun _ _ _ => sq_nonneg _) hXpos.le
      _ ≤ (((2 * X : ℕ) : ℝ) * (∑' k : ℕ, ramanujanWt (k + Qs + 1)) ^ 2) / (X : ℝ) :=
          div_le_div_of_nonneg_right (sum_sq_tsum_tail_coeff_le (2 * X) Qs) hXpos.le
      _ = b5 X := by dsimp only [b5, Qs]; push_cast; field_simp [hXpos.ne']
  calc (∑ N ∈ D, (Up N - SS_val N * (Real.pi / 8)) ^ 2) / (X : ℝ)
      ≤ (∑ N ∈ D, 5 * (((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E1 N‖ ^ 2 + ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E2 N‖ ^ 2 +
          ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E3 N‖ ^ 2 + ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E4 N‖ ^ 2 +
          ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E5 N‖ ^ 2)) / (X : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum hpoint_sq) hXpos.le
    _ = 5 * ((∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E1 N‖ ^ 2) / (X : ℝ) +
          (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E2 N‖ ^ 2) / (X : ℝ) +
          (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E3 N‖ ^ 2) / (X : ℝ) +
          (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E4 N‖ ^ 2) / (X : ℝ) +
          (∑ N ∈ D, ((X : ℝ) / (N : ℝ) ^ 2) ^ 2 * ‖E5 N‖ ^ 2) / (X : ℝ)) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib]; ring
    _ ≤ 5 * (b1 X + b2 X + b3 X + b4 X + b5 X) := by linarith only [havg1, havg2, havg3, havg4, havg5]

end

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtSqrtTargetDyadicMeanSquare_aux

open Conjectures.Goldbach.AlpogeRouteRatiosSqrtSqrtTargetDyadicMeanSquare_aux in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtSqrtTargetDyadicMeanSquare : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let U := fun N : ℕ =>
      ∑ n ∈ Finset.range (N+1),
        Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2 *
          ArithmeticFunction.vonMangoldt n*ArithmeticFunction.vonMangoldt (N-n)
    Filter.Tendsto (fun X : ℕ =>
      (∑ N ∈ (Finset.Icc X (2*X)).filter (fun N => Even N),
        (max 0 (SS N*(Real.pi/8)-U N))^2)/(X : ℝ))
      Filter.atTop (nhds 0)) := by
  classical
  dsimp only
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun X =>
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg X))
    (Filter.Eventually.of_forall fun X => ?_) dyadic_mean_square_Up
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun N _ => ?_) (Nat.cast_nonneg X)
  have hUp_le : Up N ≤
      ∑ n ∈ Finset.range (N + 1),
        Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) ^ 2 *
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n) := by
    unfold Up
    refine Finset.sum_le_sum fun n _ => ?_
    have hpw (k : ℕ) : GoldbachMajorArc.primeWeight k ≤ ArithmeticFunction.vonMangoldt k := by
      unfold GoldbachMajorArc.primeWeight; split_ifs with hpr
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      · exact ArithmeticFunction.vonMangoldt_nonneg
    have hprod := mul_le_mul (hpw n) (hpw (N - n)) (BulkCircle.pw_pos (N - n))
      ArithmeticFunction.vonMangoldt_nonneg
    have hmul := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) ^ 2 by positivity)
    linarith only [hmul]
  have hmax_le :
      max 0 (SS_val N * (Real.pi / 8) -
        ∑ n ∈ Finset.range (N + 1),
          Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) ^ 2 *
            ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)) ≤
      |Up N - SS_val N * (Real.pi / 8)| :=
    max_le (abs_nonneg _) (by linarith only [hUp_le, neg_le_abs (Up N - SS_val N * (Real.pi / 8))])
  have hsq := pow_le_pow_left₀ (le_max_left 0 _) hmax_le 2
  rwa [sq_abs] at hsq
