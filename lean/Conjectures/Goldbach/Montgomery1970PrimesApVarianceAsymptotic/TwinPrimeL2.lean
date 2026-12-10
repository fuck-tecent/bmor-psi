import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.TotientSums
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.MainTerm

/-!
# Lavrik's Averaged Twin-Prime L2 Asymptotic via the Circle Method

Establishes the L2 mean-square error bound for shifted prime correlations
`twinCorr N h = ∑_{1 ≤ n ≤ N - h} primeWeight n * primeWeight (n + h)`
against the truncated singular-series model `(N + 1 - h) * truncSing D h`
using the verified Siegel-Walfisz major-arc bounds, Vaughan uniform minor-arc bound,
and Bessel's inequality from `Conjectures.Goldbach.EstermannAlmostAllPolylog`.
-/

namespace Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux
noncomputable section

open Finset Filter MeasureTheory
open scoped BigOperators Classical ComplexConjugate Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

def twinCorr (N h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (N - h),
    GoldbachMajorArc.primeWeight n * GoldbachMajorArc.primeWeight (n + h)

private lemma phase_add_aux (a b : ℝ) :
    GoldbachMajorArc.phase (a + b) = GoldbachMajorArc.phase a * GoldbachMajorArc.phase b := by
  unfold GoldbachMajorArc.phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_conj_aux (a : ℝ) :
    conj (GoldbachMajorArc.phase a) = GoldbachMajorArc.phase (-a) := by
  unfold GoldbachMajorArc.phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma phase_norm_aux (a : ℝ) : ‖GoldbachMajorArc.phase a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma phase_eq_realPhase (x : ℝ) :
    GoldbachMajorArc.phase x = OAI.Problem337.RealPhase.phase x := by
  unfold GoldbachMajorArc.phase OAI.Problem337.RealPhase.phase
  congr 1
  ring

private lemma ram_im_zero (q h : ℕ) (hq : 1 ≤ q) : (GoldbachMajorArc.ram q h).im = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [GoldbachMajorArc.ram_one]
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ j =>
      rw [GoldbachMajorArc.ram_primePower p j h hp, Complex.sub_im]
      split_ifs <;> simp only [Complex.natCast_im, Complex.zero_im, sub_self]
  | coprime u v hu hv huv iu iv =>
    rw [GoldbachMajorArc.ram_mul (by omega) (by omega) huv, Complex.mul_im,
      iu (by omega), iv (by omega)]
    ring

private lemma unitMean_eq_ram_div (q a : ℕ) :
    GoldbachMajorArc.unitMean q a = GoldbachMajorArc.ram q a / (q.totient : ℂ) := by
  unfold GoldbachMajorArc.unitMean GoldbachMajorArc.ram
  refine congrArg (· / (q.totient : ℂ)) (Finset.sum_congr rfl fun r _ => ?_)
  exact congrArg GoldbachMajorArc.phase (by ring)

private lemma unitMean_im_zero (q a : ℕ) (hq : 1 ≤ q) : (GoldbachMajorArc.unitMean q a).im = 0 := by
  rw [unitMean_eq_ram_div, ← Complex.ofReal_natCast, Complex.div_ofReal_im, ram_im_zero q a hq, zero_div]

private lemma unitMean_norm_sq_eq_sq (q a : ℕ) (hq : 1 ≤ q) :
    ((‖GoldbachMajorArc.unitMean q a‖ ^ 2 : ℝ) : ℂ) = (GoldbachMajorArc.unitMean q a) ^ 2 := by
  set z := GoldbachMajorArc.unitMean q a
  have him : z.im = 0 := unitMean_im_zero q a hq
  have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  calc ((‖z‖ ^ 2 : ℝ) : ℂ)
      = ((z.re ^ 2 : ℝ) : ℂ) := by
        congr 1
        conv_lhs => rw [hz]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = (z.re : ℂ) ^ 2 := by push_cast; rfl
    _ = z ^ 2 := by rw [← hz]

private lemma unitMean_norm_le_inv_totient {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) :
    ‖GoldbachMajorArc.unitMean q a‖ ≤ 1 / (q.totient : ℝ) := by
  rw [GoldbachMajorArc.unitMean_eq_ram hcop, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (ram_one_norm_le_one q hq) (Nat.cast_nonneg _)

private lemma unitMean_norm_le_one (q a : ℕ) (hq : 1 ≤ q) :
    ‖GoldbachMajorArc.unitMean q a‖ ≤ 1 := by
  rw [unitMean_eq_ram_div, norm_div, Complex.norm_natCast]
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  exact (div_le_one hφ).mpr (ram_norm_le_totient q a)

private lemma fourier_mode_unit (m : ℤ) :
    (∫ t in (0 : ℝ)..1, GoldbachMajorArc.phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [GoldbachMajorArc.phase]
  · let c : ℂ := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (by exact_mod_cast hm)
        (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have he (t : ℝ) : GoldbachMajorArc.phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
      unfold GoldbachMajorArc.phase
      dsimp [c]
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

private lemma fourier_mode_symm (m : ℤ) :
    (∫ β in (-1 / 2 : ℝ)..(1 / 2), GoldbachMajorArc.phase ((m : ℝ) * β)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [GoldbachMajorArc.phase]
    norm_num
  · let c : ℂ := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (by exact_mod_cast hm)
        (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have he (β : ℝ) : GoldbachMajorArc.phase ((m : ℝ) * β) = Complex.exp (c * (β : ℂ)) := by
      unfold GoldbachMajorArc.phase
      dsimp [c]
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc, ite_eq_right hm]
    have hdiff : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) := by
      have harg : c * ((1 / 2 : ℝ) : ℂ) = c * ((-1 / 2 : ℝ) : ℂ) + c := by push_cast; ring
      rw [harg, Complex.exp_add]
      have hexp1 : Complex.exp c = 1 := Complex.exp_int_mul_two_pi_mul_I m
      rw [hexp1, mul_one]
    rw [hdiff, sub_self, zero_div]

private lemma twinCorr_eq_integral (N h : ℕ) (hh1 : 1 ≤ h) (hhN : h ≤ N) :
    ((twinCorr N h : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..1,
        ((‖GoldbachMajorArc.primeSum N t‖ ^ 2 : ℝ) : ℂ) * GoldbachMajorArc.phase (-(h : ℝ) * t) := by
  let w := GoldbachMajorArc.primeWeight
  let T := Finset.range (N + 1)
  have hpoint (t : ℝ) :
      ((‖GoldbachMajorArc.primeSum N t‖ ^ 2 : ℝ) : ℂ) * GoldbachMajorArc.phase (-(h : ℝ) * t) =
      ∑ m ∈ T, ∑ n ∈ T,
        ((w m * w n : ℝ) : ℂ) * GoldbachMajorArc.phase ((((n : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * t) := by
    have hnorm : ((‖GoldbachMajorArc.primeSum N t‖ ^ 2 : ℝ) : ℂ) =
        conj (GoldbachMajorArc.primeSum N t) * GoldbachMajorArc.primeSum N t := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rw [hnorm]
    unfold GoldbachMajorArc.primeSum
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [map_mul, Complex.conj_ofReal, phase_conj_aux, Complex.ofReal_mul]
    have hph : GoldbachMajorArc.phase (-((m : ℝ) * t)) * GoldbachMajorArc.phase ((n : ℝ) * t) *
        GoldbachMajorArc.phase (-(h : ℝ) * t) =
        GoldbachMajorArc.phase ((((n : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * t) := by
      rw [← phase_add_aux, ← phase_add_aux]
      congr 1
      push_cast
      ring
    calc ((w m : ℂ) * GoldbachMajorArc.phase (-((m : ℝ) * t))) *
          ((w n : ℂ) * GoldbachMajorArc.phase ((n : ℝ) * t)) *
          GoldbachMajorArc.phase (-(h : ℝ) * t)
        = ((w m : ℂ) * (w n : ℂ)) *
          (GoldbachMajorArc.phase (-((m : ℝ) * t)) * GoldbachMajorArc.phase ((n : ℝ) * t) *
            GoldbachMajorArc.phase (-(h : ℝ) * t)) := by ring
      _ = _ := by rw [hph]
  have hcont (m n : ℕ) : Continuous (fun t : ℝ =>
      ((w m * w n : ℝ) : ℂ) * GoldbachMajorArc.phase ((((n : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * t)) := by
    unfold GoldbachMajorArc.phase; fun_prop
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
    (continuous_finsetSum T (fun n _ => hcont m n)).intervalIntegrable 0 1)]
  have hinner (m : ℕ) :
      (∫ t in (0 : ℝ)..1, ∑ n ∈ T,
        ((w m * w n : ℝ) : ℂ) * GoldbachMajorArc.phase ((((n : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * t)) =
      ∑ n ∈ T, ((w m * w n : ℝ) : ℂ) * (if ((n : ℤ) - (m : ℤ) - (h : ℤ)) = 0 then 1 else 0) := by
    rw [intervalIntegral.integral_finsetSum (fun n _ => (hcont m n).intervalIntegrable 0 1)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, fourier_mode_unit]
  simp_rw [hinner]
  have hred (m : ℕ) :
      (∑ n ∈ T, ((w m * w n : ℝ) : ℂ) * (if ((n : ℤ) - (m : ℤ) - (h : ℤ)) = 0 then 1 else 0)) =
      if m + h ≤ N then ((w m * w (m + h) : ℝ) : ℂ) else 0 := by
    by_cases hm : m + h ≤ N
    · rw [ite_eq_left hm]
      rw [Finset.sum_eq_single (m + h)]
      · simp
      · intro n _ hne
        have hne' : ((n : ℤ) - (m : ℤ) - (h : ℤ)) ≠ 0 := by omega
        simp [hne']
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · rw [ite_eq_right hm]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hne' : ((n : ℤ) - (m : ℤ) - (h : ℤ)) ≠ 0 := by omega
      simp [hne']
  simp_rw [hred]
  unfold twinCorr
  rw [Complex.ofReal_sum]
  symm
  have hsub : Finset.Icc 1 (N - h) ⊆ T := by
    intro m hm
    simp only [Finset.mem_Icc, Finset.mem_range, T] at hm ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hmle : m + h ≤ N := by have := (Finset.mem_Icc.mp hm).2; omega
    rw [ite_eq_left hmle]
  · intro m hm hnot
    simp only [Finset.mem_range, Finset.mem_Icc, T] at hm hnot
    by_cases hm0 : m = 0
    · subst hm0
      split_ifs <;> simp [w, GoldbachMajorArc.primeWeight]
    · have hgt : ¬ m + h ≤ N := by omega
      rw [ite_eq_right hgt]

private lemma kernel_full_integral (N h : ℕ) (hh1 : 1 ≤ h) (hhN : h ≤ N) :
    (∫ β in (-1 / 2 : ℝ)..(1 / 2),
      ((‖GoldbachMajorArc.kernel N β‖ ^ 2 : ℝ) : ℂ) * GoldbachMajorArc.phase (-(h : ℝ) * β)) =
    ((N + 1 - h : ℕ) : ℂ) := by
  let T := Finset.range (N + 1)
  have hpoint (β : ℝ) :
      ((‖GoldbachMajorArc.kernel N β‖ ^ 2 : ℝ) : ℂ) * GoldbachMajorArc.phase (-(h : ℝ) * β) =
      ∑ j ∈ T, ∑ k ∈ T,
        GoldbachMajorArc.phase ((((k : ℤ) - (j : ℤ) - (h : ℤ) : ℤ) : ℝ) * β) := by
    have hnorm : ((‖GoldbachMajorArc.kernel N β‖ ^ 2 : ℝ) : ℂ) =
        conj (GoldbachMajorArc.kernel N β) * GoldbachMajorArc.kernel N β := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rw [hnorm]
    unfold GoldbachMajorArc.kernel
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [phase_conj_aux, ← phase_add_aux, ← phase_add_aux]
    congr 1
    push_cast
    ring
  have hcont (j k : ℕ) : Continuous (fun β : ℝ =>
      GoldbachMajorArc.phase ((((k : ℤ) - (j : ℤ) - (h : ℤ) : ℤ) : ℝ) * β)) := by
    unfold GoldbachMajorArc.phase; fun_prop
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (continuous_finsetSum T (fun k _ => hcont j k)).intervalIntegrable _ _)]
  have hinner (j : ℕ) :
      (∫ β in (-1 / 2 : ℝ)..(1 / 2), ∑ k ∈ T,
        GoldbachMajorArc.phase ((((k : ℤ) - (j : ℤ) - (h : ℤ) : ℤ) : ℝ) * β)) =
      ∑ k ∈ T, (if ((k : ℤ) - (j : ℤ) - (h : ℤ)) = 0 then (1 : ℂ) else 0) := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hcont j k).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun k _ => fourier_mode_symm _
  simp_rw [hinner]
  have hred (j : ℕ) :
      (∑ k ∈ T, (if ((k : ℤ) - (j : ℤ) - (h : ℤ)) = 0 then (1 : ℂ) else 0)) =
      if j < N + 1 - h then (1 : ℂ) else 0 := by
    by_cases hj : j < N + 1 - h
    · rw [ite_eq_left hj, Finset.sum_eq_single (j + h)]
      · simp
      · intro k _ hne
        have hne' : ((k : ℤ) - (j : ℤ) - (h : ℤ)) ≠ 0 := by omega
        simp [hne']
      · intro hnot
        exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne' : ((k : ℤ) - (j : ℤ) - (h : ℤ)) ≠ 0 := by omega
      simp [hne']
  simp_rw [hred]
  rw [Finset.sum_boole]
  have hfil : T.filter (fun j => j < N + 1 - h) = Finset.range (N + 1 - h) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, T]; omega
  rw [hfil, Finset.card_range]

private lemma kernel_norm_le_inv_two_abs (N : ℕ) {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖GoldbachMajorArc.kernel N β‖ ≤ 1 / (2 * |β|) := by
  have heq : GoldbachMajorArc.kernel N β =
      ∑ k ∈ Finset.range (N + 1), OAI.Problem337.RealPhase.phase ((k : ℝ) * β) := by
    unfold GoldbachMajorArc.kernel
    refine Finset.sum_congr rfl fun k _ => phase_eq_realPhase _
  rw [heq]
  have hdist : |β| ≤ OAI.Problem337.RealPhase.integerDistance β := by
    unfold OAI.Problem337.RealPhase.integerDistance
    rcases lt_trichotomy (round β) 0 with hneg | hzero | hpos
    · have hle : (round β : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have h1 : -(1 / 2 : ℝ) ≤ β := (abs_le.mp hβ).1
      have h2 : |β - (round β : ℝ)| = β - (round β : ℝ) := abs_of_nonneg (by linarith)
      linarith
    · rw [hzero, Int.cast_zero, sub_zero]
    · have hge : (1 : ℝ) ≤ (round β : ℝ) := by exact_mod_cast hpos
      have h1 : β ≤ 1 / 2 := (abs_le.mp hβ).2
      have h2 : |β - (round β : ℝ)| = (round β : ℝ) - β := by
        rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      linarith
  have hpos_abs : 0 < |β| := abs_pos.mpr hβ0
  have hdist_ne : OAI.Problem337.RealPhase.integerDistance β ≠ 0 := by linarith
  refine (OAI.Problem337.RealPhase.norm_sum_phase_le_envelope β (N + 1)).trans ?_
  unfold OAI.Problem337.RealPhase.envelope
  rw [ite_eq_right hdist_ne]
  exact (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity) (by linarith))

private lemma integral_inv_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (1 : ℝ) / (4 * x ^ 2)) ≤ 1 / (4 * a) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -(1 / (4 * t))) (1 / (4 * x ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le ha hx.1).ne'
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
    have h2 := h1.const_mul (-(1 / 4 : ℝ))
    convert h2 using 1
    · ext t; ring
    · field_simp
  have hcont : ContinuousOn (fun x : ℝ => (1 : ℝ) / (4 * x ^ 2)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    have hx0 : (4 * x ^ 2 : ℝ) ≠ 0 := by
      have : 0 < x := lt_of_lt_of_le ha hx.1
      positivity
    exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hx0).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hpos : 0 ≤ 1 / (4 * b) := by positivity
  linarith

private lemma kernel_tail_integral_le (N h : ℕ) {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    ‖(∫ β in (-1 / 2 : ℝ)..(1 / 2),
        ((‖GoldbachMajorArc.kernel N β‖ ^ 2 : ℝ) : ℂ) * GoldbachMajorArc.phase (-(h : ℝ) * β)) -
      (∫ β in (-w)..w,
        ((‖GoldbachMajorArc.kernel N β‖ ^ 2 : ℝ) : ℂ) * GoldbachMajorArc.phase (-(h : ℝ) * β))‖ ≤
      1 / (2 * w) := by
  let g : ℝ → ℂ := fun β =>
    ((‖GoldbachMajorArc.kernel N β‖ ^ 2 : ℝ) : ℂ) * GoldbachMajorArc.phase (-(h : ℝ) * β)
  have hcont : Continuous g := by
    dsimp [g]; unfold GoldbachMajorArc.kernel GoldbachMajorArc.phase; fun_prop
  have hsplit : (∫ β in (-1 / 2 : ℝ)..(1 / 2), g β) - (∫ β in (-w)..w, g β) =
      (∫ β in (-1 / 2 : ℝ)..(-w), g β) + (∫ β in w..(1 / 2 : ℝ), g β) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1 / 2) (-w))
      (hcont.intervalIntegrable (μ := volume) (-w) w)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1 / 2) w)
      (hcont.intervalIntegrable (μ := volume) w (1 / 2))
    rw [← h1] at h2
    calc (∫ β in (-1 / 2 : ℝ)..(1 / 2), g β) - (∫ β in (-w)..w, g β)
        = ((∫ β in (-1 / 2 : ℝ)..(-w), g β) + (∫ β in (-w)..w, g β) + (∫ β in w..(1 / 2 : ℝ), g β)) -
            (∫ β in (-w)..w, g β) := by rw [h2]
      _ = _ := by ring
  change ‖(∫ β in (-1 / 2 : ℝ)..(1 / 2), g β) - (∫ β in (-w)..w, g β)‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hnorm_g (β : ℝ) (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) : ‖g β‖ ≤ 1 / (4 * β ^ 2) := by
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      phase_norm_aux, mul_one]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (kernel_norm_le_inv_two_abs N hβ0 hβ) 2
    calc ‖GoldbachMajorArc.kernel N β‖ ^ 2
        ≤ (1 / (2 * |β|)) ^ 2 := h1
      _ = 1 / (4 * β ^ 2) := by rw [div_pow, one_pow, mul_pow, sq_abs]; ring
  have hright : ‖∫ β in w..(1 / 2 : ℝ), g β‖ ≤ 1 / (4 * w) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hw).trans ?_
    have hcont_rhs : ContinuousOn (fun β : ℝ => (1 : ℝ) / (4 * β ^ 2)) (Set.uIcc w (1 / 2)) := by
      rw [Set.uIcc_of_le hw]
      intro β hβ
      have hβ0 : (4 * β ^ 2 : ℝ) ≠ 0 := by have := lt_of_lt_of_le hw0 hβ.1; positivity
      exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hβ0).continuousWithinAt
    refine (intervalIntegral.integral_mono_on hw (hcont.norm.intervalIntegrable _ _)
      hcont_rhs.intervalIntegrable fun β hβ => ?_).trans (integral_inv_sq_le hw0 hw)
    exact hnorm_g β (lt_of_lt_of_le hw0 hβ.1).ne'
      (abs_le.mpr ⟨by linarith [hβ.1], hβ.2⟩)
  have hleft : ‖∫ β in (-1 / 2 : ℝ)..(-w), g β‖ ≤ 1 / (4 * w) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : (-1 / 2 : ℝ) ≤ -w)).trans ?_
    have hcomp : (∫ β in (-1 / 2 : ℝ)..(-w), ‖g β‖) = ∫ u in w..(1 / 2 : ℝ), ‖g (-u)‖ := by
      have h := intervalIntegral.integral_comp_neg (fun β => ‖g β‖) (a := w) (b := 1 / 2)
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring]
      exact h.symm
    rw [hcomp]
    have hcont_rhs : ContinuousOn (fun u : ℝ => (1 : ℝ) / (4 * u ^ 2)) (Set.uIcc w (1 / 2)) := by
      rw [Set.uIcc_of_le hw]
      intro u hu
      have hu0 : (4 * u ^ 2 : ℝ) ≠ 0 := by have := lt_of_lt_of_le hw0 hu.1; positivity
      exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hu0).continuousWithinAt
    have hcont_lhs : Continuous (fun u : ℝ => ‖g (-u)‖) := (hcont.comp continuous_neg).norm
    refine (intervalIntegral.integral_mono_on hw (hcont_lhs.intervalIntegrable _ _)
      hcont_rhs.intervalIntegrable fun u hu => ?_).trans (integral_inv_sq_le hw0 hw)
    have h1 := hnorm_g (-u) (neg_ne_zero.mpr (lt_of_lt_of_le hw0 hu.1).ne')
      (by rw [abs_neg]; exact abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)
    simpa [neg_sq] using h1
  have hadd : (1 : ℝ) / (4 * w) + 1 / (4 * w) = 1 / (2 * w) := by field_simp; ring
  linarith

def smallArcs (D Q₀ N : ℕ) : Set ℝ :=
  {t : ℝ | ∃ d a : ℕ, 1 ≤ d ∧ d ≤ D ∧ a ≤ d ∧ a.Coprime d ∧
    |t - (a : ℝ) / (d : ℝ)| ≤ GoldbachBlockGeometry.width Q₀ N d}

private lemma measurable_smallArcs (D Q₀ N : ℕ) : MeasurableSet (smallArcs D Q₀ N) := by
  unfold smallArcs
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun a => ?_
  by_cases h : 1 ≤ d ∧ d ≤ D ∧ a ≤ d ∧ a.Coprime d
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hm : MeasurableSet {t : ℝ | |t - (a : ℝ) / (d : ℝ)| ≤ GoldbachBlockGeometry.width Q₀ N d} :=
      measurableSet_le (show Continuous (fun t : ℝ => |t - (a : ℝ) / (d : ℝ)|) by fun_prop).measurable
        measurable_const
    convert hm using 1
    ext t
    exact ⟨fun ht => ht.2.2.2.2, fun ht => ⟨h1, h2, h3, h4, ht⟩⟩
  · convert MeasurableSet.empty (α := ℝ) using 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3, h4, _⟩
    exact h ⟨h1, h2, h3, h4⟩

private lemma window_center_unique {Q₀ N q r a b : ℕ} {t : ℝ} (hN : 2 * Q₀ ^ 2 < N)
    (hq : q ∈ Finset.Icc 1 Q₀) (hr : r ∈ Finset.Icc 1 Q₀)
    (ha : a ∈ GoldbachBlockGeometry.numerators q) (hb : b ∈ GoldbachBlockGeometry.numerators r)
    (hta : t ∈ GoldbachBlockGeometry.window Q₀ N q a)
    (htb : t ∈ GoldbachBlockGeometry.window Q₀ N r b) : q = r ∧ a = b := by
  obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨hr1, hrQ⟩ := Finset.mem_Icc.mp hr
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsmall : Q₀ * r + Q₀ * q < N := by
    nlinarith only [hN, Nat.mul_le_mul_left Q₀ hrQ, Nat.mul_le_mul_left Q₀ hqQ]
  have hradii : (Q₀ : ℝ) / ((q : ℝ) * N) + (Q₀ : ℝ) / ((r : ℝ) * N) < 1 / ((q : ℝ) * r) := by
    calc (Q₀ : ℝ) / ((q : ℝ) * N) + (Q₀ : ℝ) / ((r : ℝ) * N)
        = ((Q₀ : ℝ) * r + Q₀ * q) / ((q : ℝ) * r * N) := by field_simp
      _ < (N : ℝ) / ((q : ℝ) * r * N) :=
          (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hsmall)
      _ = 1 / ((q : ℝ) * r) := by field_simp
  have hcross : a * r = b * q := by
    by_contra hne
    have hsep : 1 / ((q : ℝ) * r) ≤ |(a : ℝ) / q - (b : ℝ) / r| := by
      rw [show (a : ℝ) / q - (b : ℝ) / r = ((a : ℝ) * r - b * q) / ((q : ℝ) * r) by field_simp,
        abs_div, abs_of_pos (mul_pos hqr hrr)]
      refine (div_le_div_iff_of_pos_right (mul_pos hqr hrr)).mpr ?_
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hgap : (a : ℝ) * r + 1 ≤ (b : ℝ) * q := by exact_mod_cast Nat.succ_le_of_lt hab
        linarith [neg_le_abs ((a : ℝ) * r - b * q)]
      · have hgap : (b : ℝ) * q + 1 ≤ (a : ℝ) * r := by exact_mod_cast Nat.succ_le_of_lt hba
        linarith [le_abs_self ((a : ℝ) * r - b * q)]
    have ht := abs_sub_le ((a : ℝ) / q) t ((b : ℝ) / r)
    rw [abs_sub_comm ((a : ℝ) / q) t] at ht
    have h1 := (GoldbachBlockGeometry.mem_window (Q := Q₀) N q a t).mp hta
    have h2 := (GoldbachBlockGeometry.mem_window (Q := Q₀) N r b t).mp htb
    change |t - (a : ℝ) / q| ≤ (Q₀ : ℝ) / ((q : ℝ) * N) at h1
    change |t - (b : ℝ) / r| ≤ (Q₀ : ℝ) / ((r : ℝ) * N) at h2
    linarith
  have hc1 := (Finset.mem_filter.mp ha).2
  have hc2 := (Finset.mem_filter.mp hb).2
  have hqr_dvd : q ∣ r := hc1.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left q b)
  have hrq_dvd : r ∣ q := hc2.symm.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hqr_dvd hrq_dvd
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq1 hcross⟩

private lemma smallArcs_indicator_sum {D Q₀ N : ℕ} (hDQ : D ≤ Q₀) (hN : 2 * Q₀ ^ 2 < N)
    (F : ℝ → ℂ) (t : ℝ) :
    (smallArcs D Q₀ N).indicator F t =
      ∑ d ∈ Finset.Icc 1 D, ∑ a ∈ GoldbachBlockGeometry.numerators d,
        (GoldbachBlockGeometry.window Q₀ N d a).indicator F t := by
  by_cases ht : t ∈ smallArcs D Q₀ N
  · rw [Set.indicator_of_mem ht]
    obtain ⟨d, a, hd1, hdD, ha, hcop, habs⟩ := ht
    have hd_mem : d ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨hd1, hdD⟩
    have hd_Q : d ∈ Finset.Icc 1 Q₀ := Finset.mem_Icc.mpr ⟨hd1, hdD.trans hDQ⟩
    have ha_mem : a ∈ GoldbachBlockGeometry.numerators d :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩
    have hw : t ∈ GoldbachBlockGeometry.window Q₀ N d a :=
      (GoldbachBlockGeometry.mem_window (Q := Q₀) N d a t).mpr habs
    symm
    calc ∑ r ∈ Finset.Icc 1 D, ∑ b ∈ GoldbachBlockGeometry.numerators r,
            (GoldbachBlockGeometry.window Q₀ N r b).indicator F t
        = ∑ b ∈ GoldbachBlockGeometry.numerators d,
            (GoldbachBlockGeometry.window Q₀ N d b).indicator F t := by
          refine Finset.sum_eq_single_of_mem d hd_mem fun r hr hrd => Finset.sum_eq_zero fun b hb => ?_
          have hr_Q : r ∈ Finset.Icc 1 Q₀ :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans hDQ⟩
          exact Set.indicator_of_notMem
            (fun ht' => hrd (window_center_unique hN hr_Q hd_Q hb ha_mem ht' hw).1) _
      _ = (GoldbachBlockGeometry.window Q₀ N d a).indicator F t :=
          Finset.sum_eq_single_of_mem a ha_mem fun b hb hba =>
            Set.indicator_of_notMem
              (fun ht' => hba (window_center_unique hN hd_Q hd_Q hb ha_mem ht' hw).2) _
      _ = F t := Set.indicator_of_mem hw _
  · rw [Set.indicator_of_notMem ht]
    symm
    refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun a ha => ?_
    refine Set.indicator_of_notMem (fun hw => ht ?_) _
    exact ⟨d, a, (Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2,
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
      (Finset.mem_filter.mp ha).2, (GoldbachBlockGeometry.mem_window (Q := Q₀) N d a t).mp hw⟩

private lemma smallMajor_error {D Q₀ N : ℕ} (hDQ : D ≤ Q₀) (hN : 2 * Q₀ ^ 2 < N)
    (F K : ℝ → ℂ) (hF : Continuous F) (hK : Continuous K)
    (C : ℕ → ℕ → ℂ) (hC : C 1 0 = C 1 1) :
    ‖(∫ t in (0 : ℝ)..1, (smallArcs D Q₀ N).indicator F t) -
      ∑ d ∈ Finset.Icc 1 D,
        (∑ a ∈ (Finset.range d).filter (fun a => a.Coprime d), C d a) *
          ∫ β in -(GoldbachBlockGeometry.width Q₀ N d)..(GoldbachBlockGeometry.width Q₀ N d), K β‖ ≤
    ∑ d ∈ Finset.Icc 1 D, ∑ a ∈ Finset.range (d + 1),
      ∫ β in -(GoldbachBlockGeometry.width Q₀ N d)..(GoldbachBlockGeometry.width Q₀ N d),
        ‖F (GoldbachBlockGeometry.center d a + β) - C d a * K β‖ := by
  have hInt (d a : ℕ) :
      IntervalIntegrable ((GoldbachBlockGeometry.window Q₀ N d a).indicator F) volume 0 1 :=
    ⟨(hF.intervalIntegrable 0 1).1.indicator measurableSet_Icc,
     (hF.intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  have hsplit : (∫ t in (0 : ℝ)..1, (smallArcs D Q₀ N).indicator F t) =
      ∑ d ∈ Finset.Icc 1 D, ∑ a ∈ GoldbachBlockGeometry.numerators d,
        GoldbachBlockGeometry.actualPiece Q₀ N d a F := by
    simp_rw [smallArcs_indicator_sum hDQ hN F]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [intervalIntegral.integral_finsetSum (fun a _ => hInt d a)]
      exact Finset.sum_congr rfl fun a ha =>
        GoldbachBlockGeometry.indicator_clipped (Q := Q₀) (mem_Icc.mp hd).1
          (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)) F
    · intro d _
      exact ⟨integrable_finsetSum _ fun a _ => (hInt d a).1,
             integrable_finsetSum _ fun a _ => (hInt d a).2⟩
  have hmodel (d : ℕ) (hd : d ∈ Finset.Icc 1 D) :
      ∑ a ∈ GoldbachBlockGeometry.numerators d, GoldbachBlockGeometry.modelPiece Q₀ N d a C K =
      (∑ a ∈ (Finset.range d).filter (fun a => a.Coprime d), C d a) *
        ∫ β in -(GoldbachBlockGeometry.width Q₀ N d)..(GoldbachBlockGeometry.width Q₀ N d), K β := by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rcases eq_or_lt_of_le hd1 with rfl | hd_gt
    · have hone : (Finset.range 1).filter (fun a => a.Coprime 1) = {0} := by decide
      rw [hone, Finset.sum_singleton]
      let w := GoldbachBlockGeometry.width Q₀ N 1
      have hw : 0 ≤ w := GoldbachBlockGeometry.width_nonneg N 1
      have hw1 : w ≤ 1 := by
        simpa [w] using GoldbachBlockGeometry.width_le_unit (Q := Q₀) hN (by decide : 0 < 1)
      have h0 : GoldbachBlockGeometry.leftEnd Q₀ N 1 0 = 0 ∧
          GoldbachBlockGeometry.rightEnd Q₀ N 1 0 = w := by
        change max (0 / (1 : ℝ) - w) 0 - 0 / 1 = 0 ∧ min (0 / 1 + w) 1 - 0 / 1 = w
        simp [hw, hw1]
      have h1 : GoldbachBlockGeometry.leftEnd Q₀ N 1 1 = -w ∧
          GoldbachBlockGeometry.rightEnd Q₀ N 1 1 = 0 := by
        change max (1 / (1 : ℝ) - w) 0 - 1 / 1 = -w ∧ min (1 / 1 + w) 1 - 1 / 1 = 0
        rw [one_div_one, max_eq_left (by linarith), min_eq_right (by linarith)]
        constructor <;> ring
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hK.intervalIntegrable (μ := volume) (-w) 0) (hK.intervalIntegrable 0 w)
      rw [show GoldbachBlockGeometry.numerators 1 = {0, 1} by decide]
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
        Finset.sum_singleton, GoldbachBlockGeometry.modelPiece, h0.1, h0.2, h1.1, h1.2]
      rw [← hC, ← mul_add, add_comm, hadd]
    · have hs : GoldbachBlockGeometry.numerators d = (Finset.range d).filter (fun a => a.Coprime d) := by
        ext a
        simp only [GoldbachBlockGeometry.numerators, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨ha, hc⟩
          refine ⟨?_, hc⟩
          have hne : a ≠ d := by rintro rfl; simp [Nat.Coprime] at hc; omega
          omega
        · rintro ⟨ha, hc⟩; exact ⟨by omega, hc⟩
      rw [← hs, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_pos : 0 < a ∧ a < d := by
        rw [hs] at ha
        obtain ⟨ha1, hc⟩ := Finset.mem_filter.mp ha
        have hne : a ≠ 0 := by rintro rfl; simp [Nat.Coprime] at hc; omega
        exact ⟨by omega, Finset.mem_range.mp ha1⟩
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hw := GoldbachBlockGeometry.width_le_unit (Q := Q₀) hN (by omega : 0 < d)
      have hc1 : 1 / (d : ℝ) ≤ GoldbachBlockGeometry.center d a :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha_pos.1) hd0.le
      have hc2 : GoldbachBlockGeometry.center d a + 1 / (d : ℝ) ≤ 1 := by
        rw [GoldbachBlockGeometry.center, ← add_div, div_le_one hd0]
        exact_mod_cast Nat.succ_le_of_lt ha_pos.2
      have hl : GoldbachBlockGeometry.leftEnd Q₀ N d a = -(GoldbachBlockGeometry.width Q₀ N d) := by
        unfold GoldbachBlockGeometry.leftEnd
        rw [max_eq_left (by linarith)]
        ring
      have hr : GoldbachBlockGeometry.rightEnd Q₀ N d a = GoldbachBlockGeometry.width Q₀ N d := by
        unfold GoldbachBlockGeometry.rightEnd
        rw [min_eq_left (by linarith)]
        ring
      simp only [GoldbachBlockGeometry.modelPiece, hl, hr]
  rw [hsplit, ← Finset.sum_congr rfl hmodel, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a ha => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
      intervalIntegral.integral_nonneg
        (by linarith [GoldbachBlockGeometry.width_nonneg (Q := Q₀) N d])
        fun _ _ => norm_nonneg _)))
  have hi : Continuous (fun β => F (GoldbachBlockGeometry.center d a + β)) :=
    hF.comp (continuous_const.add continuous_id)
  have hm : Continuous (fun β => C d a * K β) := continuous_const.mul hK
  have ⟨hl, ho, hr⟩ := GoldbachBlockGeometry.clipped_order (Q := Q₀) (n := N)
    (Finset.mem_Icc.mp hd).1
    (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1))
  rw [GoldbachBlockGeometry.actualPiece, GoldbachBlockGeometry.modelPiece,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hm.intervalIntegrable _ _)]
  exact (intervalIntegral.norm_integral_le_integral_norm ho).trans
    (intervalIntegral.integral_mono_interval hl ho hr (Eventually.of_forall fun _ => norm_nonneg _)
      ((hi.sub hm).norm.intervalIntegrable _ _))

private lemma minor_bessel_sq (N : ℕ) (A : Set ℝ) (hA : MeasurableSet A) (U : ℝ) (hU : 0 ≤ U)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ A → ‖GoldbachMajorArc.primeSum N t‖ ≤ U) :
    (∑ h ∈ Finset.Icc 1 N,
      ‖∫ t in (0 : ℝ)..1,
        Aᶜ.indicator (fun t => ((‖GoldbachMajorArc.primeSum N t‖ ^ 2 : ℝ) : ℂ) *
          GoldbachMajorArc.phase (-(h : ℝ) * t)) t‖ ^ 2) ≤
    U ^ 2 * ∑ k ∈ Finset.range (N + 1), (GoldbachMajorArc.primeWeight k) ^ 2 := by
  let S := GoldbachMajorArc.primeSum N
  let f : ℝ → ℂ := Aᶜ.indicator (fun t => ((‖S t‖ ^ 2 : ℝ) : ℂ))
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hSc : Continuous S := by unfold S GoldbachMajorArc.primeSum GoldbachMajorArc.phase; fun_prop
  have hc : Continuous (fun t => ((‖S t‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hSc.norm.pow 2)
  have hmem : MemLp f 2 μ := by
    apply MemLp.indicator hA.compl.nullMeasurableSet
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    exact ((hc.norm.pow 2).intervalIntegrable (μ := volume) 0 1).1
  have hcoeff (h : ℕ) : fourierCoeffOn zero_lt_one f (h : ℤ) =
      ∫ t in (0 : ℝ)..1,
        Aᶜ.indicator (fun t => ((‖S t‖ ^ 2 : ℝ) : ℂ) * GoldbachMajorArc.phase (-(h : ℝ) * t)) t := by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases ht : t ∈ Aᶜ
    · simp only [f, Set.indicator_of_mem ht, smul_eq_mul, fourier_coe_apply]
      rw [mul_comm]
      congr 2
      push_cast
      ring
    · simp [f, ht]
  let s : Finset ℤ := (Finset.Icc 1 N).map ⟨Int.ofNat, fun _ _ h => Int.ofNat_inj.mp h⟩
  have hParse := hasSum_sq_fourierCoeffOn zero_lt_one hmem
  have hbound := sum_le_hasSum s (fun i _ => sq_nonneg ‖fourierCoeffOn zero_lt_one f i‖) hParse
  have hpoint (t : ℝ) : ‖f t‖ ^ 2 = Aᶜ.indicator (fun t => ‖S t‖ ^ 4) t := by
    by_cases ht : t ∈ Aᶜ
    · simp only [f, Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖S t‖)]
      ring
    · simp [f, ht]
  simp only [s, Finset.sum_map, sub_zero, inv_one, one_smul, hpoint] at hbound
  change (∑ h ∈ Finset.Icc 1 N, ‖fourierCoeffOn zero_lt_one f (h : ℤ)‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..1, Aᶜ.indicator (fun t => ‖S t‖ ^ 4) t at hbound
  simp_rw [hcoeff] at hbound
  have hfour : IntervalIntegrable (Aᶜ.indicator (fun t => ‖S t‖ ^ 4)) volume 0 1 :=
    ⟨((hSc.norm.pow 4).intervalIntegrable _ _).1.indicator hA.compl,
     ((hSc.norm.pow 4).intervalIntegrable _ _).2.indicator hA.compl⟩
  have hparseval : (∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2) =
      ∑ k ∈ Finset.range (N + 1), (GoldbachMajorArc.primeWeight k) ^ 2 := by
    have hpt (t : ℝ) : ((‖S t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
          ((GoldbachMajorArc.primeWeight m * GoldbachMajorArc.primeWeight n : ℝ) : ℂ) *
            GoldbachMajorArc.phase ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
      have hnorm : ((‖S t‖ ^ 2 : ℝ) : ℂ) = conj (S t) * S t := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rw [hnorm]
      unfold S GoldbachMajorArc.primeSum
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      simp only [map_mul, Complex.conj_ofReal, phase_conj_aux, Complex.ofReal_mul]
      have hph : GoldbachMajorArc.phase (-((m : ℝ) * t)) * GoldbachMajorArc.phase ((n : ℝ) * t) =
          GoldbachMajorArc.phase ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
        rw [← phase_add_aux]; congr 1; push_cast; ring
      calc ((GoldbachMajorArc.primeWeight m : ℂ) * GoldbachMajorArc.phase (-((m : ℝ) * t))) *
            ((GoldbachMajorArc.primeWeight n : ℂ) * GoldbachMajorArc.phase ((n : ℝ) * t))
          = ((GoldbachMajorArc.primeWeight m : ℂ) * (GoldbachMajorArc.primeWeight n : ℂ)) *
            (GoldbachMajorArc.phase (-((m : ℝ) * t)) * GoldbachMajorArc.phase ((n : ℝ) * t)) := by ring
        _ = _ := by rw [hph]
    have hcmn (m n : ℕ) : Continuous (fun t : ℝ =>
        ((GoldbachMajorArc.primeWeight m * GoldbachMajorArc.primeWeight n : ℝ) : ℂ) *
          GoldbachMajorArc.phase ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) := by
      unfold GoldbachMajorArc.phase; fun_prop
    have hre : (∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2) =
        (∫ t in (0 : ℝ)..1, ((‖S t‖ ^ 2 : ℝ) : ℂ)).re := by
      rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
        intervalIntegral.intervalIntegral_eq_integral_uIoc,
        Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simp only [show (0 : ℝ) ≤ 1 by norm_num, ite_true, one_smul]
      have h := integral_re (hc.intervalIntegrable (μ := volume) 0 1).1
      simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h
    rw [hre]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum (fun m _ =>
      (continuous_finsetSum (Finset.range (N + 1)) (fun n _ => hcmn m n)).intervalIntegrable 0 1)]
    have hstep (m : ℕ) (hm : m ∈ Finset.range (N + 1)) :
        (∫ t in (0 : ℝ)..1, ∑ n ∈ Finset.range (N + 1),
          ((GoldbachMajorArc.primeWeight m * GoldbachMajorArc.primeWeight n : ℝ) : ℂ) *
            GoldbachMajorArc.phase ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) =
        (((GoldbachMajorArc.primeWeight m) ^ 2 : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_finsetSum (fun n _ => (hcmn m n).intervalIntegrable 0 1)]
      have h1 : ∀ n ∈ Finset.range (N + 1),
          (∫ t in (0 : ℝ)..1,
            ((GoldbachMajorArc.primeWeight m * GoldbachMajorArc.primeWeight n : ℝ) : ℂ) *
              GoldbachMajorArc.phase ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) =
          ((GoldbachMajorArc.primeWeight m * GoldbachMajorArc.primeWeight n : ℝ) : ℂ) *
            (if ((n : ℤ) - (m : ℤ)) = 0 then 1 else 0) := fun n _ => by
        rw [intervalIntegral.integral_const_mul, fourier_mode_unit]
      rw [Finset.sum_congr rfl h1, Finset.sum_eq_single m]
      · simp [sq]
      · intro n _ hne
        have hne' : ((n : ℤ) - (m : ℤ)) ≠ 0 := by omega
        simp [hne']
      · intro hnot; exact (hnot hm).elim
    rw [Finset.sum_congr rfl hstep, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => Complex.ofReal_re _
  refine hbound.trans ?_
  calc (∫ t in (0 : ℝ)..1, Aᶜ.indicator (fun t => ‖S t‖ ^ 4) t)
      ≤ ∫ t in (0 : ℝ)..1, U ^ 2 * ‖S t‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one hfour
          ((continuous_const.mul (hSc.norm.pow 2)).intervalIntegrable 0 1) fun t ht => ?_
        by_cases h : t ∈ Aᶜ
        · rw [Set.indicator_of_mem h]
          calc ‖S t‖ ^ 4 = ‖S t‖ ^ 2 * ‖S t‖ ^ 2 := by ring
            _ ≤ U ^ 2 * ‖S t‖ ^ 2 := by gcongr; exact hsup t ht h
        · rw [Set.indicator_of_notMem h]
          exact mul_nonneg (sq_nonneg U) (sq_nonneg _)
    _ = U ^ 2 * ∑ k ∈ Finset.range (N + 1), (GoldbachMajorArc.primeWeight k) ^ 2 := by
        rw [intervalIntegral.integral_const_mul, hparseval]

private lemma sum_primeWeight_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), (GoldbachMajorArc.primeWeight k) ^ 2 ≤
      2 * (N : ℝ) * Real.log (N : ℝ) := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hw_nonneg (k : ℕ) : 0 ≤ GoldbachMajorArc.primeWeight k := by
    unfold GoldbachMajorArc.primeWeight
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have hw_le (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
      GoldbachMajorArc.primeWeight k ≤ Real.log (N : ℝ) := by
    unfold GoldbachMajorArc.primeWeight
    split_ifs with hp
    · exact Real.log_le_log (by exact_mod_cast hp.pos)
        (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    · exact hlogN
  have hsum_theta : ∑ k ∈ Finset.range (N + 1), GoldbachMajorArc.primeWeight k =
      Chebyshev.theta (N : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, Finset.sum_filter]
    rfl
  calc ∑ k ∈ Finset.range (N + 1), (GoldbachMajorArc.primeWeight k) ^ 2
      ≤ ∑ k ∈ Finset.range (N + 1), Real.log (N : ℝ) * GoldbachMajorArc.primeWeight k := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hw_le k hk) (hw_nonneg k)
    _ = Real.log (N : ℝ) * Chebyshev.theta (N : ℝ) := by
        rw [← Finset.mul_sum, hsum_theta]
    _ ≤ Real.log (N : ℝ) * (2 * (N : ℝ)) := by
        have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
          linarith [Real.log_two_lt_d9]
        have hth : Chebyshev.theta (N : ℝ) ≤ 2 * (N : ℝ) :=
          (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)).trans
            (mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg N))
        exact mul_le_mul_of_nonneg_left hth hlogN
    _ = 2 * (N : ℝ) * Real.log (N : ℝ) := by ring

private lemma log_le_nat_log_two {N : ℕ} (hN : 64 ≤ N) :
    Real.log (N : ℝ) ≤ (Nat.log 2 (N + 2) : ℝ) := by
  have hlt : N < 2 ^ (Nat.log 2 (N + 2) + 1) :=
    lt_trans (by omega : N < N + 2) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + 2))
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : Real.log (N : ℝ) ≤ ((Nat.log 2 (N + 2) : ℝ) + 1) * Real.log 2 := by
    have h1 := Real.log_le_log hN0 (by exact_mod_cast hlt.le : (N : ℝ) ≤ ((2 ^ (Nat.log 2 (N + 2) + 1) : ℕ) : ℝ))
    rw [Nat.cast_pow, Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlogN : 4 ≤ Real.log (N : ℝ) := by
    have h64 : (2 : ℝ) ^ 6 ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 6) h64
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith [Real.log_two_gt_d9]
  have hnn : 0 ≤ (Nat.log 2 (N + 2) : ℝ) + 1 := by positivity
  nlinarith

private lemma smallMajor_pointwise_bound {D Q₀ N h : ℕ} {env : ℝ}
    (hDQ : D ≤ Q₀) (hN : 2 * Q₀ ^ 2 < N) (hD1 : 1 ≤ D) (hh1 : 1 ≤ h) (hhN : h ≤ N)
    (henv : 0 ≤ env)
    (hPreN : ∀ q a : ℕ, 0 < q → q ≤ Q₀ →
      GoldbachMajorArc.prefixError N ((a : ℝ) / q) (GoldbachMajorArc.unitMean q a) ≤ (q : ℝ) * env) :
    ‖(∫ t in (0 : ℝ)..1, (smallArcs D Q₀ N).indicator
        (fun t => ((‖GoldbachMajorArc.primeSum N t‖ ^ 2 : ℝ) : ℂ) *
          GoldbachMajorArc.phase (-(h : ℝ) * t)) t) -
      (((N + 1 - h : ℕ) : ℝ) * truncSing D h : ℂ)‖ ≤
    128 * (Q₀ : ℝ) ^ 4 * env + 2 * (N : ℝ) * (D : ℝ) * Real.sqrt (D : ℝ) / (Q₀ : ℝ) := by
  have hQ₀1 : 1 ≤ Q₀ := hD1.trans hDQ
  have hNpos : 0 < N := by nlinarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hQ₀0 : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀1
  let S := GoldbachMajorArc.primeSum N
  let F : ℝ → ℂ := fun t => ((‖S t‖ ^ 2 : ℝ) : ℂ) * GoldbachMajorArc.phase (-(h : ℝ) * t)
  let K : ℝ → ℂ := fun β =>
    ((‖GoldbachMajorArc.kernel N β‖ ^ 2 : ℝ) : ℂ) * GoldbachMajorArc.phase (-(h : ℝ) * β)
  let C : ℕ → ℕ → ℂ := fun d a =>
    (GoldbachMajorArc.unitMean d a) ^ 2 * GoldbachMajorArc.phase (-(h : ℝ) * GoldbachBlockGeometry.center d a)
  have hF : Continuous F := by
    dsimp [F, S]; unfold GoldbachMajorArc.primeSum GoldbachMajorArc.phase; fun_prop
  have hK : Continuous K := by
    dsimp [K]; unfold GoldbachMajorArc.kernel GoldbachMajorArc.phase; fun_prop
  have hC : C 1 0 = C 1 1 := by
    have hu (a : ℕ) : GoldbachMajorArc.unitMean 1 a = 1 := by
      rw [GoldbachMajorArc.unitMean_eq_ram (by simp), GoldbachMajorArc.ram_one]; simp
    have hz : GoldbachMajorArc.phase 0 = 1 := by simp [GoldbachMajorArc.phase]
    have hint : GoldbachMajorArc.phase (-(h : ℝ)) = 1 := by
      unfold GoldbachMajorArc.phase
      convert Complex.exp_int_mul_two_pi_mul_I (-(h : ℤ)) using 2
      push_cast; ring
    simp [C, hu, GoldbachBlockGeometry.center, hz, hint]
  have hmaj := smallMajor_error hDQ hN F K hF hK C hC
  have hcoef (d : ℕ) :
      (∑ a ∈ (Finset.range d).filter (fun a => a.Coprime d), C d a) =
        GoldbachMajorArc.coefficient d h := by
    simpa [C, GoldbachBlockGeometry.center] using GoldbachMajorArc.sum_centers_eq_coefficient d h
  simp_rw [hcoef] at hmaj
  -- Bound the RHS of hmaj by 128 * Q₀^4 * env
  have hS_le (t : ℝ) : ‖S t‖ ≤ 2 * (N : ℝ) := by
    have hsum : ∑ j ∈ Finset.range (N + 1), GoldbachMajorArc.primeWeight j = Chebyshev.theta (N : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, Finset.sum_filter]; rfl
    have hpw (j : ℕ) : 0 ≤ GoldbachMajorArc.primeWeight j := by
      unfold GoldbachMajorArc.primeWeight
      split_ifs with hp
      · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
      · exact le_rfl
    calc ‖S t‖ ≤ ∑ j ∈ Finset.range (N + 1), GoldbachMajorArc.primeWeight j := by
          unfold S GoldbachMajorArc.primeSum
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, phase_norm_aux, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpw j)]
      _ ≤ 2 * (N : ℝ) := by
          rw [hsum]
          have h4 : Real.log (4 : ℝ) ≤ 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
          exact (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)).trans
            (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg N))
  have hK_le (β : ℝ) : ‖GoldbachMajorArc.kernel N β‖ ≤ (N : ℝ) + 1 := by
    unfold GoldbachMajorArc.kernel
    refine (norm_sum_le _ _).trans ?_
    simp [phase_norm_aux]
  have hpt (d a : ℕ) (hd1 : 1 ≤ d) (hdQ : d ≤ Q₀) (β : ℝ)
      (hβ : |β| ≤ GoldbachBlockGeometry.width Q₀ N d) :
      ‖F (GoldbachBlockGeometry.center d a + β) - C d a * K β‖ ≤ 32 * (N : ℝ) * (Q₀ : ℝ) * env := by
    let r := GoldbachBlockGeometry.center d a
    let A := GoldbachMajorArc.unitMean d a
    have hrew : F (r + β) - C d a * K β =
        ((((‖S (r + β)‖ ^ 2 - ‖A * GoldbachMajorArc.kernel N β‖ ^ 2) : ℝ) : ℂ)) *
          GoldbachMajorArc.phase (-(h : ℝ) * (r + β)) := by
      dsimp [F, C, K, r, A]
      have hph : GoldbachMajorArc.phase (-(h : ℝ) * (GoldbachBlockGeometry.center d a + β)) =
          GoldbachMajorArc.phase (-(h : ℝ) * GoldbachBlockGeometry.center d a) *
          GoldbachMajorArc.phase (-(h : ℝ) * β) := by
        rw [← phase_add_aux]; congr 1; ring
      rw [hph, norm_mul, mul_pow, Complex.ofReal_sub, Complex.ofReal_mul,
        unitMean_norm_sq_eq_sq d a hd1]
      ring
    rw [hrew, norm_mul, phase_norm_aux, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hsq : |‖S (r + β)‖ ^ 2 - ‖A * GoldbachMajorArc.kernel N β‖ ^ 2| =
        |‖S (r + β)‖ - ‖A * GoldbachMajorArc.kernel N β‖| *
        (‖S (r + β)‖ + ‖A * GoldbachMajorArc.kernel N β‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    rw [hsq]
    have hdiff : |‖S (r + β)‖ - ‖A * GoldbachMajorArc.kernel N β‖| ≤ 8 * (Q₀ : ℝ) * env := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have happrox := GoldbachMajorArc.Polylog.rational_arc_error (Q := Q₀) (n := N) (q := d) (a := a)
        hNpos hd1 hβ
      refine happrox.trans ?_
      have h1 := mul_le_mul_of_nonneg_right (hPreN d a hd1 hdQ)
        (show 0 ≤ 1 + 2 * Real.pi * ((Q₀ : ℝ) / (d : ℝ)) by positivity)
      refine h1.trans ?_
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have heq : ((d : ℝ) * env) * (1 + 2 * Real.pi * ((Q₀ : ℝ) / (d : ℝ))) =
          ((d : ℝ) + 2 * Real.pi * (Q₀ : ℝ)) * env := by field_simp
      rw [heq]
      have hdQ' : (d : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hdQ
      have hpi : Real.pi < 3.5 := by linarith [Real.pi_lt_d2]
      have h8 : (d : ℝ) + 2 * Real.pi * (Q₀ : ℝ) ≤ 8 * (Q₀ : ℝ) := by nlinarith only [hdQ', hpi, hQ₀0]
      exact (mul_le_mul_of_nonneg_right h8 henv).trans_eq (by ring)
    have hsum_norm : ‖S (r + β)‖ + ‖A * GoldbachMajorArc.kernel N β‖ ≤ 4 * (N : ℝ) := by
      have hA1 : ‖A‖ ≤ 1 := unitMean_norm_le_one d a hd1
      have hAK : ‖A * GoldbachMajorArc.kernel N β‖ ≤ (N : ℝ) + 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hA1).trans (hK_le β)
      have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      linarith [hS_le (r + β)]
    calc |‖S (r + β)‖ - ‖A * GoldbachMajorArc.kernel N β‖| *
          (‖S (r + β)‖ + ‖A * GoldbachMajorArc.kernel N β‖)
        ≤ (8 * (Q₀ : ℝ) * env) * (4 * (N : ℝ)) :=
          mul_le_mul hdiff hsum_norm (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = 32 * (N : ℝ) * (Q₀ : ℝ) * env := by ring
  have hSW_err :
      (∑ d ∈ Finset.Icc 1 D, ∑ a ∈ Finset.range (d + 1),
        ∫ β in -(GoldbachBlockGeometry.width Q₀ N d)..(GoldbachBlockGeometry.width Q₀ N d),
          ‖F (GoldbachBlockGeometry.center d a + β) - C d a * K β‖) ≤
      128 * (Q₀ : ℝ) ^ 4 * env := by
    have heach (d : ℕ) (hd : d ∈ Finset.Icc 1 D) (a : ℕ) :
        (∫ β in -(GoldbachBlockGeometry.width Q₀ N d)..(GoldbachBlockGeometry.width Q₀ N d),
          ‖F (GoldbachBlockGeometry.center d a + β) - C d a * K β‖) ≤
        64 * (Q₀ : ℝ) ^ 2 * env := by
      let w := GoldbachBlockGeometry.width Q₀ N d
      have hw0 : 0 ≤ w := GoldbachBlockGeometry.width_nonneg N d
      have hw_le : w ≤ (Q₀ : ℝ) / (N : ℝ) := by
        unfold w GoldbachBlockGeometry.width
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg Q₀) hN0
        have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        nlinarith
      have hcont_i : Continuous (fun β => ‖F (GoldbachBlockGeometry.center d a + β) - C d a * K β‖) :=
        ((hF.comp (continuous_const.add continuous_id)).sub (continuous_const.mul hK)).norm
      calc (∫ β in -w..w, ‖F (GoldbachBlockGeometry.center d a + β) - C d a * K β‖)
          ≤ ∫ _β in -w..w, 32 * (N : ℝ) * (Q₀ : ℝ) * env :=
            intervalIntegral.integral_mono_on (by linarith) (hcont_i.intervalIntegrable _ _)
              intervalIntegrable_const fun β hβ =>
                hpt d a (Finset.mem_Icc.mp hd).1 ((Finset.mem_Icc.mp hd).2.trans hDQ) β (abs_le.mpr hβ)
        _ = 2 * w * (32 * (N : ℝ) * (Q₀ : ℝ) * env) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ 2 * ((Q₀ : ℝ) / (N : ℝ)) * (32 * (N : ℝ) * (Q₀ : ℝ) * env) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 64 * (Q₀ : ℝ) ^ 2 * env := by field_simp; ring
    calc ∑ d ∈ Finset.Icc 1 D, ∑ a ∈ Finset.range (d + 1),
            ∫ β in -(GoldbachBlockGeometry.width Q₀ N d)..(GoldbachBlockGeometry.width Q₀ N d),
              ‖F (GoldbachBlockGeometry.center d a + β) - C d a * K β‖
        ≤ ∑ d ∈ Finset.Icc 1 D, ((d + 1 : ℕ) : ℝ) * (64 * (Q₀ : ℝ) ^ 2 * env) := by
          refine Finset.sum_le_sum fun d hd => ?_
          calc ∑ a ∈ Finset.range (d + 1), _ ≤ ∑ _a ∈ Finset.range (d + 1), (64 * (Q₀ : ℝ) ^ 2 * env) :=
                Finset.sum_le_sum fun a _ => heach d hd a
            _ = ((d + 1 : ℕ) : ℝ) * (64 * (Q₀ : ℝ) ^ 2 * env) := by simp
      _ ≤ ∑ _d ∈ Finset.Icc 1 D, (2 * (Q₀ : ℝ)) * (64 * (Q₀ : ℝ) ^ 2 * env) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdQ : d ≤ Q₀ := (Finset.mem_Icc.mp hd).2.trans hDQ
          have h1 : ((d + 1 : ℕ) : ℝ) ≤ 2 * (Q₀ : ℝ) := by exact_mod_cast (show d + 1 ≤ 2 * Q₀ by omega)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (D : ℝ) * ((2 * (Q₀ : ℝ)) * (64 * (Q₀ : ℝ) ^ 2 * env)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (Q₀ : ℝ) * ((2 * (Q₀ : ℝ)) * (64 * (Q₀ : ℝ) ^ 2 * env)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hDQ) (by positivity)
      _ = 128 * (Q₀ : ℝ) ^ 4 * env := by ring
  -- Tail error from replacing ∫_{-w_d}^{w_d} K by ∫_{-1/2}^{1/2} K = N + 1 - h
  have htrunc_cast : (((N + 1 - h : ℕ) : ℝ) * truncSing D h : ℂ) =
      ∑ d ∈ Finset.Icc 1 D, GoldbachMajorArc.coefficient d h * ((N + 1 - h : ℕ) : ℂ) := by
    have hcoeff_real : (truncSing D h : ℂ) = ∑ d ∈ Finset.Icc 1 D, GoldbachMajorArc.coefficient d h := by
      unfold truncSing
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      exact Complex.ext rfl (by simp [GoldbachMajorArc.coefficient_im_zero h (Finset.mem_Icc.mp hd).1])
    rw [hcoeff_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by push_cast; ring
  have hTail :
      ‖(∑ d ∈ Finset.Icc 1 D, GoldbachMajorArc.coefficient d h *
          ∫ β in -(GoldbachBlockGeometry.width Q₀ N d)..(GoldbachBlockGeometry.width Q₀ N d), K β) -
        (((N + 1 - h : ℕ) : ℝ) * truncSing D h : ℂ)‖ ≤
      2 * (N : ℝ) * (D : ℝ) * Real.sqrt (D : ℝ) / (Q₀ : ℝ) := by
    rw [htrunc_cast, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 D,
          ‖GoldbachMajorArc.coefficient d h *
              (∫ β in -(GoldbachBlockGeometry.width Q₀ N d)..(GoldbachBlockGeometry.width Q₀ N d), K β) -
            GoldbachMajorArc.coefficient d h * ((N + 1 - h : ℕ) : ℂ)‖
        ≤ ∑ d ∈ Finset.Icc 1 D,
            ‖GoldbachMajorArc.coefficient d h‖ * ((D : ℝ) * (N : ℝ) / (2 * (Q₀ : ℝ))) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
          rw [← mul_sub, norm_mul, norm_sub_rev, ← kernel_full_integral N h hh1 hhN]
          have hw0 : 0 < GoldbachBlockGeometry.width Q₀ N d := by
            unfold GoldbachBlockGeometry.width
            have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
            positivity
          have hw_half : GoldbachBlockGeometry.width Q₀ N d ≤ 1 / 2 := by
            unfold GoldbachBlockGeometry.width
            have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
            rw [div_le_iff₀ (mul_pos hd0 hN0)]
            have h2QN : 2 * Q₀ ≤ N := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) Q₀]
            have h1 : (Q₀ : ℝ) ≤ (1 / 2) * (N : ℝ) := by
              have : 2 * (Q₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2QN
              linarith
            have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
            nlinarith
          have htail_d := kernel_tail_integral_le N h hw0 hw_half
          have hinv_eq : 1 / (2 * GoldbachBlockGeometry.width Q₀ N d) =
              (d : ℝ) * (N : ℝ) / (2 * (Q₀ : ℝ)) := by
            unfold GoldbachBlockGeometry.width
            have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
            field_simp
          rw [hinv_eq] at htail_d
          have hd_le : (d : ℝ) * (N : ℝ) / (2 * (Q₀ : ℝ)) ≤ (D : ℝ) * (N : ℝ) / (2 * (Q₀ : ℝ)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdD) hN0.le
          exact mul_le_mul_of_nonneg_left (htail_d.trans hd_le) (norm_nonneg _)
      _ = ((D : ℝ) * (N : ℝ) / (2 * (Q₀ : ℝ))) * ∑ d ∈ Finset.Icc 1 D, ‖GoldbachMajorArc.coefficient d h‖ := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ ((D : ℝ) * (N : ℝ) / (2 * (Q₀ : ℝ))) * (4 * Real.sqrt (D : ℝ)) :=
          mul_le_mul_of_nonneg_left (GoldbachMajorArc.sum_norm_coefficient_le_sqrt D h) (by positivity)
      _ = 2 * (N : ℝ) * (D : ℝ) * Real.sqrt (D : ℝ) / (Q₀ : ℝ) := by ring
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (∫ t in (0 : ℝ)..1, (smallArcs D Q₀ N).indicator F t)
    (∑ d ∈ Finset.Icc 1 D, GoldbachMajorArc.coefficient d h *
      ∫ β in -(GoldbachBlockGeometry.width Q₀ N d)..(GoldbachBlockGeometry.width Q₀ N d), K β)
    (((N + 1 - h : ℕ) : ℝ) * truncSing D h : ℂ)
  linarith [hmaj.trans hSW_err]

theorem lavrik_twinPrime_L2 (A₁ : ℕ) (hA₁ : 2 ≤ A₁) :
    let B₁ := 2 * A₁ + 12
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 100 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        let D := GoldbachMajorArc.Polylog.cutoff B₁ N
        (∑ h ∈ Finset.Icc 1 N,
          (twinCorr N h - ((N + 1 - h : ℕ) : ℝ) * truncSing D h) ^ 2) ≤
          C * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 10) := by
  intro B₁
  let Amin : ℕ := 2 * A₁ + 10
  let B : ℕ := 2 * Amin + 16
  let K : ℕ := 4 * B + A₁ + 10
  have hB_pos : 0 < B := by dsimp [B]; omega
  have hB1_le_B : B₁ ≤ B := by dsimp [B₁, B, Amin]; omega
  obtain ⟨N_min, hMinor⟩ := GoldbachEstermann.uniformMinorSum (Amin : ℝ) (by positivity)
  have hceil : ⌈(Amin : ℝ)⌉₊ = Amin := Nat.ceil_natCast Amin
  obtain ⟨M, hM, hPref⟩ := GoldbachMajorArc.Polylog.uniform_prefix_error B K hB_pos
  have hEnv := GoldbachMajorArc.Polylog.envelope_saving B K M
  have hQpow_o : Tendsto (fun N : ℕ => (4 * Real.log (N : ℝ)) ^ (2 * B) / (N : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop ((2 * B : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h2 := (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((4 : ℝ) ^ (2 * B))
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    simp only [Function.comp_def, Real.rpow_natCast, Real.rpow_one, mul_pow]
    ring
  have hLog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hEv : ∀ᶠ N : ℕ in atTop,
      100 ≤ N ∧ N_min ≤ N ∧
      (∀ q a : ℕ, 0 < q → q ≤ GoldbachMajorArc.Polylog.cutoff B N →
        GoldbachMajorArc.prefixError N ((a : ℝ) / q) (GoldbachMajorArc.unitMean q a) ≤
          (q : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope B K M N) ∧
      (Real.log (N : ℝ)) ^ K * GoldbachMajorArc.Polylog.errorEnvelope B K M N / (N : ℝ) ≤
        1 / ((1000 : ℝ) * (4 : ℝ) ^ (4 * B)) ∧
      (4 * Real.log (N : ℝ)) ^ (2 * B) / (N : ℝ) ≤ 1 / 4 ∧
      max 4 ((4 : ℝ) ^ (A₁ + 6)) ≤ Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (100 : ℕ), eventually_ge_atTop N_min, hPref,
      hEnv.eventually_le_const (by positivity : (0 : ℝ) < 1 / ((1000 : ℝ) * (4 : ℝ) ^ (4 * B))),
      hQpow_o.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
      hLog_inf.eventually_ge_atTop (max 4 ((4 : ℝ) ^ (A₁ + 6)))] with N h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hEv
  refine ⟨1000, by norm_num, max N₀ 100, le_max_right _ _, ?_⟩
  intro N hN D
  obtain ⟨hN100, hNmin, hPreN, hEnvN, hSepN, hLogMax⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hLog4 : 4 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hLogMax
  have hLogPow : (4 : ℝ) ^ (A₁ + 6) ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hLogMax
  let Q₀ := GoldbachMajorArc.Polylog.cutoff B N
  let L₂ := Nat.log 2 (N + 2)
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLog0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hL₂_ge : Real.log (N : ℝ) ≤ (L₂ : ℝ) := log_le_nat_log_two (by omega)
  have hL₂_pos : 1 ≤ L₂ := by
    have : (1 : ℝ) ≤ (L₂ : ℝ) := by linarith
    exact_mod_cast this
  have hDQ : D ≤ Q₀ := Nat.pow_le_pow_right hL₂_pos hB1_le_B
  have hQ₀_le : (Q₀ : ℝ) ≤ (4 * Real.log (N : ℝ)) ^ B :=
    GoldbachMajorArc.Polylog.cutoff_le_log B (by omega)
  have hQ₀_pos : 1 ≤ Q₀ := one_le_pow₀ hL₂_pos
  have hD_pos : 1 ≤ D := one_le_pow₀ hL₂_pos
  have hSep : 2 * Q₀ ^ 2 < N := by
    have hsq : (Q₀ : ℝ) ^ 2 ≤ (4 * Real.log (N : ℝ)) ^ (2 * B) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg Q₀) hQ₀_le 2
      simpa only [← pow_mul, mul_comm B 2] using this
    have h4 : (4 * Real.log (N : ℝ)) ^ (2 * B) ≤ (N : ℝ) / 4 := by
      have h := (div_le_iff₀ hN0).mp hSepN
      linarith
    have h2 : 2 * (Q₀ : ℝ) ^ 2 < (N : ℝ) := by linarith
    exact_mod_cast h2
  have henv_nn : 0 ≤ GoldbachMajorArc.Polylog.errorEnvelope B K M N := by
    unfold GoldbachMajorArc.Polylog.errorEnvelope; positivity
  have henv_le : GoldbachMajorArc.Polylog.errorEnvelope B K M N ≤
      (N : ℝ) / (1000 * (4 : ℝ) ^ (4 * B) * (Real.log (N : ℝ)) ^ K) := by
    have h1 := (div_le_iff₀ hN0).mp hEnvN
    rw [le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1000 * (4 : ℝ) ^ (4 * B) by positivity)
    have hr : 1 / (1000 * (4 : ℝ) ^ (4 * B)) * (N : ℝ) * (1000 * (4 : ℝ) ^ (4 * B)) = (N : ℝ) := by
      field_simp
    calc GoldbachMajorArc.Polylog.errorEnvelope B K M N *
          (1000 * (4 : ℝ) ^ (4 * B) * (Real.log (N : ℝ)) ^ K)
        = (Real.log (N : ℝ)) ^ K * GoldbachMajorArc.Polylog.errorEnvelope B K M N *
          (1000 * (4 : ℝ) ^ (4 * B)) := by ring
      _ ≤ 1 / (1000 * (4 : ℝ) ^ (4 * B)) * (N : ℝ) * (1000 * (4 : ℝ) ^ (4 * B)) := h2
      _ = (N : ℝ) := hr
  have hQ₀4_env : (Q₀ : ℝ) ^ 4 * GoldbachMajorArc.Polylog.errorEnvelope B K M N ≤
      (N : ℝ) / (1000 * (Real.log (N : ℝ)) ^ (A₁ + 10)) := by
    have hq4 : (Q₀ : ℝ) ^ 4 ≤ (4 : ℝ) ^ (4 * B) * (Real.log (N : ℝ)) ^ (4 * B) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Q₀) hQ₀_le 4
      simpa only [mul_pow, ← pow_mul, mul_comm B 4] using h1
    calc (Q₀ : ℝ) ^ 4 * GoldbachMajorArc.Polylog.errorEnvelope B K M N
        ≤ ((4 : ℝ) ^ (4 * B) * (Real.log (N : ℝ)) ^ (4 * B)) *
            ((N : ℝ) / (1000 * (4 : ℝ) ^ (4 * B) * (Real.log (N : ℝ)) ^ K)) :=
          mul_le_mul hq4 henv_le henv_nn (by positivity)
      _ = (N : ℝ) / (1000 * (Real.log (N : ℝ)) ^ (A₁ + 10)) := by
          have hK_split : (Real.log (N : ℝ)) ^ K =
              (Real.log (N : ℝ)) ^ (4 * B) * (Real.log (N : ℝ)) ^ (A₁ + 10) := by
            rw [show K = 4 * B + (A₁ + 10) by dsimp [K]; omega, pow_add]
          rw [hK_split]
          have h4ne : (4 : ℝ) ^ (4 * B) ≠ 0 := by positivity
          have hLne : (Real.log (N : ℝ)) ^ (4 * B) ≠ 0 := by positivity
          field_simp
  have hD_sqrt : Real.sqrt (D : ℝ) = (L₂ : ℝ) ^ (A₁ + 6) := by
    have hDeq : (D : ℝ) = ((L₂ : ℝ) ^ (A₁ + 6)) ^ 2 := by
      dsimp [D, GoldbachMajorArc.Polylog.cutoff, L₂, B₁]
      rw [Nat.cast_pow, ← pow_mul]
      congr 1; omega
    rw [hDeq, Real.sqrt_sq (by positivity)]
  -- Step 1: Sup bound on complement of smallArcs D Q₀ N
  let U : ℝ := 2 * (N : ℝ) / Real.sqrt (D : ℝ)
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  have hMinorSup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ smallArcs D Q₀ N →
      ‖GoldbachMajorArc.primeSum N t‖ ≤ U := by
    intro t ht hnot
    by_cases harc : t ∈ GoldbachBlockGeometry.arcs Q₀ N
    · obtain ⟨d, a, hd1, hdQ₀, had, hcop, habs⟩ := harc
      have hDd : D < d := by
        by_contra hle
        exact hnot ⟨d, a, hd1, by omega, had, hcop, habs⟩
      let β : ℝ := t - (a : ℝ) / (d : ℝ)
      have ht_eq : t = (a : ℝ) / (d : ℝ) + β := by dsimp [β]; ring
      have hβ : |β| ≤ (Q₀ : ℝ) / ((d : ℝ) * (N : ℝ)) := habs
      have happrox := GoldbachMajorArc.Polylog.rational_arc_error (Q := Q₀) (n := N) (q := d) (a := a)
        (by omega) hd1 hβ
      have hpref_d := hPreN d a hd1 hdQ₀
      have hdiff_le : ‖GoldbachMajorArc.primeSum N t -
          GoldbachMajorArc.unitMean d a * GoldbachMajorArc.kernel N β‖ ≤
          8 * (Q₀ : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope B K M N := by
        rw [ht_eq]
        refine happrox.trans ?_
        have h1 : GoldbachMajorArc.prefixError N ((a : ℝ) / (d : ℝ)) (GoldbachMajorArc.unitMean d a) *
              (1 + 2 * Real.pi * ((Q₀ : ℝ) / (d : ℝ))) ≤
            ((d : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope B K M N) *
              (1 + 2 * Real.pi * ((Q₀ : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_right hpref_d (by positivity)
        refine h1.trans ?_
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        have hrew : ((d : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope B K M N) *
            (1 + 2 * Real.pi * ((Q₀ : ℝ) / (d : ℝ))) =
            ((d : ℝ) + 2 * Real.pi * (Q₀ : ℝ)) * GoldbachMajorArc.Polylog.errorEnvelope B K M N := by
          field_simp
        rw [hrew]
        have hdQ' : (d : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hdQ₀
        have hpi : Real.pi < 3.5 := by linarith [Real.pi_lt_d2]
        have h8 : (d : ℝ) + 2 * Real.pi * (Q₀ : ℝ) ≤ 8 * (Q₀ : ℝ) := by
          nlinarith only [hdQ', hpi, Nat.cast_nonneg (α := ℝ) Q₀]
        exact (mul_le_mul_of_nonneg_right h8 henv_nn).trans_eq (by ring)
      have hmain_le : ‖GoldbachMajorArc.unitMean d a * GoldbachMajorArc.kernel N β‖ ≤
          Real.sqrt 2 * ((N : ℝ) + 1) / Real.sqrt (D : ℝ) := by
        rw [norm_mul]
        have hu1 : ‖GoldbachMajorArc.unitMean d a‖ ≤ 1 / (d.totient : ℝ) :=
          unitMean_norm_le_inv_totient hd1 hcop
        have hφ_lo : Real.sqrt (d : ℝ) / Real.sqrt 2 ≤ (d.totient : ℝ) :=
          sqrt_div_sqrt_two_le_totient d hd1
        have hu2 : 1 / (d.totient : ℝ) ≤ Real.sqrt 2 / Real.sqrt (D : ℝ) := by
          have hd_sq : Real.sqrt (D : ℝ) ≤ Real.sqrt (d : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hDd.le)
          have hD0 : (0 : ℝ) < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD_pos)
          have hφ0 : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
          rw [div_le_div_iff₀ hφ0 hD0]
          have hmul := mul_le_mul_of_nonneg_right hφ_lo (Real.sqrt_nonneg 2)
          have hr : Real.sqrt (d : ℝ) / Real.sqrt 2 * Real.sqrt 2 = Real.sqrt (d : ℝ) := by
            have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            field_simp
          nlinarith only [hmul, hr, hd_sq]
        have hk_le : ‖GoldbachMajorArc.kernel N β‖ ≤ (N : ℝ) + 1 := by
          unfold GoldbachMajorArc.kernel
          refine (norm_sum_le _ _).trans ?_
          simp [phase_norm_aux]
        calc ‖GoldbachMajorArc.unitMean d a‖ * ‖GoldbachMajorArc.kernel N β‖
            ≤ (Real.sqrt 2 / Real.sqrt (D : ℝ)) * ((N : ℝ) + 1) :=
              mul_le_mul (hu1.trans hu2) hk_le (norm_nonneg _) (by positivity)
          _ = Real.sqrt 2 * ((N : ℝ) + 1) / Real.sqrt (D : ℝ) := by ring
      have htri := norm_le_norm_sub_add (GoldbachMajorArc.primeSum N t)
        (GoldbachMajorArc.unitMean d a * GoldbachMajorArc.kernel N β)
      have hQ1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀_pos
      have hsd_Q : Real.sqrt (D : ℝ) ≤ (Q₀ : ℝ) ^ 3 := by
        have hD_le_Q : (D : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hDQ
        have h1' : Real.sqrt (D : ℝ) ≤ (D : ℝ) := by
          refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg D, ?_⟩
          have hD1' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
          nlinarith only [hD1']
        calc Real.sqrt (D : ℝ) ≤ (Q₀ : ℝ) := h1'.trans hD_le_Q
          _ = (Q₀ : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (Q₀ : ℝ) ^ 3 := pow_le_pow_right₀ hQ1 (by norm_num)
      have hQ4_use : 8 * (Q₀ : ℝ) * Real.sqrt (D : ℝ) *
          GoldbachMajorArc.Polylog.errorEnvelope B K M N ≤ (N : ℝ) / 10 := by
        calc 8 * (Q₀ : ℝ) * Real.sqrt (D : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope B K M N
            ≤ 8 * ((Q₀ : ℝ) ^ 4 * GoldbachMajorArc.Polylog.errorEnvelope B K M N) := by
              have hle : (Q₀ : ℝ) * Real.sqrt (D : ℝ) ≤ (Q₀ : ℝ) ^ 4 := by
                calc (Q₀ : ℝ) * Real.sqrt (D : ℝ) ≤ (Q₀ : ℝ) * (Q₀ : ℝ) ^ 3 :=
                      mul_le_mul_of_nonneg_left hsd_Q (Nat.cast_nonneg Q₀)
                  _ = (Q₀ : ℝ) ^ 4 := by ring
              calc 8 * (Q₀ : ℝ) * Real.sqrt (D : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope B K M N
                  = 8 * ((Q₀ : ℝ) * Real.sqrt (D : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope B K M N) := by ring
                _ ≤ 8 * ((Q₀ : ℝ) ^ 4 * GoldbachMajorArc.Polylog.errorEnvelope B K M N) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle henv_nn) (by norm_num)
          _ ≤ 8 * ((N : ℝ) / (1000 * (Real.log (N : ℝ)) ^ (A₁ + 10))) :=
              mul_le_mul_of_nonneg_left hQ₀4_env (by norm_num)
          _ ≤ (N : ℝ) / 10 := by
              have hlp : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (A₁ + 10) := one_le_pow₀ (by linarith)
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith only [hlp, hN0]
      have hsd0 : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD_pos)
      have hdiff_small : 8 * (Q₀ : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope B K M N ≤
          (N : ℝ) / (10 * Real.sqrt (D : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        calc 8 * (Q₀ : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope B K M N * (10 * Real.sqrt (D : ℝ))
            = 10 * (8 * (Q₀ : ℝ) * Real.sqrt (D : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope B K M N) := by ring
          _ ≤ 10 * ((N : ℝ) / 10) := mul_le_mul_of_nonneg_left hQ4_use (by norm_num)
          _ = (N : ℝ) := by ring
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
        have : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
        have h := Real.sqrt_le_sqrt this
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
      have hN100' : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      have hmain2 : Real.sqrt 2 * ((N : ℝ) + 1) / Real.sqrt (D : ℝ) ≤
          (16 / 10 : ℝ) * (N : ℝ) / Real.sqrt (D : ℝ) := by
        apply div_le_div_of_nonneg_right _ hsd0.le
        nlinarith only [hsq2, hN100', Real.sqrt_nonneg 2]
      have hsum_U : (16 / 10 : ℝ) * (N : ℝ) / Real.sqrt (D : ℝ) +
          (N : ℝ) / (10 * Real.sqrt (D : ℝ)) ≤ U := by
        dsimp [U]
        rw [show (N : ℝ) / (10 * Real.sqrt (D : ℝ)) = (1 / 10 : ℝ) * (N : ℝ) / Real.sqrt (D : ℝ) by ring]
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hsd0.le
        linarith
      linarith
    · -- t ∉ arcs Q₀ N: use uniformMinorSum
      have hnot_poly : t ∉ {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ (Nat.log 2 (N + 2)) ^ (2 * ⌈(Amin : ℝ)⌉₊ + 16) ∧
          a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (((Nat.log 2 (N + 2)) ^ (2 * ⌈(Amin : ℝ)⌉₊ + 16) : ℕ) : ℝ) /
            ((q : ℝ) * (N : ℝ))} := by
        rw [hceil]
        exact harc
      have hm := (hMinor N hNmin t ht hnot_poly).2
      have hps : GoldbachMajorArc.primeSum N t =
          ∑ k ∈ Finset.range (N + 1),
            ((if Nat.Prime k then Real.log (k : ℝ) else 0 : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := rfl
      rw [hps]
      refine hm.trans ?_
      have hL₂_le : (L₂ : ℝ) ≤ 4 * Real.log (N : ℝ) := by
        have h := GoldbachMajorArc.Polylog.cutoff_le_log 1 (by omega : 2 ≤ N)
        simpa [GoldbachMajorArc.Polylog.cutoff, L₂] using h
      have hsd_le : Real.sqrt (D : ℝ) ≤ (Real.log (N : ℝ)) ^ Amin := by
        rw [hD_sqrt]
        have h1 : (L₂ : ℝ) ^ (A₁ + 6) ≤ (4 : ℝ) ^ (A₁ + 6) * (Real.log (N : ℝ)) ^ (A₁ + 6) := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg L₂) hL₂_le (A₁ + 6)
          simpa [mul_pow] using this
        have h2 : (4 : ℝ) ^ (A₁ + 6) * (Real.log (N : ℝ)) ^ (A₁ + 6) ≤
            (Real.log (N : ℝ)) ^ (A₁ + 7) := by
          have hpow : (Real.log (N : ℝ)) ^ (A₁ + 7) =
              Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 6) := by
            rw [show A₁ + 7 = (A₁ + 6) + 1 by omega, pow_succ']
          rw [hpow]
          exact mul_le_mul_of_nonneg_right hLogPow (by positivity)
        have h3 : (Real.log (N : ℝ)) ^ (A₁ + 7) ≤ (Real.log (N : ℝ)) ^ Amin :=
          pow_le_pow_right₀ (by linarith) (by dsimp [Amin]; omega)
        exact h1.trans (h2.trans h3)
      have hsd0 : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD_pos)
      rw [Real.rpow_neg hLog0.le, Real.rpow_natCast, ← div_eq_mul_inv]
      dsimp [U]
      calc (N : ℝ) / (Real.log (N : ℝ)) ^ Amin
          ≤ (N : ℝ) / Real.sqrt (D : ℝ) := div_le_div_of_nonneg_left hN0.le hsd0 hsd_le
        _ ≤ 2 * (N : ℝ) / Real.sqrt (D : ℝ) := by
            apply div_le_div_of_nonneg_right _ hsd0.le; linarith
  -- Step 2: Minor-arc Bessel bound
  have hMinorL2 :
      (∑ h ∈ Finset.Icc 1 N,
        ‖∫ t in (0 : ℝ)..1,
          (smallArcs D Q₀ N)ᶜ.indicator
            (fun t => ((‖GoldbachMajorArc.primeSum N t‖ ^ 2 : ℝ) : ℂ) *
              GoldbachMajorArc.phase (-(h : ℝ) * t)) t‖ ^ 2) ≤
      8 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 11) := by
    have h1 := minor_bessel_sq N (smallArcs D Q₀ N) (measurable_smallArcs D Q₀ N) U hU_nn hMinorSup
    refine h1.trans ?_
    have h2 := sum_primeWeight_sq_le N (by omega)
    have hU2 : U ^ 2 = 4 * (N : ℝ) ^ 2 / (D : ℝ) := by
      dsimp [U]
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
      ring
    have hD_ge : (Real.log (N : ℝ)) ^ (2 * A₁ + 12) ≤ (D : ℝ) := by
      dsimp [D, GoldbachMajorArc.Polylog.cutoff, B₁]
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ hLog0.le hL₂_ge (2 * A₁ + 12)
    have hD0 : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    calc U ^ 2 * ∑ k ∈ Finset.range (N + 1), (GoldbachMajorArc.primeWeight k) ^ 2
        ≤ (4 * (N : ℝ) ^ 2 / (D : ℝ)) * (2 * (N : ℝ) * Real.log (N : ℝ)) := by
          rw [hU2]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 8 * (N : ℝ) ^ 3 * Real.log (N : ℝ) / (D : ℝ) := by ring
      _ ≤ 8 * (N : ℝ) ^ 3 * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * A₁ + 12) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge
      _ = 8 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 11) := by
          rw [show 2 * A₁ + 12 = (2 * A₁ + 11) + 1 by omega, pow_succ]
          field_simp
          ring
  -- Step 3: Pointwise major-arc error bound
  have hTail_ratio : (D : ℝ) * Real.sqrt (D : ℝ) / (Q₀ : ℝ) ≤
      1 / (Real.log (N : ℝ)) ^ (A₁ + 10) := by
    rw [hD_sqrt]
    have hD_cast : (D : ℝ) = (L₂ : ℝ) ^ (2 * A₁ + 12) := by
      dsimp [D, GoldbachMajorArc.Polylog.cutoff, B₁, L₂]; rw [Nat.cast_pow]
    have hQ₀_cast : (Q₀ : ℝ) = (L₂ : ℝ) ^ (4 * A₁ + 36) := by
      dsimp [Q₀, GoldbachMajorArc.Polylog.cutoff, B, Amin, L₂]
      rw [Nat.cast_pow]; congr 1; omega
    have hratio : (L₂ : ℝ) ^ (2 * A₁ + 12) * (L₂ : ℝ) ^ (A₁ + 6) / (L₂ : ℝ) ^ (4 * A₁ + 36) =
        1 / (L₂ : ℝ) ^ (A₁ + 18) := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add]
      congr 1; omega
    rw [hD_cast, hQ₀_cast, hratio]
    apply one_div_le_one_div_of_le (by positivity)
    calc (Real.log (N : ℝ)) ^ (A₁ + 10)
        ≤ (Real.log (N : ℝ)) ^ (A₁ + 18) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ (L₂ : ℝ) ^ (A₁ + 18) := pow_le_pow_left₀ hLog0.le hL₂_ge (A₁ + 18)
  have hMajor_pt (h : ℕ) (hh : h ∈ Finset.Icc 1 N) :
      ‖(∫ t in (0 : ℝ)..1, (smallArcs D Q₀ N).indicator
          (fun t => ((‖GoldbachMajorArc.primeSum N t‖ ^ 2 : ℝ) : ℂ) *
            GoldbachMajorArc.phase (-(h : ℝ) * t)) t) -
        (((N + 1 - h : ℕ) : ℝ) * truncSing D h : ℂ)‖ ≤
      3 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10) := by
    have h1 := smallMajor_pointwise_bound hDQ hSep hD_pos (Finset.mem_Icc.mp hh).1
      (Finset.mem_Icc.mp hh).2 henv_nn hPreN
    refine h1.trans ?_
    have hA : 128 * (Q₀ : ℝ) ^ 4 * GoldbachMajorArc.Polylog.errorEnvelope B K M N ≤
        (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10) := by
      calc 128 * (Q₀ : ℝ) ^ 4 * GoldbachMajorArc.Polylog.errorEnvelope B K M N
          = 128 * ((Q₀ : ℝ) ^ 4 * GoldbachMajorArc.Polylog.errorEnvelope B K M N) := by ring
        _ ≤ 128 * ((N : ℝ) / (1000 * (Real.log (N : ℝ)) ^ (A₁ + 10))) :=
            mul_le_mul_of_nonneg_left hQ₀4_env (by norm_num)
        _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [hN0, pow_pos hLog0 (A₁ + 10)]
    have hB : 2 * (N : ℝ) * (D : ℝ) * Real.sqrt (D : ℝ) / (Q₀ : ℝ) ≤
        2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10) := by
      calc 2 * (N : ℝ) * (D : ℝ) * Real.sqrt (D : ℝ) / (Q₀ : ℝ)
          = 2 * (N : ℝ) * ((D : ℝ) * Real.sqrt (D : ℝ) / (Q₀ : ℝ)) := by ring
        _ ≤ 2 * (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ (A₁ + 10)) :=
            mul_le_mul_of_nonneg_left hTail_ratio (by positivity)
        _ = 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10) := by ring
    have h3 : (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10) +
        2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10) =
        3 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10) := by ring
    linarith only [hA, hB, h3]
  -- Step 4: Combine major and minor L2 sums
  have hterm_sq (h : ℕ) (hh : h ∈ Finset.Icc 1 N) :
      (twinCorr N h - ((N + 1 - h : ℕ) : ℝ) * truncSing D h) ^ 2 ≤
      2 * (3 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10)) ^ 2 +
      2 * ‖∫ t in (0 : ℝ)..1,
        (smallArcs D Q₀ N)ᶜ.indicator
          (fun t => ((‖GoldbachMajorArc.primeSum N t‖ ^ 2 : ℝ) : ℂ) *
            GoldbachMajorArc.phase (-(h : ℝ) * t)) t‖ ^ 2 := by
    let g : ℝ → ℂ := fun t =>
      ((‖GoldbachMajorArc.primeSum N t‖ ^ 2 : ℝ) : ℂ) * GoldbachMajorArc.phase (-(h : ℝ) * t)
    have hcont_g : Continuous g := by
      dsimp [g]; unfold GoldbachMajorArc.primeSum GoldbachMajorArc.phase; fun_prop
    have hsplit := WindowBessel.ExceptionalCoefficients.indicator_integral_split
      (measurable_smallArcs D Q₀ N) (hcont_g.intervalIntegrable 0 1)
    have htw := twinCorr_eq_integral N h (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2
    have hdiff_c : (((twinCorr N h - ((N + 1 - h : ℕ) : ℝ) * truncSing D h : ℝ) : ℂ)) =
        ((∫ t in (0 : ℝ)..1, (smallArcs D Q₀ N).indicator g t) -
          (((N + 1 - h : ℕ) : ℝ) * truncSing D h : ℂ)) +
        (∫ t in (0 : ℝ)..1, (smallArcs D Q₀ N)ᶜ.indicator g t) := by
      rw [Complex.ofReal_sub, htw, ← hsplit]
      push_cast; ring
    have hnorm_le : |twinCorr N h - ((N + 1 - h : ℕ) : ℝ) * truncSing D h| ≤
        3 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10) +
        ‖∫ t in (0 : ℝ)..1, (smallArcs D Q₀ N)ᶜ.indicator g t‖ := by
      have h1 : |twinCorr N h - ((N + 1 - h : ℕ) : ℝ) * truncSing D h| =
          ‖(((twinCorr N h - ((N + 1 - h : ℕ) : ℝ) * truncSing D h : ℝ) : ℂ))‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [h1, hdiff_c]
      exact (norm_add_le _ _).trans (add_le_add (hMajor_pt h hh) le_rfl)
    rw [← sq_abs]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2
    nlinarith only [hsq, sq_nonneg (3 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10) -
      ‖∫ t in (0 : ℝ)..1, (smallArcs D Q₀ N)ᶜ.indicator g t‖)]
  calc ∑ h ∈ Finset.Icc 1 N, (twinCorr N h - ((N + 1 - h : ℕ) : ℝ) * truncSing D h) ^ 2
      ≤ ∑ h ∈ Finset.Icc 1 N,
          (2 * (3 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10)) ^ 2 +
            2 * ‖∫ t in (0 : ℝ)..1,
              (smallArcs D Q₀ N)ᶜ.indicator
                (fun t => ((‖GoldbachMajorArc.primeSum N t‖ ^ 2 : ℝ) : ℂ) *
                  GoldbachMajorArc.phase (-(h : ℝ) * t)) t‖ ^ 2) :=
        Finset.sum_le_sum hterm_sq
    _ = 2 * (N : ℝ) * (3 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10)) ^ 2 +
        2 * ∑ h ∈ Finset.Icc 1 N,
          ‖∫ t in (0 : ℝ)..1,
            (smallArcs D Q₀ N)ᶜ.indicator
              (fun t => ((‖GoldbachMajorArc.primeSum N t‖ ^ 2 : ℝ) : ℂ) *
                GoldbachMajorArc.phase (-(h : ℝ) * t)) t‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ 18 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 20) +
        16 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 11) := by
        have h1 : 2 * (N : ℝ) * (3 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 10)) ^ 2 =
            18 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 20) := by
          rw [div_pow, ← pow_mul, show (A₁ + 10) * 2 = 2 * A₁ + 20 by omega]; ring
        rw [h1]
        have h16 : 2 * (8 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 11)) =
            16 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 11) := by ring
        linarith only [hMinorL2, h16]
    _ ≤ 1000 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 10) := by
        have hp1 : (Real.log (N : ℝ)) ^ (2 * A₁ + 10) ≤ (Real.log (N : ℝ)) ^ (2 * A₁ + 20) :=
          pow_le_pow_right₀ (by linarith only [hLog4]) (by omega)
        have hp2 : (Real.log (N : ℝ)) ^ (2 * A₁ + 10) ≤ (Real.log (N : ℝ)) ^ (2 * A₁ + 11) :=
          pow_le_pow_right₀ (by linarith only [hLog4]) (by omega)
        have ht1 : 18 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 20) ≤
            18 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 10) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hp1
        have ht2 : 16 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 11) ≤
            16 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 10) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hp2
        have hsum : 18 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 10) +
            16 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 10) ≤
            1000 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 10) := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith only [pow_pos hN0 3]
        linarith only [ht1, ht2, hsum]

end
end Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux
