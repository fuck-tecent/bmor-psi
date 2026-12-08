import Mathlib
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionLittlewoodArgument
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaLogMeanDerivative
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsGammaDigammaRealPart
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsEntireFunctionsLocalPoleWindow


open MeasureTheory

namespace MGWLS

/-! ## Definitions mirroring the frozen statement -/

/-- The zero count N(T), verbatim from the statement. -/
noncomputable def Nz (T : ℝ) : ℝ :=
  tsum (fun ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} =>
    ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ))

/-- S_err of the statement. -/
noncomputable def Serr (T : ℝ) : ℝ :=
  Nz T - (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))

/-- The RH hypothesis of the statement. -/
def RHyp : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

/-- t is the ordinate of a critical-strip zero (lixiang90 IsZeroOrdinate). -/
def IsOrd (t : ℝ) : Prop :=
  ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ ρ.im = t

/-- Exactly lixiang90 argumentSApprox. -/
noncomputable def Sapprox (t : ℝ) : ℝ :=
  (1 / Real.pi) * ((riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)).arg -
    ∫ x in (1 / 2 : ℝ)..(2 : ℝ),
      (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
        riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)).im)

/-- Exactly lixiang90 logTaperedSum (coeffPartialSum unfolded). -/
noncomputable def taper (a : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n +
    ∑ n ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp (u + u)⌋₊,
      a n * (((u + u - Real.log n) / u : ℝ) : ℂ)

/-- Selberg tapered prime polynomial P(s) = logTaperedSum (powMul (-s) Λ) u. -/
noncomputable def Pol (u : ℝ) (s : ℂ) : ℂ :=
  taper (fun n => (n : ℂ) ^ (-s) * (ArithmeticFunction.vonMangoldt n : ℂ)) u

/-- Its antiderivative in Re s: coefficients Λ(n)/log n. -/
noncomputable def Dol (u : ℝ) (s : ℂ) : ℂ :=
  taper (fun n => (n : ℂ) ^ (-s) *
    ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ)) u

/-- Selberg abscissa sigma_1 = 1/2 + 2/u (so (sigma_1 - 1/2) u = 2). -/
noncomputable def sig1 (u : ℝ) : ℝ := 1 / 2 + 2 / u

/-- Primes p ≤ N. -/
def primesUpTo (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime

/-- Prime Dirichlet polynomial with frequencies p^j: sum over p ≤ N of a p (p^j)^(-it). -/
noncomputable def primePoly (a : ℕ → ℂ) (j N : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ primesUpTo N, a p * (((p ^ j : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I)))

/-- General Dirichlet polynomial: sum over 1 ≤ m ≤ M of b m m^(-it). -/
noncomputable def Dpoly (b : ℕ → ℂ) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, b m * ((m : ℂ) ^ (-((t : ℂ) * Complex.I)))

/-- The Selberg cutoff for the 2k-th moment at height T: u = log T / (4k). -/
noncomputable def uk (T : ℝ) (k : ℕ) : ℝ := Real.log T / (4 * (k : ℝ))

/-! ## Group 1 (PortBridge): needs the ported lixiang90 bundle -/

theorem zeros_finite (T : ℝ) :
    {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0}.Finite := by
  refine (AnalyticNumberTheory.RiemannZeta.criticalStripZeros_strip_finite 0 T).subset ?_
  rintro ρ ⟨h0, h1, h2, h3, hz⟩
  exact ⟨⟨hz, h0, h1⟩, h2.le, h3⟩

theorem G1_Nz_eq (T : ℝ) : Nz T = (AnalyticNumberTheory.RiemannZeta.zeroCountUpTo T : ℝ) := by
  classical
  have hS := zeros_finite T
  set S := {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} with hSdef
  have hL : Nz T = ∑ ρ ∈ hS.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
    have e1 : Nz T = ∑' ρ : S, ((analyticOrderAt riemannZeta (ρ : ℂ)).toNat : ℝ) := rfl
    rw [e1, tsum_subtype S (fun ρ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ))]
    rw [tsum_eq_sum (s := hS.toFinset)]
    · apply Finset.sum_congr rfl
      intro ρ hρ
      rw [Set.indicator_of_mem ((hS.mem_toFinset).mp hρ)]
    · intro ρ hρ
      rw [Set.indicator_of_notMem (fun h => hρ ((hS.mem_toFinset).mpr h))]
  rw [hL]
  unfold AnalyticNumberTheory.RiemannZeta.zeroCountUpTo
  rw [finsum_eq_sum_of_support_subset (s := hS.toFinset)]
  · push_cast
    apply Finset.sum_congr rfl
    intro ρ hρ
    obtain ⟨h0, h1, h2, h3, hz⟩ := (hS.mem_toFinset).mp hρ
    rw [if_pos ⟨⟨hz, h0, h1⟩, h2, h3⟩]
    rfl
  · intro ρ hρ
    rw [Function.mem_support] at hρ
    rw [Finset.mem_coe, hS.mem_toFinset]
    by_contra hn
    apply hρ
    rw [if_neg]
    rintro ⟨⟨hz, h0, h1⟩, h2, h3⟩
    exact hn ⟨h0, h1, h2, h3, hz⟩

theorem G1_not_isZeroOrdinate {T : ℝ} (h : ¬ IsOrd T) :
    ¬ AnalyticNumberTheory.RiemannZeta.IsZeroOrdinate T := by
  rintro ⟨ρ, ⟨hz, h0, h1⟩, him⟩
  exact h ⟨ρ, h0, h1, hz, him⟩

theorem G1_Sapprox_eq (t : ℝ) : AnalyticNumberTheory.RiemannZeta.argumentSApprox t = Sapprox t := rfl

theorem G1_Serr_sub_argS :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      |Serr T - 7 / 8 - AnalyticNumberTheory.RiemannZeta.argumentS T| ≤ C / T := by
  obtain ⟨C, hC, h⟩ := AnalyticNumberTheory.RiemannZeta.riemannVonMangoldt_explicit
  refine ⟨C, hC, fun T hT => ?_⟩
  have h1 := h T hT
  rw [← G1_Nz_eq] at h1
  have e : Serr T - 7 / 8 - AnalyticNumberTheory.RiemannZeta.argumentS T =
      Nz T - (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8 +
        AnalyticNumberTheory.RiemannZeta.argumentS T) := by
    unfold Serr; ring
  rw [e]
  exact h1

theorem Serr_sub_Sapprox :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ¬ IsOrd T → |Serr T - 7 / 8 - Sapprox T| ≤ C / T := by
  obtain ⟨C, hC, h⟩ := G1_Serr_sub_argS
  refine ⟨C, hC, fun T hT hno => ?_⟩
  have hS := AnalyticNumberTheory.RiemannZeta.argumentS_eq_argumentSApprox_of_not_isZeroOrdinate
    (by linarith : (0 : ℝ) < T) (G1_not_isZeroOrdinate hno)
  have h1 := h T hT
  rw [hS, G1_Sapprox_eq] at h1
  exact h1

theorem abs_Serr_le_log : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → |Serr T| ≤ C * Real.log T := by
  obtain ⟨C1, hC1, h1⟩ := G1_Serr_sub_argS
  obtain ⟨C2, hC2, h2⟩ := AnalyticNumberTheory.RiemannZeta.argumentS_abs_le_log
  refine ⟨C1 + 2 + C2, by positivity, fun T hT => ?_⟩
  have hlog : (1 : ℝ) / 2 ≤ Real.log T := by
    have h2T : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have := Real.log_two_gt_d9
    linarith
  obtain ⟨hA1, hA2⟩ := abs_le.mp (h1 T hT)
  obtain ⟨hB1, hB2⟩ := abs_le.mp (h2 T hT)
  have hCT : C1 / T ≤ C1 / 2 := div_le_div_of_nonneg_left hC1.le (by norm_num) hT
  have hCT' : 0 ≤ C1 / T := div_nonneg hC1.le (by linarith)
  have hm : (C1 + 2) * (1 / 2) ≤ (C1 + 2) * Real.log T :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have he : (C1 + 2 + C2) * Real.log T = (C1 + 2) * Real.log T + C2 * Real.log T := by ring
  rw [he, abs_le]
  constructor <;> linarith

theorem Serr_littlewood (hRH : RHyp) :
    ∃ A T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T → |Serr T| ≤ A * (Real.log T / Real.log (Real.log T)) := by
  have hRH' : AnalyticNumberTheory.RiemannZeta.RiemannHypothesisProp :=
    fun s hz h0 h1 => hRH s h0 h1 hz
  obtain ⟨A, B, hev⟩ := AnalyticNumberTheory.PrimeDistribution.littlewood_argument_bounds_of_rh hRH'
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨C, hC, h1⟩ := G1_Serr_sub_argS
  refine ⟨7 / 8 + C + |A|, max T0 10, fun T hT => ?_⟩
  have hT10 : 10 ≤ T := le_trans (le_max_right _ _) hT
  have he : Real.exp 1 < T := lt_of_lt_of_le (by have := Real.exp_one_lt_d9; linarith) hT10
  have hlog1 : 1 < Real.log T := by rw [Real.lt_log_iff_exp_lt (by linarith)]; exact he
  have hll : 0 < Real.log (Real.log T) := Real.log_pos hlog1
  have hll2 : Real.log (Real.log T) ≤ Real.log T := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < Real.log T); linarith
  have hL : 1 ≤ Real.log T / Real.log (Real.log T) := by rw [le_div_iff₀ hll]; linarith
  have hA := (hT0 T (le_trans (le_max_left _ _) hT)).1
  have hE := h1 T (by linarith)
  set L := Real.log T / Real.log (Real.log T) with hLdef
  have hCT : C / T ≤ C := div_le_self hC.le (by linarith)
  have hCT' : 0 ≤ C / T := div_nonneg hC.le (by linarith)
  have hAL : A * L ≤ |A| * L := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have hCL : C ≤ C * L := le_mul_of_one_le_right hC.le hL
  obtain ⟨hE1, hE2⟩ := abs_le.mp hE
  obtain ⟨hA1, hA2⟩ := abs_le.mp hA
  have hAL2 : 0 ≤ |A| * L := mul_nonneg (abs_nonneg A) (by linarith)
  have hm : (7 / 8 + C + |A|) * L = 7 / 8 * L + C * L + |A| * L := by ring
  rw [hm, abs_le]
  constructor <;> nlinarith

/-! ## Group 2 (SelbergAnalyticCore): needs the ported lixiang90 bundle -/

section G2Core

open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.PrimeDistribution
  AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

theorem G2_rh (hRH : RHyp) : RiemannHypothesisProp :=
  fun s hz h0 h1 => hRH s h0 h1 hz

theorem G2_noOrd {t : ℝ} (h : ¬ IsOrd t) : ¬ IsZeroOrdinate t := by
  rintro ⟨ρ, hρ, hi⟩
  obtain ⟨hz, h0, h1⟩ := mem_criticalStripZeros.mp hρ
  exact h ⟨ρ, h0, h1, hz, hi⟩

theorem G2_re (x t : ℝ) : ((x : ℂ) + (t : ℂ) * Complex.I).re = x := by simp

theorem G2_im (x t : ℝ) : ((x : ℂ) + (t : ℂ) * Complex.I).im = t := by simp

theorem G2_Pol_eq (u : ℝ) (s : ℂ) :
    Pol u s = logTaperedSum (powMul (-s) (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))) u := by
  unfold Pol taper logTaperedSum coeffPartialSum
  congr 1
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp only [powMul, hn0, ite_false]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    simp only [powMul, hn0, ite_false]

theorem G2_trivial_bound {s : ℂ} (hs : 0 ≤ s.re) {u : ℝ} (hu : 1 ≤ u) :
    ‖∑' n, logarithmicPoleSlope (trivialZetaZero n - s) u u‖ ≤ 2 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (1:ℝ)
  apply (tsum_of_norm_bounded hg ?_).trans_eq (by norm_num)
  intro n
  have hr : (trivialZetaZero n - s).re ≤ (trivialZetaZero n).re := by rw [Complex.sub_re]; linarith
  have ht : (trivialZetaZero n).re ≤ -2 := by
    rw [re_trivialZetaZero]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm : 1 ≤ ‖trivialZetaZero n - s‖ := by
    have hb := Complex.abs_re_le_norm (trivialZetaZero n - s)
    linarith [neg_le_abs (trivialZetaZero n - s).re]
  have he (v : ℝ) (hv : 1 ≤ v) : Real.exp ((trivialZetaZero n - s).re * v) ≤ (1/2 : ℝ)^(n+1) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (zero_le_one.trans hv))).trans
      (exp_re_trivialZetaZero_le_half_pow n hv)
  apply (norm_logarithmicPoleSlope_le_endpoints (norm_pos_iff.mp (zero_lt_one.trans_le hnorm)) u
    (zero_lt_one.trans_le hu).ne').trans
  refine (div_le_self (by positivity) hnorm).trans ?_
  exact (add_le_add (he _ (by linarith)) (he _ hu)).trans_eq (by rw [pow_succ]; ring)

theorem G2_pole_bound {s : ℂ} (hs : 0 ≤ s.re) {u : ℝ} (hu : 2 ≤ u) (ht : 1 ≤ s.im)
    (hX : Real.exp (2 * u) ≤ s.im) : ‖logarithmicPoleSlope (1 - s) u u‖ ≤ 1 := by
  have hu₀ : 0 < u := by linarith
  have him : (1 - s).im ≠ 0 := by
    rw [Complex.sub_im, Complex.one_im]; intro h; linarith
  have H := norm_logarithmicPoleSlope_le_height him u hu₀.ne'
  have hre : (1 - s).re = 1 - s.re := by simp
  have him2 : (1 - s).im ^ 2 = s.im ^ 2 := by rw [Complex.sub_im, Complex.one_im]; ring
  rw [hre, him2, abs_of_pos hu₀] at H
  refine H.trans ?_
  have he1 : Real.exp ((1 - s.re) * u) ≤ Real.exp u :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hs hu₀.le])
  have he0 : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu₀.le
  have h2u : Real.exp (2 * u) = Real.exp u * Real.exp u := by
    rw [show 2 * u = u + u by ring, Real.exp_add]
  have hnum : Real.exp ((1 - s.re) * u) * (Real.exp ((1 - s.re) * u) + 1) ≤ 2 * s.im := by
    have hp := (Real.exp_pos ((1 - s.re) * u)).le
    calc _ ≤ Real.exp u * (Real.exp u + 1) := mul_le_mul he1 (by linarith) (by positivity) (by positivity)
      _ ≤ 2 * Real.exp (2 * u) := by rw [h2u]; nlinarith
      _ ≤ 2 * s.im := by linarith
  have hden : 2 * s.im ≤ u * s.im ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg s.im)]
  rw [div_le_one (mul_pos hu₀ (pow_pos (by linarith) 2))]
  linarith

theorem G2_explicit (Z : ZetaZeroEnumeration) (hRH' : RiemannHypothesisProp) {s : ℂ} {u : ℝ}
    (hs : 1 / 2 < s.re) (hu : 2 ≤ u) (ht : 1 ≤ s.im) (hX : Real.exp (2 * u) ≤ s.im)
    (hδu : 2 ≤ (s.re - 1 / 2) * u) :
    ‖deriv riemannZeta s / riemannZeta s + Pol u s‖ ≤
      Real.exp (-((s.re - 1 / 2) * u)) * Z.poissonMass s + 3 := by
  have hu₀ : 0 < u := by linarith
  have hs₁ : s ≠ 1 := fun he => by rw [he, Complex.one_im] at ht; linarith
  have hζ := riemannHypothesisProp_iff_ne_zero_of_half_lt_re.mp hRH' s hs
  have H := selberg_logDeriv_explicit_formula Z hs₁ hζ hu₀
  rw [G2_Pol_eq]
  set P := logTaperedSum (powMul (-s) (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))) u
  set A := logarithmicPoleSlope (1 - s) u u
  set B := ∑' n, logarithmicPoleSlope (Z.zero n - s) u u
  set T := ∑' n, logarithmicPoleSlope (trivialZetaZero n - s) u u
  have hD : deriv riemannZeta s / riemannZeta s = -(P - A + B + T) := by
    rw [← H]; ring
  have he : deriv riemannZeta s / riemannZeta s + P = A - B - T := by rw [hD]; ring
  rw [he]
  have hA := G2_pole_bound (s := s) (by linarith) hu ht hX
  have hB := norm_selberg_zero_sum_le Z hRH' s hu₀ hδu
  have hT := G2_trivial_bound (s := s) (by linarith) (u := u) (by linarith)
  calc ‖A - B - T‖ ≤ ‖A - B‖ + ‖T‖ := norm_sub_le _ _
    _ ≤ ‖A‖ + ‖B‖ + ‖T‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ _ := by linarith

theorem G2_poissonMass_nonneg (Z : ZetaZeroEnumeration) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    0 ≤ Z.poissonMass s := by
  unfold ZetaZeroEnumeration.poissonMass
  exact mul_nonneg (by linarith) (tsum_nonneg fun n => inv_nonneg.mpr (sq_nonneg _))

theorem G2_poissonMass_mono (Z : ZetaZeroEnumeration) (hRH' : RiemannHypothesisProp)
    {t x x₁ : ℝ} (h₁ : 1 / 2 < x₁) (hx : x₁ ≤ x) :
    Z.poissonMass ((x : ℂ) + (t : ℂ) * Complex.I) ≤
      ((x - 1 / 2) / (x₁ - 1 / 2)) * Z.poissonMass ((x₁ : ℂ) + (t : ℂ) * Complex.I) := by
  unfold ZetaZeroEnumeration.poissonMass
  rw [G2_re, G2_re]
  have hd : 0 < x₁ - 1 / 2 := by linarith
  have hterm : ∀ n, (‖Z.zero n - ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)⁻¹ ≤
      (‖Z.zero n - ((x₁ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)⁻¹ := by
    intro n
    have hr := riemannHypothesisProp_iff_criticalStripZeros.mp hRH' _ (Z.mem_strip n)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, G2_re, G2_im, hr]
    apply inv_anti₀
    · nlinarith [sq_nonneg ((Z.zero n).im - t)]
    · nlinarith [sq_nonneg ((Z.zero n).im - t)]
  have hsum := Summable.tsum_le_tsum hterm (Z.summable_inv_sq_sub _) (Z.summable_inv_sq_sub _)
  have hnn : 0 ≤ ∑' n, (‖Z.zero n - ((x₁ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)⁻¹ :=
    tsum_nonneg fun n => inv_nonneg.mpr (sq_nonneg _)
  rw [← mul_assoc, div_mul_cancel₀ _ hd.ne']
  exact mul_le_mul_of_nonneg_left hsum (by linarith)

theorem G2_sig1_sub {u : ℝ} (hu : 0 < u) : (sig1 u - 1 / 2) * u = 2 := by
  unfold sig1; rw [show 1 / 2 + 2 / u - 1 / 2 = 2 / u by ring]; field_simp

theorem G2_exp_neg_two : Real.exp (-2) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp 2])

/-- Shared helper: the Poisson mass at the Selberg abscissa is controlled by the
tapered polynomial there and log t. -/
theorem G2_F_bound (hRH : RHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : ZetaZeroEnumeration) (u t : ℝ), 2 ≤ u → 10 ≤ t →
      Real.exp (2 * u) ≤ t →
      Z.poissonMass ((sig1 u : ℂ) + (t : ℂ) * Complex.I) ≤
        2 * ‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ + Real.log t + C := by
  have hRH' := G2_rh hRH
  obtain ⟨C₀, hC₀, H₀⟩ := poissonMass_sub_re_logDeriv_estimate hRH'
  refine ⟨2 * (3 + C₀), by positivity, ?_⟩
  intro Z u t hu ht hX
  have hu₀ : 0 < u := by linarith
  set w : ℂ := (sig1 u : ℂ) + (t : ℂ) * Complex.I with hw
  have hwre : w.re = sig1 u := G2_re _ _
  have hwim : w.im = t := G2_im _ _
  have hsig : 1 / 2 < sig1 u := by unfold sig1; have := div_pos two_pos hu₀; linarith
  have hsig2 : sig1 u ≤ 2 := by
    unfold sig1; have : 2 / u ≤ 1 := (div_le_one hu₀).mpr hu; linarith
  have hδ := G2_sig1_sub hu₀
  have hζ := riemannHypothesisProp_iff_ne_zero_of_half_lt_re.mp hRH' w (by rw [hwre]; exact hsig)
  have h := H₀ Z (s := w) (by rw [hwre]; linarith) (by rw [hwre]; exact hsig2)
    (by rw [hwim, abs_of_pos (show (0:ℝ) < t by linarith)]; linarith) hζ
  rw [hwim, abs_of_pos (show (0:ℝ) < t by linarith)] at h
  have hE := G2_explicit Z hRH' (s := w) (u := u) (by rw [hwre]; exact hsig) hu
    (by rw [hwim]; linarith) (by rw [hwim]; exact hX) (by rw [hwre, hδ])
  rw [hwre, hδ] at hE
  have hF0 : 0 ≤ Z.poissonMass w := G2_poissonMass_nonneg Z (by rw [hwre]; linarith)
  have hre : (deriv riemannZeta w / riemannZeta w).re ≤
      ‖deriv riemannZeta w / riemannZeta w + Pol u w‖ + ‖Pol u w‖ := by
    refine (Complex.re_le_norm _).trans ?_
    have := norm_sub_le (deriv riemannZeta w / riemannZeta w + Pol u w) (Pol u w)
    rw [add_sub_cancel_right] at this
    exact this
  have hlog : Real.log (t / (2 * Real.pi)) ≤ Real.log t :=
    Real.log_le_log (by positivity) (div_le_self (by linarith) (by linarith [Real.pi_gt_three]))
  have hCt : C₀ / t ≤ C₀ := div_le_self hC₀.le (by linarith)
  have he2 : Real.exp (-2) * Z.poissonMass w ≤ 1 / 2 * Z.poissonMass w :=
    mul_le_mul_of_nonneg_right G2_exp_neg_two hF0
  have habs := (abs_le.mp h).2
  linarith

theorem G2_exp_bound (y : ℝ) : Real.exp (-y) * (y / 2) ≤ Real.exp (-(y / 2)) := by
  have h1 : Real.exp (-y) = Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(y / 2)) * (y / 2) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    linarith [Real.add_one_le_exp (y / 2)]
  rw [h1, mul_assoc]
  calc Real.exp (-(y / 2)) * (Real.exp (-(y / 2)) * (y / 2)) ≤ Real.exp (-(y / 2)) * 1 :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := mul_one _

theorem G2_left_core (hRH' : RiemannHypothesisProp) (Z : ZetaZeroEnumeration) (C₂ : ℝ)
    (HC₂ : ∀ {s : ℂ}, -1 ≤ s.re → s.re ≤ 2 → 4 ≤ |s.im| → riemannZeta s ≠ 0 →
      ‖deriv xi s / xi s - deriv riemannZeta s / riemannZeta s‖ ≤ Real.log (|s.im|) + C₂)
    (C : ℝ) (hC : 0 < C) {u t : ℝ}
    (hF : Z.poissonMass ((sig1 u : ℂ) + (t : ℂ) * Complex.I) ≤
        2 * ‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ + Real.log t + C)
    (hu : 2 ≤ u) (ht : 10 ≤ t) (hX : Real.exp (2 * u) ≤ t) (hno : ¬ IsOrd t) (hC₂ : 0 < C₂) :
    |∫ x in (1 / 2 : ℝ)..sig1 u, (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)).im| ≤
        2 * ((19 + 4 * Real.pi) * (C + 2) + 2 * C₂ + 3) *
          (‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ + Real.log t + 1) / u := by
  have hu₀ : 0 < u := by linarith
  have ht₀ : 0 < t := by linarith
  have hno' := G2_noOrd hno
  have hδ : sig1 u - 1 / 2 = 2 / u := by unfold sig1; ring
  have hδpos : 0 < 2 / u := div_pos two_pos hu₀
  have hδ1 : 2 / u ≤ 1 := (div_le_one hu₀).mpr (by linarith)
  have hb1 : 1 / 2 < sig1 u := by linarith
  have hb2 : sig1 u ≤ 2 := by linarith
  have hbu : (sig1 u - 1 / 2) * u = 2 := G2_sig1_sub hu₀
  have hwre := G2_re (sig1 u) t
  have hwim := G2_im (sig1 u) t
  generalize hwdef : (sig1 u : ℂ) + (t : ℂ) * Complex.I = w at hF hwre hwim ⊢
  have hw : 1 / 2 < w.re := by rw [hwre]; exact hb1
  have hF0 := G2_poissonMass_nonneg Z hw.le
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hPn := norm_nonneg (Pol u w)
  have hcard := Z.card_ordinateWindow_le_poissonMass hRH' hw (d := (sig1 u - 1 / 2) / 8)
    (by rw [hwre]; linarith)
  rw [hwim, hwre] at hcard
  have hE := G2_explicit Z hRH' (s := w) (u := u) hw hu
    (by rw [hwim]; linarith) (by rw [hwim]; exact hX) (by rw [hwre]; linarith)
  rw [hwre, hbu] at hE
  have he2 := mul_le_mul_of_nonneg_right G2_exp_neg_two hF0
  have hsub := norm_sub_le (deriv riemannZeta w / riemannZeta w + Pol u w) (Pol u w)
  rw [add_sub_cancel_right] at hsub
  have hζ : ∀ x : ℝ, 1 / 2 ≤ x → riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    fun x hx => riemannZeta_ne_zero_on_horizontal_of_no_ordinate hno' (by linarith)
  have hwζ : riemannZeta w ≠ 0 :=
    riemannHypothesisProp_iff_ne_zero_of_half_lt_re.mp hRH' w hw
  have hGw : ‖deriv xi w / xi w - deriv riemannZeta w / riemannZeta w‖ ≤ Real.log t + C₂ := by
    have h := HC₂ (s := w) (by rw [hwre]; linarith) (by rw [hwre]; exact hb2)
      (by rw [hwim, abs_of_pos ht₀]; linarith) hwζ
    rwa [hwim, abs_of_pos ht₀] at h
  have hlocal : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (sig1 u),
      ‖deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) -
        ∑ n ∈ Z.ordinateWindow t ((sig1 u - 1 / 2) / 8),
          1 / ((x : ℂ) + (t : ℂ) * Complex.I - Z.zero n)‖ ≤
        19 * Z.poissonMass w + 2 * Real.log t + 2 * C₂ + 3 + ‖Pol u w‖ := by
    intro x hx
    have hsre := G2_re x t
    have hsim := G2_im x t
    have hsζ := hζ x hx.1
    generalize (x : ℂ) + (t : ℂ) * Complex.I = s at hsre hsim hsζ ⊢
    have hs₀ : s ≠ 0 := fun he => by rw [he, Complex.zero_im] at hsim; linarith
    have hξ : xi s ≠ 0 := fun he => hsζ (xi_eq_zero_iff.mp he).1
    have hnear := Z.norm_logDeriv_xi_sub_window_le hRH' hw (s := s) (by rw [hsim, hwim])
      (by rw [hsre, hwre, abs_of_nonneg (show (0:ℝ) ≤ x - 1 / 2 by linarith [hx.1])]
          linarith [hx.2]) hs₀ hξ
    rw [hwim, hwre] at hnear
    have hGs : ‖deriv riemannZeta s / riemannZeta s - deriv xi s / xi s‖ ≤ Real.log t + C₂ := by
      have h := HC₂ (s := s) (by rw [hsre]; linarith [hx.1]) (by rw [hsre]; linarith [hx.2])
        (by rw [hsim, abs_of_pos ht₀]; linarith) hsζ
      rw [hsim, abs_of_pos ht₀, norm_sub_rev] at h
      exact h
    have hsplit : deriv riemannZeta s / riemannZeta s -
          ∑ n ∈ Z.ordinateWindow t ((sig1 u - 1 / 2) / 8), 1 / (s - Z.zero n) =
        (deriv riemannZeta s / riemannZeta s - deriv xi s / xi s) +
        (deriv xi s / xi s - deriv xi w / xi w -
          ∑ n ∈ Z.ordinateWindow t ((sig1 u - 1 / 2) / 8), 1 / (s - Z.zero n)) +
        (deriv xi w / xi w - deriv riemannZeta w / riemannZeta w) +
        deriv riemannZeta w / riemannZeta w := by ring
    rw [hsplit]
    have h1 := norm_add_le ((deriv riemannZeta s / riemannZeta s - deriv xi s / xi s) +
        (deriv xi s / xi s - deriv xi w / xi w -
          ∑ n ∈ Z.ordinateWindow t ((sig1 u - 1 / 2) / 8), 1 / (s - Z.zero n)) +
        (deriv xi w / xi w - deriv riemannZeta w / riemannZeta w))
      (deriv riemannZeta w / riemannZeta w)
    have h2 := norm_add_le ((deriv riemannZeta s / riemannZeta s - deriv xi s / xi s) +
        (deriv xi s / xi s - deriv xi w / xi w -
          ∑ n ∈ Z.ordinateWindow t ((sig1 u - 1 / 2) / 8), 1 / (s - Z.zero n)))
      (deriv xi w / xi w - deriv riemannZeta w / riemannZeta w)
    have h3 := norm_add_le (deriv riemannZeta s / riemannZeta s - deriv xi s / xi s)
      (deriv xi s / xi s - deriv xi w / xi w -
          ∑ n ∈ Z.ordinateWindow t ((sig1 u - 1 / 2) / 8), 1 / (s - Z.zero n))
    linarith
  have hc : ∀ n ∈ Z.ordinateWindow t ((sig1 u - 1 / 2) / 8), (Z.zero n).re = 1 / 2 :=
    fun n _ => riemannHypothesisProp_iff_criticalStripZeros.mp hRH' _ (Z.mem_strip n)
  have htn : ∀ n ∈ Z.ordinateWindow t ((sig1 u - 1 / 2) / 8), t ≠ (Z.zero n).im :=
    fun n _ he => hno' ⟨Z.zero n, Z.mem_strip n, he.symm⟩
  have hf := (continuousOn_horizontal_zeta_logDeriv ht₀.ne' hno').mono
    (Set.Icc_subset_Icc_right hb2)
  have hnear := (local_pole_integral_bounds (Z.ordinateWindow t ((sig1 u - 1 / 2) / 8)) Z.zero
    (c := 1 / 2) (b := sig1 u) (t := t) hb1.le hc htn
    (fun x : ℝ => deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
      riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)) hf hlocal).1
  refine hnear.trans ?_
  rw [hδ] at hcard ⊢
  have hcardπ := mul_le_mul_of_nonneg_left hcard Real.pi_pos.le
  have hFG : Z.poissonMass w ≤ (C + 2) * (‖Pol u w‖ + Real.log t + 1) := by
    nlinarith [mul_nonneg hC.le hPn, mul_nonneg hC.le hlogt]
  have hFG' := mul_le_mul_of_nonneg_left hFG (by positivity : (0:ℝ) ≤ 19 + 4 * Real.pi)
  have hrest : 2 * Real.log t + 2 * C₂ + 3 + ‖Pol u w‖ ≤
      (2 * C₂ + 3) * (‖Pol u w‖ + Real.log t + 1) := by
    nlinarith [mul_nonneg hC₂.le hPn, mul_nonneg hC₂.le hlogt]
  have key : 19 * Z.poissonMass w + 2 * Real.log t + 2 * C₂ + 3 + ‖Pol u w‖ +
      4 * Real.pi * Z.poissonMass w ≤
      ((19 + 4 * Real.pi) * (C + 2) + 2 * C₂ + 3) * (‖Pol u w‖ + Real.log t + 1) := by
    nlinarith
  calc (19 * Z.poissonMass w + 2 * Real.log t + 2 * C₂ + 3 + ‖Pol u w‖) * (2 / u) +
        Real.pi * ((Z.ordinateWindow t (2 / u / 8)).card : ℝ) ≤
      (19 * Z.poissonMass w + 2 * Real.log t + 2 * C₂ + 3 + ‖Pol u w‖) * (2 / u) +
        Real.pi * (4 * (2 / u) * Z.poissonMass w) := by linarith
    _ = (2 / u) * (19 * Z.poissonMass w + 2 * Real.log t + 2 * C₂ + 3 + ‖Pol u w‖ +
      4 * Real.pi * Z.poissonMass w) := by ring
    _ ≤ (2 / u) * (((19 + 4 * Real.pi) * (C + 2) + 2 * C₂ + 3) *
        (‖Pol u w‖ + Real.log t + 1)) := mul_le_mul_of_nonneg_left key hδpos.le
    _ = _ := by ring

end G2Core

theorem right_pointwise (hRH : RHyp) :
    ∃ K : ℝ, 0 < K ∧ ∀ u t x : ℝ, 2 ≤ u → 10 ≤ t → Real.exp (2 * u) ≤ t → sig1 u ≤ x → x ≤ 2 →
      ‖deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) +
          Pol u ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        K * Real.exp (-((x - 1 / 2) * u / 2)) *
          (‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ + Real.log t + 1) + K := by
  have hRH' := G2_rh hRH
  obtain ⟨Z, -⟩ := AnalyticNumberTheory.RiemannZeta.exists_centered_logDeriv_riemannZeta
  obtain ⟨C, hC, HC⟩ := G2_F_bound hRH
  refine ⟨C + 3, by positivity, ?_⟩
  intro u t x hu ht hX hx hx2
  have hu₀ : 0 < u := by linarith
  have hsig : 1 / 2 < sig1 u := by unfold sig1; have := div_pos two_pos hu₀; linarith
  have hδ := G2_sig1_sub hu₀
  have hy : 2 ≤ (x - 1 / 2) * u := by
    have := mul_le_mul_of_nonneg_right (show sig1 u - 1 / 2 ≤ x - 1 / 2 by linarith) hu₀.le
    linarith
  have hE := G2_explicit Z hRH' (s := (x : ℂ) + (t : ℂ) * Complex.I) (u := u)
    (by rw [G2_re]; linarith) hu (by rw [G2_im]; linarith) (by rw [G2_im]; exact hX)
    (by rw [G2_re]; exact hy)
  rw [G2_re] at hE
  have hM := G2_poissonMass_mono Z hRH' (t := t) hsig hx
  have hratio : (x - 1 / 2) / (sig1 u - 1 / 2) = (x - 1 / 2) * u / 2 := by
    have : sig1 u - 1 / 2 = 2 / u := by unfold sig1; ring
    rw [this]; field_simp
  rw [hratio] at hM
  have hF := HC Z u t hu ht hX
  have hF₁0 := G2_poissonMass_nonneg Z (s := (sig1 u : ℂ) + (t : ℂ) * Complex.I)
    (by rw [G2_re]; linarith)
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hPn := norm_nonneg (Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I))
  have hG : AnalyticNumberTheory.RiemannZeta.ZetaZeroEnumeration.poissonMass Z
        ((sig1 u : ℂ) + (t : ℂ) * Complex.I) ≤
      (C + 3) * (‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ + Real.log t + 1) := by
    nlinarith [mul_nonneg hC.le hPn, mul_nonneg hC.le hlogt]
  have hexp := G2_exp_bound ((x - 1 / 2) * u)
  have hey := (Real.exp_pos (-((x - 1 / 2) * u))).le
  have hey2 := (Real.exp_pos (-((x - 1 / 2) * u / 2))).le
  have step1 : Real.exp (-((x - 1 / 2) * u)) *
        AnalyticNumberTheory.RiemannZeta.ZetaZeroEnumeration.poissonMass Z
          ((x : ℂ) + (t : ℂ) * Complex.I) ≤
      Real.exp (-((x - 1 / 2) * u / 2)) *
        AnalyticNumberTheory.RiemannZeta.ZetaZeroEnumeration.poissonMass Z
          ((sig1 u : ℂ) + (t : ℂ) * Complex.I) := by
    calc _ ≤ Real.exp (-((x - 1 / 2) * u)) * ((x - 1 / 2) * u / 2 *
          AnalyticNumberTheory.RiemannZeta.ZetaZeroEnumeration.poissonMass Z
            ((sig1 u : ℂ) + (t : ℂ) * Complex.I)) := mul_le_mul_of_nonneg_left hM hey
      _ = (Real.exp (-((x - 1 / 2) * u)) * ((x - 1 / 2) * u / 2)) *
          AnalyticNumberTheory.RiemannZeta.ZetaZeroEnumeration.poissonMass Z
            ((sig1 u : ℂ) + (t : ℂ) * Complex.I) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp hF₁0
  have step2 := mul_le_mul_of_nonneg_left hG hey2
  have hring : Real.exp (-((x - 1 / 2) * u / 2)) *
      ((C + 3) * (‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ + Real.log t + 1)) =
      (C + 3) * Real.exp (-((x - 1 / 2) * u / 2)) *
        (‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ + Real.log t + 1) := by ring
  linarith

theorem left_integral (hRH : RHyp) :
    ∃ K : ℝ, 0 < K ∧ ∀ u t : ℝ, 2 ≤ u → 10 ≤ t → Real.exp (2 * u) ≤ t → ¬ IsOrd t →
      |∫ x in (1 / 2 : ℝ)..sig1 u, (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)).im| ≤
        K * (‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ + Real.log t + 1) / u := by
  have hRH' := G2_rh hRH
  obtain ⟨Z, -⟩ := AnalyticNumberTheory.RiemannZeta.exists_centered_logDeriv_riemannZeta
  obtain ⟨C, hC, HC⟩ := G2_F_bound hRH
  obtain ⟨C₂, hC₂, HC₂⟩ := AnalyticNumberTheory.RiemannZeta.norm_logDeriv_xi_sub_zeta_le
  refine ⟨2 * ((19 + 4 * Real.pi) * (C + 2) + 2 * C₂ + 3), by positivity, ?_⟩
  intro u t hu ht hX hno
  exact G2_left_core hRH' Z C₂ HC₂ C hC (HC Z u t hu ht hX) hu ht hX hno hC₂

/-! ## Group 3 (HorizontalCalculus): pure Mathlib -/

theorem zeta_ne_zero_of_half_lt (hRH : RHyp) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  intro hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  · have := hRH s (by linarith) (by linarith) hz
    linarith

theorem zeta_ne_zero_horizontal (hRH : RHyp) {t : ℝ} (hno : ¬ IsOrd t) {x : ℝ}
    (hx : 1 / 2 ≤ x) : riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  rcases hx.lt_or_eq with h | h
  · exact zeta_ne_zero_of_half_lt hRH (by simpa using h)
  · intro hz
    exact hno ⟨(x : ℂ) + (t : ℂ) * Complex.I, by simp; linarith, by simp; linarith, hz, by simp⟩

theorem continuousOn_logDeriv_horizontal {t a b : ℝ} (ht : t ≠ 0)
    (hz : ∀ x ∈ Set.Icc a b, riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    ContinuousOn (fun x : ℝ => deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
      riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)) (Set.Icc a b) := by
  have hdiff : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  have han : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    hdiff.analyticOnNhd isOpen_compl_singleton
  have hne : ∀ x : ℝ, ((x : ℂ) + (t : ℂ) * Complex.I) ∈ ({1}ᶜ : Set ℂ) := by
    intro x h
    have := congrArg Complex.im (Set.mem_singleton_iff.mp h)
    simp at this
    exact ht this
  have hcont : Continuous (fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have h1 : Continuous (fun x : ℝ => deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)) :=
    han.deriv.continuousOn.comp_continuous hcont hne
  have h2 : Continuous (fun x : ℝ => riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)) :=
    han.continuousOn.comp_continuous hcont hne
  exact (h1.continuousOn).div h2.continuousOn hz

theorem continuous_Pol_horizontal (u t : ℝ) :
    Continuous (fun x : ℝ => Pol u ((x : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold Pol taper
  have hterm : ∀ n : ℕ, 1 ≤ n → Continuous (fun x : ℝ =>
      (n : ℂ) ^ (-((x : ℂ) + (t : ℂ) * Complex.I)) * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
    intro n hn
    refine Continuous.mul ?_ continuous_const
    exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (by omega : n ≠ 0)))
  refine Continuous.add (continuous_finsetSum _ fun n hn => hterm n (Finset.mem_Icc.mp hn).1)
    (continuous_finsetSum _ fun n hn => (hterm n ?_).mul continuous_const)
  have := (Finset.mem_Ioc.mp hn).1
  omega

theorem G3_hasDerivAt_term (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => (n : ℂ) ^ (-((y : ℂ) + (t : ℂ) * Complex.I)) *
      ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ))
      (-((n : ℂ) ^ (-((x : ℂ) + (t : ℂ) * Complex.I)) *
        (ArithmeticFunction.vonMangoldt n : ℂ))) x := by
  by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
  · simp only [hΛ, zero_div, Complex.ofReal_zero, mul_zero, neg_zero]
    exact hasDerivAt_const _ _
  · have hn0 : n ≠ 0 := by rintro rfl; simp at hΛ
    have hn1 : n ≠ 1 := by rintro rfl; simp at hΛ
    have hlog : Real.log n ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      exact (Real.log_pos this).ne'
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hd : HasDerivAt (fun s : ℂ => (n : ℂ) ^ (-(s + (t : ℂ) * Complex.I)) *
        ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ))
        ((n : ℂ) ^ (-((x : ℂ) + (t : ℂ) * Complex.I)) * Complex.log n * (-1) *
          ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ)) (x : ℂ) := by
      have := (((hasDerivAt_id (x : ℂ)).add_const ((t : ℂ) * Complex.I)).neg).const_cpow
        (c := (n : ℂ)) (Or.inl hnC)
      exact this.mul_const _
    have := hd.comp_ofReal
    convert this using 1
    have hlogC : Complex.log (n : ℂ) ≠ 0 := by
      rw [← Complex.natCast_log]; exact_mod_cast hlog
    push_cast
    field_simp

theorem G3_hasDerivAt_Dol (u t x : ℝ) :
    HasDerivAt (fun y : ℝ => Dol u ((y : ℂ) + (t : ℂ) * Complex.I))
      (-Pol u ((x : ℂ) + (t : ℂ) * Complex.I)) x := by
  unfold Dol Pol taper
  rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine HasDerivAt.add (HasDerivAt.fun_sum fun n _ => G3_hasDerivAt_term n t x)
    (HasDerivAt.fun_sum fun n _ => ?_)
  rw [← neg_mul]
  exact (G3_hasDerivAt_term n t x).mul_const _

theorem integral_Pol_horizontal (u t a b : ℝ) :
    ∫ x in a..b, Pol u ((x : ℂ) + (t : ℂ) * Complex.I) =
      Dol u ((a : ℂ) + (t : ℂ) * Complex.I) - Dol u ((b : ℂ) + (t : ℂ) * Complex.I) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => -Dol u ((y : ℂ) + (t : ℂ) * Complex.I))
    (f' := fun x : ℝ => Pol u ((x : ℂ) + (t : ℂ) * Complex.I)) (a := a) (b := b)
    (fun x _ => by simpa using (G3_hasDerivAt_Dol u t x).fun_neg)
    ((continuous_Pol_horizontal u t).intervalIntegrable a b)
  rw [h]
  ring

theorem G3_norm_cpow_two (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))‖ = ((n : ℝ) ^ 2)⁻¹ := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  have : (-((2 : ℂ) + (t : ℂ) * Complex.I)).re = -((2 : ℕ) : ℝ) := by simp
  rw [this, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]

theorem G3_coef_bound (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n / Real.log n ∧
      ArithmeticFunction.vonMangoldt n / Real.log n ≤ 1 :=
  ⟨div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n),
    div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log (Real.log_natCast_nonneg n)⟩

theorem norm_Dol_two_le {u : ℝ} (hu : 1 ≤ u) (t : ℝ) :
    ‖Dol u ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 := by
  unfold Dol taper
  set A := ⌊Real.exp u⌋₊ with hA
  set B := ⌊Real.exp (u + u)⌋₊ with hB
  set g : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n / Real.log n * ((n : ℝ) ^ 2)⁻¹
    with hg
  have hu0 : 0 < u := by linarith
  have hAB : A ≤ B := Nat.floor_le_floor (Real.exp_le_exp.mpr (by linarith))
  have hB1 : 1 ≤ B := by
    rw [hB, Nat.one_le_floor_iff]
    exact Real.one_le_exp (by linarith)
  have h1 : ∀ n ∈ Finset.Icc 1 A, ‖(n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
      ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ)‖ ≤ g n := by
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    obtain ⟨c0, _⟩ := G3_coef_bound n
    rw [norm_mul, G3_norm_cpow_two n hn1, Complex.norm_real, Real.norm_of_nonneg c0, hg, mul_comm]
  have h2 : ∀ n ∈ Finset.Ioc A B, ‖(n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
      ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ) *
        (((u + u - Real.log n) / u : ℝ) : ℂ)‖ ≤ g n := by
    intro n hn
    obtain ⟨hAn, hnB⟩ := Finset.mem_Ioc.mp hn
    have hn1 : 1 ≤ n := by omega
    obtain ⟨c0, _⟩ := G3_coef_bound n
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlow : u < Real.log n := by
      rw [Real.lt_log_iff_exp_lt hnpos]
      have := Nat.lt_floor_add_one (Real.exp u)
      have h' : ((A : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hAn
      linarith
    have hhigh : Real.log n ≤ u + u := by
      rw [Real.log_le_iff_le_exp hnpos]
      have h' : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnB
      exact h'.trans (Nat.floor_le (Real.exp_pos _).le)
    have w0 : 0 ≤ (u + u - Real.log n) / u := div_nonneg (by linarith) hu0.le
    have w1 : (u + u - Real.log n) / u ≤ 1 := by
      rw [div_le_one hu0]; linarith
    rw [norm_mul, norm_mul, G3_norm_cpow_two n hn1, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg c0, Real.norm_of_nonneg w0, hg]
    have hp : 0 ≤ ((n : ℝ) ^ 2)⁻¹ * (ArithmeticFunction.vonMangoldt n / Real.log n) := by
      positivity
    calc ((n : ℝ) ^ 2)⁻¹ * (ArithmeticFunction.vonMangoldt n / Real.log n) *
          ((u + u - Real.log n) / u)
        ≤ ((n : ℝ) ^ 2)⁻¹ * (ArithmeticFunction.vonMangoldt n / Real.log n) * 1 :=
          mul_le_mul_of_nonneg_left w1 hp
      _ = _ := by ring
  have hIcc : Finset.Icc 1 A = Finset.Ioc 0 A := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsub : Finset.Ioo 1 (B + 1) ⊆ Finset.Ioc 0 B := by
    intro n hn; simp only [Finset.mem_Ioo, Finset.mem_Ioc] at hn ⊢; omega
  have hzero : ∀ n ∈ Finset.Ioc 0 B, n ∉ Finset.Ioo 1 (B + 1) → g n = 0 := by
    intro n hn hn'
    simp only [Finset.mem_Ioo, Finset.mem_Ioc] at hn hn'
    have : n = 1 := by omega
    subst this
    simp [hg]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 A, g n + ∑ n ∈ Finset.Ioc A B, g n :=
        by gcongr <;> exact norm_sum_le_of_le _ (by assumption)
    _ = ∑ n ∈ Finset.Ioc 0 B, g n := by
        rw [hIcc, Finset.sum_Ioc_consecutive _ (Nat.zero_le A) hAB]
    _ = ∑ n ∈ Finset.Ioo 1 (B + 1), g n := (Finset.sum_subset hsub hzero).symm
    _ ≤ ∑ n ∈ Finset.Ioo 1 (B + 1), ((n : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun n _ => ?_
        obtain ⟨c0, c1⟩ := G3_coef_bound n
        rw [hg]
        have : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
        calc ArithmeticFunction.vonMangoldt n / Real.log n * ((n : ℝ) ^ 2)⁻¹
            ≤ 1 * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right c1 this
          _ = _ := one_mul _
    _ ≤ 2 / ((1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 1 (B + 1)
    _ = 1 := by norm_num

/-! ## Group 4 (SelbergFormula): pure Mathlib from Groups 2 and 3 -/

theorem right_integral (hRH : RHyp) :
    ∃ K : ℝ, 0 < K ∧ ∀ u t : ℝ, 2 ≤ u → 10 ≤ t → Real.exp (2 * u) ≤ t →
      |∫ x in sig1 u..2, (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) +
          Pol u ((x : ℂ) + (t : ℂ) * Complex.I)).im| ≤
        K * ((‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ + Real.log t + 1) / u + 1) := by
  obtain ⟨K, hK, hpt⟩ := right_pointwise hRH
  refine ⟨2 * K, by positivity, ?_⟩
  intro u t hu ht hTe
  set A := ‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ + Real.log t + 1 with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    positivity
  have hu0 : 0 < u := by linarith
  have hs1 : sig1 u ≤ 3 / 2 := by
    unfold sig1
    have : 2 / u ≤ 1 := by rw [div_le_one hu0]; linarith
    linarith
  have hs1' : 1 / 2 < sig1 u := by
    unfold sig1
    have : 0 < 2 / u := by positivity
    linarith
  have hle : sig1 u ≤ 2 := by linarith
  have hgc : Continuous (fun x : ℝ => K * Real.exp (-((x - 1 / 2) * u / 2)) * A + K) := by
    fun_prop
  have hbound : ∀ x ∈ Set.Ioc (sig1 u) 2,
      ‖(deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) +
          Pol u ((x : ℂ) + (t : ℂ) * Complex.I)).im‖ ≤
        K * Real.exp (-((x - 1 / 2) * u / 2)) * A + K := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (hpt u t x hu ht hTe hx.1.le hx.2)
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -(2 / u) * Real.exp (-((x - 1 / 2) * u / 2)))
      (Real.exp (-((x - 1 / 2) * u / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -((x - 1 / 2) * u / 2)) (-(1 * u / 2)) x :=
      ((((hasDerivAt_id x).sub_const (1 / 2)).mul_const u).div_const 2).neg
    have h2 := (h1.exp).const_mul (-(2 / u))
    convert h2 using 1
    field_simp
  have hint : ∫ x in sig1 u..2, Real.exp (-((x - 1 / 2) * u / 2)) ≤ 2 / u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-((x - 1 / 2) * u / 2)))).intervalIntegrable
        _ _)]
    have e1 : Real.exp (-((sig1 u - 1 / 2) * u / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (sig1 u - 1 / 2) * u / 2 := by
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ sig1 u - 1 / 2) hu0.le
        linarith
      linarith
    have e2 : 0 ≤ (2 / u) * Real.exp (-((2 - 1 / 2) * u / 2)) := by positivity
    have e3 : (2 / u) * Real.exp (-((sig1 u - 1 / 2) * u / 2)) ≤ 2 / u := by
      have : 0 ≤ 2 / u := by positivity
      nlinarith
    linarith
  calc |∫ x in sig1 u..2, (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) +
          Pol u ((x : ℂ) + (t : ℂ) * Complex.I)).im|
      = ‖∫ x in sig1 u..2, (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) +
          Pol u ((x : ℂ) + (t : ℂ) * Complex.I)).im‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in sig1 u..2, (K * Real.exp (-((x - 1 / 2) * u / 2)) * A + K) :=
        intervalIntegral.norm_integral_le_of_norm_le hle (Filter.Eventually.of_forall hbound)
          (hgc.intervalIntegrable _ _)
    _ = K * A * (∫ x in sig1 u..2, Real.exp (-((x - 1 / 2) * u / 2))) + K * (2 - sig1 u) := by
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          intervalIntegrable_const]
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have : ∫ x in sig1 u..2, K * Real.exp (-((x - 1 / 2) * u / 2)) * A =
            K * A * ∫ x in sig1 u..2, Real.exp (-((x - 1 / 2) * u / 2)) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1
          ext x
          ring
        rw [this]
        ring
    _ ≤ K * A * (2 / u) + K * (3 / 2) := by
        have hKA : 0 ≤ K * A := by positivity
        have := mul_le_mul_of_nonneg_left hint hKA
        have h2 : K * (2 - sig1 u) ≤ K * (3 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hK.le
        linarith
    _ ≤ 2 * K * (A / u + 1) := by
        have : K * A * (2 / u) = 2 * K * (A / u) := by ring
        rw [this]
        nlinarith

theorem selberg_Sapprox (hRH : RHyp) :
    ∃ K : ℝ, 0 < K ∧ ∀ u t : ℝ, 2 ≤ u → 10 ≤ t → Real.exp (2 * u) ≤ t → ¬ IsOrd t →
      |Real.pi * Sapprox t - (Dol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)).im| ≤
        K * (‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ / u + Real.log t / u + 1) := by
  obtain ⟨KL, hKL, hL⟩ := left_integral hRH
  obtain ⟨KR, hKR, hR⟩ := right_integral hRH
  refine ⟨KL + 2 * KR + Real.pi + 1, by positivity, ?_⟩
  intro u t hu ht hTe hno
  have hu0 : 0 < u := by linarith
  have hs1' : 1 / 2 < sig1 u := by
    unfold sig1
    have : 0 < 2 / u := by positivity
    linarith
  have hle : sig1 u ≤ 2 := by
    unfold sig1
    have : 2 / u ≤ 1 := by rw [div_le_one hu0]; linarith
    linarith
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; linarith
  have hcont : ContinuousOn (fun x : ℝ => deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
      riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)) (Set.Icc (1 / 2) 2) :=
    continuousOn_logDeriv_horizontal ht0 (fun x hx => zeta_ne_zero_horizontal hRH hno hx.1)
  have hcIm : ContinuousOn (fun x : ℝ => (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
      riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)).im) (Set.Icc (1 / 2) 2) :=
    Complex.continuous_im.comp_continuousOn hcont
  have hPc := continuous_Pol_horizontal u t
  have hI1 : IntervalIntegrable (fun x : ℝ => (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
      riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)).im) volume (1 / 2) (sig1 u) :=
    (hcIm.mono (Set.Icc_subset_Icc le_rfl hle)).intervalIntegrable_of_Icc hs1'.le
  have hI2 : IntervalIntegrable (fun x : ℝ => (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
      riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)).im) volume (sig1 u) 2 :=
    (hcIm.mono (Set.Icc_subset_Icc hs1'.le le_rfl)).intervalIntegrable_of_Icc hle
  have hI3 : IntervalIntegrable (fun x : ℝ => (Pol u ((x : ℂ) + (t : ℂ) * Complex.I)).im)
      volume (sig1 u) 2 :=
    (Complex.continuous_im.comp hPc).intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  have hsum : ∫ x in sig1 u..2, (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) +
          Pol u ((x : ℂ) + (t : ℂ) * Complex.I)).im =
      (∫ x in sig1 u..2, (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)).im) +
        ∫ x in sig1 u..2, (Pol u ((x : ℂ) + (t : ℂ) * Complex.I)).im := by
    rw [← intervalIntegral.integral_add hI2 hI3]
    simp only [Complex.add_im]
  have hPint : ∫ x in sig1 u..2, (Pol u ((x : ℂ) + (t : ℂ) * Complex.I)).im =
      (Dol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)).im -
        (Dol u ((2 : ℂ) + (t : ℂ) * Complex.I)).im := by
    have h1 := Complex.imCLM.intervalIntegral_comp_comm
      (hPc.intervalIntegrable (μ := volume) (sig1 u) 2)
    simp only [Complex.imCLM_apply] at h1
    rw [h1, integral_Pol_horizontal, Complex.sub_im]
    push_cast
    rfl
  have hL' := hL u t hu ht hTe hno
  have hR' := hR u t hu ht hTe
  have harg := Complex.abs_arg_le_pi (riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I))
  have hD2 : |(Dol u ((2 : ℂ) + (t : ℂ) * Complex.I)).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (norm_Dol_two_le (by linarith) t)
  have hkey : Real.pi * Sapprox t - (Dol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)).im =
      (riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)).arg -
        (∫ x in (1 / 2 : ℝ)..sig1 u, (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)).im) -
        (∫ x in sig1 u..2, (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) +
          Pol u ((x : ℂ) + (t : ℂ) * Complex.I)).im) -
        (Dol u ((2 : ℂ) + (t : ℂ) * Complex.I)).im := by
    unfold Sapprox
    rw [← hsplit, ← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul, hsum, hPint]
    ring
  rw [hkey]
  set L := ∫ x in (1 / 2 : ℝ)..sig1 u, (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)).im with hLdef
  set R := ∫ x in sig1 u..2, (deriv riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) +
          Pol u ((x : ℂ) + (t : ℂ) * Complex.I)).im with hRdef
  set a := (riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)).arg with hadef
  set d := (Dol u ((2 : ℂ) + (t : ℂ) * Complex.I)).im with hddef
  set p := ‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ with hpdef
  have hp0 : 0 ≤ p := norm_nonneg _
  have hlt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  set B := p / u + Real.log t / u + 1 with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ p / u := by positivity
    have : 0 ≤ Real.log t / u := by positivity
    linarith
  have hAu : (p + Real.log t + 1) / u ≤ B := by
    have : 1 / u ≤ 1 := by rw [div_le_one hu0]; linarith
    rw [add_div, add_div]
    linarith
  have hL2 : |L| ≤ KL * B := by
    calc |L| ≤ KL * (p + Real.log t + 1) / u := hL'
      _ = KL * ((p + Real.log t + 1) / u) := by ring
      _ ≤ KL * B := mul_le_mul_of_nonneg_left hAu hKL.le
  have hR2 : |R| ≤ KR * (B + 1) :=
    hR'.trans (mul_le_mul_of_nonneg_left (by linarith) hKR.le)
  have htri : |a - L - R - d| ≤ |a| + |L| + |R| + |d| := by
    have h1 := abs_sub (a - L - R) d
    have h2 := abs_sub (a - L) R
    have h3 := abs_sub a L
    linarith
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  calc |a - L - R - d| ≤ |a| + |L| + |R| + |d| := htri
    _ ≤ Real.pi + KL * B + KR * (B + 1) + 1 := by linarith
    _ ≤ (KL + 2 * KR + Real.pi + 1) * B := by
        nlinarith [mul_le_mul_of_nonneg_left hB1 hKR.le, mul_le_mul_of_nonneg_left hB1 hpi]

/-! ## Group 5 helpers: Mertens chain (adapted from a verified module) -/
namespace G5Mertens.WTJ
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem prime_log_div_bounded_error :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p - log x| ≤ C := by
  refine ⟨log 4 + 6 + E₁, by positivity [E₁.nonneg], fun x hx => ?_⟩
  rw [Nat.primesLE_eq_filter_Ioc_zero]
  change |E₁p x| ≤ log 4 + 6 + E₁
  have hlog : 0 ≤ log 4 := by positivity
  exact abs_le.mpr
    ⟨by linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx],
     by linarith [E₁Λ.le hx, E₁p.le_E₁Λ x, E₁.nonneg]⟩

end G5Mertens.WTJ
namespace G5Mertens.ES.Mertens

open Finset Real

/-- The set of primes `p ≤ x`. -/
def G5primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime

@[simp]
theorem mem_G5primesUpTo {p x : ℕ} : p ∈ G5primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [G5primesUpTo, and_comm]

/-- The sum `∑_{p ≤ x} 1/p`. -/
noncomputable def primeReciprocalSum (x : ℕ) : ℝ :=
  (G5primesUpTo x).sum fun p => 1 / (p : ℝ)

end G5Mertens.ES.Mertens
namespace G5Mertens.ES
open Finset

theorem sum_Ioc_eq_prefix_sub (c : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (∑ j ∈ Ioc m n, c j) =
      (∑ j ∈ Icc 0 n, c j) - (∑ j ∈ Icc 0 m, c j) := by
  have hsplit : (∑ j ∈ Icc 0 n, c j) =
      (∑ j ∈ Icc 0 m, c j) + (∑ j ∈ Ioc m n, c j) := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (f := c) (Nat.zero_le n),
      ← Finset.add_sum_Ioc_eq_sum_Icc (f := c) (Nat.zero_le m),
      ← Finset.sum_Ioc_consecutive c (Nat.zero_le m) hmn]
    ring
  linarith
end G5Mertens.ES
namespace G5Mertens.ES.Mertens

open Filter MeasureTheory Real Set
open scoped Topology

theorem hasDerivAt_neg_inv_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => -(log t)⁻¹) (x⁻¹ / (log x) ^ 2) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : log x ≠ 0 := (log_pos hx).ne'
  refine ((Real.hasDerivAt_log hx0).inv hl0).neg.congr_deriv ?_
  simp [div_eq_mul_inv]

theorem inv_log_tendsto_zero :
    Tendsto (fun t : ℝ => -(log t)⁻¹) atTop (𝓝 0) := by
  simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg

theorem integrableOn_inv_div_log_sq_Ioi {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t : ℝ => t⁻¹ / (log t) ^ 2) (Ioi x) := by
  apply integrableOn_Ioi_deriv_of_nonneg' (g := fun t : ℝ => -(log t)⁻¹)
    (l := 0) (fun t ht => hasDerivAt_neg_inv_log (hx.trans_le ht))
    (fun t ht => div_nonneg (inv_nonneg.mpr (zero_lt_one.trans (hx.trans ht)).le)
      (sq_nonneg _)) inv_log_tendsto_zero

theorem integral_inv_div_log_sq_Ioi {x : ℝ} (hx : 1 < x) :
    (∫ t in Ioi x, t⁻¹ / (log t) ^ 2) = 1 / log x := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun t : ℝ => -(log t)⁻¹)
    (l := 0) (fun t ht => hasDerivAt_neg_inv_log (hx.trans_le ht))
    (fun t ht => div_nonneg (inv_nonneg.mpr (zero_lt_one.trans (hx.trans ht)).le)
      (sq_nonneg _)) inv_log_tendsto_zero
  simpa using h

theorem integral_interval_sub_Ioi {f : ℝ → ℝ} {a x : ℝ}
    (hf : IntegrableOn f (Ioi a)) (hx : a ≤ x) :
    (∫ t in a..x, f t) - (∫ t in Ioi a, f t) = -(∫ t in Ioi x, f t) := by
  have hdisj : Disjoint (Ioc a x) (Ioi x) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    exact (not_lt_of_ge ht.2) ht'
  have h := setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hx))
  rw [Ioc_union_Ioi_eq_Ioi hx] at h
  rw [intervalIntegral.integral_of_le hx]
  linarith

end G5Mertens.ES.Mertens
namespace G5Mertens.ES.Mertens

open Finset Real
open scoped BigOperators
theorem mertensFirst :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ G5primesUpTo ⌊x⌋₊, log p / p) - log x| ≤ C := by
  obtain ⟨C,hC,hh⟩ := G5Mertens.WTJ.prime_log_div_bounded_error
  refine ⟨C,hC, fun x hx => ?_⟩
  have heq : G5primesUpTo ⌊x⌋₊ = Nat.primesLE ⌊x⌋₊ := by
    ext q
    simp [Nat.mem_primesLE, and_comm]
  rw [heq]
  exact hh x (by linarith)
/-- `B₁(x) = ∑_{p ≤ x} log p / p`. -/
noncomputable def primeLogReciprocal (x : ℝ) : ℝ := ∑ p ∈ G5primesUpTo ⌊x⌋₊, log p / p

/-- The remainder `R(x) = B₁(x) - log x` in Mertens' first theorem. -/
noncomputable def mertensRemainder (x : ℝ) : ℝ := primeLogReciprocal x - log x

/-- `R(x) = B₁(x) - log x` is bounded on `[2, ∞)`. -/
theorem mertensRemainder_bound :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → |mertensRemainder x| ≤ C :=
  mertensFirst

/-- Express `B₁(x)` as a sum over primes up to the given bound. -/
theorem primeLogReciprocal_eq_sum_Icc (x : ℝ) :
    primeLogReciprocal x =
      ∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime then log (n : ℝ) / n else 0 := by
  rw [primeLogReciprocal, G5primesUpTo, sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_range, mem_Icc]
  omega

theorem measurable_primeLogReciprocal : Measurable primeLogReciprocal :=
  (measurable_of_countable
    (fun N : ℕ => ∑ p ∈ G5primesUpTo N, log (p : ℝ) / p)).comp Nat.measurable_floor

theorem measurable_mertensRemainder : Measurable mertensRemainder :=
  measurable_primeLogReciprocal.sub measurable_log

end G5Mertens.ES.Mertens

/-! ## Mertens' second theorem

Abel summation against `B₁` gives
`∑_{p ≤ x} 1/p = B₁(x)/log x + ∫_2^x B₁(t)/(t (log t)²) dt`.
Writing `B₁(t) = log t + R(t)` with `R` bounded, the error integral converges
with tail `O(1/log x)`, so `∑_{p ≤ x} 1/p = log log x + B + O(1/log x)`.
-/

namespace G5Mertens.ES.Mertens

open Filter Finset MeasureTheory Real
open scoped BigOperators

/-- A function dominated by `C / (t (log t)²)` has tail integral at most `C / log x`. -/
theorem norm_integral_Ioi_le_div_log {f : ℝ → ℝ} {x C : ℝ} (hx : 1 < x)
    (hbound : ∀ t ∈ Set.Ioi x, ‖f t‖ ≤ C * (t⁻¹ / (log t) ^ 2)) :
    ‖∫ t in Set.Ioi x, f t‖ ≤ C / log x := by
  have hk : IntegrableOn (fun t : ℝ => t⁻¹ / (log t) ^ 2) (Set.Ioi x) volume :=
    integrableOn_inv_div_log_sq_Ioi hx
  have hCk : IntegrableOn (fun t : ℝ => C * (t⁻¹ / (log t) ^ 2)) (Set.Ioi x) volume :=
    hk.const_mul C
  calc
    ‖∫ t in Set.Ioi x, f t‖ ≤ ∫ t in Set.Ioi x, C * (t⁻¹ / (log t) ^ 2) := by
      apply MeasureTheory.norm_integral_le_of_norm_le hCk
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hbound t ht
    _ = C * ∫ t in Set.Ioi x, t⁻¹ / (log t) ^ 2 := by rw [integral_const_mul]
    _ = C / log x := by rw [integral_inv_div_log_sq_Ioi hx]; ring

/-- `(1 / log t)' = -1 / (t (log t)²)`. -/
theorem hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => (log u)⁻¹) (-(t⁻¹ / (log t) ^ 2)) t := by
  convert (hasDerivAt_neg_inv_log ht).neg using 1
  ext u
  simp
/-- Abel summation against `B₁`:
`∑_{p ≤ x} 1/p = B₁(x)/log x + ∫_2^x B₁(t)/(t (log t)²) dt`. -/
theorem primeReciprocalSum_abel {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum ⌊x⌋₊ =
      primeLogReciprocal x / log x +
        ∫ t in (2 : ℝ)..x, primeLogReciprocal t / (t * (log t) ^ 2) := by
  let c : ℕ → ℝ := fun n => if n.Prime then log (n : ℝ) / n else 0
  let f : ℝ → ℝ := fun u => (log u)⁻¹
  have hderiv : ∀ t : ℝ, 1 < t → deriv f t = -(t⁻¹ / (log t) ^ 2) :=
    fun t ht => (hasDerivAt_inv_log ht).deriv
  have hf : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t :=
    fun t ht => (hasDerivAt_inv_log (by linarith [ht.1])).differentiableAt
  have hfi : IntegrableOn (deriv f) (Set.Icc 2 x) := by
    have hc : ContinuousOn (fun t : ℝ => -(t⁻¹ / (log t) ^ 2)) (Set.Icc 2 x) := by
      have hlog : ContinuousOn log (Set.Icc 2 x) := fun t ht =>
        (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
      refine (((continuousOn_id' _).inv₀ fun t ht => ?_).div (hlog.pow 2) fun t ht => ?_).neg
      · exact (show (0 : ℝ) < t by linarith [ht.1]).ne'
      · exact pow_ne_zero 2 (log_pos (by linarith [ht.1])).ne'
    exact hc.integrableOn_Icc.congr_fun
      (fun t ht => (hderiv t (by linarith [ht.1])).symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul c (by norm_num : (0 : ℝ) ≤ 2) hx hf hfi
  have hfloor : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  simp only [Nat.floor_ofNat] at h
  rw [sum_Ioc_eq_prefix_sub (fun n => f n * c n) hfloor] at h
  have hinit : (∑ n ∈ Icc (0 : ℕ) 2, f n * c n) = f 2 * ∑ n ∈ Icc (0 : ℕ) 2, c n := by
    norm_num [c, Finset.sum_Icc_succ_top]
  have hB : ∀ t : ℝ, (∑ n ∈ Icc 0 ⌊t⌋₊, c n) = primeLogReciprocal t :=
    fun t => (primeLogReciprocal_eq_sum_Icc t).symm
  have hsum : (∑ n ∈ Icc 0 ⌊x⌋₊, f n * c n) = primeReciprocalSum ⌊x⌋₊ := by
    unfold primeReciprocalSum G5primesUpTo
    have hset : range (⌊x⌋₊ + 1) = Icc 0 ⌊x⌋₊ := by
      ext n
      simp only [mem_range, mem_Icc]
      omega
    rw [hset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hp : n.Prime
    · have hl : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simp only [c, f, hp, ite_true]
      field_simp
    · simp [c, hp]
  rw [hinit, hsum] at h
  simp_rw [hB] at h
  rw [← intervalIntegral.integral_of_le hx] at h
  have hint : -(∫ t in (2 : ℝ)..x, deriv f t * primeLogReciprocal t) =
      ∫ t in (2 : ℝ)..x, primeLogReciprocal t / (t * (log t) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hl0 : log t ≠ 0 := (log_pos ht1).ne'
    simp only [hderiv t ht1]
    field_simp
  have hfx : f x * primeLogReciprocal x = primeLogReciprocal x / log x := by
    simp only [f]; ring
  linarith

/-- The integrand `R(t) / (t (log t)²)` of the remainder in Mertens' second theorem. -/
noncomputable def mertensKernel (t : ℝ) : ℝ := mertensRemainder t * (t⁻¹ / (log t) ^ 2)

theorem measurable_mertensKernel : Measurable mertensKernel :=
  measurable_mertensRemainder.mul (measurable_inv.div (measurable_log.pow_const 2))

/-- `|R(t) / (t (log t)²)| ≤ C / (t (log t)²)` whenever `|R(t)| ≤ C`. -/
theorem norm_mertensKernel_le {C t : ℝ} (ht : 0 ≤ t) (hR : |mertensRemainder t| ≤ C) :
    ‖mertensKernel t‖ ≤ C * (t⁻¹ / (log t) ^ 2) := by
  have hpos : 0 ≤ t⁻¹ / (log t) ^ 2 := by positivity
  rw [Real.norm_eq_abs, mertensKernel, abs_mul, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right hR hpos

/-- The error integral `∫_2^∞ R(t) / (t (log t)²) dt` converges. -/
theorem integrableOn_mertensKernel : IntegrableOn mertensKernel (Set.Ioi 2) := by
  obtain ⟨C, _, hR⟩ := mertensRemainder_bound
  have hg : IntegrableOn (fun t : ℝ => C * (t⁻¹ / (log t) ^ 2)) (Set.Ioi 2) :=
    (integrableOn_inv_div_log_sq_Ioi (by norm_num)).const_mul C
  refine hg.mono' measurable_mertensKernel.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : (2 : ℝ) ≤ t := le_of_lt ht
  exact norm_mertensKernel_le (by linarith) (hR t ht2)

/-- The constant `B` in `∑_{p ≤ x} 1/p = log log x + B + O(1/log x)`. -/
noncomputable def mertensSecondConstant : ℝ :=
  1 - log (log 2) + ∫ t in Set.Ioi (2 : ℝ), mertensKernel t

/-- The remainder in Mertens' second theorem:
`∑_{p ≤ x} 1/p - log log x - B = R(x)/log x - ∫_x^∞ R(t)/(t (log t)²) dt`. -/
theorem mertensSecond_error_eq {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum ⌊x⌋₊ - (log (log x) + mertensSecondConstant) =
      mertensRemainder x / log x - ∫ t in Set.Ioi x, mertensKernel t := by
  have hlx : 0 < log x := log_pos (by linarith)
  have hlog : ContinuousOn log (Set.Icc 2 x) := fun t ht =>
    (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
  have hK : IntervalIntegrable mertensKernel volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      (integrableOn_mertensKernel.mono_set Set.Ioc_subset_Ioi_self)
  have hL : IntervalIntegrable (fun t : ℝ => t⁻¹ / log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    refine ((continuousOn_id' _).inv₀ fun t ht => ?_).div hlog fun t ht => ?_
    · exact (show (0 : ℝ) < t by linarith [ht.1]).ne'
    · exact (log_pos (by linarith [ht.1])).ne'
  have hsplit : (∫ t in (2 : ℝ)..x, primeLogReciprocal t / (t * (log t) ^ 2)) =
      (∫ t in (2 : ℝ)..x, t⁻¹ / log t) + ∫ t in (2 : ℝ)..x, mertensKernel t := by
    rw [← intervalIntegral.integral_add hL hK]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl0 : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    simp only [mertensKernel, mertensRemainder]
    field_simp
    ring
  have hloglog : (∫ t in (2 : ℝ)..x, t⁻¹ / log t) = log (log x) - log (log 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hL
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl0 : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    exact (Real.hasDerivAt_log ht0).log hl0
  have htail := integral_interval_sub_Ioi integrableOn_mertensKernel hx
  have hBx : primeLogReciprocal x / log x = 1 + mertensRemainder x / log x := by
    unfold mertensRemainder
    field_simp
    ring
  rw [primeReciprocalSum_abel hx, hsplit, hloglog, hBx]
  unfold mertensSecondConstant
  linarith

/-- Mertens' second theorem: `∑_{p ≤ x} 1/p = log log x + B + O(1/log x)`. -/
theorem mertensSecond :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (log (log x) + mertensSecondConstant)| ≤ C / log x := by
  obtain ⟨C, hC, hR⟩ := mertensRemainder_bound
  refine ⟨2 * C, by positivity, fun x hx => ?_⟩
  have hlx : 0 < log x := log_pos (by linarith)
  rw [mertensSecond_error_eq hx]
  have h1 : |mertensRemainder x / log x| ≤ C / log x := by
    rw [abs_div, abs_of_pos hlx]
    exact div_le_div_of_nonneg_right (hR x hx) hlx.le
  have h2 : ‖∫ t in Set.Ioi x, mertensKernel t‖ ≤ C / log x :=
    norm_integral_Ioi_le_div_log (by linarith) fun t ht =>
      norm_mertensKernel_le (by linarith [ht.out]) (hR t (hx.trans ht.out.le))
  rw [Real.norm_eq_abs] at h2
  calc
    _ ≤ |mertensRemainder x / log x| + |∫ t in Set.Ioi x, mertensKernel t| := abs_sub _ _
    _ ≤ C / log x + C / log x := add_le_add h1 h2
    _ = 2 * C / log x := by ring

end G5Mertens.ES.Mertens

/-! ## Group 5 (Mertens): pure Mathlib -/

theorem sum_log_div_prime_le :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ N : ℕ,
      ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (N : ℝ) + c := by
  refine ⟨Real.log 4 + 4, by positivity, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : primesUpTo 0 = ∅ := by
      ext p
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
        iff_false, not_and]
      intro hp hpr
      have : p = 0 := by omega
      exact Nat.not_prime_zero (this ▸ hpr)
    rw [h0, Finset.sum_empty]
    simp only [Nat.cast_zero, Real.log_zero, zero_add]
    positivity
  · have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 := G5Mertens.WTJ.E₁p.le_E₁Λ (N : ℝ)
    have h2 := G5Mertens.WTJ.E₁Λ.le hx
    have hset : primesUpTo N = (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter Nat.Prime := by
      rw [Nat.floor_natCast]
      ext p
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2.pos, by omega⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨by omega, h2⟩⟩
    unfold G5Mertens.WTJ.E₁p at h1
    rw [hset]
    linarith

end MGWLS
