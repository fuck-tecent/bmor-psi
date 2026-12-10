import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Base

/-! Copied (KTM) from KcTargetThm113SmallRadical/Major/Sep.lean (author KUH3), namespace changed.
KUH3: proof of `SepStmt`, the discrete form of (4.5) in Section 4, Step 3
of Karalis-Cleveland.

In the variable `u = log w` the function `ee (Λ e^u)` is multiplied by a smooth cutoff `rho`
equal to `1` on `[0, log 16]` and vanishing outside `(-1, log 16 + 1)`, and expanded in a
Fourier series on the period interval `[-2, log 16 + 2]`. Two integrations by parts
(`fourierCoeffOn_of_hasDerivAt`) give the decay `(1 + |Λ|)² / n²` of the coefficients; then the
series converges pointwise (`has_pointwise_sum_fourier_series_of_summable`). -/

noncomputable section
open MeasureTheory

namespace KcSec10.MajW

/-- Step 3 of Section 4: on [1,16], ee(Λ w) is a Fourier series in w^{iτ_n} with decaying coefficients. -/
def SepStmt : Prop :=
  ∃ CF : ℝ, 0 < CF ∧ ∀ Λ : ℝ, ∃ (τ : ℤ → ℝ) (c : ℤ → ℂ),
    (∀ n : ℤ, |τ n| ≤ CF * |(n : ℝ)|) ∧
    (∀ n : ℤ, ‖c n‖ ≤ CF * (1 + |Λ|) ^ 2 / (1 + (n : ℝ) ^ 2)) ∧
    ∀ w : ℝ, 1 ≤ w → w ≤ 16 →
      HasSum (fun n : ℤ => c n * ((w : ℂ) ^ (Complex.I * (τ n : ℂ)))) (KcMaj.ee (Λ * w))

namespace SepAux

/-- Left end of the period interval. -/
def a0 : ℝ := -2

/-- Length of the period interval. -/
def P0 : ℝ := Real.log 16 + 4

theorem log16_nonneg : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)

theorem P0_pos : 0 < P0 := by unfold P0; linarith [log16_nonneg]

/-- The cutoff. -/
def rho (u : ℝ) : ℝ :=
  Real.smoothTransition (u + 1) * Real.smoothTransition (Real.log 16 + 1 - u)

theorem rho_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rho := by
  unfold rho
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  exact (h.comp (contDiff_id.add contDiff_const)).mul
    (h.comp (contDiff_const.sub contDiff_id))

theorem rho_le (u : ℝ) : |rho u| ≤ 1 := by
  unfold rho
  rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  calc _ ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem rho_zero_left {u : ℝ} (hu : u ≤ -1) : rho u = 0 := by
  unfold rho
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem rho_zero_right {u : ℝ} (hu : Real.log 16 + 1 ≤ u) : rho u = 0 := by
  unfold rho
  rw [Real.smoothTransition.zero_of_nonpos (x := Real.log 16 + 1 - u) (by linarith), mul_zero]

theorem rho_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Real.log 16) : rho u = 1 := by
  unfold rho
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem drho_zero_left {u : ℝ} (hu : u < -1) : deriv rho u = 0 := by
  have h : rho =ᶠ[nhds u] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hu] with v hv
    exact rho_zero_left (le_of_lt hv)
  rw [h.deriv_eq, deriv_const]

theorem drho_zero_right {u : ℝ} (hu : Real.log 16 + 1 < u) : deriv rho u = 0 := by
  have h : rho =ᶠ[nhds u] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact rho_zero_right (le_of_lt hv)
  rw [h.deriv_eq, deriv_const]

theorem rho_diff : Differentiable ℝ rho := rho_contDiff.differentiable (by simp)

theorem drho_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv rho) :=
  (contDiff_infty_iff_deriv.mp rho_contDiff).2

theorem drho_diff : Differentiable ℝ (deriv rho) := drho_contDiff.differentiable (by simp)

theorem ddrho_cont : Continuous (deriv (deriv rho)) :=
  drho_contDiff.continuous_deriv (by simp)

theorem drho_cont : Continuous (deriv rho) := drho_contDiff.continuous

/-- `E u = 2 π i Λ e^u`, the logarithmic derivative of `ee (Λ e^u)`. -/
def E (Λ u : ℝ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((Λ * Real.exp u : ℝ) : ℂ)

/-- `g u = ee (Λ e^u)`. -/
def g (Λ u : ℝ) : ℂ := KcMaj.ee (Λ * Real.exp u)

theorem hasDerivAt_inner (Λ u : ℝ) : HasDerivAt (fun v : ℝ => ((Λ * Real.exp v : ℝ) : ℂ))
    ((Λ * Real.exp u : ℝ) : ℂ) u :=
  ((Real.hasDerivAt_exp u).const_mul Λ).ofReal_comp

theorem hasDerivAt_g (Λ u : ℝ) : HasDerivAt (g Λ) (g Λ u * E Λ u) u := by
  have h := ((hasDerivAt_inner Λ u).const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  unfold g KcMaj.ee E
  exact h

theorem hasDerivAt_E (Λ u : ℝ) : HasDerivAt (E Λ) (E Λ u) u := by
  unfold E
  exact (hasDerivAt_inner Λ u).const_mul (2 * (Real.pi : ℂ) * Complex.I)

theorem norm_g (Λ u : ℝ) : ‖g Λ u‖ = 1 := KcMaj.ee_size _

theorem norm_E (Λ u : ℝ) : ‖E Λ u‖ = 2 * Real.pi * (|Λ| * Real.exp u) := by
  unfold E
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos u),
    abs_of_pos Real.pi_pos, Complex.norm_two]
  ring

theorem continuous_g (Λ : ℝ) : Continuous (g Λ) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_g Λ u).continuousAt

theorem continuous_E (Λ : ℝ) : Continuous (E Λ) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_E Λ u).continuousAt

/-- The periodised function and its first two derivatives. -/
def h (Λ u : ℝ) : ℂ := (rho u : ℂ) * g Λ u

def h1 (Λ u : ℝ) : ℂ := (((deriv rho u : ℝ) : ℂ) + (rho u : ℂ) * E Λ u) * g Λ u

def h2 (Λ u : ℝ) : ℂ :=
  (((deriv (deriv rho) u : ℝ) : ℂ) + 2 * ((deriv rho u : ℝ) : ℂ) * E Λ u + (rho u : ℂ) * E Λ u ^ 2 +
    (rho u : ℂ) * E Λ u) * g Λ u

theorem hasDerivAt_h (Λ u : ℝ) : HasDerivAt (h Λ) (h1 Λ u) u := by
  have hr : HasDerivAt (fun v => (rho v : ℂ)) ((deriv rho u : ℝ) : ℂ) u :=
    (rho_diff u).hasDerivAt.ofReal_comp
  have := hr.mul (hasDerivAt_g Λ u)
  refine this.congr_deriv ?_
  unfold h1
  ring

theorem hasDerivAt_h1 (Λ u : ℝ) : HasDerivAt (h1 Λ) (h2 Λ u) u := by
  have hr : HasDerivAt (fun v => (rho v : ℂ)) ((deriv rho u : ℝ) : ℂ) u :=
    (rho_diff u).hasDerivAt.ofReal_comp
  have hr1 : HasDerivAt (fun v => ((deriv rho v : ℝ) : ℂ)) ((deriv (deriv rho) u : ℝ) : ℂ) u :=
    (drho_diff u).hasDerivAt.ofReal_comp
  have := (hr1.add (hr.mul (hasDerivAt_E Λ u))).mul (hasDerivAt_g Λ u)
  refine this.congr_deriv ?_
  simp only [h2, Pi.add_apply, Pi.mul_apply]
  ring

theorem continuous_h (Λ : ℝ) : Continuous (h Λ) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_h Λ u).continuousAt

theorem continuous_h1 (Λ : ℝ) : Continuous (h1 Λ) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_h1 Λ u).continuousAt

theorem continuous_h2 (Λ : ℝ) : Continuous (h2 Λ) := by
  have c0 : Continuous fun u => (rho u : ℂ) :=
    Complex.continuous_ofReal.comp rho_diff.continuous
  have c1 : Continuous fun u => ((deriv rho u : ℝ) : ℂ) := Complex.continuous_ofReal.comp drho_cont
  have c2 : Continuous fun u => ((deriv (deriv rho) u : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ddrho_cont
  have cE := continuous_E Λ
  have cg := continuous_g Λ
  unfold h2
  exact ((((c2.add ((continuous_const.mul c1).mul cE)).add (c0.mul (cE.pow 2))).add
    (c0.mul cE)).mul cg)

theorem a0_lt : a0 < -1 := by unfold a0; norm_num

theorem b0_gt : Real.log 16 + 1 < a0 + P0 := by unfold a0 P0; linarith

theorem h_left (Λ : ℝ) : h Λ a0 = 0 := by
  unfold h; rw [rho_zero_left a0_lt.le]; simp

theorem h_right (Λ : ℝ) : h Λ (a0 + P0) = 0 := by
  unfold h; rw [rho_zero_right b0_gt.le]; simp

theorem h1_left (Λ : ℝ) : h1 Λ a0 = 0 := by
  unfold h1; rw [rho_zero_left a0_lt.le, drho_zero_left a0_lt]; simp

theorem h1_right (Λ : ℝ) : h1 Λ (a0 + P0) = 0 := by
  unfold h1; rw [rho_zero_right b0_gt.le, drho_zero_right b0_gt]; simp

theorem hab : a0 < a0 + P0 := lt_add_of_pos_right a0 P0_pos

/-- Trivial bound for a Fourier coefficient on the period interval. -/
theorem coeff_le (f : ℝ → ℂ) (M : ℝ) (hM : ∀ x ∈ Set.Icc a0 (a0 + P0), ‖f x‖ ≤ M) (n : ℤ) :
    ‖fourierCoeffOn hab f n‖ ≤ M := by
  rw [fourierCoeffOn_eq_integral, norm_smul, add_sub_cancel_left]
  have hI : ‖∫ x in a0..a0 + P0, fourier (-n) (x : AddCircle P0) • f x‖ ≤ M * |a0 + P0 - a0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le hab.le] at hx
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact hM x ⟨hx.1.le, hx.2⟩
  rw [add_sub_cancel_left, abs_of_pos P0_pos] at hI
  have hP := P0_pos
  rw [norm_div, norm_one, Real.norm_eq_abs, abs_of_pos hP]
  calc 1 / P0 * ‖∫ x in a0..a0 + P0, fourier (-n) (x : AddCircle P0) • f x‖
      ≤ 1 / P0 * (M * P0) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = M := by field_simp

/-- One integration by parts. -/
theorem coeff_ibp (f f' : ℝ → ℂ) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (h0 : f a0 = 0) (h1' : f (a0 + P0) = 0) {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeffOn hab f n‖ ≤ P0 / (2 * Real.pi * |(n : ℝ)|) * ‖fourierCoeffOn hab f' n‖ := by
  rw [fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => hd x) (hc.intervalIntegrable _ _), h0, h1',
    sub_self, mul_zero, zero_sub,
    show ((a0 + P0 : ℝ) : ℂ) - (a0 : ℂ) = (P0 : ℂ) by push_cast; ring]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have habs : 0 < |(n : ℝ)| := abs_pos.mpr hn'
  have hnorm : ‖(-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))‖ = 2 * Real.pi * |(n : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two, Complex.norm_intCast]
    ring
  rw [norm_mul, norm_neg, norm_mul, norm_div, norm_one, hnorm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos P0_pos]
  have : 0 < 2 * Real.pi * |(n : ℝ)| := by positivity
  rw [div_mul_eq_mul_div, one_mul]
  apply le_of_eq
  ring

theorem drho_bounds : ∃ R : ℝ, 1 ≤ R ∧ ∀ x ∈ Set.Icc a0 (a0 + P0),
    |deriv rho x| ≤ R ∧ |deriv (deriv rho) x| ≤ R := by
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := a0) (b := a0 + P0)).exists_bound_of_continuousOn
    drho_cont.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := a0) (b := a0 + P0)).exists_bound_of_continuousOn
    ddrho_cont.continuousOn
  refine ⟨1 + |C1| + |C2|, by linarith [abs_nonneg C1, abs_nonneg C2], fun x hx => ⟨?_, ?_⟩⟩
  · have := hC1 x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C1, abs_nonneg C2]
  · have := hC2 x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C2, abs_nonneg C1]

/-- `B = 2 π e^{a0 + P0}` bounds `|E| / |Λ|` on the period interval. -/
def B0 : ℝ := 2 * Real.pi * Real.exp (a0 + P0)

theorem B0_nonneg : 0 ≤ B0 := by unfold B0; positivity

theorem norm_E_le (Λ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc a0 (a0 + P0)) :
    ‖E Λ x‖ ≤ B0 * |Λ| := by
  rw [norm_E]
  unfold B0
  have h1 : Real.exp x ≤ Real.exp (a0 + P0) := Real.exp_le_exp.mpr hx.2
  have h2 : |Λ| * Real.exp x ≤ |Λ| * Real.exp (a0 + P0) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg Λ)
  nlinarith [Real.pi_pos]

theorem norm_ofReal' (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

theorem norm_h_le (Λ : ℝ) (x : ℝ) : ‖h Λ x‖ ≤ 1 := by
  unfold h
  rw [norm_mul, norm_g, mul_one, norm_ofReal']
  exact rho_le x

theorem norm_h2_le {R : ℝ} (hR1 : 1 ≤ R)
    (hR : ∀ x ∈ Set.Icc a0 (a0 + P0), |deriv rho x| ≤ R ∧ |deriv (deriv rho) x| ≤ R)
    (Λ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc a0 (a0 + P0)) :
    ‖h2 Λ x‖ ≤ R * (1 + 2 * B0) ^ 2 * (1 + |Λ|) ^ 2 := by
  unfold h2
  rw [norm_mul, norm_g, mul_one]
  set e := ‖E Λ x‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have heB : e ≤ B0 * |Λ| := norm_E_le Λ hx
  have hr := rho_le x
  obtain ⟨h1, h2'⟩ := hR x hx
  have t1 : ‖((deriv (deriv rho) x : ℝ) : ℂ)‖ ≤ R := by rw [norm_ofReal']; exact h2'
  have t2 : ‖2 * ((deriv rho x : ℝ) : ℂ) * E Λ x‖ ≤ 2 * R * e := by
    rw [norm_mul, norm_mul, norm_ofReal', Complex.norm_two]
    have := mul_le_mul_of_nonneg_right h1 he0
    nlinarith
  have t3 : ‖(rho x : ℂ) * E Λ x ^ 2‖ ≤ e ^ 2 := by
    rw [norm_mul, norm_pow, norm_ofReal', ← he]
    have := mul_le_mul_of_nonneg_right hr (sq_nonneg e)
    linarith
  have t4 : ‖(rho x : ℂ) * E Λ x‖ ≤ e := by
    rw [norm_mul, norm_ofReal', ← he]
    have := mul_le_mul_of_nonneg_right hr he0
    linarith
  have hsum : ‖((deriv (deriv rho) x : ℝ) : ℂ) + 2 * ((deriv rho x : ℝ) : ℂ) * E Λ x +
      (rho x : ℂ) * E Λ x ^ 2 + (rho x : ℂ) * E Λ x‖ ≤ R + 2 * R * e + e ^ 2 + e := by
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add t1 t2)) t3)) t4
  refine hsum.trans ?_
  have hy : 1 + 2 * e ≤ (1 + 2 * B0) * (1 + |Λ|) := by
    have := B0_nonneg
    have := abs_nonneg Λ
    nlinarith
  have hy0 : 0 ≤ 1 + 2 * e := by linarith
  have hsq : (1 + 2 * e) ^ 2 ≤ ((1 + 2 * B0) * (1 + |Λ|)) ^ 2 := pow_le_pow_left₀ hy0 hy 2
  have hR0 : 0 ≤ R := by linarith
  calc R + 2 * R * e + e ^ 2 + e ≤ R * (1 + 2 * e) ^ 2 := by nlinarith
    _ ≤ R * ((1 + 2 * B0) * (1 + |Λ|)) ^ 2 := mul_le_mul_of_nonneg_left hsq hR0
    _ = _ := by ring

theorem alg_eq {n : ℝ} (hn : n ≠ 0) (X : ℝ) :
    P0 / (2 * Real.pi * |n|) * (P0 / (2 * Real.pi * |n|) * X) =
      (P0 / (2 * Real.pi)) ^ 2 * X * (1 / n ^ 2) := by
  have ha : |n| ≠ 0 := abs_ne_zero.mpr hn
  have hpi := Real.pi_pos.ne'
  rw [← sq_abs n]
  field_simp

theorem alg_le {n : ℤ} (hn : n ≠ 0) {Y c : ℝ} (hY : 0 ≤ Y) (hc : 2 * Y ≤ c) :
    Y * (1 / (n : ℝ) ^ 2) ≤ c / (1 + (n : ℝ) ^ 2) := by
  have hn1' : (1 : ℤ) ≤ n ^ 2 := by nlinarith [Int.one_le_abs hn, sq_abs n]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hn1'
  rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end SepAux
open SepAux in
/-- `SepStmt`: the discrete form of (4.5). -/
theorem sep : SepStmt := by
  obtain ⟨R, hR1, hR⟩ := drho_bounds
  set K := P0 / (2 * Real.pi) with hK
  set CF : ℝ := 1 + 2 * Real.pi / P0 + 2 * (K ^ 2 * (R * (1 + 2 * B0) ^ 2)) with hCF
  have hP := P0_pos
  have hB := B0_nonneg
  have hR0 : 0 ≤ R := by linarith
  have hCF1 : 1 ≤ CF := by
    have : 0 ≤ 2 * Real.pi / P0 := by positivity
    have : 0 ≤ 2 * (K ^ 2 * (R * (1 + 2 * B0) ^ 2)) := by positivity
    linarith
  refine ⟨CF, by linarith, fun Λ => ?_⟩
  have : Fact (0 < P0) := ⟨P0_pos⟩
  let F : C(AddCircle P0, ℂ) := ⟨AddCircle.liftIco P0 a0 (h Λ),
    AddCircle.liftIco_continuous (by rw [h_left, h_right]) (continuous_h Λ).continuousOn⟩
  have hcoef : ∀ n : ℤ, fourierCoeff (⇑F) n = fourierCoeffOn hab (h Λ) n := fun n =>
    fourierCoeff_liftIco_eq (h Λ) n
  set M2 := R * (1 + 2 * B0) ^ 2 * (1 + |Λ|) ^ 2 with hM2
  have hM20 : 0 ≤ M2 := by positivity
  have hne : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeff (⇑F) n‖ ≤ K ^ 2 * M2 * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [hcoef, hK, ← alg_eq hn' M2]
    have e1 := coeff_ibp (h Λ) (h1 Λ) (hasDerivAt_h Λ) (continuous_h1 Λ) (h_left Λ) (h_right Λ) hn
    have e2 := coeff_ibp (h1 Λ) (h2 Λ) (hasDerivAt_h1 Λ) (continuous_h2 Λ) (h1_left Λ)
      (h1_right Λ) hn
    have e3 := coeff_le (h2 Λ) M2 (fun x hx => norm_h2_le hR1 hR Λ hx) n
    have hq : 0 ≤ P0 / (2 * Real.pi * |(n : ℝ)|) := by positivity
    exact e1.trans (mul_le_mul_of_nonneg_left (e2.trans (mul_le_mul_of_nonneg_left e3 hq)) hq)
  have hsum : Summable (fourierCoeff (⇑F)) := by
    refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => K ^ 2 * M2 * (1 / (n : ℝ) ^ 2))
      ((Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _) ?_
    filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    exact hne n hn
  refine ⟨fun n => 2 * Real.pi * n / P0, fun n => fourierCoeff (⇑F) n, ?_, ?_, ?_⟩
  · intro n
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hP,
      mul_div_right_comm]
    have : 2 * Real.pi / P0 ≤ CF := by
      have : 0 ≤ 2 * (K ^ 2 * (R * (1 + 2 * B0) ^ 2)) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  · intro n
    have hL : 1 ≤ (1 + |Λ|) ^ 2 := by nlinarith [abs_nonneg Λ]
    by_cases hn : n = 0
    · subst hn
      show ‖fourierCoeff (⇑F) 0‖ ≤ _
      rw [hcoef]
      refine (coeff_le (h Λ) 1 (fun x _ => norm_h_le Λ x) 0).trans ?_
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one]
      nlinarith
    · refine (hne n hn).trans ?_
      have := alg_le hn (Y := K ^ 2 * M2) (c := CF * (1 + |Λ|) ^ 2) (by positivity) (by
        rw [hM2]
        have h0 : 0 ≤ (1 + |Λ|) ^ 2 := by positivity
        have : 2 * (K ^ 2 * (R * (1 + 2 * B0) ^ 2)) ≤ CF := by
          have : 0 ≤ 2 * Real.pi / P0 := by positivity
          linarith
        nlinarith)
      exact this
  · intro w hw1 hw16
    have hw0 : 0 < w := by linarith
    have hlw : Real.log w ∈ Set.Ico a0 (a0 + P0) := by
      have h0 : 0 ≤ Real.log w := Real.log_nonneg hw1
      have h1 : Real.log w ≤ Real.log 16 := Real.log_le_log hw0 hw16
      unfold a0 P0
      constructor <;> linarith
    have hs := has_pointwise_sum_fourier_series_of_summable hsum (Real.log w : AddCircle P0)
    convert hs using 1
    · funext n
      rw [smul_eq_mul, fourier_coe_apply, Complex.cpow_def_of_ne_zero (by exact_mod_cast hw0.ne'),
        ← Complex.ofReal_log hw0.le]
      congr 2
      push_cast
      field_simp
    · show KcMaj.ee (Λ * w) = AddCircle.liftIco P0 a0 (h Λ) (Real.log w : AddCircle P0)
      rw [AddCircle.liftIco_coe_apply hlw]
      unfold h g
      have h0 : 0 ≤ Real.log w := Real.log_nonneg hw1
      have h1 : Real.log w ≤ Real.log 16 := Real.log_le_log hw0 hw16
      rw [rho_one h0 h1, Real.exp_log hw0]
      simp

end KcSec10.MajW
