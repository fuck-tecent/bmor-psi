import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Conjectures.QuantumProblems.SicAllDimensions.P016
import Conjectures.QuantumProblems.SicAllDimensions.P021
import Conjectures.QuantumProblems.SicAllDimensions.P027
import Conjectures.QuantumProblems.SicAllDimensions.P028
import Conjectures.QuantumProblems.SicAllDimensions.P030
import Conjectures.QuantumProblems.SicAllDimensions.P031

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Real MeasureTheory Filter
open scoped MatrixGroups
open scoped Topology
namespace SIC
private lemma norm_intervalIntegral_le_exp_tail {f : ℝ → ℂ} {x X a B : ℝ}
    (hx : x ≤ X) (ha : 0 < a) (hB : 0 ≤ B)
    (hf : ∀ s ∈ Set.Icc x X, ‖f s‖ ≤ B * Real.exp (-a * s)) :
    ‖∫ s in x..X, f s‖ ≤ B * Real.exp (-a * x) / a := by
  have hi : IntegrableOn (fun s : ℝ => B * Real.exp (-a * s)) (Set.Ioi x) := by
    simpa [IntegrableOn, neg_mul] using
      (integrableOn_exp_mul_Ioi (a := -a) (by linarith) x).const_mul B
  have hab : IntervalIntegrable (fun s : ℝ => B * Real.exp (-a * s)) volume x X :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2
      (hi.mono_set (Set.Ioc_subset_Ioi_self))
  have hn := intervalIntegral.norm_integral_le_of_norm_le hx
    (ae_of_all _ fun s hs => hf s ⟨hs.1.le, hs.2⟩) hab
  calc
    ‖∫ s in x..X, f s‖ ≤ ∫ s in x..X, B * Real.exp (-a * s) := hn
    _ = ∫ s in Set.Ioc x X, B * Real.exp (-a * s) := intervalIntegral.integral_of_le hx
    _ ≤ ∫ s in Set.Ioi x, B * Real.exp (-a * s) :=
      setIntegral_mono_set hi (ae_of_all _ fun _ => mul_nonneg hB (Real.exp_pos _).le)
        (ae_of_all _ fun _ hs => hs.1)
    _ = B * Real.exp (-a * x) / a := by
      rw [integral_const_mul, show (fun s : ℝ => Real.exp (-a * s)) =
        (fun s : ℝ => Real.exp ((-a) * s)) from rfl,
        integral_exp_mul_Ioi (a := -a) (by linarith)]
      ring
private lemma tendsto_const_mul_exp_decay {Y : ℕ → ℝ} (hY : Tendsto Y atTop atTop)
    {κ : ℝ} (hκ : 0 < κ) (D B : ℝ) :
    Tendsto (fun n => B * Real.exp (D - κ * Y n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => Real.exp (-(κ * Y n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hY.const_mul_atTop hκ)
  convert h0.const_mul (B * Real.exp D) using 1
  · ext n
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  · simp
private lemma exists_fiveTermClosing_right_integral_bound (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (a b δ : ℝ) (hδ : 0 < δ) :
    ∃ C R : ℝ, ∀ X ≥ R,
      (∀ t ∈ Set.uIcc a b, ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ,
        δ ≤ ‖((X : ℂ) + t * I) - u‖) →
      ‖∫ t in a..b,
        fiveTermKernelUHP γ ℓ p w y τ m ((X : ℂ) + t * I)‖ ≤
        C * Real.exp (-2 * π * (γ 1 0 : ℝ) *
          ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im * X) * |b - a| := by
  obtain ⟨C, R, hR⟩ := exists_norm_fiveTermKernelUHP_le_right
    γ hc ℓ p w y τ hτ m δ hδ (max |a| |b|)
  refine ⟨|C|, R, ?_⟩
  intro X hX hp
  apply (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_).trans
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le) (abs_nonneg _)
  have hab : t ∈ Set.uIcc a b := Set.uIoc_subset_uIcc ht
  have hreal : (((X : ℂ) + t * I)).re = X := by simp
  have him : (((X : ℂ) + t * I)).im = t := by simp
  have htp : |t| ≤ max |a| |b| := by
    rcases (Set.mem_uIcc.mp hab) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
        by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    · exact abs_le.mpr ⟨by linarith [neg_abs_le b, le_max_right |a| |b|],
        by linarith [le_abs_self a, le_max_left |a| |b|]⟩
  have hb := hR _ (by simpa [hreal] using hX) (by simpa [him] using htp)
    (hp t hab)
  rw [hreal] at hb
  simpa only [neg_mul, mul_assoc] using hb
theorem tendsto_integral_fiveTermKernelUHP_right (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (a b : ℝ) (X : ℕ → ℝ) (hX : Tendsto X atTop atTop)
    (δ : ℝ) (hδ : 0 < δ)
    (hp : ∀ n, ∀ t ∈ Set.uIcc a b, ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ,
      δ ≤ ‖((X n : ℂ) + t * I) - u‖)
    (hwy : 0 < ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im) :
    Tendsto (fun n => ∫ t in a..b,
      fiveTermKernelUHP γ ℓ p w y τ m ((X n : ℂ) + t * I)) atTop (𝓝 0) := by
  let k : ℝ := 2 * π * (γ 1 0 : ℝ) *
    ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨C, R, hbound⟩ :=
    exists_fiveTermClosing_right_integral_bound γ hc ℓ p m w y τ hτ a b δ hδ
  have hlim : Tendsto (fun n => C * Real.exp (-k * X n) * |b - a|)
      atTop (𝓝 0) := by
    convert tendsto_const_mul_exp_decay hX hk 0 (C * |b - a|) using 1
    ext n
    simp only [zero_sub]
    ring_nf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hX.eventually_ge_atTop R |>.mono fun n hn => hbound (X n) hn (hp n))
    (by simpa only [k, neg_mul, mul_assoc] using hlim)
private lemma fiveTermClosing_denominator_im_pos (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (τ : ℂ) (hτ : 0 < τ.im) :
    0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im := by
  have hc' : (0 : ℝ) < (γ 1 0 : ℝ) := by exact_mod_cast hc
  rw [fltDenominator_im]
  exact mul_pos hc' hτ
private lemma fiveTermClosing_bottom_geometry (e : ℂ) (x T : ℝ)
    (hr : 0 < e.re) (hi : 0 < e.im) :
    ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ s ≥ x,
      (s - Y * I : ℂ).im ≤ -T ∧ ((s - Y * I : ℂ) / e).im ≤ -T := by
  have hn : 0 < Complex.normSq e := Complex.normSq_pos.mpr (by
    intro he; simp [he] at hr)
  refine ⟨max T ((Complex.normSq e * T - x * e.im) / e.re), ?_⟩
  intro Y hY s hs
  have hYT : T ≤ Y := (le_max_left _ _).trans hY
  have hYr : (Complex.normSq e * T - x * e.im) / e.re ≤ Y :=
    (le_max_right _ _).trans hY
  have hphase : Complex.normSq e * T ≤ Y * e.re + s * e.im := by
    have := (div_le_iff₀ hr).mp hYr
    nlinarith
  constructor
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, mul_zero, zero_sub, mul_one]
    linarith
  · rw [Complex.div_im]
    simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.mul_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_sub, sub_zero]
    calc
      _ = (-Y * e.re - s * e.im) / Complex.normSq e := by ring
      _ ≤ -T := (div_le_iff₀ hn).2 (by nlinarith [hphase])
private lemma fiveTermClosing_bottom_phase (μ : ℂ) (s Y : ℝ) :
    -2 * π * (μ * ((s : ℂ) - Y * I)).im =
      2 * π * μ.re * Y - (2 * π * μ.im) * s := by
  rw [Complex.mul_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, zero_sub]
  ring
private lemma exists_fiveTermClosing_bottom_integral_bound (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (hwy : 0 < ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (x : ℝ) :
    let μ : ℂ := ((γ 1 0 : ℤ) : ℂ) * (w + y) /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1
    ∃ C a Y₀ : ℝ, 0 < a ∧ ∀ Y ≥ Y₀, ∀ X ≥ x,
      ‖∫ s in x..X, fiveTermKernelUHP γ ℓ p w y τ m ((s : ℂ) - Y * I)‖ ≤
        (C * Real.exp (2 * π * μ.re * Y)) * Real.exp (-a * x) / a := by
  intro μ
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let a : ℝ := 2 * π * μ.im
  have hc' : (0 : ℝ) < (γ 1 0 : ℝ) := by exact_mod_cast hc
  have hμi : μ.im = (γ 1 0 : ℝ) * ((w + y) / e).im := by
    dsimp [μ, e]
    rw [mul_div_assoc]
    simp [Complex.mul_im]
  have ha : 0 < a := by dsimp [a]; rw [hμi]; positivity
  obtain ⟨C, T, hC⟩ := exists_norm_fiveTermKernelUHP_le_lower
    γ ℓ p w y τ hτ m
  obtain ⟨Y₀, hgeom⟩ := fiveTermClosing_bottom_geometry e x T he
    (fiveTermClosing_denominator_im_pos γ hc τ hτ)
  refine ⟨|C|, a, Y₀, ha, ?_⟩
  intro Y hY X hX
  apply norm_intervalIntegral_le_exp_tail hX ha (mul_nonneg (abs_nonneg _)
    (Real.exp_pos _).le)
  intro s hs
  obtain ⟨hz, hze⟩ := hgeom Y hY s hs.1
  have hb := hC ((s : ℂ) - Y * I) hz hze
  calc
    ‖fiveTermKernelUHP γ ℓ p w y τ m ((s : ℂ) - Y * I)‖
        ≤ C * Real.exp (-2 * π * (μ * ((s : ℂ) - Y * I)).im) := hb
    _ ≤ |C| * Real.exp (-2 * π * (μ * ((s : ℂ) - Y * I)).im) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ = (|C| * Real.exp (2 * π * μ.re * Y)) * Real.exp (-a * s) := by
      rw [fiveTermClosing_bottom_phase, sub_eq_add_neg, Real.exp_add]
      dsimp [a]
      ring_nf
theorem tendsto_integral_fiveTermKernelUHP_bottom (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (hμ : (((γ 1 0 : ℤ) : ℂ) * (w + y) /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1).re < 0)
    (hwy : 0 < ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (x : ℝ) (Y X : ℕ → ℝ) (hY : Tendsto Y atTop atTop)
    (hX : ∀ n, x ≤ X n) :
    Tendsto (fun n => ∫ s in x..X n,
      fiveTermKernelUHP γ ℓ p w y τ m ((s : ℂ) - Y n * I)) atTop (𝓝 0) := by
  let μ : ℂ := ((γ 1 0 : ℤ) : ℂ) * (w + y) /
    fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1
  obtain ⟨C, a, Y₀, ha, hbound⟩ :=
    exists_fiveTermClosing_bottom_integral_bound γ hc ℓ p m w y τ hτ he hwy x
  have hκ : 0 < -(2 * π * μ.re) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hμ)
  have hlim : Tendsto (fun n =>
      (C * Real.exp (2 * π * μ.re * Y n)) * Real.exp (-a * x) / a)
      atTop (𝓝 0) := by
    convert tendsto_const_mul_exp_decay hY hκ 0 (C * Real.exp (-a * x) / a)
      using 1
    ext n
    simp only [zero_sub]
    have hex : -(-(2 * π * μ.re) * Y n) = 2 * π * μ.re * Y n := by ring
    rw [hex]
    ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hY.eventually_ge_atTop Y₀ |>.mono fun n hn => hbound (Y n) hn (X n) (hX n)) hlim
private lemma fiveTermClosing_crossing_rate (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (ℓ : ℤ) (w τ : ℂ) (hτ : 0 < τ.im) :
    let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
    let L : ℂ := ((γ 1 0 : ℤ) : ℂ) * w / e + ℓ
    L.re + L.im * (e.re / e.im) = (ℓ * τ + w).im / τ.im := by
  intro e L
  have hei : e.im = (γ 1 0 : ℝ) * τ.im := fltDenominator_im (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have heipos : 0 < e.im := fiveTermClosing_denominator_im_pos γ hc τ hτ
  have hene : e ≠ 0 := by intro hz; simp [hz] at heipos
  have hprod : L * e = ((γ 1 0 : ℤ) : ℂ) * w + ℓ * e := by
    dsimp [L]
    field_simp [hene]
  have him := congrArg Complex.im hprod
  simp only [Complex.mul_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero] at him
  have htarget : L.re * e.im + L.im * e.re =
      (γ 1 0 : ℝ) * (ℓ * τ + w).im := by
    calc
      _ = (γ 1 0 : ℝ) * w.im + (ℓ : ℝ) * e.im := him
      _ = (γ 1 0 : ℝ) * (ℓ * τ + w).im := by
        rw [hei]
        simp [Complex.mul_im]
        ring
  have hc' : (γ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  apply (eq_div_iff hτ.ne').2
  calc
    (L.re + L.im * (e.re / e.im)) * τ.im =
        (L.re * e.im + L.im * e.re) / (γ 1 0 : ℝ) := by
      rw [hei]
      field_simp [hτ.ne', hc']
    _ = (ℓ * τ + w).im := by rw [htarget]; field_simp [hc']
private lemma fiveTermClosing_top_phase_right (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (ℓ : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im) (s Y : ℝ) :
    let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
    let L : ℂ := ((γ 1 0 : ℤ) : ℂ) * w / e + ℓ
    let z : ℂ := s + Y * I
    (-2 * π * (L * z).im +
        2 * π * (y / e).im * (z / e).im / (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im) =
      -2 * π * (L.re + L.im * (e.re / e.im)) * Y -
        (2 * π * (γ 1 0 : ℝ) * ((w + y) / e).im) *
          (s - (e.re / e.im) * Y) := by
  intro e L z
  have hei : e.im = (γ 1 0 : ℝ) * τ.im := fltDenominator_im (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hLi : L.im = (γ 1 0 : ℝ) * (w / e).im := by
    dsimp [L]
    rw [mul_div_assoc]
    simp [Complex.mul_im]
  have hwy : ((w + y) / e).im = (w / e).im + (y / e).im := by
    rw [add_div, Complex.add_im]
  have hphase := fiveTerm_right_phase γ ℓ w y z τ hτ
  rw [hphase]
  simp only [show z.re = s by simp [z], show z.im = Y by simp [z]]
  rw [hwy, hLi, hei]
  have hc' : (γ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  dsimp only [L, e]
  field_simp [hτ.ne', hc']
  ring
private lemma fiveTermClosing_top_quotient_sign (e : ℂ) (he : 0 < e.im) (s Y : ℝ) :
    (s ≤ e.re / e.im * Y → 0 ≤ (((s : ℂ) + Y * I) / e).im) ∧
    (e.re / e.im * Y ≤ s → (((s : ℂ) + Y * I) / e).im ≤ 0) := by
  have hn : 0 < Complex.normSq e := Complex.normSq_pos.mpr (by
    intro hz; simp [hz] at he)
  have hcut : (e.re / e.im * Y) * e.im = e.re * Y := by
    field_simp [he.ne']
  have hdiv : (((s : ℂ) + Y * I) / e).im =
      (Y * e.re - s * e.im) / Complex.normSq e := by
    rw [Complex.div_im]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  constructor
  · intro hs
    rw [hdiv]
    have hprod := mul_le_mul_of_nonneg_right hs he.le
    rw [hcut] at hprod
    exact div_nonneg (by nlinarith) hn.le
  · intro hs
    rw [hdiv]
    have hprod := mul_le_mul_of_nonneg_right hs he.le
    rw [hcut] at hprod
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hn.le
private lemma fiveTermClosing_hinge_envelope (lr li r A h x κ a Y s E : ℝ)
    (hcross : h = lr + li * r) (hY : 0 ≤ Y) (hs : x ≤ s)
    (hκ : 0 ≤ κ) (hκr : κ ≤ π * lr) (hκh : κ ≤ π * h)
    (ha : 0 ≤ a) (haA : a ≤ A) (har : a * |r| ≤ κ)
    (hleft : s ≤ r * Y → E = -2 * π * (li * s + lr * Y))
    (hright : r * Y ≤ s → E = -2 * π * h * Y - A * (s - r * Y)) :
    E ≤ |(a - 2 * π * li) * x| - κ * Y - a * s := by
  have har' : a * r ≤ κ := (mul_le_mul_of_nonneg_left (le_abs_self r) ha).trans har
  have hdec : (-2 * π * h + a * r) * Y ≤ -κ * Y := by
    have hd : 0 ≤ 2 * π * h - a * r - κ := by linarith
    nlinarith [mul_nonneg hd hY]
  have hrewrite : (a - 2 * π * li) * (r * Y) - 2 * π * lr * Y =
      (-2 * π * h + a * r) * Y := by rw [hcross]; ring
  by_cases hsr : s ≤ r * Y
  · rw [hleft hsr]
    by_cases hsign : 0 ≤ a - 2 * π * li
    · have hstep := mul_le_mul_of_nonneg_left hsr hsign
      nlinarith [hstep, hdec, hrewrite, abs_nonneg ((a - 2 * π * li) * x)]
    · have hstep := mul_le_mul_of_nonpos_left hs (le_of_not_ge hsign)
      have hd : 0 ≤ 2 * π * lr - κ := by linarith
      nlinarith [hstep, mul_nonneg hd hY,
        le_abs_self ((a - 2 * π * li) * x)]
  · have hsr' : r * Y ≤ s := le_of_not_ge hsr
    rw [hright hsr']
    have hstep : 0 ≤ (A - a) * (s - r * Y) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hstep, hdec, abs_nonneg ((a - 2 * π * li) * x)]
private lemma fiveTermClosing_envelope_rates (lr h A r : ℝ)
    (hlr : 0 < lr) (hh : 0 < h) (hA : 0 < A) :
    let κ := min (π * lr) (π * h)
    let a := min (A / 2) (κ / (2 * (1 + |r|)))
    0 < κ ∧ 0 < a ∧ a ≤ A ∧ a * |r| ≤ κ := by
  intro κ a
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haA : a ≤ A := (min_le_left _ _).trans (by linarith [hA])
  have har : a * |r| ≤ κ := by
    have hsmall : a * (2 * (1 + |r|)) ≤ κ :=
      (le_div_iff₀ (by positivity : 0 < 2 * (1 + |r|))).mp (min_le_right _ _)
    nlinarith [abs_nonneg r, ha.le]
  exact ⟨hκ, ha, haA, har⟩
private lemma fiveTermClosing_top_exponent_envelope (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (ℓ : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (hLam : 0 < ((((γ 1 0 : ℤ) : ℂ) * w /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re)
    (hℓ : 0 < (ℓ * τ + w).im)
    (hwy : 0 < ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (x Y s : ℝ) (hY : 0 ≤ Y) (hs : x ≤ s) :
    let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
    let L : ℂ := ((γ 1 0 : ℤ) : ℂ) * w / e + ℓ
    let r : ℝ := e.re / e.im
    let h : ℝ := (ℓ * τ + w).im / τ.im
    let A : ℝ := 2 * π * (γ 1 0 : ℝ) * ((w + y) / e).im
    let κ : ℝ := min (π * L.re) (π * h)
    let a : ℝ := min (A / 2) (κ / (2 * (1 + |r|)))
    let D : ℝ := |(a - 2 * π * L.im) * x|
    let z : ℂ := s + Y * I
    let E : ℝ := -2 * π * (L * z).im +
      2 * π * (y / e).im * min (z / e).im 0 / (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im
    E ≤ D - κ * Y - a * s := by
  intro e L r h A κ a D z E
  have hc' : (0 : ℝ) < (γ 1 0 : ℝ) := by exact_mod_cast hc
  have hh : 0 < h := div_pos hℓ hτ
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨hκ, ha, haA, har⟩ :=
    fiveTermClosing_envelope_rates L.re h A r hLam hh hA
  have hcross : h = L.re + L.im * r := by
    simpa only [e, L, r, h] using
      (fiveTermClosing_crossing_rate γ hc ℓ w τ hτ).symm
  have hei : 0 < e.im := fiveTermClosing_denominator_im_pos γ hc τ hτ
  obtain ⟨hql, hqr⟩ := fiveTermClosing_top_quotient_sign e hei s Y
  have hzre : z.re = s := by simp [z]
  have hzim : z.im = Y := by simp [z]
  have hleft : s ≤ r * Y → E = -2 * π * (L.im * s + L.re * Y) := by
    intro hsr
    have hq : 0 ≤ (z / e).im := hql hsr
    simp only [E, min_eq_right hq, mul_zero, zero_div, add_zero, Complex.mul_im,
      hzre, hzim]
    ring
  have hright : r * Y ≤ s → E = -2 * π * h * Y - A * (s - r * Y) := by
    intro hsr
    have hq : (z / e).im ≤ 0 := hqr hsr
    simp only [E, min_eq_left hq]
    simpa only [e, L, z, h, A, r, hcross] using
      fiveTermClosing_top_phase_right γ hc ℓ w y τ hτ s Y
  exact fiveTermClosing_hinge_envelope L.re L.im r A h x κ a Y s E
    hcross hY hs hκ.le (min_le_left _ _) (min_le_right _ _)
    ha.le haA har hleft hright
private lemma fiveTermClosing_exp_envelope (C E D κ a Y s : ℝ)
    (hE : E ≤ D - κ * Y - a * s) :
    C * Real.exp E ≤ (|C| * Real.exp (D - κ * Y)) * Real.exp (-a * s) := by
  calc
    C * Real.exp E ≤ |C| * Real.exp E :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (D - κ * Y - a * s) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (abs_nonneg _)
    _ = (|C| * Real.exp (D - κ * Y)) * Real.exp (-a * s) := by
      rw [show D - κ * Y - a * s = (D - κ * Y) + -a * s by ring,
        Real.exp_add]
      ring
private lemma exists_fiveTermClosing_top_kernel_envelope (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (hLam : 0 < ((((γ 1 0 : ℤ) : ℂ) * w /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re)
    (hℓ : 0 < (ℓ * τ + w).im)
    (hwy : 0 < ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (x δ : ℝ) (hδ : 0 < δ) :
    ∃ C κ a D Y₀ : ℝ, 0 ≤ C ∧ 0 < κ ∧ 0 < a ∧
      ∀ Y ≥ Y₀, ∀ s ≥ x,
        (∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ,
          δ ≤ ‖((s : ℂ) + Y * I) - u‖) →
        ‖fiveTermKernelUHP γ ℓ p w y τ m ((s : ℂ) + Y * I)‖ ≤
          (C * Real.exp (D - κ * Y)) * Real.exp (-a * s) := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let L : ℂ := ((γ 1 0 : ℤ) : ℂ) * w / e + ℓ
  let r : ℝ := e.re / e.im
  let h : ℝ := (ℓ * τ + w).im / τ.im
  let A : ℝ := 2 * π * (γ 1 0 : ℝ) * ((w + y) / e).im
  let κ : ℝ := min (π * L.re) (π * h)
  let a : ℝ := min (A / 2) (κ / (2 * (1 + |r|)))
  let D : ℝ := |(a - 2 * π * L.im) * x|
  have hc' : (0 : ℝ) < (γ 1 0 : ℝ) := by exact_mod_cast hc
  have hh : 0 < h := div_pos hℓ hτ
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨hκ, ha, _, _⟩ := fiveTermClosing_envelope_rates L.re h A r hLam hh hA
  obtain ⟨C, T, hC⟩ := exists_norm_fiveTermKernelUHP_le_top
    γ ℓ p w y τ hτ m δ hδ
  refine ⟨|C|, κ, a, D, max T 0, abs_nonneg _, hκ, ha, ?_⟩
  intro Y hY s hs hp
  have hYn : 0 ≤ Y := (le_max_right _ _).trans hY
  let z : ℂ := (s : ℂ) + Y * I
  let E : ℝ := -2 * π * (L * z).im +
    2 * π * (y / e).im * min (z / e).im 0 / (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im
  have hE : E ≤ D - κ * Y - a * s :=
    fiveTermClosing_top_exponent_envelope γ hc ℓ w y τ hτ hLam hℓ hwy
      x Y s hYn hs
  have hb := hC z (by simpa [z] using (le_max_left _ _).trans hY) hp
  exact hb.trans (fiveTermClosing_exp_envelope C E D κ a Y s hE)
private lemma exists_fiveTermClosing_top_integral_bound (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (hLam : 0 < ((((γ 1 0 : ℤ) : ℂ) * w /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re)
    (hℓ : 0 < (ℓ * τ + w).im)
    (hwy : 0 < ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (x δ : ℝ) (hδ : 0 < δ) :
    ∃ C κ a D Y₀ : ℝ, 0 < κ ∧ 0 < a ∧
      ∀ Y ≥ Y₀, ∀ X ≥ x,
        (∀ s ≥ x, ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ,
          δ ≤ ‖((s : ℂ) + Y * I) - u‖) →
        ‖∫ s in x..X,
          fiveTermKernelUHP γ ℓ p w y τ m ((s : ℂ) + Y * I)‖ ≤
          (C * Real.exp (D - κ * Y)) * Real.exp (-a * x) / a := by
  obtain ⟨C, κ, a, D, Y₀, hC, hκ, ha, hbound⟩ :=
    exists_fiveTermClosing_top_kernel_envelope γ hc ℓ p m w y τ hτ hLam hℓ hwy
      x δ hδ
  refine ⟨C, κ, a, D, Y₀, hκ, ha, ?_⟩
  intro Y hY X hX hp
  apply norm_intervalIntegral_le_exp_tail hX ha
    (mul_nonneg hC (Real.exp_pos _).le)
  intro s hs
  exact hbound Y hY s hs.1 (hp s hs.1)
theorem tendsto_integral_fiveTermKernelUHP_top (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (hLam : 0 < ((((γ 1 0 : ℤ) : ℂ) * w /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re)
    (hℓ : 0 < (ℓ * τ + w).im)
    (hwy : 0 < ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (x : ℝ) (Y X : ℕ → ℝ) (hY : Tendsto Y atTop atTop)
    (hX : ∀ n, x ≤ X n) (δ : ℝ) (hδ : 0 < δ)
    (hp : ∀ n, ∀ s ≥ x, ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ,
      δ ≤ ‖((s : ℂ) + Y n * I) - u‖) :
    Tendsto (fun n => ∫ s in x..X n,
      fiveTermKernelUHP γ ℓ p w y τ m ((s : ℂ) + Y n * I)) atTop (𝓝 0) := by
  obtain ⟨C, κ, a, D, Y₀, hκ, ha, hbound⟩ :=
    exists_fiveTermClosing_top_integral_bound γ hc ℓ p m w y τ hτ hLam hℓ hwy x δ hδ
  have hlim : Tendsto (fun n =>
      (C * Real.exp (D - κ * Y n)) * Real.exp (-a * x) / a) atTop (𝓝 0) := by
    convert tendsto_const_mul_exp_decay hY hκ D (C * Real.exp (-a * x) / a)
      using 1
    ext n
    ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hY.eventually_ge_atTop Y₀ |>.mono fun n hn => hbound (Y n) hn (X n) (hX n)
      (hp n)) hlim
end SIC
end
end

section
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped MatrixGroups Topology
namespace SIC
private lemma fiveTerm_heights_tendsto (τ : ℂ) (hτ : 0 < τ.im) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2) * τ.im) atTop atTop := by
  exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hτ
private lemma fiveTerm_height_pole_gaps (γ : SL(2, ℤ)) (m : ℤ) (τ : ℂ)
    (hτ : 0 < τ.im) (n : ℕ) (s : ℝ) {u : ℂ}
    (hu : u ∈ faddeevModularUHPPoles γ (m + 1) τ) :
    τ.im / 2 ≤ ‖((s : ℂ) + (((n : ℝ) + 1 / 2) * τ.im) * I) - u‖ ∧
    τ.im / 2 ≤ ‖((s : ℂ) - (((n : ℝ) + 1 / 2) * τ.im) * I) - u‖ := by
  constructor
  · simpa using dist_faddeevModularUHPPoles_le_of_half_height
      γ m τ hτ (n : ℤ) s hu
  · convert dist_faddeevModularUHPPoles_le_of_half_height
      γ m τ hτ (-(n : ℤ) - 1) s hu using 1
    congr 1
    push_cast
    ring
private lemma fiveTerm_height_avoids_poles (γ : SL(2, ℤ)) (m : ℤ) (τ : ℂ)
    (hτ : 0 < τ.im) (n : ℕ) {u : ℂ}
    (hu : u ∈ faddeevModularUHPPoles γ (m + 1) τ) :
    u.im ≠ -(((n : ℝ) + 1 / 2) * τ.im) ∧
      u.im ≠ ((n : ℝ) + 1 / 2) * τ.im := by
  have hg := fiveTerm_height_pole_gaps γ m τ hτ n u.re hu
  constructor
  · intro h
    have hz : ((u.re : ℂ) - (((n : ℝ) + 1 / 2) * τ.im) * I) = u := by
      calc
        _ = (u.re : ℂ) + (u.im : ℂ) * I := by rw [h]; push_cast; ring
        _ = u := Complex.re_add_im u
    rw [hz, sub_self, norm_zero] at hg
    linarith [hg.2]
  · intro h
    have hz : ((u.re : ℂ) + (((n : ℝ) + 1 / 2) * τ.im) * I) = u := by
      calc
        _ = (u.re : ℂ) + (u.im : ℂ) * I := by rw [h]; push_cast; ring
        _ = u := Complex.re_add_im u
    rw [hz, sub_self, norm_zero] at hg
    linarith [hg.1]
private lemma exists_fiveTerm_diagonal_right_edge (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (hv : 0 < ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (x : ℝ) (n : ℕ) :
    ∃ X : ℝ, x + 1 ≤ X ∧ (n : ℝ) + 1 ≤ X ∧
      (∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.re ≠ X) ∧
      ‖∫ t in -(((n : ℝ) + 1 / 2) * τ.im)..(((n : ℝ) + 1 / 2) * τ.im),
        fiveTermKernelUHP γ ℓ p w y τ m ((X : ℂ) + t * I)‖ <
        1 / ((n : ℝ) + 1) := by
  let Y : ℝ := ((n : ℝ) + 1 / 2) * τ.im
  obtain ⟨δ, hδ, R, hR, hsep, havoid⟩ :=
    exists_pos_dist_fiveTerm_right_sides γ m τ hτ (-Y) Y
  have hlim := tendsto_integral_fiveTermKernelUHP_right
    γ hc ℓ p m w y τ hτ (-Y) Y R hR δ hδ hsep hv
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim)
    (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨k, hk, hkN⟩ :=
    ((hR.eventually_ge_atTop (max (x + 1) ((n : ℝ) + 1))).and
      (eventually_ge_atTop N)).exists
  refine ⟨R k, le_trans (le_max_left _ _) hk,
    le_trans (le_max_right _ _) hk, havoid k, ?_⟩
  simpa only [dist_zero_right] using hN k hkN
private lemma exists_fiveTerm_diagonal_right_edges (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (hv : 0 < ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (x : ℝ) :
    ∃ X : ℕ → ℝ, Tendsto X atTop atTop ∧ (∀ n, x < X n) ∧
      (∀ n, ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.re ≠ X n) ∧
      (∀ n,
        ‖∫ t in -(((n : ℝ) + 1 / 2) * τ.im)..(((n : ℝ) + 1 / 2) * τ.im),
          fiveTermKernelUHP γ ℓ p w y τ m ((X n : ℂ) + t * I)‖ <
          1 / ((n : ℝ) + 1)) := by
  classical
  let edge := fun n : ℕ =>
    exists_fiveTerm_diagonal_right_edge γ hc ℓ p m w y τ hτ hv x n
  refine ⟨fun n => (edge n).choose, ?_, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun n => (edge n).choose_spec.2.1)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · intro n
    linarith [(edge n).choose_spec.1]
  · intro n u hu
    exact (edge n).choose_spec.2.2.1 u hu
  · intro n
    exact (edge n).choose_spec.2.2.2
private lemma fiveTerm_rectangle_indices_exhaust (γ : SL(2, ℤ))
    (m : ℤ) (τ : ℂ) (hτ : 0 < τ.im) (x : ℝ)
    (hxP : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.re ≠ x)
    (X : ℕ → ℝ) (hX : Tendsto X atTop atTop)
    (S : ℕ → Finset (ℤ × ℕ))
    (hS : ∀ n kj, kj ∈ S n ↔
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
        x < (faddeevModularUHPPole γ τ kj.1 kj.2).re ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < X n ∧
        -(((n : ℝ) + 1 / 2) * τ.im) < (faddeevModularUHPPole γ τ kj.1 kj.2).im ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).im < ((n : ℝ) + 1 / 2) * τ.im)
    (F : Finset (ℤ × ℕ))
    (hF : ∀ kj : ℤ × ℕ, kj ∈ F ↔
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < x) :
    Tendsto (fun n => (S n ∪ F).subtype (fun kj =>
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2)) atTop atTop := by
  classical
  rw [Filter.atTop_finset_eq_iInf, tendsto_iInf]
  rintro ⟨⟨k, j⟩, hN⟩
  simp only [tendsto_principal, mem_Ici, Finset.singleton_subset_iff]
  have hu : faddeevModularUHPPole γ τ k j ∈
      faddeevModularUHPPoles γ (m + 1) τ :=
    (mem_faddeevModularUHPPoles_iff γ m hτ).mpr ⟨k, j, rfl, hN⟩
  rcases lt_trichotomy (faddeevModularUHPPole γ τ k j).re x with hx | heq | hx
  · exact Eventually.of_forall fun n => by
      simp [Finset.mem_subtype, (hF (k, j)).mpr ⟨hN, hx⟩]
  · exact False.elim (hxP _ hu heq)
  let Y : ℕ → ℝ := fun n => ((n : ℝ) + 1 / 2) * τ.im
  have hY : Tendsto Y atTop atTop := fiveTerm_heights_tendsto τ hτ
  filter_upwards [hX.eventually_ge_atTop ((faddeevModularUHPPole γ τ k j).re + 1),
    hY.eventually_ge_atTop (|(faddeevModularUHPPole γ τ k j).im| + 1)] with n hnX hnY
  simp only [Finset.mem_subtype, Finset.mem_union]
  left
  apply (hS n (k, j)).mpr
  have hlo := neg_abs_le (faddeevModularUHPPole γ τ k j).im
  have hhi := le_abs_self (faddeevModularUHPPole γ τ k j).im
  exact ⟨hN, hx, by linarith, by dsimp [Y] at hnY; linarith,
    by dsimp [Y] at hnY; linarith⟩
private lemma fiveTerm_sum_union_subtype (γ : SL(2, ℤ)) (m : ℤ)
    (S F : Finset (ℤ × ℕ))
    (hS : ∀ kj ∈ S, kj ∈ fiveTermPoles γ m)
    (hF : ∀ kj ∈ F, kj ∈ fiveTermPoles γ m)
    (hdisj : Disjoint S F) (f : ℤ × ℕ → ℂ) :
    (∑ kj ∈ S, f kj) + ∑ kj ∈ F, f kj =
      ∑ kj ∈ (S ∪ F).subtype (fun kj =>
        0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2), f kj.1 := by
  classical
  have hmem : ∀ kj ∈ S ∪ F,
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 := by
    intro kj hkj
    rcases Finset.mem_union.mp hkj with hkj | hkj
    · exact hS kj hkj
    · exact hF kj hkj
  have hmap : ((S ∪ F).subtype (fun kj : ℤ × ℕ =>
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2)).map
      (Function.Embedding.subtype _) = S ∪ F := Finset.subtype_map_of_mem hmem
  calc
    _ = ∑ kj ∈ S ∪ F, f kj := (Finset.sum_union hdisj).symm
    _ = _ := by
      conv_lhs => rw [← hmap, Finset.sum_map]
      rfl
private lemma fiveTerm_rectangle_residues_tendsto (γ : SL(2, ℤ))
    (m : ℤ) (ℓ p : ℤ) (w y τ : ℂ)
    (S : ℕ → Finset (ℤ × ℕ))
    (hS : ∀ n kj, kj ∈ S n → kj ∈ fiveTermPoles γ m)
    (F : Finset (ℤ × ℕ))
    (hF : ∀ kj ∈ F, kj ∈ fiveTermPoles γ m)
    (hdisj : ∀ n, Disjoint (S n) F)
    (hexhaust : Tendsto (fun n => (S n ∪ F).subtype (fun kj =>
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2))
      atTop atTop)
    (hs : Summable (fun kj : fiveTermPoles γ m =>
      fiveTermResidueUHP γ ℓ p w y τ
        (faddeevModularUHPIndex γ m kj.1.1 kj.1.2) kj.1.2)) :
    Tendsto (fun n => ∑ kj ∈ S n, fiveTermResidueUHP γ ℓ p w y τ
      (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2) atTop
      (𝓝 ((∑' kj : fiveTermPoles γ m,
        fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ m kj.1.1 kj.1.2) kj.1.2) -
        ∑ kj ∈ F, fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2)) := by
  classical
  have hlim := hs.hasSum.comp hexhaust
  have hlim' : Tendsto (fun n =>
      (∑ kj ∈ S n, fiveTermResidueUHP γ ℓ p w y τ
        (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2) +
      ∑ kj ∈ F, fiveTermResidueUHP γ ℓ p w y τ
        (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2) atTop
      (𝓝 (∑' kj : fiveTermPoles γ m,
        fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ m kj.1.1 kj.1.2) kj.1.2)) := by
    convert hlim using 1
    ext n
    change (∑ kj ∈ S n, fiveTermResidueUHP γ ℓ p w y τ
        (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2) +
      ∑ kj ∈ F, fiveTermResidueUHP γ ℓ p w y τ
        (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2 =
      ∑ kj ∈ (S n ∪ F).subtype (fun kj =>
        0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2),
        fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ m kj.1.1 kj.1.2) kj.1.2
    exact fiveTerm_sum_union_subtype γ m (S n) F (hS n) hF (hdisj n) _
  convert hlim'.sub_const (∑ kj ∈ F,
    fiveTermResidueUHP γ ℓ p w y τ
      (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2) using 1
  simp
private lemma fiveTerm_diagonal_right_tendsto (γ : SL(2, ℤ))
    (ℓ p m : ℤ) (w y τ : ℂ) (X : ℕ → ℝ)
    (hX : ∀ n,
      ‖∫ t in -(((n : ℝ) + 1 / 2) * τ.im)..(((n : ℝ) + 1 / 2) * τ.im),
        fiveTermKernelUHP γ ℓ p w y τ m ((X n : ℂ) + t * I)‖ <
        1 / ((n : ℝ) + 1)) :
    Tendsto (fun n => ∫ t in -(((n : ℝ) + 1 / 2) * τ.im)..
      (((n : ℝ) + 1 / 2) * τ.im),
      fiveTermKernelUHP γ ℓ p w y τ m ((X n : ℂ) + t * I))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun n => (hX n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
private lemma fiveTerm_vertical_truncations_tendsto (γ : SL(2, ℤ))
    (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im) (x : ℝ)
    (hi : Integrable (fun t : ℝ => fiveTermKernelUHP γ ℓ p w y τ m
      ((x : ℂ) + t * I))) :
    Tendsto (fun n : ℕ => ∫ t in -(((n : ℝ) + 1 / 2) * τ.im)..
      (((n : ℝ) + 1 / 2) * τ.im),
      fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + t * I))
      atTop (𝓝 (∫ t : ℝ, fiveTermKernelUHP γ ℓ p w y τ m
        ((x : ℂ) + t * I))) := by
  have hY := fiveTerm_heights_tendsto τ hτ
  exact intervalIntegral_tendsto_integral hi
    (tendsto_neg_atTop_atBot.comp hY) hY
private lemma fiveTerm_four_side_limit {B T R L P : ℕ → ℂ} {Llim Plim : ℂ}
    (hB : Tendsto B atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 0))
    (hR : Tendsto R atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 Llim))
    (hP : Tendsto P atTop (𝓝 Plim))
    (hrect : ∀ n, B n - T n + I * R n - I * L n = 2 * π * I * P n) :
    I * Llim = (-2 * π * I) * Plim := by
  have hboundary := ((hB.sub hT).add
    ((tendsto_const_nhds (x := (I : ℂ))).mul hR)).sub
    ((tendsto_const_nhds (x := (I : ℂ))).mul hL)
  have hresidue := (tendsto_const_nhds (x := (2 * π * I : ℂ))).mul hP
  have heq : (0 : ℂ) - 0 + I * 0 - I * Llim = (2 * π * I) * Plim := by
    exact tendsto_nhds_unique
      (hboundary.congr' (Eventually.of_forall hrect)) hresidue
  calc
    I * Llim = -((0 : ℂ) - 0 + I * 0 - I * Llim) := by ring
    _ = -((2 * π * I) * Plim) := congrArg Neg.neg heq
    _ = _ := by ring
private lemma fiveTerm_rectangle_pole_sets_disjoint (γ : SL(2, ℤ))
    (τ : ℂ) (x : ℝ) (S : ℕ → Finset (ℤ × ℕ))
    (hS : ∀ n kj, kj ∈ S n →
      x < (faddeevModularUHPPole γ τ kj.1 kj.2).re)
    (F : Finset (ℤ × ℕ))
    (hF : ∀ kj ∈ F, (faddeevModularUHPPole γ τ kj.1 kj.2).re < x) :
    ∀ n, Disjoint (S n) F := by
  intro n
  apply Finset.disjoint_left.mpr
  intro kj hkj hkjF
  exact lt_asymm (hS n kj hkj) (hF kj hkjF)
private lemma fiveTerm_rectangle_limit (γ : SL(2, ℤ)) (hc : 0 < γ 1 0)
    (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (hLam : 0 < ((((γ 1 0 : ℤ) : ℂ) * w /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re)
    (hMu : ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)).re < 0)
    (hu : 0 < ((ℓ : ℂ) * τ + w).im)
    (hv : 0 < ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (x : ℝ) (hi : Integrable (fun t : ℝ =>
      fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + t * I)))
    (hxP : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.re ≠ x)
    (X : ℕ → ℝ) (hX : Tendsto X atTop atTop) (hxX : ∀ n, x ≤ X n)
    (hRight : ∀ n,
      ‖∫ t in -(((n : ℝ) + 1 / 2) * τ.im)..(((n : ℝ) + 1 / 2) * τ.im),
        fiveTermKernelUHP γ ℓ p w y τ m ((X n : ℂ) + t * I)‖ <
        1 / ((n : ℝ) + 1))
    (S : ℕ → Finset (ℤ × ℕ))
    (hS : ∀ n kj, kj ∈ S n ↔
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
        x < (faddeevModularUHPPole γ τ kj.1 kj.2).re ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < X n ∧
        -(((n : ℝ) + 1 / 2) * τ.im) < (faddeevModularUHPPole γ τ kj.1 kj.2).im ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).im < ((n : ℝ) + 1 / 2) * τ.im)
    (hRect : ∀ n : ℕ,
      (∫ s : ℝ in x..X n, fiveTermKernelUHP γ ℓ p w y τ m
          (s - (((n : ℝ) + 1 / 2) * τ.im) * I)) -
        (∫ s : ℝ in x..X n, fiveTermKernelUHP γ ℓ p w y τ m
          (s + (((n : ℝ) + 1 / 2) * τ.im) * I)) +
        I * (∫ t : ℝ in -(((n : ℝ) + 1 / 2) * τ.im)..
          (((n : ℝ) + 1 / 2) * τ.im), fiveTermKernelUHP γ ℓ p w y τ m
            (X n + t * I)) -
        I * (∫ t : ℝ in -(((n : ℝ) + 1 / 2) * τ.im)..
          (((n : ℝ) + 1 / 2) * τ.im), fiveTermKernelUHP γ ℓ p w y τ m
            (x + t * I)) =
      2 * π * I * ∑ kj ∈ S n, fiveTermResidueUHP γ ℓ p w y τ
        (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2)
    (hs : Summable (fun kj : fiveTermPoles γ m =>
      fiveTermResidueUHP γ ℓ p w y τ
        (faddeevModularUHPIndex γ m kj.1.1 kj.1.2) kj.1.2))
    (F : Finset (ℤ × ℕ))
    (hF : ∀ kj : ℤ × ℕ, kj ∈ F ↔
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < x) :
    I * (∫ t : ℝ, fiveTermKernelUHP γ ℓ p w y τ m
      ((x : ℂ) + t * I)) =
      (-2 * π * I) * ((∑' kj : fiveTermPoles γ m,
        fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ m kj.1.1 kj.1.2) kj.1.2) -
        ∑ kj ∈ F, fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2) := by
  let Y : ℕ → ℝ := fun n => ((n : ℝ) + 1 / 2) * τ.im
  have hY : Tendsto Y atTop atTop := fiveTerm_heights_tendsto τ hτ
  have htop := tendsto_integral_fiveTermKernelUHP_top γ hc ℓ p m w y τ
    hτ hLam hu hv x Y X hY hxX (τ.im / 2) (by positivity)
    (fun n s _ u h => by simpa [Y] using
      (fiveTerm_height_pole_gaps γ m τ hτ n s h).1)
  have hbottom := tendsto_integral_fiveTermKernelUHP_bottom γ hc ℓ p m w y τ
    hτ he hMu hv x Y X hY hxX
  have hright := fiveTerm_diagonal_right_tendsto γ ℓ p m w y τ X hRight
  have hleft := fiveTerm_vertical_truncations_tendsto γ ℓ p m w y τ hτ x hi
  have hexhaust := fiveTerm_rectangle_indices_exhaust γ m τ hτ x hxP
    X hX S hS F hF
  have hdisj := fiveTerm_rectangle_pole_sets_disjoint γ τ x S
    (fun n kj h => ((hS n kj).mp h).2.1) F (fun kj h => ((hF kj).mp h).2)
  have hres := fiveTerm_rectangle_residues_tendsto γ m ℓ p w y τ S
    (fun n kj h => (hS n kj).mp h |>.1) F
    (fun kj h => (hF kj).mp h |>.1) hdisj hexhaust hs
  apply fiveTerm_four_side_limit hbottom htop hright hleft hres
  intro n
  simpa [Y] using hRect n
theorem integral_fiveTermKernelUHP_of_crossed
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (hLam : 0 < ((((γ 1 0 : ℤ) : ℂ) * w /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re)
    (hMu : ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)).re < 0)
    (hu : 0 < ((ℓ : ℂ) * τ + w).im)
    (hv : 0 < ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (ha : qPochhammer ((p : ℂ) * τ + y) τ ≠ 0)
    (x : ℝ)
    (hxP : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.re ≠ x)
    (hxL : (-((m + p : ℤ) : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
      (γ 1 0 : ℝ) - y.re < x)
    (hs : Summable (fun kj : fiveTermPoles γ m =>
      fiveTermResidueUHP γ ℓ p w y τ
        (faddeevModularUHPIndex γ m kj.1.1 kj.1.2) kj.1.2))
    (F : Finset (ℤ × ℕ))
    (hF : ∀ kj : ℤ × ℕ, kj ∈ F ↔ 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
      (faddeevModularUHPPole γ τ kj.1 kj.2).re < x) :
    I * (∫ t : ℝ, fiveTermKernelUHP γ ℓ p w y τ m
      ((x : ℂ) + t * I)) =
      (-2 * π * I) * ((∑' kj : fiveTermPoles γ m,
        fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ m kj.1.1 kj.1.2) kj.1.2) -
        ∑ kj ∈ F, fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2) := by
  classical
  let Y : ℕ → ℝ := fun n => ((n : ℝ) + 1 / 2) * τ.im
  obtain ⟨X, hX, hxX, hAvoid, hRight⟩ :=
    exists_fiveTerm_diagonal_right_edges γ hc ℓ p m w y τ hτ hv x
  let rect := fun n : ℕ =>
    integral_boundary_rect_fiveTermKernelUHP_of_regular γ hc ℓ p m w y τ
      hτ he.le x (X n) (-Y n) (Y n)
      (hxX n)
      (by have hY : 0 < Y n := mul_pos (by positivity) hτ; linarith)
      hxP hxL ha
      (fun u hu => (fiveTerm_height_avoids_poles γ m τ hτ n hu).1)
      (fun u hu => (fiveTerm_height_avoids_poles γ m τ hτ n hu).2)
      (hAvoid n)
  let S : ℕ → Finset (ℤ × ℕ) := fun n => (rect n).choose
  refine fiveTerm_rectangle_limit γ hc ℓ p m w y τ hτ he hLam hMu hu hv x
    (integrable_fiveTermKernelUHP_of_regular γ hc ℓ p m w y τ
      hτ he hLam hMu x hxP hxL) hxP X hX (fun n => (hxX n).le) hRight S ?_ ?_ hs F hF
  · intro n kj
    simpa [S, Y] using (rect n).choose_spec.1 kj
  · intro n
    simpa [S, Y, sub_eq_add_neg] using (rect n).choose_spec.2
private lemma fiveTerm_full_residue_sum
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p : ℤ) (w y τ : ℂ)
    (hτ : 0 < τ.im) (hu : 0 < ((ℓ : ℂ) * τ + w).im)
    (hv : 0 < ((y + w) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (ha : qPochhammer ((p : ℂ) * τ + y) τ ≠ 0) :
    (-2 * π * I) * (∑ m : FiveTermIndex γ,
      ∑' kj : fiveTermPoles γ ((m : ℕ) : ℤ),
        fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1.1 kj.1.2) kj.1.2) =
      faddeevModularUHPOriginValue γ τ *
        (faddeevModularUHP γ (p + ℓ) 0 (w + y) τ /
          (faddeevModularUHP γ p 0 y τ * faddeevModularUHP γ ℓ 1 w τ)) := by
  have hs := hasSum_fiveTermResidueUHP_poles γ hc ℓ p w y τ hτ hu hv ha
  have hnonzero : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  calc
    _ = (-2 * π * I) * ∑' a :
        Σ m : FiveTermIndex γ, fiveTermPoles γ ((m : ℕ) : ℤ),
        fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ ((a.1 : ℕ) : ℤ) a.2.1.1 a.2.1.2)
          a.2.1.2 := by
            congr 1
            rw [hs.summable.tsum_sigma, tsum_fintype]
    _ = _ := by
      rw [hs.tsum_eq]
      exact mul_div_cancel₀ _ hnonzero
theorem sum_integral_fiveTermKernelUHP_of_im_pos_of_crossed
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p : ℤ) (w y τ : ℂ)
    (hτ : 0 < τ.im)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (hLam : 0 < ((((γ 1 0 : ℤ) : ℂ) * w /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re)
    (hMu : ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)).re < 0)
    (hu : 0 < ((ℓ : ℂ) * τ + w).im)
    (hv : 0 < ((y + w) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (ha : qPochhammer ((p : ℂ) * τ + y) τ ≠ 0)
    (x : FiveTermIndex γ → ℝ)
    (hxP : ∀ m : FiveTermIndex γ,
      ∀ u ∈ faddeevModularUHPPoles γ (((m : ℕ) : ℤ) + 1) τ, u.re ≠ x m)
    (hxL : ∀ m : FiveTermIndex γ, (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) *
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
      (γ 1 0 : ℝ) - y.re < x m)
    (F : FiveTermIndex γ → Finset (ℤ × ℕ))
    (hF : ∀ (m : FiveTermIndex γ) (kj : ℤ × ℕ), kj ∈ F m ↔
      0 ≤ faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2 ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < x m) :
    (∑ m : FiveTermIndex γ, I * (∫ t : ℝ,
      fiveTermKernelUHP γ ℓ p w y τ ((m : ℕ) : ℤ) ((x m : ℂ) + t * I))) =
      faddeevModularUHPOriginValue γ τ *
          (faddeevModularUHP γ (p + ℓ) 0 (w + y) τ /
            (faddeevModularUHP γ p 0 y τ * faddeevModularUHP γ ℓ 1 w τ)) +
        2 * π * I * fiveTermResidueSumUHP γ ℓ p w y τ F := by
  have hs := hasSum_fiveTermResidueUHP_poles γ hc ℓ p w y τ hτ hu hv ha
  have hv' : 0 < ((w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im := by
    simpa only [add_comm w y] using hv
  have hm (m : FiveTermIndex γ) :=
    integral_fiveTermKernelUHP_of_crossed γ hc ℓ p
      ((m : ℕ) : ℤ) w y τ hτ he hLam hMu hu hv' ha (x m)
      (hxP m) (hxL m) (hs.summable.sigma_factor m) (F m) (hF m)
  calc
    (∑ m : FiveTermIndex γ, I * (∫ t : ℝ,
      fiveTermKernelUHP γ ℓ p w y τ ((m : ℕ) : ℤ)
        ((x m : ℂ) + t * I))) =
        (-2 * π * I) * (∑ m : FiveTermIndex γ,
          ∑' kj : fiveTermPoles γ ((m : ℕ) : ℤ),
            fiveTermResidueUHP γ ℓ p w y τ
              (faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1.1 kj.1.2) kj.1.2) -
        (-2 * π * I) * fiveTermResidueSumUHP γ ℓ p w y τ F := by
          simp_rw [hm, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rfl
    _ = _ := by
      rw [fiveTerm_full_residue_sum γ hc ℓ p w y τ hτ hu hv ha]
      ring
end SIC
end
end

section
noncomputable section
open Complex Real Filter Set
open scoped Topology MatrixGroups
namespace SIC
def fiveTermClosedFormUHP (γ : SL(2, ℤ)) (ℓ p : ℤ) (y τ w : ℂ) : ℂ :=
  faddeevModularUHPOriginValue γ τ *
    (faddeevModularUHP γ (p + ℓ) 0 (w + y) τ /
      (faddeevModularUHP γ p 0 y τ * faddeevModularUHP γ ℓ 1 w τ))
def fiveTermClosedFormUHPContinued (γ : SL(2, ℤ)) (ℓ p : ℤ) (y τ w : ℂ) : ℂ :=
  toMeromorphicNFAt (fiveTermClosedFormUHP γ ℓ p y τ) w w
theorem meromorphic_fiveTermClosedFormUHP (γ : SL(2, ℤ)) (ℓ p : ℤ)
    (y τ : ℂ) (hτ : 0 < τ.im) :
    Meromorphic (fiveTermClosedFormUHP γ ℓ p y τ) := by
  have hnum : Meromorphic (fun w => faddeevModularUHP γ (p + ℓ) 0 (w + y) τ) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr
      (meromorphic_faddeevModularUHP γ (p + ℓ) 0 τ hτ)
  have hden := meromorphic_faddeevModularUHP γ ℓ 1 τ hτ
  unfold fiveTermClosedFormUHP
  exact (Meromorphic.const _).mul (hnum.div
    ((Meromorphic.const _).mul hden))
theorem fiveTermClosedFormUHPContinued_eq_of_nhdsNE
    (γ : SL(2, ℤ)) (ℓ p : ℤ) (y τ w : ℂ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f w)
    (heq : fiveTermClosedFormUHP γ ℓ p y τ =ᶠ[𝓝[≠] w] f) :
    fiveTermClosedFormUHPContinued γ ℓ p y τ w = f w := by
  unfold fiveTermClosedFormUHPContinued
  exact toMeromorphicNFAt_self_eq hf heq
theorem fiveTermClosedFormUHPContinued_eq
    (γ : SL(2, ℤ)) (ℓ p : ℤ) (y τ w : ℂ)
    (h : AnalyticAt ℂ (fiveTermClosedFormUHP γ ℓ p y τ) w) :
    fiveTermClosedFormUHPContinued γ ℓ p y τ w =
      fiveTermClosedFormUHP γ ℓ p y τ w := by
  exact fiveTermClosedFormUHPContinued_eq_of_nhdsNE
    γ ℓ p y τ w h Filter.EventuallyEq.rfl
private lemma analyticAt_and_ne_zero_faddeevModularUHP_one_one
    (γ : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im) :
    AnalyticAt ℂ (fun w => faddeevModularUHP γ 1 1 w τ) 0 ∧
      faddeevModularUHP γ 1 1 0 τ ≠ 0 := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hσ : 0 < σ.im := flt_im_pos γ hτ
  have hn : AnalyticAt ℂ (fun w : ℂ => qPochhammer (w + (1 : ℤ) * τ) τ) 0 :=
    ((qPochhammer_differentiable τ hτ).comp (by fun_prop)).analyticAt 0
  have hd : AnalyticAt ℂ (fun w : ℂ => qPochhammer (w / ε + (1 : ℤ) * σ) σ) 0 :=
    ((qPochhammer_differentiable σ hσ).comp (by fun_prop)).analyticAt 0
  have hdne : qPochhammer (0 / ε + (1 : ℤ) * σ) σ ≠ 0 := by
    simpa using qPochhammer_tau_ne_zero σ hσ
  have hne : faddeevModularUHP γ 1 1 0 τ ≠ 0 := by
    simpa [faddeevModularUHP, ε, σ] using
      div_ne_zero (qPochhammer_tau_ne_zero τ hτ) (qPochhammer_tau_ne_zero σ hσ)
  exact ⟨by
    change AnalyticAt ℂ (fun w : ℂ => qPochhammer (w + (1 : ℤ) * τ) τ /
      qPochhammer (w / ε + (1 : ℤ) * σ) σ) 0
    exact hn.div hd hdne, hne⟩
private lemma analyticAt_fiveTermClosedFormUHP_one_zero
    (γ : SL(2, ℤ)) (p : ℤ) (y τ : ℂ)
    (hτ : 0 < τ.im) (hy : ¬ IsPeriodLatticePoint τ y) :
    AnalyticAt ℂ (fiveTermClosedFormUHP γ 1 p y τ) 0 := by
  obtain ⟨h11, h11ne⟩ :=
    analyticAt_and_ne_zero_faddeevModularUHP_one_one γ τ hτ
  have hnum : AnalyticAt ℂ
      (fun w => faddeevModularUHP γ (p + 1) 0 (w + y) τ) 0 := by
    have h := analyticAt_faddeevModularUHP_of_not_mem_lattice
      γ (p + 1) 0 y τ hτ hy
    simpa only [Function.comp_def] using
      h.comp_of_eq (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w + y) 0) (by simp)
  have hden : faddeevModularUHP γ p 0 y τ ≠ 0 :=
    faddeevModularUHP_ne_zero_of_not_mem_lattice γ p 0 y τ hτ hy
  change AnalyticAt ℂ (fun w =>
    faddeevModularUHPOriginValue γ τ *
      (faddeevModularUHP γ (p + 1) 0 (w + y) τ /
        (faddeevModularUHP γ p 0 y τ * faddeevModularUHP γ 1 1 w τ))) 0
  exact analyticAt_const.mul (hnum.div (analyticAt_const.mul h11)
    (mul_ne_zero hden h11ne))
theorem fiveTermClosedFormUHPContinued_zero_left
    (γ : SL(2, ℤ)) (p : ℤ) (y τ : ℂ) (hτ : 0 < τ.im)
    (hy : ¬ IsPeriodLatticePoint τ y) :
    fiveTermClosedFormUHPContinued γ 1 p y τ 0 =
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
        faddeevModularUHP γ (p + 1) 0 y τ / faddeevModularUHP γ p 0 y τ := by
  rw [fiveTermClosedFormUHPContinued_eq γ 1 p y τ 0
    (analyticAt_fiveTermClosedFormUHP_one_zero γ p y τ hτ hy)]
  have hσ : 0 < (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im := flt_im_pos γ hτ
  have hqσ : qPochhammer (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 :=
    qPochhammer_tau_ne_zero _ hσ
  have hqτ : qPochhammer τ τ ≠ 0 := qPochhammer_tau_ne_zero τ hτ
  simp only [fiveTermClosedFormUHP, zero_add,
    faddeevModularUHPOriginValue]
  have h11 : faddeevModularUHP γ 1 1 0 τ =
      qPochhammer τ τ /
        qPochhammer (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
    simp [faddeevModularUHP]
  rw [h11]
  field_simp
end SIC
end
end

section
noncomputable section
open Complex Real Filter MeasureTheory Set Metric
open scoped Topology MatrixGroups
namespace SIC
private lemma affine_rect_corner (a b u v r : ℝ) (hu : |u| ≤ r) (hv : |v| ≤ r) :
    ∃ s ∈ ({-r, r} : Set ℝ), ∃ t ∈ ({-r, r} : Set ℝ),
      a * u + b * v ≤ a * s + b * t := by
  obtain ⟨huL, huR⟩ := abs_le.mp hu
  obtain ⟨hvL, hvR⟩ := abs_le.mp hv
  rcases le_total 0 a with ha | ha
  · rcases le_total 0 b with hb | hb
    · exact ⟨r, by simp, r, by simp, add_le_add (mul_le_mul_of_nonneg_left huR ha)
          (mul_le_mul_of_nonneg_left hvR hb)⟩
    · exact ⟨r, by simp, -r, by simp, add_le_add (mul_le_mul_of_nonneg_left huR ha)
          (mul_le_mul_of_nonpos_left hvL hb)⟩
  · rcases le_total 0 b with hb | hb
    · exact ⟨-r, by simp, r, by simp, add_le_add (mul_le_mul_of_nonpos_left huL ha)
          (mul_le_mul_of_nonneg_left hvR hb)⟩
    · exact ⟨-r, by simp, -r, by simp, add_le_add (mul_le_mul_of_nonpos_left huL ha)
          (mul_le_mul_of_nonpos_left hvL hb)⟩
private lemma complex_exp_corner (b w₀ w : ℂ) (r : ℝ)
    (hre : |w.re - w₀.re| ≤ r) (him : |w.im - w₀.im| ≤ r) :
    ∃ s ∈ ({-r, r} : Set ℝ), ∃ t ∈ ({-r, r} : Set ℝ),
      (b * w).re ≤ (b * (w₀ + (s : ℂ) + (t : ℂ) * I)).re := by
  obtain ⟨s, hs, t, ht, h⟩ :=
    affine_rect_corner b.re (-b.im) (w.re - w₀.re) (w.im - w₀.im) r hre him
  refine ⟨s, hs, t, ht, ?_⟩
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  nlinarith [h]
private lemma complex_norm_exp_rect_bound (a b w₀ w : ℂ) (r : ℝ)
    (hre : |w.re - w₀.re| ≤ r) (him : |w.im - w₀.im| ≤ r) :
    ‖a * exp (b * w)‖ ≤
      ‖a * exp (b * (w₀ + ((-r : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * I))‖ +
      ‖a * exp (b * (w₀ + ((-r : ℝ) : ℂ) + (r : ℂ) * I))‖ +
      ‖a * exp (b * (w₀ + (r : ℂ) + ((-r : ℝ) : ℂ) * I))‖ +
      ‖a * exp (b * (w₀ + (r : ℂ) + (r : ℂ) * I))‖ := by
  obtain ⟨s, hs, t, ht, hreal⟩ := complex_exp_corner b w₀ w r hre him
  have hle : ‖a * exp (b * w)‖ ≤
      ‖a * exp (b * (w₀ + (s : ℂ) + (t : ℂ) * I))‖ := by
    simp only [norm_mul, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hreal) (norm_nonneg _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    subst s <;> subst t <;> nlinarith [hle,
      norm_nonneg (a * exp (b * (w₀ + ((-r : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * I))),
      norm_nonneg (a * exp (b * (w₀ + ((-r : ℝ) : ℂ) + (r : ℂ) * I))),
      norm_nonneg (a * exp (b * (w₀ + (r : ℂ) + ((-r : ℝ) : ℂ) * I))),
      norm_nonneg (a * exp (b * (w₀ + (r : ℂ) + (r : ℂ) * I)))]
private lemma kernel_param_eq (γ : SL(2, ℤ)) (ℓ p m : ℤ)
    (w y τ z : ℂ) :
    fiveTermKernelUHP γ ℓ p w y τ m z =
      (faddeevModularUHP γ (m + 1) 0 z τ /
        faddeevModularUHP γ (m + p) 0 (z + y) τ *
        exp (2 * π * I * (ℓ * (z + m * τ)))) *
        exp (2 * π * I *
          ((((γ 1 0 : ℤ) : ℂ) * z + fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) * w) := by
  unfold fiveTermKernelUHP
  have hphase :
      2 * π * I *
        (((((γ 1 0 : ℤ) : ℂ) * z + fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) + ℓ * (z + m * τ)) =
        2 * π * I * (ℓ * (z + m * τ)) +
          2 * π * I *
            ((((γ 1 0 : ℤ) : ℂ) * z + fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) /
              fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) * w := by ring
  rw [hphase, Complex.exp_add]
  ring
private lemma norm_kernel_rect_le (γ : SL(2, ℤ)) (ℓ p m : ℤ)
    (w₀ w y τ z : ℂ) (r : ℝ)
    (hre : |w.re - w₀.re| ≤ r) (him : |w.im - w₀.im| ≤ r) :
    ‖fiveTermKernelUHP γ ℓ p w y τ m z‖ ≤
      ‖fiveTermKernelUHP γ ℓ p
        (w₀ + ((-r : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * I) y τ m z‖ +
      ‖fiveTermKernelUHP γ ℓ p
        (w₀ + ((-r : ℝ) : ℂ) + (r : ℂ) * I) y τ m z‖ +
      ‖fiveTermKernelUHP γ ℓ p
        (w₀ + (r : ℂ) + ((-r : ℝ) : ℂ) * I) y τ m z‖ +
      ‖fiveTermKernelUHP γ ℓ p
        (w₀ + (r : ℂ) + (r : ℂ) * I) y τ m z‖ := by
  simpa only [kernel_param_eq] using
    (complex_norm_exp_rect_bound
      (faddeevModularUHP γ (m + 1) 0 z τ /
        faddeevModularUHP γ (m + p) 0 (z + y) τ *
        exp (2 * π * I * (ℓ * (z + m * τ))))
      (2 * π * I *
        ((((γ 1 0 : ℤ) : ℂ) * z + fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) w₀ w r hre him)
private lemma corner_dist_le (w₀ : ℂ) (r s t : ℝ) (hs : |s| ≤ r) (ht : |t| ≤ r) :
    dist (w₀ + (s : ℂ) + (t : ℂ) * I) w₀ ≤ 2 * r := by
  rw [Complex.dist_eq]
  calc
    ‖w₀ + (s : ℂ) + (t : ℂ) * I - w₀‖ = ‖(s : ℂ) + (t : ℂ) * I‖ := by abel_nf
    _ ≤ ‖(s : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
    _ = |s| + |t| := by simp
    _ ≤ 2 * r := by linarith
private lemma exists_rectangle_radius {U : Set ℂ} (hU : IsOpen U)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) :
    ∃ r > 0, closedBall w₀ r ⊆ U ∧
      ∀ s ∈ ({-r, r} : Set ℝ), ∀ t ∈ ({-r, r} : Set ℝ),
        w₀ + (s : ℂ) + (t : ℂ) * I ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball, ?_⟩
  intro s hs t ht
  have hcorner_abs (u : ℝ) (hu : u ∈ ({-r, r} : Set ℝ)) : |u| ≤ r := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with hu | hu
    · rw [hu, abs_neg, abs_of_nonneg hr.le]
    · rw [hu, abs_of_nonneg hr.le]
  apply hball
  rw [mem_ball]
  exact (corner_dist_le w₀ r s t (hcorner_abs s hs) (hcorner_abs t ht)).trans_lt
    (by dsimp [r]; linarith)
private lemma exists_integrable_kernel_rect_bound
    (γ : SL(2, ℤ)) (ℓ p m : ℤ) (y τ : ℂ) (x : ℝ)
    (hint : ∀ w ∈ fiveTermParameterStrip γ ℓ p y τ,
      Integrable (fun t : ℝ =>
        fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + t * I)))
    (w₀ : ℂ) (hw₀ : w₀ ∈ fiveTermParameterStrip γ ℓ p y τ) :
    ∃ r > 0, closedBall w₀ r ⊆ fiveTermParameterStrip γ ℓ p y τ ∧
      ∃ g : ℝ → ℝ, Integrable g ∧
        ∀ᵐ t : ℝ ∂volume, ∀ w ∈ closedBall w₀ r,
          ‖fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + t * I)‖ ≤ g t := by
  obtain ⟨r, hr, hrU, hcorner⟩ :=
    exists_rectangle_radius (isOpen_fiveTermParameterStrip γ ℓ p y τ) hw₀
  let corner (s q : ℝ) : ℂ := w₀ + (s : ℂ) + (q : ℂ) * I
  let K (s q : ℝ) (t : ℝ) : ℝ :=
    ‖fiveTermKernelUHP γ ℓ p (corner s q) y τ m ((x : ℂ) + t * I)‖
  let g (t : ℝ) := K (-r) (-r) t + K (-r) r t + K r (-r) t + K r r t
  have hK : ∀ s ∈ ({-r, r} : Set ℝ), ∀ q ∈ ({-r, r} : Set ℝ),
      Integrable (K s q) := by
    intro s hs q hq
    exact (hint (corner s q) (hcorner s hs q hq)).norm
  have hg : Integrable g :=
    (((hK (-r) (by simp) (-r) (by simp)).add
      (hK (-r) (by simp) r (by simp))).add
      (hK r (by simp) (-r) (by simp))).add (hK r (by simp) r (by simp))
  refine ⟨r, hr, hrU, g, hg, Filter.Eventually.of_forall ?_⟩
  intro t w hw
  have hre := abs_re_sub_le_of_mem_closedBall hw
  have him : |w.im - w₀.im| ≤ r := by
    have hi := Complex.abs_im_le_norm (w - w₀)
    exact (by simpa only [Complex.sub_im] using hi.trans (mem_closedBall_iff_norm.mp hw))
  exact norm_kernel_rect_le γ ℓ p m w₀ w y τ ((x : ℂ) + t * I) r hre him
private lemma differentiableOn_integral_kernelUHP_of_integrable
    (γ : SL(2, ℤ)) (ℓ p m : ℤ) (y τ : ℂ) (hτ : 0 < τ.im) (x : ℝ)
    (hint : ∀ w ∈ fiveTermParameterStrip γ ℓ p y τ,
      Integrable (fun t : ℝ =>
        fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + t * I))) :
    DifferentiableOn ℂ
      (fun w => ∫ t : ℝ, fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + t * I))
      (fiveTermParameterStrip γ ℓ p y τ) := by
  apply differentiableOn_integral_of_locally_bounded
  · intro w hw
    exact ((measurable_fiveTermKernelUHP γ ℓ p w y τ hτ m).comp
      (by fun_prop)).aestronglyMeasurable
  · filter_upwards [] with t
    intro w hw
    unfold fiveTermKernelUHP
    fun_prop
  · intro w hw
    exact exists_integrable_kernel_rect_bound γ ℓ p m y τ x hint w hw
theorem differentiableOn_integral_fiveTermKernelUHP_of_regular
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p m : ℤ) (y τ : ℂ)
    (hτ : 0 < τ.im) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (x : ℝ)
    (hxP : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.re ≠ x)
    (hxL : (-((m + p : ℤ) : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
      (γ 1 0 : ℝ) - y.re < x) :
    DifferentiableOn ℂ
      (fun w => ∫ t : ℝ, fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + t * I))
      (fiveTermParameterStrip γ ℓ p y τ) := by
  apply differentiableOn_integral_kernelUHP_of_integrable γ ℓ p m y τ hτ x
  intro w hw
  obtain ⟨hLam, hMu⟩ := hw
  exact integrable_fiveTermKernelUHP_of_regular γ hc ℓ p m w y τ hτ he
    hLam hMu x hxP hxL
end SIC
end
end

section
open Finset
namespace SIC
noncomputable def residueCoordinateChar (N : ℕ) [NeZero N] (c : Fin 2 → ZMod N) :
    AddChar (Fin 2 → ZMod N) ℂ where
  toFun v := ZMod.stdAddChar (c 0 * v 0 + c 1 * v 1)
  map_zero_eq_one' := by simp
  map_add_eq_mul' v w := by
    have he : c 0 * (v + w) 0 + c 1 * (v + w) 1 =
        (c 0 * v 0 + c 1 * v 1) + (c 0 * w 0 + c 1 * w 1) := by
      simp only [Pi.add_apply, mul_add]
      ring
    exact (congrArg ZMod.stdAddChar he).trans (ZMod.stdAddChar.map_add_eq_mul ..)
theorem exists_residueCoordinateChar (N : ℕ) [NeZero N]
    (χ : AddChar (Fin 2 → ZMod N) ℂ) :
    ∃ c : Fin 2 → ZMod N, χ = residueCoordinateChar N c := by
  classical
  let u (i : Fin 2) : AddChar (ZMod N) ℂ :=
    χ.compAddMonoidHom (AddMonoidHom.single (fun _ : Fin 2 => ZMod N) i)
  let a : ZMod N := AddChar.zmodAddEquiv.symm (u 0)
  let b : ZMod N := AddChar.zmodAddEquiv.symm (u 1)
  let c : Fin 2 → ZMod N := ![a, b]
  refine ⟨c, AddChar.ext _ _ (fun v => ?_)⟩
  have hv : v = Pi.single 0 (v 0) + Pi.single 1 (v 1) := by
    funext i
    fin_cases i <;> simp
  have ha : χ (Pi.single 0 (v 0)) = ZMod.stdAddChar (a * v 0) := by
    change u 0 (v 0) = _
    rw [← AddEquiv.apply_symm_apply AddChar.zmodAddEquiv (u 0)]
    rfl
  have hb : χ (Pi.single 1 (v 1)) = ZMod.stdAddChar (b * v 1) := by
    change u 1 (v 1) = _
    rw [← AddEquiv.apply_symm_apply AddChar.zmodAddEquiv (u 1)]
    rfl
  calc
    χ v = χ (Pi.single 0 (v 0) + Pi.single 1 (v 1)) := by rw [← hv]
    _ = χ (Pi.single 0 (v 0)) * χ (Pi.single 1 (v 1)) := χ.map_add_eq_mul ..
    _ = residueCoordinateChar N c v := by
      rw [ha, hb]
      change ZMod.stdAddChar (a * v 0) * ZMod.stdAddChar (b * v 1) =
        ZMod.stdAddChar (c 0 * v 0 + c 1 * v 1)
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (ZMod.stdAddChar.map_add_eq_mul ..).symm
theorem exists_extend_addChar {A : Type*} [AddCommGroup A] [Finite A]
    (H : AddSubgroup A) (θ : AddChar H ℂ) :
    ∃ χ : AddChar A ℂ, ∀ x : H, χ (x : A) = θ x := by
  classical
  let S : Subgroup (Multiplicative A) := H.toSubgroup
  let toH (y : S) : H :=
    ⟨y.1.toAdd, (Multiplicative.mem_toSubgroup H y.1).mp y.2⟩
  let θm : S →* ℂ := {
    toFun y := θ (toH y)
    map_one' := by change θ (0 : H) = 1; simp
    map_mul' a b := by
      have he : toH (a * b) = toH a + toH b := by apply Subtype.ext; rfl
      exact he ▸ θ.map_add_eq_mul (toH a) (toH b)
  }
  let θu : S →* ℂˣ := IsUnit.liftRight θm (fun y => θ.val_isUnit (toH y))
  obtain ⟨Φ, hΦ⟩ := MonoidHom.domRestrict_surjective ℂ S θu
  let χ : AddChar A ℂ :=
    AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp Φ)
  refine ⟨χ, ?_⟩
  intro x
  let y : S := ⟨Multiplicative.ofAdd (x : A),
    (Multiplicative.mem_toSubgroup H _).mpr x.2⟩
  have hval := congrArg (fun f : S →* ℂˣ => ((f y : ℂˣ) : ℂ)) hΦ
  change (Φ (Multiplicative.ofAdd (x : A)) : ℂ) = θ x at hval
  exact hval
theorem charSum_translate {G : Type*} [AddCommGroup G] [Fintype G]
    (w : G → ℂ) (u : G) (χ : AddChar G ℂ) :
    ∑ v : G, w (v - u) * χ v = χ u * ∑ v : G, w v * χ v := by
  classical
  calc
    ∑ v : G, w (v - u) * χ v = ∑ v : G, w v * χ (v + u) := by
      symm
      apply Fintype.sum_equiv (Equiv.addRight u)
      intro v
      simp
    _ = χ u * ∑ v : G, w v * χ v := by
      simp_rw [χ.map_add_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring
section Coefficients
variable {G : Type*} [AddCommGroup G] [Fintype G]
noncomputable def charCoeff (w : G → ℂ) (θ : AddChar G ℂ) : ℂ :=
  ∑ x, w x * θ (-x)
theorem charCoeff_eq_zero_of_add_eq {w : G → ℂ} {θ : AddChar G ℂ} {u : G}
    (hw : ∀ x, w (x + u) = w x) (hθ : θ u ≠ 1) : charCoeff w θ = 0 := by
  have hw' (x : G) : w (x - u) = w x := by
    simpa only [sub_add_cancel] using (hw (x - u)).symm
  have hθ' (x : G) : θ (-(x - u)) = θ u * θ (-x) := by
    rw [show -(x - u) = u + -x by abel, AddChar.map_add_eq_mul]
  have hsum : charCoeff w θ = θ u * charCoeff w θ := by
    calc
      charCoeff w θ = ∑ x, w (x - u) * θ (-(x - u)) := by
        simpa only [charCoeff] using
          (Fintype.sum_equiv (Equiv.addRight u)
            (fun x : G => w x * θ (-x))
            (fun x : G => w (x - u) * θ (-(x - u)))
            (by intro x; simp))
      _ = θ u * charCoeff w θ := by
        simp_rw [hw', hθ']
        simp only [charCoeff, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
  exact (mul_eq_zero.mp (by calc
    (θ u - 1) * charCoeff w θ = θ u * charCoeff w θ - charCoeff w θ := by ring
    _ = 0 := by rw [← hsum, sub_self])).resolve_left
    (sub_ne_zero.mpr hθ)
theorem eq_zero_of_forall_charCoeff_eq_zero {w : G → ℂ}
    (h : ∀ θ : AddChar G ℂ, charCoeff w θ = 0) : w = 0 := by
  classical
  funext y
  have hsum : ∑ θ : AddChar G ℂ, charCoeff w θ * θ y = 0 := by
    simp [h]
  have hsum' : ∑ θ : AddChar G ℂ, charCoeff w θ * θ y =
      (Fintype.card G : ℂ) * w y := by
    calc
      _ = ∑ x : G, w x * ∑ θ : AddChar G ℂ, θ (y - x) := by
        simp only [charCoeff, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro θ _
        calc
          w x * θ (-x) * θ y = w x * (θ (-x) * θ y) := by ring
          _ = w x * θ (y - x) := by rw [← AddChar.map_add_eq_mul, add_comm, sub_eq_add_neg]
      _ = (Fintype.card G : ℂ) * w y := by
        simp_rw [AddChar.sum_apply_eq_ite]
        simp only [sub_eq_zero]
        simp [mul_comm]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp (hsum'.symm.trans hsum)).resolve_left hcard
theorem charCoeff_comp_addEquiv {G' : Type*} [AddCommGroup G'] [Fintype G'] (e : G ≃+ G')
    (w : G' → ℂ) (θ : AddChar G' ℂ) :
    charCoeff (w ∘ e) (θ.compAddMonoidHom e.toAddMonoidHom) = charCoeff w θ := by
  unfold charCoeff
  refine Fintype.sum_equiv e.toEquiv _ _ ?_
  intro x
  simp
end Coefficients
section Averages
variable {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [AddCommGroup G₂]
  [Fintype G₂] [DecidableEq G₂]
private theorem sum_compatible_char (hcard : Fintype.card G₁ = Fintype.card G₂)
    (φ : G₁ →+ G₂) (θ : AddChar G₁ ℂ) (y : G₂) :
    ∑ χ ∈ univ.filter (fun χ : AddChar G₂ ℂ => χ.compAddMonoidHom φ = θ), χ y =
      ∑ x ∈ univ.filter (fun x => φ x = y), θ x := by
  classical
  have horth (χ : AddChar G₂ ℂ) :
      (∑ x : G₁, θ x * χ (-(φ x))) =
        if χ.compAddMonoidHom φ = θ then (Fintype.card G₁ : ℂ) else 0 := by
    simpa only [AddChar.sub_apply, AddChar.compAddMonoidHom_apply,
      map_neg, sub_eq_zero, eq_comm] using
      (AddChar.sum_eq_ite (θ - χ.compAddMonoidHom φ))
  have hn : (Fintype.card G₁ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  calc
    (Fintype.card G₁ : ℂ) *
        ∑ χ ∈ univ.filter (fun χ : AddChar G₂ ℂ => χ.compAddMonoidHom φ = θ), χ y =
      ∑ χ : AddChar G₂ ℂ,
        (if χ.compAddMonoidHom φ = θ then (Fintype.card G₁ : ℂ) else 0) * χ y := by
        simp [Finset.sum_filter, Finset.mul_sum]
    _ = ∑ χ : AddChar G₂ ℂ, (∑ x : G₁, θ x * χ (-(φ x))) * χ y := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [horth]
    _ = ∑ x : G₁, θ x * ∑ χ : AddChar G₂ ℂ, χ (y - φ x) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro χ _
      calc
        θ x * χ (-(φ x)) * χ y = θ x * (χ (-(φ x)) * χ y) := by ring
        _ = θ x * χ (y - φ x) := by rw [← AddChar.map_add_eq_mul, add_comm, sub_eq_add_neg]
    _ = (Fintype.card G₁ : ℂ) *
        ∑ x ∈ univ.filter (fun x => φ x = y), θ x := by
      simp_rw [AddChar.sum_apply_eq_ite]
      rw [← hcard]
      simp only [sub_eq_zero, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : φ x = y
      · simp [hx, mul_comm]
      · have hyx : y ≠ φ x := Ne.symm hx
        simp [hx, hyx]
open scoped Classical in
theorem card_filter_compAddMonoidHom_eq (hcard : Fintype.card G₁ = Fintype.card G₂)
    (φ : G₁ →+ G₂) {θ : AddChar G₁ ℂ} (hθ : ∀ k, φ k = 0 → θ k = 1) :
    (univ.filter fun χ : AddChar G₂ ℂ => χ.compAddMonoidHom φ = θ).card =
      (univ.filter fun k => φ k = 0).card := by
  classical
  have hs := sum_compatible_char hcard φ θ 0
  have hleft : (∑ χ ∈ univ.filter (fun χ : AddChar G₂ ℂ =>
      χ.compAddMonoidHom φ = θ), χ 0) =
        ((univ.filter fun χ : AddChar G₂ ℂ => χ.compAddMonoidHom φ = θ).card : ℂ) := by
    simp
  have hright : (∑ x ∈ univ.filter (fun x => φ x = 0), θ x) =
      ((univ.filter fun x => φ x = 0).card : ℂ) := by
    calc
      _ = ∑ x ∈ univ.filter (fun x => φ x = 0), (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hθ x (Finset.mem_filter.mp hx).2
      _ = _ := by simp
  have hs' := hleft.symm.trans (hs.trans hright)
  exact Nat.cast_injective hs'
omit [DecidableEq G₂] in
private theorem sum_compatible_charCoeff (hcard : Fintype.card G₁ = Fintype.card G₂)
    (φ : G₁ →+ G₂) (w₂ : G₂ → ℂ) (θ : AddChar G₁ ℂ) :
    ∑ χ ∈ univ.filter (fun χ : AddChar G₂ ℂ => χ.compAddMonoidHom φ = θ), charCoeff w₂ χ =
      ∑ x : G₁, w₂ (φ x) * θ (-x) := by
  classical
  calc
    _ = ∑ y : G₂, w₂ y *
        ∑ χ ∈ univ.filter (fun χ : AddChar G₂ ℂ => χ.compAddMonoidHom φ = θ), χ (-y) := by
          simp only [charCoeff, Finset.mul_sum]
          rw [Finset.sum_comm]
    _ = ∑ y : G₂, w₂ y *
        ∑ x ∈ univ.filter (fun x : G₁ => φ x = -y), θ x := by
          apply Finset.sum_congr rfl
          intro y _
          rw [sum_compatible_char hcard φ θ (-y)]
    _ = ∑ x : G₁, w₂ (-(φ x)) * θ x := by
      simp only [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      have hpred (y : G₂) : (φ x = -y) ↔ (y = -φ x) := by
        rw [eq_comm (a := φ x) (b := -y), neg_eq_iff_eq_neg]
      simp_rw [hpred]
      simp
    _ = ∑ x : G₁, w₂ (φ x) * θ (-x) := by
      apply Fintype.sum_equiv (Equiv.neg G₁)
      intro x
      simp
open scoped Classical in
theorem sum_charCoeff_compAddMonoidHom (hcard : Fintype.card G₁ = Fintype.card G₂)
    (φ : G₁ →+ G₂) {w₁ : G₁ → ℂ} {w₂ : G₂ → ℂ}
    (hw : ∀ x, w₂ (φ x) = ∑ k ∈ univ.filter (fun k => φ k = 0), w₁ (x + k))
    {θ : AddChar G₁ ℂ} (hθ : ∀ k, φ k = 0 → θ k = 1) :
    ∑ χ ∈ univ.filter (fun χ : AddChar G₂ ℂ => χ.compAddMonoidHom φ = θ), charCoeff w₂ χ =
      (univ.filter fun k => φ k = 0).card * charCoeff w₁ θ := by
  classical
  let K := univ.filter (fun k : G₁ => φ k = 0)
  have hinner (k : G₁) (hk : k ∈ K) :
      (∑ x : G₁, w₁ (x + k) * θ (-x)) = charCoeff w₁ θ := by
    have hθk : θ (-k) = 1 := by
      rw [AddChar.map_neg_eq_inv, hθ k (Finset.mem_filter.mp hk).2, inv_one]
    calc
      _ = ∑ x : G₁, w₁ (x + k) * θ (-(x + k)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [show -(x + k) = -x + -k by abel, AddChar.map_add_eq_mul, hθk, mul_one]
      _ = charCoeff w₁ θ := by
        simpa only [charCoeff] using
          (Fintype.sum_equiv (Equiv.addRight k)
            (fun x : G₁ => w₁ (x + k) * θ (-(x + k)))
            (fun x : G₁ => w₁ x * θ (-x)) (by intro x; rfl))
  calc
    ∑ χ ∈ univ.filter (fun χ : AddChar G₂ ℂ => χ.compAddMonoidHom φ = θ), charCoeff w₂ χ =
      ∑ x : G₁, w₂ (φ x) * θ (-x) := sum_compatible_charCoeff hcard φ w₂ θ
    _ = ∑ x : G₁, (∑ k ∈ K, w₁ (x + k)) * θ (-x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hw]
    _ = ∑ k ∈ K, ∑ x : G₁, w₁ (x + k) * θ (-x) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = K.card * charCoeff w₁ θ := by
      calc
        _ = ∑ k ∈ K, charCoeff w₁ θ := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hinner k hk
        _ = _ := by simp
end Averages
theorem eq_of_sum_eq_card_mul {ι : Type*} {s : Finset ι} {z : ι → ℂ} {A : ℂ}
    (hz : ∀ i ∈ s, ‖z i‖ ≤ ‖A‖) (hsum : ∑ i ∈ s, z i = s.card * A) : ∀ i ∈ s, z i = A := by
  classical
  have hle (i : ι) (hi : i ∈ s) : (z i * (starRingEnd ℂ) A).re ≤ ‖A‖ ^ 2 := by
    calc
      (z i * (starRingEnd ℂ) A).re ≤ ‖z i * (starRingEnd ℂ) A‖ := Complex.re_le_norm _
      _ = ‖z i‖ * ‖A‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖A‖ * ‖A‖ := mul_le_mul_of_nonneg_right (hz i hi) (norm_nonneg _)
      _ = ‖A‖ ^ 2 := by ring
  have heq : ∑ i ∈ s, (z i * (starRingEnd ℂ) A).re = ∑ _i ∈ s, ‖A‖ ^ 2 := by
    rw [← Complex.re_sum, ← Finset.sum_mul, hsum]
    simp [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      -Complex.ofReal_pow]
  have hterm := (Finset.sum_eq_sum_iff_of_le hle).mp heq
  intro i hi
  have hsq : ‖z i‖ ^ 2 ≤ ‖A‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hz i hi) 2
  have hzero : Complex.normSq (z i - A) ≤ 0 := by
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [hterm i hi]
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (le_antisymm hzero (Complex.normSq_nonneg _)))
end SIC
end
