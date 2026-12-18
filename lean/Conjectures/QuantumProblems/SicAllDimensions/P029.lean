import Conjectures.QuantumProblems.SicAllDimensions.P020
import Conjectures.QuantumProblems.SicAllDimensions.P022
import Conjectures.QuantumProblems.SicAllDimensions.P027
import Conjectures.QuantumProblems.SicAllDimensions.P028

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Real Set Filter
namespace SIC
theorem faddeevS_eq_exp_doubleSineComplexLogRemainder (z τ : ℂ) (hτ : 0 < τ.re)
    (hz : -1 < z.re) (hzτ : z.re < τ.re) :
    let w := -I * (z + (1 - τ) / 2)
    faddeevS z τ = Complex.exp (I * doubleSineComplexLogRemainder w τ) := by
  dsimp only
  let w := -I * (z + (1 - τ) / 2)
  have hlow : 0 < (z + 1).re := by simp; linarith
  have hupper : (z + 1).re < τ.re + 1 := by simp; linarith
  have harg : (τ + 1) / 2 + I * w = z + 1 := by
    dsimp [w]
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    ring_nf
  rw [faddeevS,
    shintaniDoubleSineGamma_eq_integral_of_re_pos
      (z + 1) τ hτ hlow hupper,
    doubleSineComplexIntegral, doubleSineComplexLogRemainder, ← Complex.exp_add, harg]
  congr 1
  unfold faddeevSExpArg
  have hτne : τ ≠ 0 := fun h => by simpa [h] using hτ.ne'
  have hI : (I : ℂ) ^ 2 = -1 := I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, hI]; ring_nf
  field_simp
  ring_nf
  rw [hI3, hI]
  ring_nf
private lemma exists_faddeevS_logarithmic_substrip {τ₀ b₁ b₂ : ℝ}
    (hb₁ : -1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ < τ₀) :
    ∃ c : ℝ, 0 ≤ c ∧
      max |b₁ + (1 - τ₀) / 2| |b₂ + (1 - τ₀) / 2| < c ∧
      c < (τ₀ + 1) / 2 := by
  let c₀ := max |b₁ + (1 - τ₀) / 2| |b₂ + (1 - τ₀) / 2|
  have hc₀ : c₀ < (τ₀ + 1) / 2 := by
    dsimp [c₀]
    rw [max_lt_iff]
    constructor <;> apply abs_lt.mpr <;> constructor <;> nlinarith
  let c := (c₀ + (τ₀ + 1) / 2) / 2
  have hc₀c : c₀ < c := by dsimp [c]; linarith
  have hc : c < (τ₀ + 1) / 2 := by dsimp [c]; linarith
  have hc₀nonneg : 0 ≤ c₀ :=
    (abs_nonneg (b₁ + (1 - τ₀) / 2)).trans (le_max_left _ _)
  exact ⟨c, hc₀nonneg.trans hc₀c.le, hc₀c, hc⟩
private lemma faddeevS_logarithmic_argument_im_le {τ₀ b₁ b₂ c ε : ℝ}
    (hc : max |b₁ + (1 - τ₀) / 2| |b₂ + (1 - τ₀) / 2| + ε / 2 ≤ c)
    {τ z : ℂ} (hτ : ‖τ - (τ₀ : ℂ)‖ ≤ ε) (hz : z.re ∈ Icc b₁ b₂) :
    |(-I * (z + (1 - τ) / 2)).im| ≤ c := by
  have hτball : τ ∈ Metric.closedBall (τ₀ : ℂ) ε := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hτ
  have hre : |τ.re - τ₀| ≤ ε := by
    simpa only [Complex.ofReal_re] using abs_re_sub_le_of_mem_closedBall hτball
  have hbase : |z.re + (1 - τ₀) / 2| ≤
      max |b₁ + (1 - τ₀) / 2| |b₂ + (1 - τ₀) / 2| :=
    abs_le_max_abs_abs
      (by simpa [add_comm] using add_le_add_right hz.1 ((1 - τ₀) / 2))
      (by simpa [add_comm] using add_le_add_right hz.2 ((1 - τ₀) / 2))
  rw [show (-I * (z + (1 - τ) / 2)).im = -(z.re + (1 - τ.re) / 2) by
    simp [Complex.mul_im], abs_neg]
  calc
    |z.re + (1 - τ.re) / 2| =
        |(z.re + (1 - τ₀) / 2) + (τ₀ - τ.re) / 2| := by ring_nf
    _ ≤ |z.re + (1 - τ₀) / 2| + |(τ₀ - τ.re) / 2| := abs_add_le _ _
    _ ≤ max |b₁ + (1 - τ₀) / 2| |b₂ + (1 - τ₀) / 2| + ε / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
      gcongr
    _ ≤ c := hc
private lemma faddeevS_logarithmic_argument_mem_strip {τ₀ b₁ b₂ c ε : ℝ}
    (hτ₀ : 0 < τ₀) (hb₁ : -1 < b₁) (hb₂ : b₂ < τ₀)
    (hε1 : ε ≤ 1) (hετ : ε ≤ τ₀ / 2) (hεb : ε ≤ (τ₀ - b₂) / 2)
    (hc : max |b₁ + (1 - τ₀) / 2| |b₂ + (1 - τ₀) / 2| + ε / 2 ≤ c)
    {τ z : ℂ} (hτ : ‖τ - (τ₀ : ℂ)‖ ≤ ε) (hz : z.re ∈ Icc b₁ b₂)
    (hy : 1 ≤ z.im) :
    let w := -I * (z + (1 - τ) / 2)
    0 < τ.re ∧ -1 < z.re ∧ z.re < τ.re ∧ 0 ≤ w.re ∧ |w.im| ≤ c ∧
      w.re = z.im - τ.im / 2 ∧ |τ.im| ≤ 1 := by
  dsimp only
  let w := -I * (z + (1 - τ) / 2)
  have hτhalf : τ₀ / 2 ≤ τ.re ∧ |τ.im| ≤ 1 :=
    re_ge_and_abs_im_le_of_norm_sub_le hτ (by linarith) hε1
  have hτabove : (τ₀ + b₂) / 2 ≤ τ.re :=
    (re_ge_and_abs_im_le_of_norm_sub_le hτ (by linarith) hε1).1
  have hwre : w.re = z.im - τ.im / 2 := by
    simp [w, Complex.mul_re]
    ring_nf
  have hwimc : |w.im| ≤ c := by
    simpa [w] using faddeevS_logarithmic_argument_im_le hc hτ hz
  refine ⟨?_, hb₁.trans_le hz.1, ?_, ?_, hwimc, hwre, hτhalf.2⟩
  · linarith [hτhalf.1]
  · linarith [hz.2, hτabove]
  · rw [hwre]
    linarith [le_abs_self τ.im, hτhalf.2]
private lemma exists_faddeevS_complex_period_radius {ε₀ τ₀ b₂ c₀ c : ℝ}
    (hε₀ : 0 < ε₀) (hτ₀ : 0 < τ₀) (hb₂ : b₂ < τ₀) (hc : c₀ < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ 1 ∧ ε ≤ τ₀ / 2 ∧
      ε ≤ (τ₀ - b₂) / 2 ∧ c₀ + ε / 2 ≤ c := by
  let δτ := min (τ₀ / 2) ((τ₀ - b₂) / 2)
  let δc := min 1 (c - c₀)
  let δ := min δτ δc
  let ε := min ε₀ δ
  have hδτ : 0 < δτ := by dsimp [δτ]; positivity
  have hδc : 0 < δc := by dsimp [δc]; positivity
  have hδ : 0 < δ := lt_min hδτ hδc
  have hε : 0 < ε := lt_min hε₀ hδ
  have hεδ : ε ≤ δ := min_le_right _ _
  refine ⟨ε, hε, min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · exact hεδ.trans (min_le_right _ _) |>.trans (min_le_left _ _)
  · exact hεδ.trans (min_le_left _ _) |>.trans (min_le_left _ _)
  · exact hεδ.trans (min_le_left _ _) |>.trans (min_le_right _ _)
  · have hεc : ε ≤ c - c₀ :=
      hεδ.trans (min_le_right _ _) |>.trans (min_le_right _ _)
    linarith
private lemma norm_remainder_le_of_re_eq_im_sub {τ z w E : ℂ} {C κ : ℝ}
    (hκ : 0 ≤ κ) (hwre : w.re = z.im - τ.im / 2)
    (hτim : |τ.im| ≤ 1) (hE : ‖E‖ ≤ C * Real.exp (-κ * w.re)) :
    ‖E‖ ≤ (C * Real.exp (κ / 2)) * Real.exp (-κ * z.im) := by
  have hCmul : 0 ≤ C * Real.exp (-κ * w.re) := (norm_nonneg E).trans hE
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left hCmul (Real.exp_pos _)
  have hτim' : τ.im ≤ 1 := (le_abs_self τ.im).trans hτim
  calc
    ‖E‖ ≤ C * Real.exp (-κ * w.re) := hE
    _ ≤ C * Real.exp (κ / 2 - κ * z.im) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_le_exp.mpr
      rw [hwre]
      nlinarith
    _ = (C * Real.exp (κ / 2)) * Real.exp (-κ * z.im) := by
      rw [show κ / 2 - κ * z.im = κ / 2 + -κ * z.im by ring_nf, Real.exp_add]
      ring_nf
private lemma norm_exp_I_mul_sub_one_le {z E : ℂ} {D κ : ℝ}
    (hdecay : ‖E‖ ≤ D * Real.exp (-κ * z.im)) (hED : ‖E‖ ≤ D) :
    ‖Complex.exp (I * E) - 1‖ ≤
      (D * Real.exp D) * Real.exp (-κ * z.im) := by
  have hD : 0 ≤ D := (norm_nonneg E).trans hED
  have hexp := Complex.norm_exp_sub_sum_le_norm_mul_exp (I * E) 1
  have hmono : Real.exp ‖E‖ ≤ Real.exp D := Real.exp_le_exp.mpr hED
  calc
    ‖Complex.exp (I * E) - 1‖ ≤ ‖I * E‖ ^ 1 * Real.exp ‖I * E‖ := by
      simpa using hexp
    _ = ‖E‖ * Real.exp ‖E‖ := by simp
    _ ≤ (D * Real.exp (-κ * z.im)) * Real.exp D :=
      mul_le_mul hdecay hmono (Real.exp_pos _).le
        (mul_nonneg hD (Real.exp_pos _).le)
    _ = (D * Real.exp D) * Real.exp (-κ * z.im) := by ring_nf
private lemma norm_faddeevS_sub_one_le_of_log_bound {τ z w E : ℂ} {C κ : ℝ}
    (hκ : 0 ≤ κ) (hy : 0 ≤ z.im)
    (hwre : w.re = z.im - τ.im / 2) (hτim : |τ.im| ≤ 1)
    (hE : ‖E‖ ≤ C * Real.exp (-κ * w.re))
    (hrepresentation : faddeevS z τ = Complex.exp (I * E)) :
    ‖faddeevS z τ - 1‖ ≤
      ((C * Real.exp (κ / 2)) * Real.exp (C * Real.exp (κ / 2))) *
        Real.exp (-κ * z.im) := by
  let D := C * Real.exp (κ / 2)
  have hCmul : 0 ≤ C * Real.exp (-κ * w.re) := (norm_nonneg E).trans hE
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left hCmul (Real.exp_pos _)
  have hD : 0 ≤ D := mul_nonneg hC (Real.exp_nonneg _)
  have hEdecay : ‖E‖ ≤ D * Real.exp (-κ * z.im) := by
    simpa [D] using norm_remainder_le_of_re_eq_im_sub hκ hwre hτim hE
  have hED : ‖E‖ ≤ D := hEdecay.trans (by
    have he : Real.exp (-κ * z.im) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    simpa using mul_le_mul_of_nonneg_left he hD)
  rw [hrepresentation]
  simpa [D] using norm_exp_I_mul_sub_one_le hEdecay hED
theorem exists_norm_faddeevS_sub_one_le_of_re_mem_Icc {τ₀ b₁ b₂ : ℝ}
    (hτ₀ : 0 < τ₀) (hb₁ : -1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ < τ₀) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (τ₀ : ℂ)‖ ≤ ε → z.re ∈ Icc b₁ b₂ → R ≤ z.im →
        ‖faddeevS z τ - 1‖ ≤ C * Real.exp (-κ * z.im) := by
  obtain ⟨c, hc0, hcmax, hc⟩ :=
    exists_faddeevS_logarithmic_substrip hb₁ hb₁₂ hb₂
  obtain ⟨ε₀, C₀, κ, hε₀, hC₀, hκ, hlog⟩ :=
    exists_norm_doubleSineComplexLogRemainder_le hτ₀ hc0 hc
  let c₀ := max |b₁ + (1 - τ₀) / 2| |b₂ + (1 - τ₀) / 2|
  have hc₀c : c₀ < c := by
    change max |b₁ + (1 - τ₀) / 2| |b₂ + (1 - τ₀) / 2| < c
    exact hcmax
  obtain ⟨ε, hε, hε₀', hε1, hετ, hεb, hεc⟩ :=
    exists_faddeevS_complex_period_radius hε₀ hτ₀ hb₂ hc₀c
  let D := C₀ * Real.exp (κ / 2)
  let C := D * Real.exp D
  refine ⟨ε, C, κ, 1, hε, (by dsimp [C, D]; positivity), hκ, by norm_num, ?_⟩
  intro τ z hτ hz hy
  let w := -I * (z + (1 - τ) / 2)
  let E := doubleSineComplexLogRemainder w τ
  obtain ⟨hτre, hzlow, hzup, hwre0, hwim, hwre, hτim⟩ :=
    faddeevS_logarithmic_argument_mem_strip hτ₀ hb₁ hb₂ hε1 hετ hεb
      (by simpa [c₀] using hεc) hτ hz hy
  have hE0 : ‖E‖ ≤ C₀ * Real.exp (-κ * w.re) := by
    simpa [E] using hlog τ w (hτ.trans hε₀') hwre0 hwim
  have hrepresentation : faddeevS z τ = Complex.exp (I * E) := by
    simpa [E, w] using
      faddeevS_eq_exp_doubleSineComplexLogRemainder z τ hτre hzlow hzup
  simpa [C, D] using norm_faddeevS_sub_one_le_of_log_bound
    hκ.le (by linarith) hwre hτim hE0 hrepresentation
private lemma norm_faddeevS_sub_one_le_of_shift (z w τ : ℂ) (n : ℤ)
    {C D p q y : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y)
    (hw : w + n = z) (hτ : τ ∈ Complex.slitPlane) (hwi : 0 < w.im)
    (hphase : ∀ j ∈ Ico (min n 0) (max n 0),
      0 < ((w + 1) / τ + (j : ℂ) * τ⁻¹).im)
    (hstrip : ‖faddeevS w τ - 1‖ ≤ C * Real.exp (-p * y))
    (hfin : qPochhammerFin n ((w + 1) / τ) τ⁻¹ ≠ 0 ∧
      ‖(qPochhammerFin n ((w + 1) / τ) τ⁻¹)⁻¹ - 1‖ ≤
        D * Real.exp (-q * y)) :
    ‖faddeevS z τ - 1‖ ≤
      ((1 + C) * D + C) * Real.exp (-(min p q) * y) := by
  let P := qPochhammerFin n ((w + 1) / τ) τ⁻¹
  have hshift := faddeevS_add_intCast_mul_qPochhammerFin_of_pos_im
    w τ hτ hwi n hphase
  have hshift' : faddeevS z τ * P = faddeevS w τ := by
    simpa only [P, hw] using hshift
  have hquot : faddeevS z τ = faddeevS w τ * P⁻¹ := by
    simpa only [P, div_eq_mul_inv] using (eq_div_iff hfin.1).2 hshift'
  rw [hquot]
  exact norm_mul_sub_one_le_of_exponential_bounds _ _ hp hy hstrip hfin.2
private lemma exists_floor_shift_factor_bound_near_real_period
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (a K : ℝ) :
    ∃ ε D q R : ℝ, 0 < ε ∧ 0 < D ∧ 0 < q ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (τ₀ : ℂ)‖ ≤ ε → |z.re| ≤ K * z.im → R ≤ z.im →
        let n : ℤ := ⌊z.re - a⌋; let w : ℂ := z - n
        (∀ j ∈ Ico (min n 0) (max n 0), 0 < ((w + 1) / τ + (j : ℂ) * τ⁻¹).im) ∧
          qPochhammerFin n ((w + 1) / τ) τ⁻¹ ≠ 0 ∧
            ‖(qPochhammerFin n ((w + 1) / τ) τ⁻¹)⁻¹ - 1‖ ≤
              D * Real.exp (-q * z.im) := by
  obtain ⟨ε, c, hε, hc, hphase⟩ := exists_uniform_floor_phase_im_lower_bound hτ₀ a K
  obtain ⟨C, hC, R, hR, hfin⟩ :=
    exists_norm_qPochhammerFin_inv_sub_one_le K (|a| + 1) c hc
  refine ⟨ε, 2 * C, Real.pi * c, max R 1, hε, by positivity, by positivity,
    lt_of_lt_of_le hR (le_max_left _ _), ?_⟩
  intro τ z hτ hz hy
  let n : ℤ := ⌊z.re - a⌋
  let w : ℂ := z - n
  have hyR : R ≤ z.im := (le_max_left R 1).trans hy
  have hy1 : 1 ≤ z.im := (le_max_right R 1).trans hy
  have hf := floor_window_of_abs_re_le z a K hz
  have hp := hphase τ z hτ hy1 hz
  have hP := hfin z.im n ((w + 1) / τ) τ⁻¹ hyR
    (by simpa only [n, add_assoc] using hf.2) (by simpa only [n, w] using hp)
  refine ⟨fun j hj => (mul_pos hc (by linarith)).trans_le (hp j hj), hP.1, ?_⟩
  simpa only [mul_assoc] using hP.2
private lemma exists_norm_faddeevS_sub_one_le_of_window
    {τ₀ a : ℝ} (hτ₀ : 0 < τ₀) (ha : -1 < a) (haτ : a + 1 < τ₀) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (τ₀ : ℂ)‖ ≤ ε → |z.re| ≤ K * z.im → R ≤ z.im →
        ‖faddeevS z τ - 1‖ ≤ C * Real.exp (-κ * z.im) := by
  obtain ⟨εs, Cs, κs, Rs, hεs, hCs, hκs, hRs, hs⟩ :=
    exists_norm_faddeevS_sub_one_le_of_re_mem_Icc hτ₀ ha (by linarith) haτ
  obtain ⟨εf, D, q, Rf, hεf, hD, hq, hRf, hf⟩ :=
    exists_floor_shift_factor_bound_near_real_period hτ₀ a K
  let ε := min εs (min εf (τ₀ / 2))
  let C := (1 + Cs) * D + Cs
  let κ := min κs q
  let R := max Rs Rf
  refine ⟨ε, C, κ, R, (by dsimp [ε]; positivity), (by dsimp [C]; positivity),
    (by dsimp [κ]; positivity), (by dsimp [R]; positivity), ?_⟩
  intro τ z hτ hz hy
  let n : ℤ := ⌊z.re - a⌋
  let w : ℂ := z - n
  have hw := (floor_window_of_abs_re_le z a K hz).1
  have hfin := hf τ z (hτ.trans ((min_le_right _ _).trans (min_le_left _ _))) hz
    ((le_max_right Rs Rf).trans hy)
  have hstrip : ‖faddeevS w τ - 1‖ ≤ Cs * Real.exp (-κs * z.im) := by
    simpa [w] using hs τ w (hτ.trans (min_le_left _ _)) (by simpa only [n, w] using hw)
      (by simpa [w] using (le_max_left Rs Rf).trans hy)
  apply norm_faddeevS_sub_one_le_of_shift z w τ n hκs.le
    (by linarith [hRs, (le_max_left Rs Rf).trans hy]) (by simp [w, n])
    (Complex.mem_slitPlane_iff.mpr (Or.inl (re_pos_of_norm_sub_le
      ((min_le_right _ _).trans (min_le_right _ _) |>.trans_lt (by linarith)) hτ)))
    (by simpa [w] using hRs.trans_le ((le_max_left Rs Rf).trans hy))
    (by simpa only [n, w] using hfin.1) hstrip
  simpa only [C, κ, n, w] using hfin.2
theorem exists_norm_faddeevS_sub_one_le_near_real_period {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (τ₀ : ℂ)‖ ≤ ε → |z.re| ≤ K * z.im → R ≤ z.im →
        ‖faddeevS z τ - 1‖ ≤ C * Real.exp (-κ * z.im) := by
  exact exists_norm_faddeevS_sub_one_le_of_window hτ₀
    (a := τ₀ / 2 - 1) (by linarith) (by linarith) K
theorem exists_norm_faddeevS_affine_sub_one_le
    {q₀ : ℂ} {a b t : ℂ → ℂ} {a₀ t₀ : ℝ}
    (ha : ContinuousAt a q₀) (hb : ContinuousAt b q₀) (ht : ContinuousAt t q₀)
    (ha₀ : a q₀ = (a₀ : ℂ)) (ht₀ : t q₀ = (t₀ : ℂ))
    (ha₀pos : 0 < a₀) (ht₀pos : 0 < t₀) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (q z : ℂ), ‖q - q₀‖ ≤ ε → |z.re| ≤ K * z.im → R ≤ z.im →
        ‖faddeevS (a q * z + b q) (t q) - 1‖ ≤ C * Real.exp (-κ * z.im) := by
  obtain ⟨εg, c, L, Rg, hεg, hc, hL, hRg, hgeom⟩ :=
    exists_upperSector_affine_near_parameter ha hb ha₀ ha₀pos K
  obtain ⟨εu, C, κu, Ru, hεu, hC, hκu, hRu, hupper⟩ :=
    exists_norm_faddeevS_sub_one_le_near_real_period ht₀pos L
  obtain ⟨δt, hδt, ht'⟩ := ContinuousAt.exists_norm_sub_le ht hεu
  let ε := min εg δt
  let κ := κu * c
  let R := max Rg (Ru / c)
  refine ⟨ε, C, κ, R, (by dsimp [ε]; positivity), hC, (by dsimp [κ]; positivity),
    (by dsimp [R]; positivity), ?_⟩
  intro q z hq hz hy
  have htq : ‖t q - (t₀ : ℂ)‖ ≤ εu := by
    simpa only [ht₀] using ht' q (hq.trans (min_le_right _ _))
  have hg := hgeom q z (hq.trans (min_le_left _ _)) hz ((le_max_left _ _).trans hy)
  have hbound := hupper (t q) (a q * z + b q) htq hg.2 (by
    have := (div_le_iff₀ hc).mp ((le_max_right Rg (Ru / c)).trans hy)
    nlinarith [hg.1])
  have hexp : -κu * (a q * z + b q).im ≤ -(κu * c) * z.im := by
    nlinarith [hg.1]
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by simpa only [κ] using hexp)) hC.le)
private lemma faddeevS_div_exp_eq_inv (z τ : ℂ) (hτ : τ ≠ 0)
    (hzden : barnesDoubleGammaInv (τ - z) 1 τ ≠ 0)
    (hwden : barnesDoubleGammaInv (z + 1) 1 τ ≠ 0) :
    faddeevS z τ / Complex.exp (-Real.pi * I *
      (z ^ 2 / τ - (1 - τ⁻¹) * z + (τ + τ⁻¹) / 6 - 1 / 2)) =
      (faddeevS (-z + τ - 1) τ)⁻¹ := by
  let E := Complex.exp (-Real.pi * I *
    (z ^ 2 / τ - (1 - τ⁻¹) * z + (τ + τ⁻¹) / 6 - 1 / 2))
  have hwden' : barnesDoubleGammaInv (1 - (-z)) 1 τ ≠ 0 := by
    simpa [sub_eq_add_neg, add_comm] using hwden
  have hzden' : barnesDoubleGammaInv (-z + τ) 1 τ ≠ 0 := by
    simpa [sub_eq_add_neg, add_comm] using hzden
  have hreflect : faddeevS (-z + τ - 1) τ * faddeevS z τ = E := by
    convert faddeevS_mul_neg (-z) τ hτ hwden' hzden' using 1
    · simp
    · dsimp [E]
      congr 1
      ring
  have hwne : faddeevS (-z + τ - 1) τ ≠ 0 := by
    intro hw
    rw [hw, zero_mul] at hreflect
    exact Complex.exp_ne_zero _ hreflect.symm
  change faddeevS z τ / E = (faddeevS (-z + τ - 1) τ)⁻¹
  apply (div_eq_iff (Complex.exp_ne_zero _)).2
  change faddeevS z τ = (faddeevS (-z + τ - 1) τ)⁻¹ * E
  rw [← hreflect]
  simp [hwne]
private lemma exists_norm_faddeevS_reflected_sub_one_le
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (τ₀ : ℂ)‖ ≤ ε → |z.re| ≤ K * (-z.im) → R ≤ -z.im →
        ‖faddeevS (-z + τ - 1) τ - 1‖ ≤ C * Real.exp (-κ * (-z.im)) := by
  obtain ⟨ε, C, κ, R, hε, hC, hκ, hR, hbound⟩ :=
    exists_norm_faddeevS_affine_sub_one_le
      (q₀ := (τ₀ : ℂ)) (a := fun _ => 1) (b := fun τ => τ - 1) (t := id)
      (a₀ := 1) (t₀ := τ₀) continuousAt_const
      (continuousAt_id.sub continuousAt_const) continuousAt_id (by simp) (by simp)
      (by norm_num) hτ₀ K
  refine ⟨ε, C, κ, R, hε, hC, hκ, hR, fun τ z hτ hz hy => ?_⟩
  simpa only [one_mul, id_eq, Complex.neg_re, Complex.neg_im, abs_neg, sub_eq_add_neg, add_assoc] using
    hbound τ (-z) hτ (by simpa only [Complex.neg_re, Complex.neg_im, abs_neg] using hz)
      (by simpa only [Complex.neg_im] using hy)
private lemma norm_faddeevS_div_exp_sub_one_le (z τ : ℂ) {C κ y : ℝ}
    (hslit : τ ∈ Complex.slitPlane) (hz : z.im < 0) (hzdiv : (z / τ).im < 0)
    (hdecay : ‖faddeevS (-z + τ - 1) τ - 1‖ ≤ C * Real.exp (-κ * y))
    (hκy : 2 * C ≤ κ * y) :
    ‖faddeevS z τ / Complex.exp (-Real.pi * I *
      (z ^ 2 / τ - (1 - τ⁻¹) * z + (τ + τ⁻¹) / 6 - 1 / 2)) - 1‖ ≤
        2 * C * Real.exp (-κ * y) := by
  let w := -z + τ - 1
  have hdecay' : ‖faddeevS w τ - 1‖ ≤ C * Real.exp (-κ * y) := by
    simpa [w] using hdecay
  have hhalf : ‖faddeevS w τ - 1‖ ≤ 1 / 2 := hdecay'.trans (by
    nlinarith [two_mul_mul_exp_neg_le_one κ C y hκy])
  obtain ⟨_, hinv⟩ := norm_inv_sub_one_le_two_mul_norm_sub_one (faddeevS w τ) hhalf
  have hzden := faddeevS_denominator_ne_zero_of_neg_im z τ hslit hz hzdiv
  have hwden := faddeevS_numerator_ne_zero_of_neg_im z τ hslit hz hzdiv
  have hreflect := faddeevS_div_exp_eq_inv z τ
    (Complex.slitPlane_ne_zero hslit) hzden hwden
  rw [hreflect]
  calc
    ‖(faddeevS w τ)⁻¹ - 1‖ ≤ 2 * ‖faddeevS w τ - 1‖ := hinv
    _ ≤ 2 * (C * Real.exp (-κ * y)) := mul_le_mul_of_nonneg_left hdecay' (by norm_num)
    _ = 2 * C * Real.exp (-κ * y) := by ring
theorem exists_norm_faddeevS_div_exp_sub_one_le
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (τ₀ : ℂ)‖ ≤ ε → |z.re| ≤ K * (-z.im) → R ≤ -z.im →
        ‖faddeevS z τ / Complex.exp (-Real.pi * I *
          (z ^ 2 / τ - (1 - τ⁻¹) * z + (τ + τ⁻¹) / 6 - 1 / 2)) - 1‖ ≤
            C * Real.exp (-κ * (-z.im)) := by
  obtain ⟨εr, Cr, κ, Rr, hεr, hCr, hκ, hRr, hreflected⟩ :=
    exists_norm_faddeevS_reflected_sub_one_le hτ₀ K
  obtain ⟨εn, cn, hεn, hcn, hn⟩ := exists_uniform_div_im_lower_bound hτ₀ K
  let ε := min εr (min εn (τ₀ / 2))
  let C := 2 * Cr
  let R := max Rr (2 * Cr / κ)
  refine ⟨ε, C, κ, R, (by dsimp [ε]; positivity), (by dsimp [C]; positivity),
    hκ, (by dsimp [R]; positivity), ?_⟩
  intro τ z hτ hz hy
  let y := -z.im
  have hyRr : Rr ≤ y := (le_max_left _ _).trans hy
  have hypos : 0 < y := hRr.trans_le hyRr
  have hdecay := hreflected τ z (hτ.trans (min_le_left _ _)) hz (by simpa [y] using hyRr)
  have hnpos := hn τ (-z) (hτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (by simpa [y] using hypos.le) (by simpa [y] using hz)
  have hzdivneg : (z / τ).im < 0 := by
    have := (mul_pos hcn hypos).trans_le (by simpa [y] using hnpos)
    simpa only [neg_div, Complex.neg_im, neg_pos] using this
  have hκy : 2 * Cr ≤ κ * y := by
    have := (div_le_iff₀ hκ).mp ((le_max_right Rr (2 * Cr / κ)).trans hy)
    nlinarith
  have hslit : τ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (re_pos_of_norm_sub_le
      ((min_le_right _ _).trans (min_le_right _ _) |>.trans_lt (by linarith)) hτ))
  have hzneg : z.im < 0 := by simpa [y] using neg_lt_zero.mpr hypos
  simpa [C, y] using norm_faddeevS_div_exp_sub_one_le z τ hslit hzneg hzdivneg
    (by simpa [y] using hdecay) hκy
theorem exists_norm_faddeevS_affine_div_exp_sub_one_le
    {q₀ : ℂ} {a b t : ℂ → ℂ} {a₀ t₀ : ℝ}
    (ha : ContinuousAt a q₀) (hb : ContinuousAt b q₀) (ht : ContinuousAt t q₀)
    (ha₀ : a q₀ = (a₀ : ℂ)) (ht₀ : t q₀ = (t₀ : ℂ))
    (ha₀pos : 0 < a₀) (ht₀pos : 0 < t₀) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (q z : ℂ), ‖q - q₀‖ ≤ ε → |z.re| ≤ K * (-z.im) → R ≤ -z.im →
        ‖faddeevS (a q * z + b q) (t q) / Complex.exp (-Real.pi * I *
          ((a q * z + b q) ^ 2 / t q - (1 - (t q)⁻¹) * (a q * z + b q) +
            (t q + (t q)⁻¹) / 6 - 1 / 2)) - 1‖ ≤
            C * Real.exp (-κ * (-z.im)) := by
  obtain ⟨εg, c, L, Rg, hεg, hc, hL, hRg, hgeom⟩ :=
    exists_lowerSector_affine_near_parameter ha hb ha₀ ha₀pos K
  obtain ⟨εl, C, κl, Rl, hεl, hC, hκl, hRl, hlower⟩ :=
    exists_norm_faddeevS_div_exp_sub_one_le ht₀pos L
  obtain ⟨δt, hδt, ht'⟩ := ContinuousAt.exists_norm_sub_le ht hεl
  let ε := min εg δt
  let κ := κl * c
  let R := max Rg (Rl / c)
  refine ⟨ε, C, κ, R, (by dsimp [ε]; positivity), hC, (by dsimp [κ]; positivity),
    (by dsimp [R]; positivity), ?_⟩
  intro q z hq hz hy
  have htq : ‖t q - (t₀ : ℂ)‖ ≤ εl := by
    simpa only [ht₀] using ht' q (hq.trans (min_le_right _ _))
  have hg := hgeom q z (hq.trans (min_le_left _ _)) hz ((le_max_left _ _).trans hy)
  have hbound := hlower (t q) (a q * z + b q) htq hg.2 (by
    have := (div_le_iff₀ hc).mp ((le_max_right Rg (Rl / c)).trans hy)
    nlinarith [hg.1])
  have hexp : -κl * (-(a q * z + b q).im) ≤ -(κl * c) * (-z.im) := by
    nlinarith [hg.1]
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by simpa only [κ] using hexp)) hC.le)
end SIC
end
end

section
noncomputable section
open Complex Real Filter
open scoped Topology
namespace SIC
def qTheta (z τ : ℂ) : ℂ :=
  qPochhammer z τ * qPochhammer (τ - z) τ
theorem qTheta_add_intCast (z τ : ℂ) (k : ℤ) : qTheta (z + k) τ = qTheta z τ := by
  unfold qTheta
  rw [qPochhammer_add_intCast z τ k]
  rw [show τ - (z + (k : ℂ)) = (τ - z) + ((-k : ℤ) : ℂ) by push_cast; ring,
    qPochhammer_add_intCast]
theorem qTheta_add_self (z τ : ℂ) (hτ : 0 < τ.im) :
    qTheta (z + τ) τ = -Complex.exp (-(2 * π * I * z)) * qTheta z τ := by
  let E := Complex.exp (2 * π * I * z)
  let F := Complex.exp (-(2 * π * I * z))
  have hsplit₁ : (1 - E) * qPochhammer (z + τ) τ = qPochhammer z τ := by
    simpa [E, qPochhammerFin_one] using
      qPochhammerFin_natCast_mul_qPochhammer_add 1 z τ hτ
  have hsplit₂ : (1 - F) * qPochhammer (τ - z) τ = qPochhammer (-z) τ := by
    simpa [F, qPochhammerFin_one, sub_eq_add_neg, add_comm] using
      qPochhammerFin_natCast_mul_qPochhammer_add 1 (-z) τ hτ
  have hEF : E * F = 1 := by
    simp [E, F, Complex.exp_neg]
  have hfactor : 1 - F = -F * (1 - E) := by
    calc 1 - F = E * F - F := by rw [hEF]
      _ = -F * (1 - E) := by ring
  by_cases hE : E = 1
  · have hF : F = 1 := by simp [E, F, Complex.exp_neg, hE]
    have hz : qPochhammer z τ = 0 := by simpa [hE] using hsplit₁.symm
    have hnz : qPochhammer (-z) τ = 0 := by simpa [hF] using hsplit₂.symm
    simp [qTheta, hz, hnz, show τ - (z + τ) = -z by ring]
  · have hkey : qTheta (z + τ) τ * (1 - E) =
        (-F * qTheta z τ) * (1 - E) := by
      simp only [qTheta, show τ - (z + τ) = -z by ring]
      calc
        qPochhammer (z + τ) τ * qPochhammer (-z) τ * (1 - E) =
            ((1 - E) * qPochhammer (z + τ) τ) * qPochhammer (-z) τ := by ring
        _ = qPochhammer z τ * qPochhammer (-z) τ := by rw [hsplit₁]
        _ = qPochhammer z τ * ((1 - F) * qPochhammer (τ - z) τ) := by rw [hsplit₂]
        _ = (-F * (qPochhammer z τ * qPochhammer (τ - z) τ)) * (1 - E) := by
          rw [hfactor]; ring
    exact mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hE)) hkey
private lemma qTheta_intCast_add_intCast_mul_eq_zero (m n : ℤ) (τ : ℂ) :
    qTheta (m + n * τ) τ = 0 := by
  by_cases hn : n ≤ 0
  · have hj : (((-n).toNat : ℕ) : ℂ) = -(n : ℂ) := by
      exact_mod_cast (Int.toNat_of_nonneg (neg_nonneg.mpr hn))
    have hz := qPochhammer_intCast_sub_natCast_mul_eq_zero m (-n).toNat τ
    have hz' : qPochhammer ((m : ℂ) + (n : ℂ) * τ) τ = 0 := by
      simpa [hj] using hz
    simp [qTheta, hz']
  · have hn' : 0 ≤ n - 1 := by omega
    have hj : ((((n - 1).toNat : ℕ) : ℂ)) = (n : ℂ) - 1 := by
      exact_mod_cast (Int.toNat_of_nonneg hn')
    have harg : τ - ((m : ℂ) + (n : ℂ) * τ) =
        ((-m : ℤ) : ℂ) - (((n - 1).toNat : ℕ) : ℂ) * τ := by
      rw [hj]
      push_cast
      ring
    have hz := qPochhammer_intCast_sub_natCast_mul_eq_zero (-m) (n - 1).toNat τ
    rw [qTheta, harg, hz, mul_zero]
theorem qTheta_eq_zero_iff (z τ : ℂ) (hτ : 0 < τ.im) :
    qTheta z τ = 0 ↔ ∃ m n : ℤ, z = m + n * τ := by
  constructor
  · intro hz
    rcases (mul_eq_zero.mp hz) with hfirst | hsecond
    · obtain ⟨j, k, hjk⟩ := (qPochhammer_eq_zero_iff z τ hτ).mp hfirst
      refine ⟨k, -(j : ℤ), ?_⟩
      rw [hjk]
      push_cast
      ring
    · obtain ⟨j, k, hjk⟩ := (qPochhammer_eq_zero_iff (τ - z) τ hτ).mp hsecond
      refine ⟨-k, (j : ℤ) + 1, ?_⟩
      push_cast
      linear_combination -hjk
  · rintro ⟨m, n, rfl⟩
    exact qTheta_intCast_add_intCast_mul_eq_zero m n τ
theorem continuous_qTheta (τ : ℂ) (hτ : 0 < τ.im) : Continuous fun z => qTheta z τ := by
  unfold qTheta
  exact (qPochhammer_continuous τ hτ).mul
    ((qPochhammer_continuous τ hτ).comp (by fun_prop))
theorem tendsto_qTheta_div_self (τ : ℂ) (hτ : 0 < τ.im) :
    Tendsto (fun u => qTheta u τ / u) (𝓝[≠] 0) (𝓝 (-2 * π * I * qPochhammer τ τ ^ 2)) := by
  have hlin : HasDerivAt (fun u : ℂ => (2 * π * I) * u) (2 * π * I) 0 := by
    convert (hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I) using 1 <;> simp
  have hderiv : HasDerivAt (fun u : ℂ => 1 - Complex.exp (2 * π * I * u))
      (-(2 * π * I)) 0 := by
    convert ((Complex.hasDerivAt_exp ((2 * π * I) * 0)).comp 0 hlin).const_sub 1
      using 1 <;> simp
  have hslope : Tendsto (fun u : ℂ => (1 - Complex.exp (2 * π * I * u)) / u)
      (𝓝[≠] 0) (𝓝 (-(2 * π * I))) := by
    simpa [div_eq_mul_inv, mul_comm] using hderiv.tendsto_slope_zero
  have htail : Tendsto (fun u : ℂ =>
      qPochhammer (u + τ) τ * qPochhammer (τ - u) τ) (𝓝[≠] 0)
      (𝓝 (qPochhammer τ τ ^ 2)) := by
    have hcont : Continuous (fun u : ℂ =>
        qPochhammer (u + τ) τ * qPochhammer (τ - u) τ) :=
      ((qPochhammer_continuous τ hτ).comp (by fun_prop)).mul
        ((qPochhammer_continuous τ hτ).comp (by fun_prop))
    simpa [pow_two] using (hcont.tendsto 0).mono_left
      (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hsplit (u : ℂ) :
      (1 - Complex.exp (2 * π * I * u)) * qPochhammer (u + τ) τ =
        qPochhammer u τ := by
    simpa [qPochhammerFin_one] using
      qPochhammerFin_natCast_mul_qPochhammer_add 1 u τ hτ
  convert (hslope.mul htail) using 1
  · ext u
    rw [qTheta, div_eq_mul_inv, ← hsplit u]
    ring
  · ring_nf
theorem exists_norm_qTheta_le (τ : ℂ) (hτ : 0 < τ.im) (A B : ℝ) :
    ∃ C, ∀ z : ℂ, A ≤ z.im → z.im ≤ B → ‖qTheta z τ‖ ≤ C := by
  let K : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc A B
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_qTheta τ hτ).continuousOn
  refine ⟨C, ?_⟩
  intro z hA hB
  obtain ⟨k, hre0, hre1, him⟩ := exists_intCast_sub_re_mem_Icc z
  have hθ : qTheta (z - k) τ = qTheta z τ := by
    simpa [sub_eq_add_neg] using qTheta_add_intCast z τ (-k)
  have hmem : z - (k : ℂ) ∈ K := by
    change (z - (k : ℂ)).re ∈ Set.Icc (0 : ℝ) 1 ∧
      (z - (k : ℂ)).im ∈ Set.Icc A B
    exact ⟨⟨hre0, hre1⟩, by rw [him]; exact ⟨hA, hB⟩⟩
  rw [← hθ]
  exact hC _ hmem
private lemma qTheta_exists_reduced_dist (z τ : ℂ) (δ : ℝ)
    (h0 : 0 ≤ z.im) (h1 : z.im ≤ τ.im)
    (hdist : ∀ m n : ℤ, δ ≤ ‖z - (m + n * τ)‖) :
    ∃ w : ℂ, 0 ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ τ.im ∧
      (∀ m n : ℤ, δ ≤ ‖w - (m + n * τ)‖) ∧ qTheta w τ = qTheta z τ := by
  obtain ⟨k, hr0, hr1, hi⟩ := exists_intCast_sub_re_mem_Icc z
  have hθ : qTheta (z - k) τ = qTheta z τ := by
    simpa [sub_eq_add_neg] using qTheta_add_intCast z τ (-k)
  refine ⟨z - k, hr0, hr1, ?_, ?_, ?_, hθ⟩
  · rwa [hi]
  · rwa [hi]
  · intro m n
    calc
      δ ≤ ‖z - (((m + k : ℤ) : ℂ) + (n : ℂ) * τ)‖ := hdist (m + k) n
      _ = ‖(z - (k : ℂ)) - ((m : ℂ) + (n : ℂ) * τ)‖ := by
        congr 1
        push_cast
        ring
private lemma qTheta_compact_reduced_dist (τ : ℂ) (δ : ℝ) :
    IsCompact {w : ℂ | w ∈ (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc 0 τ.im) ∧
      ∀ m n : ℤ, δ ≤ ‖w - (m + n * τ)‖} := by
  have hclosed : IsClosed {w : ℂ | ∀ m n : ℤ, δ ≤ ‖w - (m + n * τ)‖} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun m => isClosed_iInter (fun n =>
      isClosed_le continuous_const (by fun_prop)))
  exact (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset
    ((isClosed_Icc.reProdIm isClosed_Icc).inter hclosed) (fun _ hw => hw.1)
theorem exists_pos_le_norm_qTheta (τ : ℂ) (hτ : 0 < τ.im) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ τ.im →
      (∀ m n : ℤ, δ ≤ ‖z - (m + n * τ)‖) → c ≤ ‖qTheta z τ‖ := by
  let S : Set ℂ := {w | w ∈ (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc 0 τ.im) ∧
    ∀ m n : ℤ, δ ≤ ‖w - (m + n * τ)‖}
  have hS : IsCompact S := qTheta_compact_reduced_dist τ δ
  have hreduce (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im ≤ τ.im)
      (hd : ∀ m n : ℤ, δ ≤ ‖z - (m + n * τ)‖) :
      ∃ w ∈ S, qTheta w τ = qTheta z τ := by
    obtain ⟨w, hr0, hr1, hi0, hi1, hw, hθ⟩ :=
      qTheta_exists_reduced_dist z τ δ h0 h1 hd
    exact ⟨w, ⟨⟨⟨hr0, hr1⟩, ⟨hi0, hi1⟩⟩, hw⟩, hθ⟩
  by_cases hne : S.Nonempty
  · obtain ⟨w, hw, hmin⟩ := hS.exists_isMinOn hne
      (continuous_qTheta τ hτ).norm.continuousOn
    have hwne : qTheta w τ ≠ 0 := by
      intro hz
      obtain ⟨m, n, hmn⟩ := (qTheta_eq_zero_iff w τ hτ).mp hz
      have hd := hw.2 m n
      rw [hmn, sub_self, norm_zero] at hd
      exact (not_le_of_gt hδ) hd
    refine ⟨‖qTheta w τ‖, norm_pos_iff.mpr hwne, ?_⟩
    intro z h0 h1 hd
    obtain ⟨v, hv, hθ⟩ := hreduce z h0 h1 hd
    rw [← hθ]
    exact hmin hv
  · refine ⟨1, by norm_num, ?_⟩
    intro z h0 h1 hd
    obtain ⟨w, hw, _⟩ := hreduce z h0 h1 hd
    exact (hne ⟨w, hw⟩).elim
private lemma qTheta_exists_shift_strip (z τ : ℂ) (hτ : 0 < τ.im) (δ : ℝ)
    (hd : ∀ m n : ℤ, δ ≤ ‖z - (m + n * τ)‖) :
    ∃ n : ℤ, 0 ≤ (z + n * τ).im ∧ (z + n * τ).im ≤ τ.im ∧
      ∀ m j : ℤ, δ ≤ ‖(z + n * τ) - (m + j * τ)‖ := by
  let n := ⌈-z.im / τ.im⌉
  have hlo : -z.im / τ.im ≤ (n : ℝ) := Int.le_ceil _
  have hhi : (n : ℝ) < -z.im / τ.im + 1 := Int.ceil_lt_add_one _
  have him : (z + (n : ℂ) * τ).im = z.im + (n : ℝ) * τ.im := by simp
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [him]
    have := (div_le_iff₀ hτ).mp hlo
    nlinarith
  · rw [him]
    have := (lt_div_iff₀ hτ).mp (show (n : ℝ) - 1 < -z.im / τ.im by linarith)
    linarith
  · intro m j
    calc
      δ ≤ ‖z - ((m : ℂ) + ((j - n : ℤ) : ℂ) * τ)‖ := hd m (j - n)
      _ = ‖(z + (n : ℂ) * τ) - ((m : ℂ) + (j : ℂ) * τ)‖ := by
        congr 1
        push_cast
        ring
def qThetaGrowth (u τ : ℂ) : ℝ :=
  π * u.im ^ 2 / τ.im - π * u.im
theorem qThetaGrowth_add (u a τ : ℂ) :
    qThetaGrowth (u + a) τ - qThetaGrowth u τ = 2 * π * a.im * u.im / τ.im + qThetaGrowth a τ := by
  unfold qThetaGrowth
  rw [Complex.add_im]
  ring
private lemma qThetaGrowth_add_self (u τ : ℂ) (hτ : 0 < τ.im) :
    qThetaGrowth (u + τ) τ - qThetaGrowth u τ = 2 * π * u.im := by
  rw [qThetaGrowth_add]
  have hne : τ.im ≠ 0 := ne_of_gt hτ
  have hself : qThetaGrowth τ τ = 0 := by
    unfold qThetaGrowth
    field_simp [hne]
    ring
  rw [hself]
  field_simp [hne]
  ring
def qThetaNormalizedNorm (u τ : ℂ) : ℝ :=
  ‖qTheta u τ‖ * Real.exp (-qThetaGrowth u τ)
theorem qThetaNormalizedNorm_nonneg (u τ : ℂ) : 0 ≤ qThetaNormalizedNorm u τ := by
  unfold qThetaNormalizedNorm
  positivity
theorem qThetaNormalizedNorm_add_intCast (u τ : ℂ) (m : ℤ) :
    qThetaNormalizedNorm (u + m) τ = qThetaNormalizedNorm u τ := by
  simp [qThetaNormalizedNorm, qTheta_add_intCast, qThetaGrowth, Complex.add_im]
private lemma norm_qTheta_add_self (u τ : ℂ) (hτ : 0 < τ.im) :
    ‖qTheta (u + τ) τ‖ =
      Real.exp (qThetaGrowth (u + τ) τ - qThetaGrowth u τ) * ‖qTheta u τ‖ := by
  rw [qTheta_add_self u τ hτ, norm_mul, norm_neg, Complex.norm_exp,
    qThetaGrowth_add_self u τ hτ]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
private lemma qThetaNormalizedNorm_periodic (τ : ℂ) (hτ : 0 < τ.im) :
    Function.Periodic (fun u => qThetaNormalizedNorm u τ) τ := by
  intro u
  change ‖qTheta (u + τ) τ‖ * Real.exp (-qThetaGrowth (u + τ) τ) =
    ‖qTheta u τ‖ * Real.exp (-qThetaGrowth u τ)
  rw [norm_qTheta_add_self u τ hτ]
  calc
    _ = ‖qTheta u τ‖ *
        (Real.exp (qThetaGrowth (u + τ) τ - qThetaGrowth u τ) *
          Real.exp (-qThetaGrowth (u + τ) τ)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring_nf
theorem qThetaNormalizedNorm_add_intCast_mul (u τ : ℂ) (hτ : 0 < τ.im) (n : ℤ) :
    qThetaNormalizedNorm (u + n * τ) τ = qThetaNormalizedNorm u τ := by
  exact ((qThetaNormalizedNorm_periodic τ hτ).int_mul n) u
theorem qThetaNormalizedNorm_lattice (u τ : ℂ) (hτ : 0 < τ.im) (m n : ℤ) :
    qThetaNormalizedNorm (u + (m + n * τ)) τ = qThetaNormalizedNorm u τ := by
  rw [show u + ((m : ℂ) + n * τ) = (u + m) + n * τ by ring,
    qThetaNormalizedNorm_add_intCast_mul _ τ hτ n, qThetaNormalizedNorm_add_intCast]
theorem norm_qTheta_eq_normalized_mul_exp (u τ : ℂ) :
    ‖qTheta u τ‖ = qThetaNormalizedNorm u τ * Real.exp (qThetaGrowth u τ) := by
  rw [qThetaNormalizedNorm, mul_assoc, ← Real.exp_add]
  simp
theorem norm_qTheta_add_intCast_mul (u τ : ℂ) (hτ : 0 < τ.im) (n : ℤ) :
    ‖qTheta (u + n * τ) τ‖ =
      Real.exp (qThetaGrowth (u + n * τ) τ - qThetaGrowth u τ) * ‖qTheta u τ‖ := by
  have h := qThetaNormalizedNorm_add_intCast_mul u τ hτ n
  calc
    ‖qTheta (u + n * τ) τ‖ = qThetaNormalizedNorm (u + n * τ) τ *
        Real.exp (qThetaGrowth (u + n * τ) τ) :=
      norm_qTheta_eq_normalized_mul_exp _ _
    _ = qThetaNormalizedNorm u τ * Real.exp (qThetaGrowth (u + n * τ) τ) := by
      rw [h]
    _ = Real.exp (qThetaGrowth (u + n * τ) τ - qThetaGrowth u τ) *
          ‖qTheta u τ‖ := by
      rw [norm_qTheta_eq_normalized_mul_exp u τ]
      have he : Real.exp (qThetaGrowth (u + n * τ) τ) =
          Real.exp (qThetaGrowth (u + n * τ) τ - qThetaGrowth u τ) *
            Real.exp (qThetaGrowth u τ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring
private lemma qThetaGrowth_strip_bounds (u τ : ℂ) (hτ : 0 < τ.im)
    (h0 : 0 ≤ u.im) (h1 : u.im ≤ τ.im) :
    -(π * τ.im) / 4 ≤ qThetaGrowth u τ ∧ qThetaGrowth u τ ≤ 0 := by
  have hfirst : 0 ≤ π * (2 * u.im - τ.im) ^ 2 / (4 * τ.im) := by positivity
  have hformula_lower : qThetaGrowth u τ + π * τ.im / 4 =
      π * (2 * u.im - τ.im) ^ 2 / (4 * τ.im) := by
    unfold qThetaGrowth
    field_simp
    ring
  have hprod : 0 ≤ π * (u.im * (τ.im - u.im)) :=
    mul_nonneg Real.pi_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))
  have hformula : qThetaGrowth u τ = -(π * (u.im * (τ.im - u.im))) / τ.im := by
    unfold qThetaGrowth
    field_simp
    ring
  constructor
  · rw [← hformula_lower] at hfirst
    linarith
  · rw [hformula]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hprod) hτ.le
private lemma qThetaNormalizedNorm_upper_strip (τ : ℂ) (hτ : 0 < τ.im)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ τ.im → ‖qTheta z τ‖ ≤ C)
    (u : ℂ) (h0 : 0 ≤ u.im) (h1 : u.im ≤ τ.im) :
    qThetaNormalizedNorm u τ ≤ C * Real.exp (π * τ.im / 4) := by
  have hΓ := (qThetaGrowth_strip_bounds u τ hτ h0 h1).1
  calc
    qThetaNormalizedNorm u τ = Real.exp (-qThetaGrowth u τ) * ‖qTheta u τ‖ := by
      unfold qThetaNormalizedNorm
      ring
    _ ≤ Real.exp (-qThetaGrowth u τ) * C :=
      mul_le_mul_of_nonneg_left (hC u h0 h1) (Real.exp_pos _).le
    _ ≤ Real.exp (π * τ.im / 4) * C :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hC0
    _ = C * Real.exp (π * τ.im / 4) := mul_comm _ _
theorem exists_qThetaNormalizedNorm_le (τ : ℂ) (hτ : 0 < τ.im) :
    ∃ C ≥ 0, ∀ u : ℂ, qThetaNormalizedNorm u τ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_qTheta_le τ hτ 0 τ.im
  have hC0 : 0 ≤ C :=
    (norm_nonneg (qTheta 0 τ)).trans (hC 0 (by simp) (by simpa using hτ.le))
  refine ⟨C * Real.exp (π * τ.im / 4),
    mul_nonneg hC0 (Real.exp_pos _).le, ?_⟩
  intro u
  obtain ⟨n, h0, h1, _⟩ := qTheta_exists_shift_strip u τ hτ 0
    (fun m j => norm_nonneg _)
  have hstrip := qThetaNormalizedNorm_upper_strip τ hτ C hC0 hC
    (u + n * τ) h0 h1
  rw [← qThetaNormalizedNorm_add_intCast_mul u τ hτ n]
  exact hstrip
theorem exists_norm_qTheta_le_exp (τ : ℂ) (hτ : 0 < τ.im) :
    ∃ C, ∀ u : ℂ, ‖qTheta u τ‖ ≤ C * Real.exp (qThetaGrowth u τ) := by
  obtain ⟨C, _, hC⟩ := exists_qThetaNormalizedNorm_le τ hτ
  refine ⟨C, fun u => ?_⟩
  rw [norm_qTheta_eq_normalized_mul_exp u τ]
  exact mul_le_mul_of_nonneg_right (hC u) (Real.exp_pos _).le
private lemma qThetaNormalizedNorm_lower_strip (τ : ℂ) (hτ : 0 < τ.im)
    (δ c : ℝ)
    (hc : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ τ.im →
      (∀ m n : ℤ, δ ≤ ‖z - (m + n * τ)‖) → c ≤ ‖qTheta z τ‖)
    (u : ℂ) (h0 : 0 ≤ u.im) (h1 : u.im ≤ τ.im)
    (hd : ∀ m n : ℤ, δ ≤ ‖u - (m + n * τ)‖) :
    c ≤ qThetaNormalizedNorm u τ := by
  have hΓ := (qThetaGrowth_strip_bounds u τ hτ h0 h1).2
  calc
    c ≤ ‖qTheta u τ‖ := hc u h0 h1 hd
    _ = 1 * ‖qTheta u τ‖ := (one_mul _).symm
    _ ≤ Real.exp (-qThetaGrowth u τ) * ‖qTheta u τ‖ :=
      mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr (by linarith)) (norm_nonneg _)
    _ = qThetaNormalizedNorm u τ := by unfold qThetaNormalizedNorm; ring
theorem exists_pos_le_qThetaNormalizedNorm (τ : ℂ) (hτ : 0 < τ.im)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∀ u : ℂ, (∀ m n : ℤ, δ ≤ ‖u - (m + n * τ)‖) →
      c ≤ qThetaNormalizedNorm u τ := by
  obtain ⟨c, hc, hbelow⟩ := exists_pos_le_norm_qTheta τ hτ δ hδ
  refine ⟨c, hc, ?_⟩
  intro u hd
  obtain ⟨n, h0, h1, hd'⟩ := qTheta_exists_shift_strip u τ hτ δ hd
  have hstrip := qThetaNormalizedNorm_lower_strip τ hτ δ c hbelow
    (u + n * τ) h0 h1 hd'
  rw [← qThetaNormalizedNorm_add_intCast_mul u τ hτ n]
  exact hstrip
theorem exists_exp_le_norm_qTheta (τ : ℂ) (hτ : 0 < τ.im) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∀ u : ℂ, (∀ m n : ℤ, δ ≤ ‖u - (m + n * τ)‖) →
      c * Real.exp (qThetaGrowth u τ) ≤ ‖qTheta u τ‖ := by
  obtain ⟨c, hc, hC⟩ := exists_pos_le_qThetaNormalizedNorm τ hτ δ hδ
  refine ⟨c, hc, fun u hd => ?_⟩
  rw [norm_qTheta_eq_normalized_mul_exp u τ]
  exact mul_le_mul_of_nonneg_right (hC u hd) (Real.exp_pos _).le
theorem norm_qTheta_le_of_normalized_le (x σ y τ : ℂ) (C : ℝ)
    (h : qThetaNormalizedNorm x σ ≤ C * qThetaNormalizedNorm y τ) :
    ‖qTheta x σ‖ ≤
      C * Real.exp (qThetaGrowth x σ - qThetaGrowth y τ) * ‖qTheta y τ‖ := by
  have h' := mul_le_mul_of_nonneg_right h
    (le_of_lt (Real.exp_pos (qThetaGrowth x σ)))
  calc
    ‖qTheta x σ‖ = qThetaNormalizedNorm x σ * Real.exp (qThetaGrowth x σ) :=
      norm_qTheta_eq_normalized_mul_exp x σ
    _ ≤ (C * qThetaNormalizedNorm y τ) * Real.exp (qThetaGrowth x σ) := h'
    _ = C * ‖qTheta y τ‖ *
        (Real.exp (-qThetaGrowth y τ) * Real.exp (qThetaGrowth x σ)) := by
      simp only [qThetaNormalizedNorm]
      ring
    _ = C * Real.exp (qThetaGrowth x σ - qThetaGrowth y τ) * ‖qTheta y τ‖ := by
      rw [← Real.exp_add, show -qThetaGrowth y τ + qThetaGrowth x σ =
        qThetaGrowth x σ - qThetaGrowth y τ by ring]
      ring
end SIC
end
end

section
noncomputable section
open Complex Real
namespace SIC
def qPochhammerGrowth (u τ : ℂ) : ℝ :=
  π * min u.im 0 ^ 2 / τ.im - π * min u.im 0
theorem qPochhammerGrowth_of_nonneg (τ : ℂ) {u : ℂ} (hu : 0 ≤ u.im) :
    qPochhammerGrowth u τ = 0 := by
  simp [qPochhammerGrowth, min_eq_right hu]
theorem qPochhammerGrowth_of_nonpos (τ : ℂ) {u : ℂ} (hu : u.im ≤ 0) :
    qPochhammerGrowth u τ = qThetaGrowth u τ := by
  simp [qPochhammerGrowth, qThetaGrowth, min_eq_left hu]
theorem qThetaGrowth_le_qPochhammerGrowth {τ u : ℂ} (hτ : 0 < τ.im) (hu : u.im ≤ τ.im) :
    qThetaGrowth u τ ≤ qPochhammerGrowth u τ := by
  by_cases h : u.im ≤ 0
  · rw [qPochhammerGrowth_of_nonpos τ h]
  · have h0 : 0 ≤ u.im := le_of_not_ge h
    rw [qPochhammerGrowth_of_nonneg τ h0]
    unfold qThetaGrowth
    rw [sub_le_iff_le_add, zero_add]
    apply (div_le_iff₀ hτ).mpr
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le h0) (sub_nonneg.mpr hu)]
theorem qPochhammerGrowth_le_qThetaGrowth_add (τ u : ℂ) (hτ : 0 < τ.im) :
    qPochhammerGrowth u τ ≤ qThetaGrowth u τ + π * τ.im / 4 := by
  by_cases h : u.im ≤ 0
  · rw [qPochhammerGrowth_of_nonpos τ h]
    have : 0 ≤ π * τ.im / 4 := by positivity
    linarith
  · have h0 : 0 ≤ u.im := le_of_not_ge h
    rw [qPochhammerGrowth_of_nonneg τ h0]
    unfold qThetaGrowth
    calc
      0 ≤ π * (u.im - τ.im / 2) ^ 2 / τ.im :=
        div_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _)) hτ.le
      _ = π * u.im ^ 2 / τ.im - π * u.im + π * τ.im / 4 := by
        field_simp
        ring
theorem continuous_qPochhammerGrowth (τ : ℂ) : Continuous fun u => qPochhammerGrowth u τ := by
  unfold qPochhammerGrowth
  fun_prop
private lemma qPochhammerGrowth_shift_cross_up (t b m : ℝ) (ht : 0 < t)
    (hm : m ≤ 0) (hmb : 0 ≤ m + b) :
    |(π * 0 ^ 2 / t - π * 0) - (π * m ^ 2 / t - π * m) - 2 * π * b * m / t| ≤
      π * b ^ 2 / t + π * |b| := by
  have hπ : 0 < π := Real.pi_pos
  have hq : 0 < t⁻¹ := inv_pos.mpr ht
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hb : 0 ≤ b := by linarith
  have hquadlo : 0 ≤ -m ^ 2 - 2 * b * m := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ -m) (by linarith : 0 ≤ m + 2 * b)]
  have hquadhi : -m ^ 2 - 2 * b * m ≤ b ^ 2 := by
    nlinarith [sq_nonneg (m + b)]
  rw [abs_of_nonneg hb, abs_le]
  constructor <;> nlinarith [mul_nonneg (mul_nonneg hπ.le hq.le) hquadlo,
    mul_nonneg (mul_nonneg hπ.le hq.le) (sub_nonneg.mpr hquadhi)]
private lemma qPochhammerGrowth_shift_cross_down (t b m : ℝ) (ht : 0 < t)
    (hm : 0 ≤ m) (hmb : m + b ≤ 0) :
    |(π * (m + b) ^ 2 / t - π * (m + b)) -
      (π * 0 ^ 2 / t - π * 0) - 2 * π * b * 0 / t| ≤
      π * b ^ 2 / t + π * |b| := by
  have hπ : 0 < π := Real.pi_pos
  have hq : 0 < t⁻¹ := inv_pos.mpr ht
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hb : b ≤ 0 := by linarith
  have hylo : b ≤ m + b := by linarith
  have hyhi : (m + b) ^ 2 ≤ b ^ 2 := by
    nlinarith [mul_nonneg hm (by linarith : 0 ≤ -m - 2 * b)]
  rw [abs_of_nonpos hb, abs_le]
  constructor <;> nlinarith [
    mul_nonneg (mul_nonneg hπ.le hq.le) (sq_nonneg (m + b)),
    mul_nonneg (mul_nonneg hπ.le hq.le) (sub_nonneg.mpr hyhi),
    mul_nonneg hπ.le (sub_nonneg.mpr hylo),
    mul_nonneg hπ.le (neg_nonneg.mpr hmb)]
private lemma qPochhammerGrowth_shift_real (t b m : ℝ) (ht : 0 < t) :
    |(π * min (m + b) 0 ^ 2 / t - π * min (m + b) 0) -
      (π * min m 0 ^ 2 / t - π * min m 0) - 2 * π * b * min m 0 / t| ≤
      π * b ^ 2 / t + π * |b| := by
  have hπ : 0 < π := Real.pi_pos
  have hq : 0 < t⁻¹ := inv_pos.mpr ht
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  by_cases hm : m ≤ 0 <;> by_cases hmb : m + b ≤ 0
  · rw [min_eq_left hm, min_eq_left hmb]
    rw [abs_le]
    have hquad : 0 ≤ π * b ^ 2 * t⁻¹ :=
      mul_nonneg (mul_nonneg hπ.le (sq_nonneg b)) hq.le
    constructor <;> nlinarith [hquad,
      mul_nonneg hπ.le (sub_nonneg.mpr (le_abs_self b)),
      mul_nonneg hπ.le (sub_nonneg.mpr (neg_le_abs b))]
  · have hmb0 : 0 ≤ m + b := le_of_not_ge hmb
    rw [min_eq_left hm, min_eq_right hmb0]
    exact qPochhammerGrowth_shift_cross_up t b m ht hm hmb0
  · have hm0 : 0 ≤ m := le_of_not_ge hm
    rw [min_eq_right hm0, min_eq_left hmb]
    exact qPochhammerGrowth_shift_cross_down t b m ht hm0 hmb
  · have hm0 : 0 ≤ m := le_of_not_ge hm
    have hmb0 : 0 ≤ m + b := le_of_not_ge hmb
    rw [min_eq_right hm0, min_eq_right hmb0]
    simpa using add_nonneg
      (mul_nonneg (mul_nonneg hπ.le (sq_nonneg b)) hq.le)
      (mul_nonneg hπ.le (abs_nonneg b))
theorem qPochhammerGrowth_nonneg (τ u : ℂ) (hτ : 0 < τ.im) : 0 ≤ qPochhammerGrowth u τ := by
  dsimp [qPochhammerGrowth]
  have hm : min u.im 0 ≤ 0 := min_le_right _ _
  have hterm : 0 ≤ π * min u.im 0 ^ 2 / τ.im := by positivity
  nlinarith [Real.pi_pos]
theorem qPochhammerGrowth_le_of_abs_im_le (τ u : ℂ) (hτ : 0 < τ.im) {M : ℝ}
    (hu : |u.im| ≤ M) : qPochhammerGrowth u τ ≤ π * M ^ 2 / τ.im + π * M := by
  let v := min u.im 0
  have hM : 0 ≤ M := (abs_nonneg _).trans hu
  have hvlo : -M ≤ v := by
    dsimp [v]
    apply le_min
    · linarith [(abs_le.mp hu).1]
    · linarith
  have hvhi : v ≤ 0 := min_le_right _ _
  have hsq : v ^ 2 ≤ M ^ 2 := by nlinarith
  have hterm : π * v ^ 2 / τ.im ≤ π * M ^ 2 / τ.im := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le) hτ.le
  dsimp [qPochhammerGrowth, v]
  nlinarith [Real.pi_pos]
theorem exists_abs_qPochhammerGrowth_add_sub_le (a τ : ℂ) (hτ : 0 < τ.im) :
    ∃ C, ∀ u : ℂ, |qPochhammerGrowth (u + a) τ - qPochhammerGrowth u τ -
      2 * π * a.im * min u.im 0 / τ.im| ≤ C := by
  refine ⟨π * a.im ^ 2 / τ.im + π * |a.im|, ?_⟩
  intro u
  simpa only [qPochhammerGrowth, Complex.add_im] using
    qPochhammerGrowth_shift_real τ.im a.im u.im hτ
private lemma norm_qPochhammer_le_of_nonneg (τ : ℂ) (hτ : 0 < τ.im)
    (u : ℂ) (hu : 0 ≤ u.im) :
    ‖qPochhammer u τ‖ ≤ Real.exp (1 / (1 - Real.exp (-2 * π * τ.im))) := by
  have hden : 0 < 1 - Real.exp (-2 * π * τ.im) := by
    have hlt : Real.exp (-2 * π * τ.im) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hfactor : Real.exp (-2 * π * u.im) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have harg : Real.exp (-2 * π * u.im) / (1 - Real.exp (-2 * π * τ.im)) ≤
      1 / (1 - Real.exp (-2 * π * τ.im)) := by
    exact div_le_div_of_nonneg_right hfactor hden.le
  have hnorm : ‖qPochhammer u τ‖ ≤ ‖qPochhammer u τ - 1‖ + 1 := by
    calc
      ‖qPochhammer u τ‖ = ‖(qPochhammer u τ - 1) + 1‖ := by
        congr 1
        abel
      _ ≤ ‖qPochhammer u τ - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = _ := by simp
  have herror := norm_qPochhammer_sub_one_le u τ hτ
  have hexp := Real.exp_le_exp.mpr harg
  linarith
theorem exists_norm_qPochhammer_le_exp (τ : ℂ) (hτ : 0 < τ.im) :
    ∃ C, ∀ u : ℂ, ‖qPochhammer u τ‖ ≤ C * Real.exp (qPochhammerGrowth u τ) := by
  obtain ⟨c₀, hc₀, hbelow⟩ :=
    exists_pos_le_norm_qPochhammer_of_le_im τ hτ τ.im hτ
  obtain ⟨Cθ, habove⟩ := exists_norm_qTheta_le_exp τ hτ
  let M := Real.exp (1 / (1 - Real.exp (-2 * π * τ.im)))
  refine ⟨max M (Cθ / c₀), ?_⟩
  intro u
  by_cases hu : 0 ≤ u.im
  · rw [qPochhammerGrowth_of_nonneg τ hu, Real.exp_zero, mul_one]
    exact (norm_qPochhammer_le_of_nonneg τ hτ u hu).trans (le_max_left _ _)
  · have hu0 : u.im ≤ 0 := le_of_not_ge hu
    have hheight : τ.im ≤ (τ - u).im := by simp [Complex.sub_im]; linarith
    have hprod : ‖qTheta u τ‖ = ‖qPochhammer u τ‖ * ‖qPochhammer (τ - u) τ‖ :=
      by simp [qTheta]
    have hmul : ‖qPochhammer u τ‖ * c₀ ≤
        Cθ * Real.exp (qThetaGrowth u τ) := by
      calc
        _ ≤ ‖qPochhammer u τ‖ * ‖qPochhammer (τ - u) τ‖ :=
          mul_le_mul_of_nonneg_left (hbelow _ hheight) (norm_nonneg _)
        _ = ‖qTheta u τ‖ := hprod.symm
        _ ≤ _ := habove u
    have hdiv : ‖qPochhammer u τ‖ ≤
        (Cθ / c₀) * Real.exp (qThetaGrowth u τ) := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hc₀).mpr (by simpa [mul_comm] using hmul)
    rw [qPochhammerGrowth_of_nonpos τ hu0]
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le)
private lemma qPochhammer_dist_theta_lattice (τ : ℂ) (hτ : 0 < τ.im)
    (δ : ℝ) (u : ℂ) (hu : u.im ≤ τ.im / 2)
    (hdist : ∀ (k : ℤ) (j : ℕ), δ ≤ ‖u - (k - j * τ)‖) :
    ∀ m n : ℤ, min δ (τ.im / 2) ≤ ‖u - (m + n * τ)‖ := by
  intro m n
  by_cases hn : n ≤ 0
  · cases n with
    | ofNat j =>
      have hj : j = 0 := by
        have hjle : (j : ℤ) ≤ 0 := by simpa only [Int.ofNat_eq_natCast] using hn
        exact (Int.ofNat_le.mp hjle).antisymm (Nat.zero_le j)
      subst j
      exact (min_le_left _ _).trans (by simpa using hdist m 0)
    | negSucc j =>
      calc
        min δ (τ.im / 2) ≤ δ := min_le_left _ _
        _ ≤ ‖u - (m + Int.negSucc j * τ)‖ := by
          simpa only [Int.cast_negSucc, sub_eq_add_neg, neg_mul] using hdist m (j + 1)
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have him : (u - ((m : ℂ) + (n : ℂ) * τ)).im = u.im - (n : ℝ) * τ.im := by
      simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
    have hsep : (u - ((m : ℂ) + (n : ℂ) * τ)).im ≤ -τ.im / 2 := by
      rw [him]
      nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hτ.le]
    have habs : τ.im / 2 ≤ |(u - ((m : ℂ) + (n : ℂ) * τ)).im| := by
      linarith [neg_le_abs (u - ((m : ℂ) + (n : ℂ) * τ)).im]
    exact (min_le_right _ _).trans (habs.trans (Complex.abs_im_le_norm _))
private lemma qTheta_lower_le_qPochhammer_mul_upper (τ : ℂ) (hτ : 0 < τ.im)
    (δ cθ : ℝ)
    (hθ : ∀ u : ℂ, (∀ m n : ℤ, min δ (τ.im / 2) ≤ ‖u - (m + n * τ)‖) →
      cθ * Real.exp (qThetaGrowth u τ) ≤ ‖qTheta u τ‖)
    (u : ℂ) (hu : u.im ≤ τ.im / 2)
    (hdist : ∀ (k : ℤ) (j : ℕ), δ ≤ ‖u - (k - j * τ)‖) :
    cθ * Real.exp (qThetaGrowth u τ) ≤
      ‖qPochhammer u τ‖ * Real.exp (1 / (1 - Real.exp (-2 * π * τ.im))) := by
  have hheight : 0 ≤ (τ - u).im := by simp [Complex.sub_im]; linarith
  have hden := norm_qPochhammer_le_of_nonneg τ hτ (τ - u) hheight
  calc
    _ ≤ ‖qTheta u τ‖ := hθ u (qPochhammer_dist_theta_lattice τ hτ δ u hu hdist)
    _ = ‖qPochhammer u τ‖ * ‖qPochhammer (τ - u) τ‖ := by simp [qTheta]
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (norm_nonneg _)
private lemma norm_qPochhammer_lower_of_le_half (τ : ℂ) (hτ : 0 < τ.im)
    (δ cθ : ℝ) (hcθ : 0 < cθ)
    (hθ : ∀ u : ℂ, (∀ m n : ℤ, min δ (τ.im / 2) ≤ ‖u - (m + n * τ)‖) →
      cθ * Real.exp (qThetaGrowth u τ) ≤ ‖qTheta u τ‖)
    (u : ℂ) (hu : u.im ≤ τ.im / 2)
    (hdist : ∀ (k : ℤ) (j : ℕ), δ ≤ ‖u - (k - j * τ)‖) :
    (cθ / (Real.exp (1 / (1 - Real.exp (-2 * π * τ.im))) *
      Real.exp (π * τ.im / 4))) * Real.exp (qPochhammerGrowth u τ) ≤
      ‖qPochhammer u τ‖ := by
  let M := Real.exp (1 / (1 - Real.exp (-2 * π * τ.im)))
  let E := Real.exp (π * τ.im / 4)
  have hM : 0 < M := Real.exp_pos _
  have hE : 0 < E := Real.exp_pos _
  have hmul : cθ * Real.exp (qThetaGrowth u τ) ≤ ‖qPochhammer u τ‖ * M :=
    qTheta_lower_le_qPochhammer_mul_upper τ hτ δ cθ hθ u hu hdist
  have hdiv : cθ * Real.exp (qThetaGrowth u τ) / M ≤ ‖qPochhammer u τ‖ :=
    (div_le_iff₀ hM).mpr (by simpa [mul_comm] using hmul)
  have hgrowth : Real.exp (qPochhammerGrowth u τ) ≤
      Real.exp (qThetaGrowth u τ) * E := by
    calc
      _ ≤ Real.exp (qThetaGrowth u τ + π * τ.im / 4) :=
        Real.exp_le_exp.mpr (qPochhammerGrowth_le_qThetaGrowth_add τ u hτ)
      _ = _ := Real.exp_add _ _
  have hcoeff : 0 ≤ cθ / (M * E) := (div_pos hcθ (mul_pos hM hE)).le
  change (cθ / (M * E)) * Real.exp (qPochhammerGrowth u τ) ≤ _
  calc
    _ ≤ (cθ / (M * E)) * (Real.exp (qThetaGrowth u τ) * E) :=
      mul_le_mul_of_nonneg_left hgrowth hcoeff
    _ = cθ * Real.exp (qThetaGrowth u τ) / M := by
      field_simp
    _ ≤ _ := hdiv
theorem exists_exp_le_norm_qPochhammer (τ : ℂ) (hτ : 0 < τ.im) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∀ u : ℂ, (∀ (k : ℤ) (j : ℕ), δ ≤ ‖u - (k - j * τ)‖) →
      c * Real.exp (qPochhammerGrowth u τ) ≤ ‖qPochhammer u τ‖ := by
  let M := Real.exp (1 / (1 - Real.exp (-2 * π * τ.im)))
  let E := Real.exp (π * τ.im / 4)
  have hhalf : 0 < τ.im / 2 := by positivity
  obtain ⟨c₀, hc₀, hbelow⟩ :=
    exists_pos_le_norm_qPochhammer_of_le_im τ hτ (τ.im / 2) hhalf
  obtain ⟨cθ, hcθ, hθ⟩ :=
    exists_exp_le_norm_qTheta τ hτ (min δ (τ.im / 2)) (lt_min hδ hhalf)
  have hM : 0 < M := Real.exp_pos _
  have hE : 0 < E := Real.exp_pos _
  refine ⟨min c₀ (cθ / (M * E)), lt_min hc₀ (div_pos hcθ (mul_pos hM hE)), ?_⟩
  intro u hdist
  by_cases hu : τ.im / 2 ≤ u.im
  · have hu0 : 0 ≤ u.im := by linarith
    rw [qPochhammerGrowth_of_nonneg τ hu0, Real.exp_zero, mul_one]
    exact (min_le_left _ _).trans (hbelow u hu)
  · have hlow : u.im ≤ τ.im / 2 := le_of_not_ge hu
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.exp_pos _).le).trans
      (norm_qPochhammer_lower_of_le_half τ hτ δ cθ hcθ hθ u hlow hdist)
private lemma norm_div_le_of_norm_le_mul (a b : ℂ) (T : ℝ)
    (hT : 0 ≤ T) (hab : ‖a‖ ≤ T * ‖b‖) : ‖a / b‖ ≤ T := by
  by_cases hb : b = 0
  · simpa [hb] using hT
  · rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hb)).mpr hab
private lemma norm_div_le_exp (a b : ℂ) (X Y A c : ℝ)
    (hA : 0 ≤ A) (hc : 0 < c)
    (ha : ‖a‖ ≤ A * Real.exp X) (hb : c * Real.exp Y ≤ ‖b‖) :
    ‖a / b‖ ≤ (A / c) * Real.exp (X - Y) := by
  have hbpos : 0 < ‖b‖ := (mul_pos hc (Real.exp_pos _)).trans_le hb
  rw [norm_div]
  apply (div_le_iff₀ hbpos).mpr
  calc
    ‖a‖ ≤ A * Real.exp X := ha
    _ = ((A / c) * Real.exp (X - Y)) * (c * Real.exp Y) := by
      have hexp : Real.exp (X - Y) * Real.exp Y = Real.exp X := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hexp]
      field_simp [ne_of_gt hc]
    _ ≤ ((A / c) * Real.exp (X - Y)) * ‖b‖ :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (div_nonneg hA hc.le)
        (Real.exp_nonneg _))
private lemma qPochhammer_div_eq_theta_div_mul (x y τ₁ τ₂ : ℂ)
    (hR : qPochhammer (τ₁ - x) τ₁ ≠ 0)
    (hS : qPochhammer (τ₂ - y) τ₂ ≠ 0) :
    qPochhammer x τ₁ / qPochhammer y τ₂ =
      (qTheta x τ₁ / qTheta y τ₂) *
        (qPochhammer (τ₂ - y) τ₂ / qPochhammer (τ₁ - x) τ₁) := by
  by_cases hB : qPochhammer y τ₂ = 0
  · simp [hB, qTheta]
  · simp only [qTheta]
    field_simp [hB, hR, hS]
private lemma exists_qPochhammer_half_bounds (τ : ℂ) (hτ : 0 < τ.im) :
    ∃ c > 0, ∃ C > 0, ∀ v : ℂ, τ.im / 2 ≤ v.im →
      c ≤ ‖qPochhammer v τ‖ ∧ ‖qPochhammer v τ‖ ≤ C := by
  obtain ⟨c, hc, hlo⟩ :=
    exists_pos_le_norm_qPochhammer_of_le_im τ hτ (τ.im / 2) (by linarith)
  obtain ⟨C, hhi⟩ := exists_norm_qPochhammer_le_exp τ hτ
  refine ⟨c, hc, max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro v hv
  refine ⟨hlo v hv, ?_⟩
  have hΓ : qPochhammerGrowth v τ = 0 :=
    qPochhammerGrowth_of_nonneg τ (by linarith)
  have hC : ‖qPochhammer v τ‖ ≤ C := by simpa [hΓ] using hhi v
  exact hC.trans (le_max_left _ _)
private lemma norm_qPochhammer_div_le_of_theta_bound (x y τ₁ τ₂ : ℂ)
    (c C K : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hR : c ≤ ‖qPochhammer (τ₁ - x) τ₁‖)
    (hSpos : 0 < ‖qPochhammer (τ₂ - y) τ₂‖)
    (hS : ‖qPochhammer (τ₂ - y) τ₂‖ ≤ C)
    (hθ : ‖qTheta x τ₁‖ ≤
      K * Real.exp (qThetaGrowth x τ₁ - qThetaGrowth y τ₂) * ‖qTheta y τ₂‖) :
    ‖qPochhammer x τ₁ / qPochhammer y τ₂‖ ≤
      (C / c) * K * Real.exp (qThetaGrowth x τ₁ - qThetaGrowth y τ₂) := by
  have hRne := norm_pos_iff.mp (hc.trans_le hR)
  have hSne := norm_pos_iff.mp hSpos
  have hθratio := norm_div_le_of_norm_le_mul _ _ _
    (mul_nonneg hK (Real.exp_nonneg _)) hθ
  have hreflect : ‖qPochhammer (τ₂ - y) τ₂ / qPochhammer (τ₁ - x) τ₁‖ ≤
      C / c := by
    have h := norm_div_le_exp (qPochhammer (τ₂ - y) τ₂)
      (qPochhammer (τ₁ - x) τ₁) 0 0 C c hC hc
      (by simpa using hS) (by simpa using hR)
    simpa using h
  calc
    ‖qPochhammer x τ₁ / qPochhammer y τ₂‖ =
        ‖qTheta x τ₁ / qTheta y τ₂‖ *
          ‖qPochhammer (τ₂ - y) τ₂ / qPochhammer (τ₁ - x) τ₁‖ := by
            rw [qPochhammer_div_eq_theta_div_mul x y τ₁ τ₂ hRne hSne, norm_mul]
    _ ≤ (K * Real.exp (qThetaGrowth x τ₁ - qThetaGrowth y τ₂)) * (C / c) :=
      mul_le_mul hθratio hreflect (norm_nonneg _)
        (mul_nonneg hK (Real.exp_nonneg _))
    _ = _ := by ring
private lemma qThetaGrowth_sub_le_qPochhammerGrowth_sub_add (x y τ₁ τ₂ : ℂ)
    (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) (hx : x.im ≤ τ₁.im) :
    qThetaGrowth x τ₁ - qThetaGrowth y τ₂ ≤
      qPochhammerGrowth x τ₁ - qPochhammerGrowth y τ₂ + π * τ₂.im / 4 := by
  have hθx := qThetaGrowth_le_qPochhammerGrowth h₁ hx
  have hpy := qPochhammerGrowth_le_qThetaGrowth_add τ₂ y h₂
  linarith
theorem exists_norm_qPochhammer_div_le_exp (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C, ∀ x y : ℂ, (∀ (k : ℤ) (j : ℕ), δ ≤ ‖y - (k - j * τ₂)‖) →
      ‖qPochhammer x τ₁ / qPochhammer y τ₂‖ ≤
        C * Real.exp (qPochhammerGrowth x τ₁ - qPochhammerGrowth y τ₂) := by
  obtain ⟨A, hA⟩ := exists_norm_qPochhammer_le_exp τ₁ h₁
  obtain ⟨c, hc, hlo⟩ := exists_exp_le_norm_qPochhammer τ₂ h₂ δ hδ
  refine ⟨max A 1 / c, ?_⟩
  intro x y hdist
  have hApos : 0 ≤ max A 1 := (le_max_right _ _).trans' zero_le_one
  have hupper : ‖qPochhammer x τ₁‖ ≤
      max A 1 * Real.exp (qPochhammerGrowth x τ₁) :=
    (hA x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_nonneg _))
  exact norm_div_le_exp _ _ _ _ _ _ hApos hc hupper (hlo y hdist)
theorem exists_norm_qPochhammer_div_le_of_norm_qTheta_le (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im)
    (h₂ : 0 < τ₂.im) :
    ∃ C, ∀ (K : ℝ) (x y : ℂ), 0 ≤ K → x.im ≤ τ₁.im / 2 → y.im ≤ τ₂.im / 2 →
      ‖qTheta x τ₁‖ ≤ K * Real.exp (qThetaGrowth x τ₁ - qThetaGrowth y τ₂) * ‖qTheta y τ₂‖ →
      ‖qPochhammer x τ₁ / qPochhammer y τ₂‖ ≤
        C * K * Real.exp (qPochhammerGrowth x τ₁ - qPochhammerGrowth y τ₂) := by
  obtain ⟨c₁, hc₁, _, _, h₁bounds⟩ := exists_qPochhammer_half_bounds τ₁ h₁
  obtain ⟨c₂, hc₂, C₂, hC₂, h₂bounds⟩ := exists_qPochhammer_half_bounds τ₂ h₂
  refine ⟨(C₂ / c₁) * Real.exp (π * τ₂.im / 4), ?_⟩
  intro K x y hK hx hy hθ
  have hRheight : τ₁.im / 2 ≤ (τ₁ - x).im := by simp [Complex.sub_im]; linarith
  have hSheight : τ₂.im / 2 ≤ (τ₂ - y).im := by simp [Complex.sub_im]; linarith
  have hR := (h₁bounds (τ₁ - x) hRheight).1
  have hS := (h₂bounds (τ₂ - y) hSheight).2
  have hSpos : 0 < ‖qPochhammer (τ₂ - y) τ₂‖ :=
    hc₂.trans_le (h₂bounds (τ₂ - y) hSheight).1
  have hbound := norm_qPochhammer_div_le_of_theta_bound x y τ₁ τ₂
    c₁ C₂ K hc₁ hC₂.le hK hR hSpos hS hθ
  have hD := qThetaGrowth_sub_le_qPochhammerGrowth_sub_add x y τ₁ τ₂
    h₁ h₂ (by linarith)
  calc
    ‖qPochhammer x τ₁ / qPochhammer y τ₂‖ ≤
        (C₂ / c₁) * K * Real.exp (qThetaGrowth x τ₁ - qThetaGrowth y τ₂) := hbound
    _ ≤ (C₂ / c₁) * K *
        Real.exp (qPochhammerGrowth x τ₁ - qPochhammerGrowth y τ₂ +
          π * τ₂.im / 4) := by
      gcongr
    _ = ((C₂ / c₁) * Real.exp (π * τ₂.im / 4)) * K *
        Real.exp (qPochhammerGrowth x τ₁ - qPochhammerGrowth y τ₂) := by
      rw [Real.exp_add]
      ring
end SIC
end
end

section
noncomputable section
open Complex Real Filter
open scoped MatrixGroups Topology
namespace SIC
private lemma far_div_fltDenominator (γ : SL(2, ℤ)) (τ : ℂ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) (z : ℂ)
    (δ : ℝ) (hfar : ∀ m n : ℤ, δ ≤ ‖z - (m + n * τ)‖) :
    ∀ m n : ℤ,
      δ / ‖fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ‖ ≤
        ‖z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
          (m + n * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)‖ := by
  intro m n
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hmul := hfar (m * γ 1 1 + n * γ 0 1) (m * γ 1 0 + n * γ 0 0)
  rw [← fltDenominator_mul_intCast_add_intCast_mul γ τ hε m n] at hmul
  have hε' : ε ≠ 0 := hε
  have hcancel : ε * (z / ε) = z := by field_simp [hε']
  have heq : z - ε * ((m : ℂ) + n * σ) =
      ε * (z / ε - ((m : ℂ) + n * σ)) := by
    rw [mul_sub, hcancel]
  rw [heq, norm_mul] at hmul
  apply (div_le_iff₀ (norm_pos_iff.mpr hε)).2
  simpa only [mul_comm] using hmul
private lemma tendsto_qThetaNormalizedNorm_div_norm (τ : ℂ) (hτ : 0 < τ.im) :
    Tendsto (fun z : ℂ => qThetaNormalizedNorm z τ / ‖z‖) (𝓝[≠] 0)
      (𝓝 ‖-2 * π * I * qPochhammer τ τ ^ 2‖) := by
  have hg : ContinuousAt (fun z : ℂ => Real.exp (-qThetaGrowth z τ)) 0 := by
    unfold qThetaGrowth
    fun_prop
  have h := (tendsto_qTheta_div_self τ hτ).norm.mul
    (hg.tendsto.mono_left nhdsWithin_le_nhds)
  convert h using 1
  · ext z
    simp only [qThetaNormalizedNorm, norm_div]
    ring
  · simp [qThetaGrowth]
private lemma exists_local_qThetaNormalizedNorm_bounds (τ : ℂ) (hτ : 0 < τ.im) :
    ∃ r > 0, ∃ c > 0, ∃ C > 0, ∀ z : ℂ, ‖z‖ < r →
      c * ‖z‖ ≤ qThetaNormalizedNorm z τ ∧ qThetaNormalizedNorm z τ ≤ C * ‖z‖ := by
  let L : ℝ := ‖-2 * π * I * qPochhammer τ τ ^ 2‖
  have hL : 0 < L := by
    apply norm_pos_iff.mpr
    simp [qPochhammer_tau_ne_zero τ hτ]
  have hlim := tendsto_qThetaNormalizedNorm_div_norm τ hτ
  have hlo : ∀ᶠ z : ℂ in 𝓝[≠] 0, L / 2 < qThetaNormalizedNorm z τ / ‖z‖ :=
    hlim.eventually (lt_mem_nhds (by dsimp [L] at *; linarith))
  have hhi : ∀ᶠ z : ℂ in 𝓝[≠] 0, qThetaNormalizedNorm z τ / ‖z‖ < L + 1 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hlo.and hhi)
  refine ⟨r, hr, L / 2, by linarith, L + 1, by linarith, ?_⟩
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    have hzero : qTheta 0 τ = 0 :=
      (qTheta_eq_zero_iff 0 τ hτ).mpr ⟨0, 0, by simp⟩
    simp [qThetaNormalizedNorm, hzero]
  · have hmem : z ∈ Metric.ball (0 : ℂ) r ∩ {0}ᶜ := by
      constructor
      · simpa [Metric.mem_ball, dist_eq_norm] using hz
      · simpa using hz0
    obtain ⟨hl, hu⟩ := hball hmem
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    exact ⟨(le_div_iff₀ hn).mp (le_of_lt hl),
      (div_le_iff₀ hn).mp (le_of_lt hu)⟩
private lemma exists_local_modular_comparison (γ : SL(2, ℤ)) (τ : ℂ)
    (hτ : 0 < τ.im) :
    ∃ r > 0, ∃ C₁ C₂ : ℝ, ∀ z : ℂ, ‖z‖ < r →
      qThetaNormalizedNorm (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≤ C₁ * qThetaNormalizedNorm z τ ∧
        qThetaNormalizedNorm z τ ≤ C₂ *
          qThetaNormalizedNorm (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
            (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hε : ε ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ)
  have hE : 0 < ‖ε‖ := norm_pos_iff.mpr hε
  obtain ⟨rτ, hrτ, cτ, hcτ, Cτ, hCτ, hbτ⟩ := exists_local_qThetaNormalizedNorm_bounds τ hτ
  obtain ⟨rσ, hrσ, cσ, hcσ, Cσ, hCσ, hbσ⟩ :=
    exists_local_qThetaNormalizedNorm_bounds σ (flt_im_pos γ hτ)
  refine ⟨min rτ (rσ * ‖ε‖), lt_min hrτ (mul_pos hrσ hE),
    Cσ / (cτ * ‖ε‖), Cτ * ‖ε‖ / cσ, ?_⟩
  intro z hz
  have hzτ := hbτ z (lt_of_lt_of_le hz (min_le_left _ _))
  have hzσ : ‖z / ε‖ < rσ := by
    rw [norm_div]
    exact (div_lt_iff₀ hE).2 (lt_of_lt_of_le hz (min_le_right _ _))
  have hzu := hbσ (z / ε) hzσ
  constructor
  · calc
      qThetaNormalizedNorm (z / ε) σ ≤ Cσ * ‖z / ε‖ := hzu.2
      _ = (Cσ / (cτ * ‖ε‖)) * (cτ * ‖z‖) := by
        rw [norm_div]
        field_simp [ne_of_gt hcτ, ne_of_gt hE]
      _ ≤ (Cσ / (cτ * ‖ε‖)) * qThetaNormalizedNorm z τ :=
        mul_le_mul_of_nonneg_left hzτ.1 (by positivity)
  · calc
      qThetaNormalizedNorm z τ ≤ Cτ * ‖z‖ := hzτ.2
      _ = (Cτ * ‖ε‖ / cσ) * (cσ * ‖z / ε‖) := by
        rw [norm_div]
        field_simp [ne_of_gt hcσ, ne_of_gt hE]
      _ ≤ (Cτ * ‖ε‖ / cσ) * qThetaNormalizedNorm (z / ε) σ :=
        mul_le_mul_of_nonneg_left hzu.1 (by positivity)
private lemma exists_far_modular_comparison (γ : SL(2, ℤ)) (τ : ℂ)
    (hτ : 0 < τ.im) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ C₂ : ℝ, ∀ z : ℂ,
      (∀ m n : ℤ, δ ≤ ‖z - (m + n * τ)‖) →
        qThetaNormalizedNorm (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
            (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≤ C₁ * qThetaNormalizedNorm z τ ∧
          qThetaNormalizedNorm z τ ≤ C₂ *
            qThetaNormalizedNorm (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
              (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hε : ε ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ)
  have hE : 0 < ‖ε‖ := norm_pos_iff.mpr hε
  obtain ⟨Cτ, _, hupperτ⟩ := exists_qThetaNormalizedNorm_le τ hτ
  obtain ⟨Cσ, _, hupperσ⟩ := exists_qThetaNormalizedNorm_le σ (flt_im_pos γ hτ)
  obtain ⟨cτ, hcτ, hlowerτ⟩ := exists_pos_le_qThetaNormalizedNorm τ hτ δ hδ
  obtain ⟨cσ, hcσ, hlowerσ⟩ :=
    exists_pos_le_qThetaNormalizedNorm σ (flt_im_pos γ hτ) (δ / ‖ε‖)
      (div_pos hδ hE)
  refine ⟨Cσ / cτ, Cτ / cσ, ?_⟩
  intro z hz
  have hzσ := hlowerσ (z / ε) (far_div_fltDenominator γ τ hε z δ hz)
  constructor
  · calc
      qThetaNormalizedNorm (z / ε) σ ≤ Cσ := hupperσ _
      _ = (Cσ / cτ) * cτ := by field_simp [ne_of_gt hcτ]
      _ ≤ (Cσ / cτ) * qThetaNormalizedNorm z τ :=
        mul_le_mul_of_nonneg_left (hlowerτ z hz) (by positivity)
  · calc
      qThetaNormalizedNorm z τ ≤ Cτ := hupperτ z
      _ = (Cτ / cσ) * cσ := by field_simp [ne_of_gt hcσ]
      _ ≤ (Cτ / cσ) * qThetaNormalizedNorm (z / ε) σ :=
        mul_le_mul_of_nonneg_left hzσ (by positivity)
private lemma qThetaNormalizedNorm_flt_lattice (γ : SL(2, ℤ)) (τ : ℂ)
    (hτ : 0 < τ.im) (z : ℂ) (m n : ℤ) :
    qThetaNormalizedNorm ((z + (m + n * τ)) /
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
      qThetaNormalizedNorm (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  have hε := fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ)
  rw [add_div, intCast_add_intCast_mul_div_fltDenominator γ τ hε m n]
  exact qThetaNormalizedNorm_lattice _ _ (flt_im_pos γ hτ) _ _
private lemma modular_comparison_near_lattice (γ : SL(2, ℤ)) (τ : ℂ)
    (hτ : 0 < τ.im) (r C₁ C₂ : ℝ)
    (hlocal : ∀ w : ℂ, ‖w‖ < r →
      qThetaNormalizedNorm (w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≤ C₁ * qThetaNormalizedNorm w τ ∧
        qThetaNormalizedNorm w τ ≤ C₂ * qThetaNormalizedNorm
          (w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
    (z : ℂ) (m n : ℤ) (hnear : ‖z - (m + n * τ)‖ < r) :
    qThetaNormalizedNorm (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≤ C₁ * qThetaNormalizedNorm z τ ∧
      qThetaNormalizedNorm z τ ≤ C₂ * qThetaNormalizedNorm
        (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  let w := z - ((m : ℂ) + n * τ)
  have hzw : z = w + ((m : ℂ) + n * τ) := by dsimp [w]; ring
  have hτinv : qThetaNormalizedNorm z τ = qThetaNormalizedNorm w τ := by
    conv_lhs => rw [hzw]
    exact qThetaNormalizedNorm_lattice w τ hτ m n
  have hσinv : qThetaNormalizedNorm (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
        qThetaNormalizedNorm (w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
    conv_lhs => rw [hzw]
    exact qThetaNormalizedNorm_flt_lattice γ τ hτ w m n
  rw [hτinv, hσinv]
  exact hlocal w hnear
private lemma exists_modular_qThetaNormalizedNorm_comparison (γ : SL(2, ℤ)) (τ : ℂ)
    (hτ : 0 < τ.im) :
    ∃ C₁ C₂ : ℝ, ∀ z : ℂ,
      qThetaNormalizedNorm (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≤ C₁ * qThetaNormalizedNorm z τ ∧
        qThetaNormalizedNorm z τ ≤ C₂ *
          qThetaNormalizedNorm (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
            (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  obtain ⟨r, hr, C₁l, C₂l, hlocal⟩ := exists_local_modular_comparison γ τ hτ
  obtain ⟨C₁f, C₂f, hfar⟩ :=
    exists_far_modular_comparison γ τ hτ (r / 2) (by linarith)
  refine ⟨max C₁l C₁f, max C₂l C₂f, ?_⟩
  intro z
  by_cases hz : ∀ m n : ℤ, r / 2 ≤ ‖z - (m + n * τ)‖
  · obtain ⟨h₁, h₂⟩ := hfar z hz
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (qThetaNormalizedNorm_nonneg z τ)),
      h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (qThetaNormalizedNorm_nonneg _ _))⟩
  · have hnear : ∃ m n : ℤ, ‖z - (m + n * τ)‖ < r / 2 := by
      simpa only [not_forall, not_le] using hz
    obtain ⟨m, n, hmn⟩ := hnear
    obtain ⟨h₁, h₂⟩ := modular_comparison_near_lattice γ τ hτ r C₁l C₂l
      hlocal z m n (lt_trans hmn (by linarith))
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (qThetaNormalizedNorm_nonneg z τ)),
      h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (qThetaNormalizedNorm_nonneg _ _))⟩
theorem exists_norm_qTheta_flt_le (γ : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im) :
    ∃ C, ∀ z : ℂ,
      ‖qTheta (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)‖ ≤
        C * Real.exp (qThetaGrowth (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
            (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) - qThetaGrowth z τ) * ‖qTheta z τ‖ := by
  obtain ⟨C₁, _, h⟩ := exists_modular_qThetaNormalizedNorm_comparison γ τ hτ
  exact ⟨C₁, fun z => norm_qTheta_le_of_normalized_le _ _ _ _ C₁ (h z).1⟩
theorem exists_norm_qTheta_le_flt (γ : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im) :
    ∃ C, ∀ z : ℂ,
      ‖qTheta z τ‖ ≤
        C * Real.exp (qThetaGrowth z τ - qThetaGrowth (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
            (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) *
          ‖qTheta (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)‖ := by
  obtain ⟨_, C₂, h⟩ := exists_modular_qThetaNormalizedNorm_comparison γ τ hτ
  exact ⟨C₂, fun z => norm_qTheta_le_of_normalized_le _ _ _ _ C₂ (h z).2⟩
end SIC
end
end
