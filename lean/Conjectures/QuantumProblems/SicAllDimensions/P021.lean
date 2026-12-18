import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.Filter.AtTopBot.Field
import Conjectures.QuantumProblems.SicAllDimensions.P003

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter Set
open scoped Topology
namespace SIC
theorem upperVerticalLine_sector (x : ℝ) :
    Tendsto (fun t : ℝ => (((x : ℂ) + t * I)).im) atTop atTop ∧
      ∀ᶠ t : ℝ in atTop, |(((x : ℂ) + t * I)).re| ≤
        (1 : ℝ) * (((x : ℂ) + t * I)).im := by
  constructor
  · convert (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop) using 1
    funext t
    simp
  · filter_upwards [eventually_ge_atTop |x|] with t ht
    simpa using ht
theorem lowerVerticalLine_sector (x : ℝ) :
    Tendsto (fun t : ℝ => (((x : ℂ) + t * I)).im) atBot atBot ∧
      ∀ᶠ t : ℝ in atBot, |(((x : ℂ) + t * I)).re| ≤
        (1 : ℝ) * -(((x : ℂ) + t * I)).im := by
  constructor
  · convert (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot) using 1
    funext t
    simp
  · filter_upwards [eventually_le_atBot (-|x|)] with t ht
    simpa using (show |x| ≤ -t by linarith)
theorem exists_horizontal_segment_bound_of_sector (f : ℂ → ℂ) (a b s σ C κ R : ℝ)
    (hσ : σ ^ 2 = 1) (hκ : 0 < κ)
    (hbound : ∀ z : ℂ, |z.re| ≤ σ * z.im → R ≤ σ * z.im →
      ‖f z‖ ≤ C * Real.exp (-κ * (σ * z.im))) :
    ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ Y : ℝ in atTop, ∀ t ∈ uIcc a b,
        ‖f ((t : ℂ) + (σ * Y) * I - (s : ℂ))‖ ≤ g Y := by
  have hdecay : Tendsto (fun Y : ℝ => C * Real.exp (-κ * Y)) atTop (𝓝 0) := by
    have hκY : Tendsto (fun Y : ℝ => κ * Y) atTop atTop :=
      (tendsto_id : Tendsto (fun Y : ℝ => Y) atTop atTop).const_mul_atTop hκ
    simpa only [Function.comp_def, mul_zero, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hκY).const_mul C
  refine ⟨fun Y => C * Real.exp (-κ * Y), hdecay, ?_⟩
  filter_upwards [eventually_ge_atTop (max R (max |a - s| |b - s|))]
    with Y hY t ht
  have hts : |t - s| ≤ max |a - s| |b - s| := by
    rcases Set.mem_uIcc.mp ht with h | h
    · exact abs_le_max_abs_abs (sub_le_sub_right h.1 s) (sub_le_sub_right h.2 s)
    · simpa [max_comm] using
        abs_le_max_abs_abs (sub_le_sub_right h.1 s) (sub_le_sub_right h.2 s)
  have hre : ((t : ℂ) + (σ * Y) * I - (s : ℂ)).re = t - s := by simp
  have him : ((t : ℂ) + (σ * Y) * I - (s : ℂ)).im = σ * Y := by simp
  have hheight : σ * (σ * Y) = Y := by
    rw [← mul_assoc, ← pow_two, hσ, one_mul]
  have hsector : |((t : ℂ) + (σ * Y) * I - (s : ℂ)).re| ≤
      σ * ((t : ℂ) + (σ * Y) * I - (s : ℂ)).im := by
    rw [hre, him, hheight]
    exact hts.trans ((le_max_right _ _).trans hY)
  have hR : R ≤ σ * ((t : ℂ) + (σ * Y) * I - (s : ℂ)).im := by
    rw [him, hheight]
    exact (le_max_left _ _).trans hY
  simpa only [him, hheight] using hbound _ hsector hR
theorem upperSector_affine {α : Type*} {l : Filter α} (z w : α → ℂ) {c : ℝ} (b K : ℝ)
    (hc : 0 < c) (him : ∀ a, (w a).im = c * (z a).im)
    (hre : ∀ a, (w a).re = c * (z a).re + b)
    (hz : Tendsto (fun a => (z a).im) l atTop)
    (hK : ∀ᶠ a in l, |(z a).re| ≤ K * (z a).im) :
    Tendsto (fun a => (w a).im) l atTop ∧
      ∀ᶠ a in l, |(w a).re| ≤ (K + 1) * (w a).im := by
  constructor
  · convert hz.const_mul_atTop hc using 1
    funext a
    exact him a
  · filter_upwards [hK, hz.eventually (eventually_ge_atTop (|b| / c))] with a ha hy
    rw [hre a, him a]
    have hb : |b| ≤ c * (z a).im := by
      apply (div_le_iff₀ hc).mp at hy
      nlinarith
    calc
      |c * (z a).re + b| ≤ |c * (z a).re| + |b| := abs_add_le _ _
      _ = c * |(z a).re| + |b| := by rw [abs_mul, abs_of_pos hc]
      _ ≤ c * (K * (z a).im) + c * (z a).im := add_le_add (mul_le_mul_of_nonneg_left ha hc.le) hb
      _ = (K + 1) * (c * (z a).im) := by ring
private lemma abs_re_le_abs_add_of_norm_sub (z z₀ : ℂ) (ε : ℝ)
    (hz : ‖z - z₀‖ ≤ ε) : |z.re| ≤ |z₀.re| + ε := by
  have hcoord := (Complex.abs_re_le_norm (z - z₀)).trans hz
  simp only [Complex.sub_re] at hcoord
  rw [show z.re = (z.re - z₀.re) + z₀.re by ring]
  calc
    |z.re - z₀.re + z₀.re| ≤ |z.re - z₀.re| + |z₀.re| := abs_add_le _ _
    _ ≤ ε + |z₀.re| := add_le_add hcoord le_rfl
    _ = |z₀.re| + ε := by ring
private lemma affine_im_lower_bound_near_real (a b z : ℂ) (a₀ : ℝ) (b₀ : ℂ) (K ε : ℝ)
    (hsmall : ε * (|K| + 2) ≤ a₀ / 4)
    (ha : ‖a - (a₀ : ℂ)‖ ≤ ε) (hb : ‖b - b₀‖ ≤ ε)
    (hz : |z.re| ≤ K * z.im) (hy : 0 ≤ z.im)
    (hintercept : |b₀.im| + ε ≤ a₀ / 4 * z.im) :
    a₀ / 2 * z.im ≤ (a * z + b).im := by
  have hε : 0 ≤ ε := (norm_nonneg (a - (a₀ : ℂ))).trans ha
  have hare := (Complex.abs_re_le_norm (a - (a₀ : ℂ))).trans ha
  have haim := (Complex.abs_im_le_norm (a - (a₀ : ℂ))).trans ha
  have hbim := (Complex.abs_im_le_norm (b - b₀)).trans hb
  simp only [Complex.sub_re, Complex.ofReal_re] at hare
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at haim
  simp only [Complex.sub_im] at hbim
  have hz' : |z.re| ≤ |K| * z.im :=
    hz.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hy)
  have hare' : (a₀ - ε) * z.im ≤ a.re * z.im := by
    apply mul_le_mul_of_nonneg_right _ hy
    linarith [(abs_le.mp hare).1]
  have hcrossAbs : |a.im * z.re| ≤ ε * (|K| * z.im) := by
    rw [abs_mul]
    exact mul_le_mul haim hz' (abs_nonneg _) hε
  have hcross : -(ε * (|K| * z.im)) ≤ a.im * z.re := by
    nlinarith [neg_abs_le (a.im * z.re)]
  have hbim' : -(|b₀.im| + ε) ≤ b.im := by
    nlinarith [(abs_le.mp hbim).1, neg_le_abs b₀.im]
  have herr := mul_le_mul_of_nonneg_right hsmall hy
  simp only [Complex.add_im, Complex.mul_im]
  nlinarith
private lemma affine_re_bound_near_real (a b z : ℂ) (a₀ : ℝ) (b₀ : ℂ) (K ε : ℝ)
    (ha₀ : 0 < a₀) (ha : ‖a - (a₀ : ℂ)‖ ≤ ε) (hb : ‖b - b₀‖ ≤ ε)
    (hz : |z.re| ≤ K * z.im) (hy : 1 ≤ z.im) :
    |(a * z + b).re| ≤ ((a₀ + ε) * |K| + |b₀.re| + 2 * ε) * z.im := by
  have hε : 0 ≤ ε := (norm_nonneg (a - (a₀ : ℂ))).trans ha
  have haim := (Complex.abs_im_le_norm (a - (a₀ : ℂ))).trans ha
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at haim
  have hy0 : 0 ≤ z.im := by linarith
  have hz' : |z.re| ≤ |K| * z.im :=
    hz.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hy0)
  have hareAbs : |a.re| ≤ a₀ + ε := by
    simpa [abs_of_pos ha₀] using abs_re_le_abs_add_of_norm_sub a (a₀ : ℂ) ε ha
  have hbreAbs := abs_re_le_abs_add_of_norm_sub b b₀ ε hb
  have hfirst : |a.re * z.re| ≤ (a₀ + ε) * (|K| * z.im) := by
    rw [abs_mul]
    exact mul_le_mul hareAbs hz' (abs_nonneg _) (by positivity)
  have hsecond : |a.im * z.im| ≤ ε * z.im := by
    rw [abs_mul, abs_of_nonneg hy0]
    exact mul_le_mul_of_nonneg_right haim hy0
  have hthird : |b.re| ≤ (|b₀.re| + ε) * z.im :=
    hbreAbs.trans (by nlinarith [abs_nonneg b₀.re])
  rw [Complex.add_re, Complex.mul_re]
  calc
    |a.re * z.re - a.im * z.im + b.re| ≤
        |a.re * z.re - a.im * z.im| + |b.re| := abs_add_le _ _
    _ ≤ (|a.re * z.re| + |a.im * z.im|) + |b.re| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ (a₀ + ε) * (|K| * z.im) + ε * z.im + (|b₀.re| + ε) * z.im := by
      gcongr
    _ = ((a₀ + ε) * |K| + |b₀.re| + 2 * ε) * z.im := by ring
theorem exists_upperSector_affine_near_real {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ : ℂ) (K : ℝ) :
    ∃ ε c L R : ℝ, 0 < ε ∧ 0 < c ∧ 0 < L ∧ 0 < R ∧
      ∀ (a b z : ℂ), ‖a - (a₀ : ℂ)‖ ≤ ε → ‖b - b₀‖ ≤ ε →
        |z.re| ≤ K * z.im → R ≤ z.im →
        c * z.im ≤ (a * z + b).im ∧
          |(a * z + b).re| ≤ L * (a * z + b).im := by
  let ε := a₀ / (4 * (|K| + 2))
  let c := a₀ / 2
  let B := |b₀.im| + ε
  let R := max 1 (4 * B / a₀)
  let D := (a₀ + ε) * |K| + |b₀.re| + 2 * ε
  let L := D / c
  have hε : 0 < ε := div_pos ha₀ (mul_pos (by norm_num) (by positivity))
  have hc : 0 < c := div_pos ha₀ (by norm_num)
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hD : 0 < D := by dsimp [D]; positivity
  have hL : 0 < L := div_pos hD hc
  have hsmall : ε * (|K| + 2) = a₀ / 4 := by dsimp [ε]; field_simp
  refine ⟨ε, c, L, R, hε, hc, hL, hR, fun a b z ha hb hz hy => ?_⟩
  have hy1 : 1 ≤ z.im := (le_max_left _ _).trans (by simpa [R] using hy)
  have hBheight : B ≤ a₀ / 4 * z.im := by
    have hquot : 4 * B / a₀ ≤ z.im :=
      (le_max_right _ _).trans (by simpa [R] using hy)
    have := (div_le_iff₀ ha₀).mp hquot
    nlinarith
  have him := affine_im_lower_bound_near_real a b z a₀ b₀ K ε hsmall.le
    ha hb hz (by linarith) (by simpa [B] using hBheight)
  have hre := affine_re_bound_near_real a b z a₀ b₀ K ε ha₀ ha hb hz hy1
  refine ⟨by simpa [c] using him, hre.trans ?_⟩
  calc
    D * z.im = (D / c) * (c * z.im) := by field_simp
    _ ≤ (D / c) * (a * z + b).im :=
      mul_le_mul_of_nonneg_left (by simpa [c] using him) (div_nonneg hD.le hc.le)
    _ = L * (a * z + b).im := by rfl
lemma ContinuousAt.exists_norm_sub_le
    {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f : E → F} {x : E}
    (hf : ContinuousAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : E, ‖q - x‖ ≤ δ → ‖f q - f x‖ ≤ ε := by
  have hnear : {q : E | f q ∈ Metric.closedBall (f x) ε} ∈ nhds x :=
    hf (Metric.closedBall_mem_nhds _ hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  refine ⟨δ, hδ, fun q hq => ?_⟩
  have hmem := hsub (show q ∈ Metric.closedBall x δ by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hq)
  simpa only [Metric.mem_closedBall, dist_eq_norm, Set.mem_ofPred_eq] using hmem
theorem exists_upperSector_affine_near_parameter
    {q₀ : ℂ} {a b : ℂ → ℂ} {a₀ : ℝ}
    (ha : ContinuousAt a q₀) (hb : ContinuousAt b q₀)
    (ha₀ : a q₀ = (a₀ : ℂ)) (ha₀pos : 0 < a₀) (K : ℝ) :
    ∃ ε c L R : ℝ, 0 < ε ∧ 0 < c ∧ 0 < L ∧ 0 < R ∧
      ∀ (q z : ℂ), ‖q - q₀‖ ≤ ε → |z.re| ≤ K * z.im → R ≤ z.im →
        c * z.im ≤ (a q * z + b q).im ∧
          |(a q * z + b q).re| ≤ L * (a q * z + b q).im := by
  obtain ⟨εg, c, L, R, hεg, hc, hL, hR, hgeom⟩ :=
    exists_upperSector_affine_near_real ha₀pos (b q₀) K
  obtain ⟨δa, hδa, ha'⟩ := ContinuousAt.exists_norm_sub_le ha hεg
  obtain ⟨δb, hδb, hb'⟩ := ContinuousAt.exists_norm_sub_le hb hεg
  refine ⟨min δa δb, c, L, R, by positivity, hc, hL, hR, ?_⟩
  intro q z hq hz hy
  have haq : ‖a q - (a₀ : ℂ)‖ ≤ εg := by
    simpa only [ha₀] using ha' q (hq.trans (min_le_left _ _))
  have hbq : ‖b q - b q₀‖ ≤ εg :=
    hb' q (hq.trans (min_le_right _ _))
  exact hgeom (a q) (b q) z haq hbq hz hy
theorem exists_lowerSector_affine_near_parameter
    {q₀ : ℂ} {a b : ℂ → ℂ} {a₀ : ℝ}
    (ha : ContinuousAt a q₀) (hb : ContinuousAt b q₀)
    (ha₀ : a q₀ = (a₀ : ℂ)) (ha₀pos : 0 < a₀) (K : ℝ) :
    ∃ ε c L R : ℝ, 0 < ε ∧ 0 < c ∧ 0 < L ∧ 0 < R ∧
      ∀ (q z : ℂ), ‖q - q₀‖ ≤ ε → |z.re| ≤ K * (-z.im) → R ≤ -z.im →
        c * (-z.im) ≤ -(a q * z + b q).im ∧
          |(a q * z + b q).re| ≤ L * (-(a q * z + b q).im) := by
  obtain ⟨ε, c, L, R, hε, hc, hL, hR, hgeom⟩ :=
    exists_upperSector_affine_near_parameter
      (a := a) (b := fun q => -b q) ha hb.neg ha₀ ha₀pos K
  refine ⟨ε, c, L, R, hε, hc, hL, hR, fun q z hq hz hy => ?_⟩
  have hg := hgeom q (-z) hq
    (by simpa only [Complex.neg_re, Complex.neg_im, abs_neg] using hz)
    (by simpa only [Complex.neg_im] using hy)
  have heq : a q * (-z) + -b q = -(a q * z + b q) := by ring
  rw [heq] at hg
  exact ⟨by simpa only [Complex.neg_im] using hg.1,
    by simpa only [Complex.neg_re, Complex.neg_im, abs_neg] using hg.2⟩
lemma re_ge_and_abs_im_le_of_norm_sub_le {τ : ℂ} {τ₀ ε b M : ℝ}
    (hτ : ‖τ - (τ₀ : ℂ)‖ ≤ ε) (hεb : ε ≤ τ₀ - b) (hεM : ε ≤ M) :
    b ≤ τ.re ∧ |τ.im| ≤ M := by
  have hre := Complex.abs_re_le_norm (τ - (τ₀ : ℂ))
  have him := Complex.abs_im_le_norm (τ - (τ₀ : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
  refine ⟨?_, (him.trans hτ).trans hεM⟩
  linarith [abs_le.mp (hre.trans hτ) |>.1]
lemma floor_window_of_abs_re_le (z : ℂ) (a K : ℝ) (hre : |z.re| ≤ K * z.im) :
    let n : ℤ := ⌊z.re - a⌋
    (z - (n : ℂ)).re ∈ Set.Icc a (a + 1) ∧
      |(n : ℝ)| ≤ K * z.im + |a| + 1 := by
  dsimp
  let n : ℤ := ⌊z.re - a⌋
  have hlo : (n : ℝ) ≤ z.re - a := Int.floor_le _
  have hhi : z.re - a < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hn : |(n : ℝ)| ≤ K * z.im + |a| + 1 := by
    apply abs_le.mpr
    constructor
    · nlinarith [neg_le_abs z.re, le_abs_self a]
    · nlinarith [le_abs_self z.re, neg_le_abs a]
  have hw : (z - (n : ℂ)).re ∈ Set.Icc a (a + 1) := by
    change a ≤ z.re - (n : ℝ) ∧ z.re - (n : ℝ) ≤ a + 1
    exact ⟨by linarith, by linarith⟩
  constructor
  · simpa [n] using hw
  · simpa only [n] using hn
lemma re_pos_of_norm_sub_le {τ : ℂ} {τ₀ ε : ℝ} (hε : ε < τ₀)
    (hτ : ‖τ - (τ₀ : ℂ)‖ ≤ ε) : 0 < τ.re := by
  have hre := (re_ge_and_abs_im_le_of_norm_sub_le (b := τ₀ - ε) (M := ε)
    hτ (by linarith) le_rfl).1
  linarith
private lemma near_pos_real_period_bounds (τ : ℂ) (τ₀ K : ℝ) (hτ₀ : 0 < τ₀)
    (hτ : ‖τ - (τ₀ : ℂ)‖ ≤ τ₀ / (4 * (|K| + 1))) :
    3 * τ₀ / 4 ≤ τ.re ∧ |τ.im| ≤ τ₀ / (4 * (|K| + 1)) ∧
      Complex.normSq τ ≤ 4 * τ₀ ^ 2 := by
  let ε := τ₀ / (4 * (|K| + 1))
  have hε : 0 < ε := div_pos hτ₀ (mul_pos (by norm_num) (by positivity))
  have hεeq : ε * (|K| + 1) = τ₀ / 4 := by
    dsimp [ε]
    field_simp
  have hεle : ε ≤ τ₀ / 4 := by nlinarith [abs_nonneg K]
  obtain ⟨hre, him⟩ := re_ge_and_abs_im_le_of_norm_sub_le
    (b := 3 * τ₀ / 4) (M := ε) hτ (by linarith) le_rfl
  have hnorm : ‖τ‖ ≤ 2 * τ₀ := calc
    ‖τ‖ = ‖(τ - (τ₀ : ℂ)) + (τ₀ : ℂ)‖ := by ring_nf
    _ ≤ ‖τ - (τ₀ : ℂ)‖ + ‖(τ₀ : ℂ)‖ := norm_add_le _ _
    _ ≤ ε + τ₀ := by simpa [ε, Complex.norm_real, abs_of_pos hτ₀] using add_le_add_right hτ τ₀
    _ ≤ 2 * τ₀ := by linarith
  refine ⟨hre, him, ?_⟩
  · rw [← Complex.sq_norm]
    nlinarith [norm_nonneg τ]
theorem exists_uniform_div_im_lower_bound {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (K : ℝ) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ (τ z : ℂ), ‖τ - (τ₀ : ℂ)‖ ≤ ε → 0 ≤ z.im →
        |z.re| ≤ K * z.im → c * z.im ≤ (z / τ).im := by
  let ε := τ₀ / (4 * (|K| + 1))
  let c := 1 / (8 * τ₀)
  have hε : 0 < ε := div_pos hτ₀ (mul_pos (by norm_num) (by positivity))
  have hc : 0 < c := one_div_pos.mpr (mul_pos (by norm_num) hτ₀)
  refine ⟨ε, c, hε, hc, fun τ z hτ hz hre => ?_⟩
  obtain ⟨hτre, hτim, hτnorm⟩ := near_pos_real_period_bounds τ τ₀ K hτ₀ hτ
  have hεeq : ε * (|K| + 1) = τ₀ / 4 := by
    dsimp [ε]
    field_simp
  have hzre : |z.re| ≤ |K| * z.im :=
    hre.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hz)
  have herr : z.re * τ.im ≤ τ₀ / 4 * z.im := calc
    z.re * τ.im ≤ |z.re * τ.im| := le_abs_self _
    _ ≤ (|K| * z.im) * ε := by
      rw [abs_mul]
      exact mul_le_mul hzre hτim (abs_nonneg _) (mul_nonneg (abs_nonneg K) hz)
    _ ≤ τ₀ / 4 * z.im := by nlinarith [mul_nonneg (abs_nonneg K) hε.le]
  have hnum : τ₀ / 2 * z.im ≤ z.im * τ.re - z.re * τ.im := by
    nlinarith [mul_le_mul_of_nonneg_left hτre hz]
  have hτne : τ ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    simp only [Complex.zero_re]
    nlinarith
  rw [Complex.div_im, ← sub_div, le_div_iff₀ (Complex.normSq_pos.mpr hτne)]
  calc
    c * z.im * Complex.normSq τ ≤ c * z.im * (4 * τ₀ ^ 2) :=
      mul_le_mul_of_nonneg_left hτnorm (mul_nonneg hc.le hz)
    _ = τ₀ / 2 * z.im := by dsimp [c]; field_simp; ring
    _ ≤ z.im * τ.re - z.re * τ.im := hnum
private lemma abs_intCast_le_of_mem_Ico_min_max {n j : ℤ}
    (hj : j ∈ Set.Ico (min n 0) (max n 0)) : |(j : ℝ)| ≤ |(n : ℝ)| := by
  have hju : j ∈ Set.uIcc n 0 := by
    simpa only [Set.uIcc] using Set.Ico_subset_Icc_self hj
  have h := Set.abs_sub_right_of_mem_uIcc hju
  simp only [zero_sub, abs_neg] at h
  exact_mod_cast h
private lemma floor_phase_re_bound (z : ℂ) (a K : ℝ) (hz : 1 ≤ z.im)
    (hre : |z.re| ≤ K * z.im) :
    let n : ℤ := ⌊z.re - a⌋
    let w : ℂ := z - (n : ℂ)
    ∀ j ∈ Set.Ico (min n 0) (max n 0),
      |(w + 1 + (j : ℂ)).re| ≤ (|K| + 2 * |a| + 3) * z.im := by
  dsimp
  let n : ℤ := ⌊z.re - a⌋
  have hfloor := floor_window_of_abs_re_le z a K hre
  have hw : (z - (n : ℂ)).re ∈ Set.Icc a (a + 1) := by simpa only [n] using hfloor.1
  have hn : |(n : ℝ)| ≤ K * z.im + |a| + 1 := by simpa only [n] using hfloor.2
  intro j hj
  have hwabs : |(z - (n : ℂ)).re| ≤ |a| + 1 := by
    rw [abs_le]
    constructor
    · nlinarith [hw.1, neg_le_abs a]
    · nlinarith [hw.2, le_abs_self a]
  have hjabs : |(j : ℝ)| ≤ |(n : ℝ)| := abs_intCast_le_of_mem_Ico_min_max hj
  have hK : K * z.im ≤ |K| * z.im :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
  calc
    |(z - (n : ℂ)).re + 1 + (j : ℝ)| ≤ |(z - (n : ℂ)).re + 1| + |(j : ℝ)| :=
      abs_add_le _ _
    _ ≤ (|(z - (n : ℂ)).re| + |(1 : ℝ)|) + |(j : ℝ)| := add_le_add (abs_add_le _ _) le_rfl
    _ = |(z - (n : ℂ)).re| + 1 + |(j : ℝ)| := by norm_num
    _ ≤ |K| * z.im + 2 * |a| + 3 := by linarith
    _ ≤ (|K| + 2 * |a| + 3) * z.im := by
      nlinarith [abs_nonneg K, abs_nonneg a]
theorem exists_uniform_floor_phase_im_lower_bound {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (a K : ℝ) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ (τ z : ℂ), ‖τ - (τ₀ : ℂ)‖ ≤ ε → 1 ≤ z.im →
        |z.re| ≤ K * z.im →
        let n : ℤ := ⌊z.re - a⌋
        let w : ℂ := z - (n : ℂ)
        ∀ j ∈ Set.Ico (min n 0) (max n 0),
          c * z.im ≤ ((w + 1) / τ + (j : ℂ) * τ⁻¹).im := by
  obtain ⟨ε, c, hε, hc, hdiv⟩ :=
    exists_uniform_div_im_lower_bound hτ₀ (|K| + 2 * |a| + 3)
  refine ⟨ε, c, hε, hc, fun τ z hτ hz hre => ?_⟩
  dsimp
  intro j hj
  let n : ℤ := ⌊z.re - a⌋
  let w : ℂ := z - (n : ℂ)
  change c * z.im ≤ ((w + 1) / τ + (j : ℂ) * τ⁻¹).im
  have hphase := floor_phase_re_bound z a K hz hre j hj
  have him : (w + 1 + (j : ℂ)).im = z.im := by simp [w, n]
  have hbound : |(w + 1 + (j : ℂ)).re| ≤
      (|K| + 2 * |a| + 3) * (w + 1 + (j : ℂ)).im := by
    rw [him]
    exact hphase
  have hlower := hdiv τ (w + 1 + (j : ℂ)) hτ (by rw [him]; linarith) hbound
  rw [him] at hlower
  have heq : (w + 1) / τ + (j : ℂ) * τ⁻¹ = (w + 1 + (j : ℂ)) / τ := by
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  exact hlower
lemma abs_re_add_ofReal_le_widened_sector (z : ℂ) (y K s : ℝ)
    (hs : 1 ≤ s) (hz : |z.re| ≤ K * s) :
    |(z + y).re| ≤ (max K 0 + |y|) * s := by
  have hK : K * s ≤ max K 0 * s :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have hy : |y| ≤ |y| * s := by nlinarith [abs_nonneg y]
  have h := abs_add_le z.re y
  simp only [Complex.add_re, Complex.ofReal_re]
  nlinarith
lemma abs_re_le_widened_sector (z : ℂ) (y K s : ℝ)
    (hs : 0 ≤ s) (hz : |z.re| ≤ K * s) :
    |z.re| ≤ (max K 0 + |y|) * s := by
  have hK : K * s ≤ max K 0 * s :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hs
  nlinarith [abs_nonneg y]
end SIC
end
end

section
noncomputable section
open Complex
namespace SIC
lemma normSq_sinh (w : ℂ) :
    Complex.normSq (Complex.sinh w) = Real.sinh w.re ^ 2 + Real.sin w.im ^ 2 := by
  rw [← Complex.re_add_im w, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  simp [Complex.normSq_apply, Complex.sinh_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_re]
  nlinarith [Real.cosh_sq w.re, Real.sin_sq_add_cos_sq w.im]
lemma normSq_cosh (w : ℂ) :
    Complex.normSq (Complex.cosh w) = Real.sinh w.re ^ 2 + Real.cos w.im ^ 2 := by
  rw [← Complex.re_add_im w, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [Complex.normSq_apply, Complex.sinh_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_re]
  nlinarith [Real.cosh_sq w.re, Real.sin_sq_add_cos_sq w.im]
lemma abs_sinh_re_le_norm_sinh (w : ℂ) : |Real.sinh w.re| ≤ ‖Complex.sinh w‖ := by
  have hsq : |Real.sinh w.re| ^ 2 ≤ ‖Complex.sinh w‖ ^ 2 := by
    rw [sq_abs, Complex.sq_norm, normSq_sinh]
    exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [abs_nonneg (Real.sinh w.re), norm_nonneg (Complex.sinh w)]
lemma norm_sinh_le_cosh_re (w : ℂ) : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
  have hsq : ‖Complex.sinh w‖ ^ 2 ≤ Real.cosh w.re ^ 2 := by
    rw [Complex.sq_norm, normSq_sinh, Real.cosh_sq]
    gcongr
    exact Real.sin_sq_le_one w.im
  nlinarith [norm_nonneg (Complex.sinh w), Real.cosh_pos w.re]
lemma norm_cosh_le_cosh_re (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.cosh w.re := by
  have hsq : ‖Complex.cosh w‖ ^ 2 ≤ Real.cosh w.re ^ 2 := by
    rw [Complex.sq_norm, normSq_cosh, Real.cosh_sq]
    gcongr
    exact Real.cos_sq_le_one w.im
  nlinarith [norm_nonneg (Complex.cosh w), Real.cosh_pos w.re]
lemma sinh_re_mul_le_norm_sinh_mul_ofReal (tau : ℂ) (t : ℝ) :
    Real.sinh (tau.re * t) ≤ ‖Complex.sinh (tau * t)‖ := by
  have h := abs_sinh_re_le_norm_sinh (tau * t)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  exact (le_abs_self _).trans h
lemma sinh_mul_le_norm_sinh_mul_ofReal (tau : ℂ) {a t : ℝ} (ha : a ≤ tau.re) (ht : 0 ≤ t) :
    Real.sinh (a * t) ≤ ‖Complex.sinh (tau * t)‖ :=
  (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_right ha ht)).trans
    (sinh_re_mul_le_norm_sinh_mul_ofReal tau t)
lemma sinh_mul_ofReal_ne_zero_of_re_pos (tau : ℂ) {t : ℝ} (htau : 0 < tau.re) (ht : 0 < t) :
    Complex.sinh (tau * t) ≠ 0 := by
  intro h
  have hle := sinh_re_mul_le_norm_sinh_mul_ofReal tau t
  rw [h, norm_zero] at hle
  exact absurd hle (not_le.mpr (Real.sinh_pos_iff.mpr (mul_pos htau ht)))
lemma norm_sinh_ofReal (t : ℝ) : ‖Complex.sinh (t : ℂ)‖ = |Real.sinh t| := by
  rw [← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs]
lemma sinh_ofReal_ne_zero {t : ℝ} (ht : t ≠ 0) : Complex.sinh (t : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_sinh]
  exact_mod_cast Real.sinh_ne_zero.mpr ht
lemma norm_sinh_sub_self_le {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖Complex.sinh x - x‖ ≤ ‖x‖ ^ 3 := by
  calc
    ‖Complex.sinh x - x‖ =
        ‖(Complex.exp x - ∑ m ∈ Finset.range 3, x ^ m / m.factorial) / 2 -
          (Complex.exp (-x) - ∑ m ∈ Finset.range 3, (-x) ^ m / m.factorial) / 2‖ := by
      simp [Complex.sinh, field, Finset.sum_range_succ, Nat.factorial]
      ring_nf
    _ ≤ ‖Complex.exp x - ∑ m ∈ Finset.range 3, x ^ m / m.factorial‖ / 2 +
        ‖Complex.exp (-x) - ∑ m ∈ Finset.range 3, (-x) ^ m / m.factorial‖ / 2 := by
      grw [norm_sub_le]
      simp
    _ ≤ ‖x‖ ^ 3 *
          (Nat.succ 3 * (Nat.factorial 3 * (3 : ℕ) : ℝ)⁻¹) / 2 +
        ‖-x‖ ^ 3 *
          (Nat.succ 3 * (Nat.factorial 3 * (3 : ℕ) : ℝ)⁻¹) / 2 := by
      grw [Complex.exp_bound hx (by simp), Complex.exp_bound (by simpa) (by simp)]
    _ ≤ ‖x‖ ^ 3 := by
      norm_num
      nlinarith [pow_nonneg (norm_nonneg x) 3]
lemma norm_sinh_sub_cubic_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.sinh x - (x + x ^ 3 / 6)‖ ≤ ‖x‖ ^ 5 := by
  calc
    ‖Complex.sinh x - (x + x ^ 3 / 6)‖ =
        ‖(Complex.exp x - ∑ m ∈ Finset.range 5, x ^ m / m.factorial) / 2 -
          (Complex.exp (-x) - ∑ m ∈ Finset.range 5, (-x) ^ m / m.factorial) / 2‖ := by
      simp [Complex.sinh, field, Finset.sum_range_succ, Nat.factorial]
      ring_nf
    _ ≤ ‖Complex.exp x - ∑ m ∈ Finset.range 5, x ^ m / m.factorial‖ / 2 +
        ‖Complex.exp (-x) - ∑ m ∈ Finset.range 5, (-x) ^ m / m.factorial‖ / 2 := by
      grw [norm_sub_le]
      simp
    _ ≤ ‖x‖ ^ 5 *
          (Nat.succ 5 * (Nat.factorial 5 * (5 : ℕ) : ℝ)⁻¹) / 2 +
        ‖-x‖ ^ 5 *
          (Nat.succ 5 * (Nat.factorial 5 * (5 : ℕ) : ℝ)⁻¹) / 2 := by
      grw [Complex.exp_bound hx (by simp), Complex.exp_bound (by simpa) (by simp)]
    _ ≤ ‖x‖ ^ 5 := by
      norm_num
      nlinarith [pow_nonneg (norm_nonneg x) 5]
lemma norm_cosh_sub_quadratic_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.cosh x - (1 + x ^ 2 / 2)‖ ≤ ‖x‖ ^ 4 := by
  calc
    ‖Complex.cosh x - (1 + x ^ 2 / 2)‖ =
        ‖(Complex.exp x - ∑ m ∈ Finset.range 4, x ^ m / m.factorial) / 2 +
          (Complex.exp (-x) - ∑ m ∈ Finset.range 4, (-x) ^ m / m.factorial) / 2‖ := by
      simp [Complex.cosh, field, Finset.sum_range_succ, Nat.factorial]
      ring_nf
    _ ≤ ‖Complex.exp x - ∑ m ∈ Finset.range 4, x ^ m / m.factorial‖ / 2 +
        ‖Complex.exp (-x) - ∑ m ∈ Finset.range 4, (-x) ^ m / m.factorial‖ / 2 := by
      grw [norm_add_le]
      simp
    _ ≤ ‖x‖ ^ 4 *
          (Nat.succ 4 * (Nat.factorial 4 * (4 : ℕ) : ℝ)⁻¹) / 2 +
        ‖-x‖ ^ 4 *
          (Nat.succ 4 * (Nat.factorial 4 * (4 : ℕ) : ℝ)⁻¹) / 2 := by
      grw [Complex.exp_bound hx (by simp), Complex.exp_bound (by simpa) (by simp)]
    _ ≤ ‖x‖ ^ 4 := by
      norm_num
      nlinarith [pow_nonneg (norm_nonneg x) 4]
lemma exp_le_mul_sinh {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    Real.exp x ≤ 2 / (1 - Real.exp (-2 * x₀)) * Real.sinh x := by
  have hq : Real.exp (-(2 * x)) ≤ Real.exp (-(2 * x₀)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hd : 0 < 1 - Real.exp (-(2 * x₀)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hfactor : Real.exp x * (1 - Real.exp (-(2 * x))) = 2 * Real.sinh x := by
    have he : Real.exp x * Real.exp (-(2 * x)) = Real.exp (-x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.sinh_eq]
    linarith
  have hcomp : Real.exp x * (1 - Real.exp (-(2 * x₀))) ≤ 2 * Real.sinh x := by
    rw [← hfactor]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hq 1) (Real.exp_pos x).le
  calc
    Real.exp x ≤ (2 * Real.sinh x) / (1 - Real.exp (-(2 * x₀))) :=
      (le_div_iff₀ hd).2 hcomp
    _ = 2 / (1 - Real.exp (-2 * x₀)) * Real.sinh x := by ring_nf
lemma sq_le_sinh_sq (x : ℝ) : x ^ 2 ≤ Real.sinh x ^ 2 := by
  have h (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ Real.sinh u ^ 2 := by
    have hs : u ≤ Real.sinh u := Real.self_le_sinh_iff.mpr hu
    nlinarith
  by_cases hx : 0 ≤ x
  · exact h x hx
  · have hs := h (-x) (by linarith)
    rw [Real.sinh_neg] at hs
    nlinarith
lemma exp_div_four_le_sinh {x : ℝ} (hx : 1 ≤ x) : Real.exp x / 4 ≤ Real.sinh x := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hneg : Real.exp (-(1 : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num) he)
  have hd : 0 < 1 - Real.exp (-(1 : ℝ)) := by linarith
  have hc : 2 / (1 - Real.exp (-(1 : ℝ))) ≤ 4 :=
    (div_le_iff₀ hd).2 (by linarith)
  have h := exp_le_mul_sinh (x₀ := (1 : ℝ) / 2) (by norm_num) (by linarith : (1 : ℝ) / 2 ≤ x)
  have hs : 0 ≤ Real.sinh x := (Real.sinh_pos_iff.mpr (by linarith : 0 < x)).le
  have hm := mul_le_mul_of_nonneg_right hc hs
  nlinarith [h, hm]
lemma cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have hpos : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have hneg : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith
lemma cosh_div_sinh_mul_sinh_le_exp {a c t : ℝ} (ht : 1 ≤ t) (hat : 1 ≤ a * t) :
    Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t) ≤
      16 * Real.exp ((|c| - a - 1) * t) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hcosh : Real.cosh (c * t) ≤ Real.exp (|c| * t) := by
    calc
      Real.cosh (c * t) ≤ Real.exp |c * t| := cosh_le_exp_abs _
      _ = Real.exp (|c| * t) := by rw [abs_mul, abs_of_pos ht0]
  have hden : Real.exp (a * t) / 4 * (Real.exp t / 4) ≤ Real.sinh (a * t) * Real.sinh t := by
    gcongr
    · exact exp_div_four_le_sinh hat
    · exact exp_div_four_le_sinh ht
  calc
    Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t) ≤
        Real.exp (|c| * t) / (Real.exp (a * t) / 4 * (Real.exp t / 4)) :=
      div_le_div₀ (Real.exp_pos _).le hcosh (by positivity) hden
    _ = 16 * Real.exp ((|c| - a - 1) * t) := by
      rw [show (|c| - a - 1) * t = |c| * t - (a * t + t) by ring, Real.exp_sub, Real.exp_add]
      field_simp
      norm_num
lemma one_sub_exp_neg_two_mul (x : ℝ) :
    1 - Real.exp (-(2 * x)) = 2 * Real.exp (-x) * Real.sinh x := by
  have h : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  rw [Real.sinh_eq, show -(2 * x) = -x + -x by ring, Real.exp_add]
  linear_combination -h
lemma sinh_mul_ne_zero_of_abs_im_mul_normSq_lt {τ z : ℂ} (hτ : 0 < τ.re)
    (hz : z ≠ 0) (hstrip : |z.im| * Complex.normSq τ < Real.pi * τ.re) :
    Complex.sinh (τ * z) ≠ 0 := by
  intro hzero
  have hs := normSq_sinh (τ * z)
  rw [hzero] at hs
  simp only [Complex.normSq_zero] at hs
  have hre : (τ * z).re = 0 := Real.sinh_eq_zero.mp (by
    nlinarith [sq_nonneg (Real.sin (τ * z).im)])
  have him : Real.sin (τ * z).im = 0 := by
    nlinarith [sq_nonneg (Real.sinh (τ * z).re)]
  have hlin : τ.re * (τ * z).im = Complex.normSq τ * z.im := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at hre ⊢
    linear_combination τ.im * hre
  have habs := congrArg abs hlin
  rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_nonneg (Complex.normSq_nonneg τ)] at habs
  have him_lt : |(τ * z).im| < Real.pi := by nlinarith
  have him0 : (τ * z).im = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp him_lt).1
      (abs_lt.mp him_lt).2).mp him
  have hprod : τ * z = 0 := Complex.ext hre him0
  have hτne : τ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.zero_re] at this
    linarith
  exact hz ((mul_eq_zero.mp hprod).resolve_left hτne)
lemma eventually_sinh_mul_ne_zero_of_abs_im_le {τ₀ r : ℝ} (hτ₀ : 0 < τ₀)
    (hr : r < Real.pi / τ₀) :
    ∀ᶠ τ : ℂ in nhds (τ₀ : ℂ), ∀ z : ℂ, z ≠ 0 → |z.im| ≤ r →
      Complex.sinh (τ * z) ≠ 0 := by
  have hbase : r * Complex.normSq (τ₀ : ℂ) < Real.pi * (τ₀ : ℂ).re := by
    have hr' : r * τ₀ < Real.pi := (lt_div_iff₀ hτ₀).mp hr
    have h := mul_lt_mul_of_pos_right hr' hτ₀
    simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, add_zero] at *
    nlinarith
  have hpos : ∀ᶠ τ : ℂ in nhds (τ₀ : ℂ), 0 < τ.re :=
    continuousAt_const.eventually_lt Complex.continuous_re.continuousAt (by simpa using hτ₀)
  have hbound : ∀ᶠ τ : ℂ in nhds (τ₀ : ℂ),
      r * Complex.normSq τ < Real.pi * τ.re :=
    ((continuous_const.mul Complex.continuous_normSq).continuousAt).eventually_lt
      ((continuous_const.mul Complex.continuous_re).continuousAt) hbase
  filter_upwards [hpos, hbound] with τ hτ hb z hz him
  apply sinh_mul_ne_zero_of_abs_im_mul_normSq_lt hτ hz
  exact (mul_le_mul_of_nonneg_right him (Complex.normSq_nonneg τ)).trans_lt hb
lemma norm_inv_sinh_le_exp_of_abs_re {w : ℂ} {d : ℝ} (hd : 0 < d)
    (hw : d ≤ |w.re|) :
    ‖(Complex.sinh w)⁻¹‖ ≤
      (2 / (1 - Real.exp (-2 * d))) * Real.exp (-|w.re|) := by
  have hK : 0 < 2 / (1 - Real.exp (-2 * d)) :=
    div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hsinh : Real.sinh |w.re| ≤ ‖Complex.sinh w‖ := by
    simpa only [Real.abs_sinh] using abs_sinh_re_le_norm_sinh w
  have hspos : 0 < Real.sinh |w.re| :=
    Real.sinh_pos_iff.mpr (lt_of_lt_of_le hd hw)
  have hnormpos : 0 < ‖Complex.sinh w‖ := hspos.trans_le hsinh
  have hexp : Real.exp |w.re| ≤
      (2 / (1 - Real.exp (-2 * d))) * ‖Complex.sinh w‖ :=
    (exp_le_mul_sinh hd hw).trans (mul_le_mul_of_nonneg_left hsinh hK.le)
  rw [norm_inv, Real.exp_neg]
  have hdiv : 1 / ‖Complex.sinh w‖ ≤
      (2 / (1 - Real.exp (-2 * d))) / Real.exp |w.re| :=
    (div_le_div_iff₀ hnormpos (Real.exp_pos _)).2 (by simpa using hexp)
  simpa only [div_eq_mul_inv, one_mul] using hdiv
private lemma horizontal_point_ne_zero {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (x : ℂ) + (r : ℂ) * Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_add, Complex.zero_im] at him
  linarith
private lemma horizontal_mul_abs_re_lower {τ : ℂ} {x r b : ℝ}
    (hb : 0 ≤ b) (hτ : b ≤ τ.re) (him : |τ.im| ≤ 1) (hr : 0 ≤ r) :
    b * |x| - r ≤ |(τ * ((x : ℂ) + (r : ℂ) * Complex.I)).re| := by
  have hrepr : (τ * ((x : ℂ) + (r : ℂ) * Complex.I)).re =
      τ.re * x - τ.im * r := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hrepr]
  have hτx : b * |x| ≤ τ.re * |x| :=
    mul_le_mul_of_nonneg_right hτ (abs_nonneg x)
  have hir : |τ.im| * r ≤ r := by
    simpa using mul_le_mul_of_nonneg_right him hr
  have htriangle : τ.re * |x| ≤ |τ.re * x - τ.im * r| + |τ.im| * r := by
    calc
      τ.re * |x| = |τ.re * x| := by rw [abs_mul, abs_of_nonneg (hb.trans hτ)]
      _ = |(τ.re * x - τ.im * r) + τ.im * r| := by simp
      _ ≤ |τ.re * x - τ.im * r| + |τ.im * r| := abs_add_le _ _
      _ = |τ.re * x - τ.im * r| + |τ.im| * r := by rw [abs_mul, abs_of_nonneg hr]
  linarith
lemma norm_inv_sinh_horizontal_tail_le {τ : ℂ} {x r a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hτ : b ≤ τ.re) (him : |τ.im| ≤ 1)
    (hr : 0 ≤ r) (hx : r + 1 ≤ (b - a) * |x|) :
    ‖(Complex.sinh (τ * ((x : ℂ) + (r : ℂ) * Complex.I)))⁻¹‖ ≤
      (2 / (1 - Real.exp (-2))) * Real.exp (-a * |x|) := by
  have hre := horizontal_mul_abs_re_lower (x := x) (le_of_lt (ha.trans hab)) hτ him hr
  have hax : a * |x| ≤ |(τ * ((x : ℂ) + (r : ℂ) * Complex.I)).re| := by
    nlinarith
  have h1 : 1 ≤ |(τ * ((x : ℂ) + (r : ℂ) * Complex.I)).re| := by
    nlinarith [mul_nonneg ha.le (abs_nonneg x)]
  have hK : 0 ≤ (2 / (1 - Real.exp (-2))) := by
    have hd : 0 < 1 - Real.exp (-2) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    positivity
  calc
    _ ≤ (2 / (1 - Real.exp (-2))) *
        Real.exp (-|(τ * ((x : ℂ) + (r : ℂ) * Complex.I)).re|) := by
      simpa only [mul_one] using norm_inv_sinh_le_exp_of_abs_re (by norm_num) h1
    _ ≤ (2 / (1 - Real.exp (-2))) * Real.exp (-a * |x|) := by
      gcongr
      linarith
private lemma exists_norm_inv_sinh_horizontal_middle_bound {τ₀ ε r T : ℝ}
    (hr : 0 < r)
    (hzero : ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ z : ℂ, z ≠ 0 → |z.im| ≤ r →
      Complex.sinh (τ * z) ≠ 0) :
    ∃ M : ℝ, ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ x : ℝ, |x| ≤ T →
      ‖(Complex.sinh (τ * ((x : ℂ) + (r : ℂ) * Complex.I)))⁻¹‖ ≤ M := by
  let s : Set (ℂ × ℝ) := Metric.closedBall (τ₀ : ℂ) ε ×ˢ Set.Icc (-T) T
  have hs : IsCompact s := (ProperSpace.isCompact_closedBall _ _).prod isCompact_Icc
  have hn : ∀ p ∈ s, Complex.sinh
      (p.1 * ((p.2 : ℂ) + (r : ℂ) * Complex.I)) ≠ 0 := by
    intro ⟨τ, x⟩ hp
    apply hzero τ (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hp.1)
    · exact horizontal_point_ne_zero hr x
    · simp [abs_of_pos hr]
  have hc : Continuous (fun p : ℂ × ℝ =>
      Complex.sinh (p.1 * ((p.2 : ℂ) + (r : ℂ) * Complex.I))) := by fun_prop
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn (hc.continuousOn.inv₀ hn)
  refine ⟨M, ?_⟩
  intro τ hτ x hx
  apply hM (τ, x)
  exact ⟨by simpa only [Metric.mem_closedBall, dist_eq_norm] using hτ, abs_le.mp hx⟩
private lemma exists_closedBall_common_strip {τ₀ r b : ℝ}
    (hτ₀ : 0 < τ₀) (hb : b < τ₀) (hrπ : r < Real.pi / τ₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε →
      (∀ z : ℂ, z ≠ 0 → |z.im| ≤ r → Complex.sinh (τ * z) ≠ 0) ∧
      b ≤ τ.re ∧ |τ.im| ≤ 1 := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (eventually_sinh_mul_ne_zero_of_abs_im_le hτ₀ hrπ)
  let ε := min (δ / 2) (min (τ₀ - b) 1)
  have hε : 0 < ε := lt_min (half_pos hδ) (lt_min (sub_pos.mpr hb) (by norm_num))
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hεb : ε ≤ τ₀ - b := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, ?_⟩
  intro τ hτ
  refine ⟨hsub ?_, re_ge_and_abs_im_le_of_norm_sub_le hτ hεb hε1⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    exact hτ.trans_lt hεδ
private lemma middle_bound_le_exponential {u a T M C x : ℝ}
    (ha : 0 ≤ a) (hx : |x| ≤ T) (hu : u ≤ M)
    (hCM : max M 0 * Real.exp (a * T) ≤ C) :
    u ≤ C * Real.exp (-a * |x|) := by
  have hMnonneg : 0 ≤ max M 0 := le_max_right M 0
  have hweight : 1 ≤ Real.exp (a * T) * Real.exp (-a * |x|) := by
    rw [← Real.exp_add, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hx ha])
  calc
    u ≤ M := hu
    _ ≤ max M 0 := le_max_left M 0
    _ = max M 0 * 1 := by ring
    _ ≤ max M 0 * (Real.exp (a * T) * Real.exp (-a * |x|)) :=
      mul_le_mul_of_nonneg_left hweight hMnonneg
    _ = (max M 0 * Real.exp (a * T)) * Real.exp (-a * |x|) := by ring
    _ ≤ C * Real.exp (-a * |x|) :=
      mul_le_mul_of_nonneg_right hCM (Real.exp_pos _).le
private lemma norm_inv_sinh_horizontal_uniform_le {τ₀ ε r a b T M C : ℝ}
    (ha : 0 < a) (hab : a < b) (hr : 0 < r)
    (hT : T = (r + 1) / (b - a))
    (hnear : ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → b ≤ τ.re ∧ |τ.im| ≤ 1)
    (hM : ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ x : ℝ, |x| ≤ T →
      ‖(Complex.sinh (τ * ((x : ℂ) + (r : ℂ) * Complex.I)))⁻¹‖ ≤ M)
    (hCK : 2 / (1 - Real.exp (-2)) ≤ C)
    (hCM : max M 0 * Real.exp (a * T) ≤ C) :
    ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ x : ℝ,
      ‖(Complex.sinh (τ * ((x : ℂ) + (r : ℂ) * Complex.I)))⁻¹‖ ≤
        C * Real.exp (-a * |x|) := by
  intro τ hτ x
  obtain ⟨hτre, hτim⟩ := hnear τ hτ
  by_cases hx : |x| ≤ T
  · exact middle_bound_le_exponential ha.le hx (hM τ hτ x hx) hCM
  · have hxT : T ≤ |x| := le_of_lt (lt_of_not_ge hx)
    have hx' : r + 1 ≤ (b - a) * |x| := by
      exact (by simpa only [mul_comm] using
        (div_le_iff₀ (sub_pos.mpr hab)).mp (by simpa [hT] using hxT))
    exact (norm_inv_sinh_horizontal_tail_le ha hab hτre hτim hr.le hx').trans
      (mul_le_mul_of_nonneg_right hCK (Real.exp_pos _).le)
theorem exists_norm_inv_sinh_mul_horizontal_le_near_real {τ₀ r a : ℝ}
    (hτ₀ : 0 < τ₀) (ha : 0 < a) (haτ : a < τ₀) (hr : 0 < r)
    (hrπ : r < Real.pi / τ₀) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε →
      ∀ x : ℝ, ‖(Complex.sinh (τ * ((x : ℂ) + (r : ℂ) * Complex.I)))⁻¹‖ ≤
        C * Real.exp (-a * |x|) := by
  let b := (a + τ₀) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hbτ : b < τ₀ := by dsimp [b]; linarith
  obtain ⟨ε, hε, hnear⟩ := exists_closedBall_common_strip hτ₀ hbτ hrπ
  let T := (r + 1) / (b - a)
  obtain ⟨M, hM⟩ := exists_norm_inv_sinh_horizontal_middle_bound hr
    (fun τ hτ z hz him => (hnear τ hτ).1 z hz him)
  let K : ℝ := 2 / (1 - Real.exp (-2))
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (by norm_num)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  let C := K + max M 0 * Real.exp (a * T) + 1
  have hMnonneg : 0 ≤ max M 0 := le_max_right M 0
  have hC : 0 < C := by dsimp [C]; positivity
  have hCK : K ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hMnonneg (Real.exp_pos (a * T)).le]
  have hCM : max M 0 * Real.exp (a * T) ≤ C := by dsimp [C]; linarith
  exact ⟨ε, C, hε, hC, norm_inv_sinh_horizontal_uniform_le ha hab hr rfl
    (fun τ hτ => (hnear τ hτ).2) hM hCK hCM⟩
end SIC
end
end

section
noncomputable section
open Complex Filter Topology MeasureTheory Set Metric
namespace SIC
lemma aestronglyMeasurable_deriv_param {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℂ → α → ℂ} (z₀ : ℂ) (hmeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (f z) μ)
    (hdiff : ∀ᵐ t ∂μ, DifferentiableAt ℂ (fun w => f w t) z₀) :
    AEStronglyMeasurable (fun t => deriv (fun w => f w t) z₀) μ := by
  rcases Metric.mem_nhds_iff.mp hmeas with ⟨ε, hε, hmeasε⟩
  let q : ℕ → α → ℂ := fun n t =>
    (f (z₀ + (ε : ℂ) / (n + 2)) t - f z₀ t) / ((ε : ℂ) / (n + 2))
  apply aestronglyMeasurable_of_tendsto_ae atTop (f := q)
  · intro n
    have hz : z₀ + (ε : ℂ) / (n + 2) ∈ ball z₀ ε := by
      rw [mem_ball, dist_eq, add_sub_cancel_left, norm_div]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hden : (0 : ℝ) < n + 2 := by linarith
      have hnorm : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
        rw [show (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) by norm_num,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden]
      rw [hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      exact div_lt_self hε (by linarith)
    have hq :=
      ((hmeasε hz).sub (hmeasε (mem_ball_self hε))).mul_const (((ε : ℂ) / (n + 2))⁻¹)
    exact hq.congr (Eventually.of_forall (fun t => by simp only [q, Pi.sub_apply, div_eq_mul_inv]))
  · filter_upwards [hdiff] with t ht
    have hstep : Tendsto (fun n : ℕ => (ε : ℂ) / (n + 2)) atTop (𝓝 0) :=
      by
        have hraw :=
          (tendsto_const_div_atTop_nhds_zero_nat (ε : ℂ)).comp (tendsto_add_atTop_nat 2)
        exact hraw.congr' (Eventually.of_forall (fun n => by simp [Function.comp_apply]))
    have hstep_ne : ∀ n : ℕ, (ε : ℂ) / (n + 2) ≠ 0 := by
      intro n
      exact div_ne_zero (ofReal_ne_zero.mpr hε.ne') (by exact_mod_cast (by omega : n + 2 ≠ 0))
    have hstep' : Tendsto (fun n : ℕ => (ε : ℂ) / (n + 2)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hstep, Eventually.of_forall hstep_ne⟩
    have hlim := ht.hasDerivAt.tendsto_slope_zero.comp hstep'
    exact hlim.congr' (Eventually.of_forall (fun n => by
      simp only [q, Function.comp_apply, div_eq_mul_inv, smul_eq_mul]
      rw [mul_comm]))
theorem differentiableOn_integral_of_locally_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℂ → α → ℂ} {U : Set ℂ}
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (f z) μ)
    (hdiff : ∀ᵐ t ∂μ, ∀ z ∈ U, DifferentiableAt ℂ (fun w => f w t) z)
    (hbound : ∀ z₀ ∈ U, ∃ r > 0, closedBall z₀ r ⊆ U ∧
      ∃ g : α → ℝ, Integrable g μ ∧ ∀ᵐ t ∂μ, ∀ z ∈ closedBall z₀ r, ‖f z t‖ ≤ g t) :
    DifferentiableOn ℂ (fun z => ∫ t, f z t ∂μ) U := by
  intro z₁ hz₁
  obtain ⟨r, hr, hrU, g, hg, hfg⟩ := hbound z₁ hz₁
  have hmeas' : ∀ᶠ z in 𝓝 z₁, AEStronglyMeasurable (f z) μ := by
    filter_upwards [closedBall_mem_nhds z₁ hr] with z hz
    exact hmeas z (hrU hz)
  have hf_int : Integrable (f z₁) μ := by
    apply hg.mono' (hmeas z₁ hz₁)
    filter_upwards [hfg] with t ht
    exact ht z₁ (mem_closedBall_self hr.le)
  let F' : ℂ → α → ℂ := fun z t => deriv (fun w => f w t) z
  have hF'_meas : AEStronglyMeasurable (F' z₁) μ := by
    apply aestronglyMeasurable_deriv_param z₁ hmeas'
    filter_upwards [hdiff] with t ht
    exact ht z₁ hz₁
  have hderiv_bound : ∀ᵐ t ∂μ, ∀ z ∈ ball z₁ (r / 2), ‖F' z t‖ ≤ 2 * g t / r := by
    filter_upwards [hdiff, hfg] with t hdt hgt
    intro z hz
    have hzr : closedBall z (r / 2) ⊆ closedBall z₁ r := by
      intro w hw
      rw [mem_closedBall] at hw ⊢
      calc
        dist w z₁ ≤ dist w z + dist z z₁ := dist_triangle _ _ _
        _ ≤ r / 2 + r / 2 := add_le_add hw hz.le
        _ = r := by ring
    have hdiffOn : DifferentiableOn ℂ (fun w => f w t) U := by
      intro w hw
      exact (hdt w hw).differentiableWithinAt
    have hcauchy : ‖deriv (fun w => f w t) z‖ ≤ g t / (r / 2) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
        (hdiffOn.diffContOnCl_ball (hzr.trans hrU)) fun w hw =>
          hgt w (hzr (sphere_subset_closedBall hw))
    change ‖deriv (fun w => f w t) z‖ ≤ 2 * g t / r
    convert hcauchy using 1
    field_simp
  have hbound_int : Integrable (fun t => 2 * g t / r) μ := (hg.const_mul 2).div_const r
  have hhasDeriv : ∀ᵐ t ∂μ, ∀ z ∈ ball z₁ (r / 2), HasDerivAt (f · t) (F' z t) z := by
    filter_upwards [hdiff] with t ht
    intro z hz
    apply (ht z (hrU ?_)).hasDerivAt
    rw [mem_closedBall]
    exact hz.le.trans (half_le_self hr.le)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := F') (bound := fun t => 2 * g t / r) (s := ball z₁ (r / 2))
    (ball_mem_nhds z₁ (half_pos hr)) hmeas' hf_int hF'_meas hderiv_bound hbound_int
    hhasDeriv).2.differentiableAt.differentiableWithinAt
lemma abs_re_sub_le_of_mem_closedBall {z z₀ : ℂ} {r : ℝ} (hz : z ∈ closedBall z₀ r) :
    |z.re - z₀.re| ≤ r := by
  simpa using (Complex.abs_re_le_norm (z - z₀)).trans (mem_closedBall_iff_norm.mp hz)
end SIC
end
end

section
noncomputable section
open Complex Real MeasureTheory Set
namespace SIC
noncomputable def doubleSineComplexKernel (z tau : ℂ) (t : ℝ) : ℂ :=
  (Complex.sinh ((tau + 1 - 2 * z) * t) /
      (Complex.sinh (tau * t) * Complex.sinh t) -
    (tau + 1 - 2 * z) / (tau * t)) / t
set_option maxHeartbeats 800000 in
lemma continuousAt_doubleSineComplexKernel (z tau : ℂ) (t : ℝ)
    (htau : tau ≠ 0) (ht : t ≠ 0) (hsinh : Complex.sinh (tau * t) ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => doubleSineComplexKernel p.1 p.2 t) (z, tau) := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hsinh_t : Complex.sinh (t : ℂ) ≠ 0 := sinh_ofReal_ne_zero ht
  have hlin : Continuous (fun p : ℂ × ℂ => p.2 + 1 - 2 * p.1) :=
    (continuous_snd.add continuous_const).sub (continuous_const.mul continuous_fst)
  have harg : Continuous (fun p : ℂ × ℂ => (p.2 + 1 - 2 * p.1) * (t : ℂ)) :=
    hlin.mul continuous_const
  have htauarg : Continuous (fun p : ℂ × ℂ => p.2 * (t : ℂ)) :=
    continuous_snd.mul continuous_const
  have hnum : Continuous (fun p : ℂ × ℂ =>
      Complex.sinh ((p.2 + 1 - 2 * p.1) * (t : ℂ))) :=
    Complex.continuous_sinh.comp harg
  have hden : Continuous (fun p : ℂ × ℂ =>
      Complex.sinh (p.2 * (t : ℂ)) * Complex.sinh (t : ℂ)) :=
    (Complex.continuous_sinh.comp htauarg).mul continuous_const
  have hnumAt : ContinuousAt (fun p : ℂ × ℂ =>
      Complex.sinh ((p.2 + 1 - 2 * p.1) * (t : ℂ))) (z, tau) := hnum.continuousAt
  have hdenAt : ContinuousAt (fun p : ℂ × ℂ =>
      Complex.sinh (p.2 * (t : ℂ)) * Complex.sinh (t : ℂ)) (z, tau) := hden.continuousAt
  have hlinAt : ContinuousAt (fun p : ℂ × ℂ => p.2 + 1 - 2 * p.1) (z, tau) :=
    hlin.continuousAt
  have htauAt : ContinuousAt (fun p : ℂ × ℂ => p.2 * (t : ℂ)) (z, tau) :=
    htauarg.continuousAt
  exact ((hnumAt.div hdenAt (mul_ne_zero hsinh hsinh_t)).sub
    (hlinAt.div htauAt (mul_ne_zero htau htC))).div continuousAt_const htC
noncomputable def doubleSineComplexLogIntegral (z tau : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), doubleSineComplexKernel z tau t
noncomputable def doubleSineComplexIntegral (z tau : ℂ) : ℂ :=
  Complex.exp (-doubleSineComplexLogIntegral z tau / 2)
lemma doubleSineComplexIntegral_ne_zero (z tau : ℂ) :
    doubleSineComplexIntegral z tau ≠ 0 := by
  exact Complex.exp_ne_zero _
lemma doubleSineComplexKernel_ofReal (z tau t : ℝ) :
    doubleSineComplexKernel z tau t = (doubleSineKernel z tau 1 t : ℂ) := by
  simp only [doubleSineComplexKernel, doubleSineKernel, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_one, Complex.ofReal_sinh]
  ring_nf
lemma doubleSineComplexLogIntegral_ofReal (z tau : ℝ) :
    doubleSineComplexLogIntegral z tau = (doubleSineLogIntegral z tau 1 : ℂ) := by
  unfold doubleSineComplexLogIntegral doubleSineLogIntegral
  simp_rw [doubleSineComplexKernel_ofReal]
  exact integral_complex_ofReal
lemma doubleSineComplexIntegral_ofReal (z tau : ℝ) :
    doubleSineComplexIntegral z tau = (doubleSine' z tau : ℂ) := by
  rw [doubleSineComplexIntegral, doubleSineComplexLogIntegral_ofReal]
  simp only [doubleSine', doubleSine, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_ofNat]
lemma doubleSineComplexKernel_midpoint (tau : ℂ) (t : ℝ) :
    doubleSineComplexKernel ((1 + tau) / 2) tau t = 0 := by
  have h : tau + 1 - 2 * ((1 + tau) / 2) = 0 := by ring
  simp [doubleSineComplexKernel, h]
lemma doubleSineComplexIntegral_midpoint (tau : ℂ) :
    doubleSineComplexIntegral ((1 + tau) / 2) tau = 1 := by
  simp [doubleSineComplexIntegral, doubleSineComplexLogIntegral,
    doubleSineComplexKernel_midpoint]
lemma norm_doubleSineComplexKernel_le (z tau : ℂ) (htau : 0 < tau.re) (t : ℝ) (ht : 0 < t) :
    ‖doubleSineComplexKernel z tau t‖ ≤
      (Real.cosh ((tau + 1 - 2 * z).re * t) / (Real.sinh (tau.re * t) * Real.sinh t) +
        ‖tau + 1 - 2 * z‖ / (tau.re * t)) / t := by
  let w := tau + 1 - 2 * z
  have htaut : 0 < tau.re * t := mul_pos htau ht
  have hsinh_t : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hsinh_tau : 0 < Real.sinh (tau.re * t) := Real.sinh_pos_iff.mpr htaut
  have hsinh_tau_le : Real.sinh (tau.re * t) ≤ ‖Complex.sinh (tau * t)‖ :=
    sinh_re_mul_le_norm_sinh_mul_ofReal tau t
  have hsinh_t_norm : ‖Complex.sinh (t : ℂ)‖ = Real.sinh t := by
    rw [norm_sinh_ofReal, abs_of_pos hsinh_t]
  have hfirst :
      ‖Complex.sinh (w * t) /
          (Complex.sinh (tau * t) * Complex.sinh t)‖ ≤
        Real.cosh (w.re * t) / (Real.sinh (tau.re * t) * Real.sinh t) := by
    rw [Complex.norm_div, Complex.norm_mul, hsinh_t_norm]
    apply div_le_div₀ (Real.cosh_pos _).le
      (by simpa [Complex.mul_re] using norm_sinh_le_cosh_re (w * t))
      (mul_pos hsinh_tau hsinh_t)
    exact mul_le_mul_of_nonneg_right hsinh_tau_le hsinh_t.le
  have htau_norm : tau.re * t ≤ ‖tau * t‖ := by
    rw [Complex.norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right (Complex.re_le_norm tau) ht.le
  have hsecond : ‖w / (tau * t)‖ ≤ ‖w‖ / (tau.re * t) := by
    rw [Complex.norm_div]
    exact div_le_div₀ (norm_nonneg _) le_rfl htaut htau_norm
  change ‖((Complex.sinh (w * t) /
      (Complex.sinh (tau * t) * Complex.sinh t) - w / (tau * t)) / t : ℂ)‖ ≤ _
  rw [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  exact (norm_sub_le _ _).trans (add_le_add hfirst hsecond)
private lemma norm_kernel_numerator_le (w tau : ℂ) {T : ℝ} (hT : 1 ≤ T) (htau : ‖tau‖ ≤ T)
    (hw : ‖w‖ ≤ T) (t : ℝ) (ht : 0 < t) (htT : T * t ≤ 1) :
    ‖tau * t * Complex.sinh (w * t) - w * Complex.sinh (tau * t) * Complex.sinh t‖ ≤
      7 * T ^ 4 * t ^ 4 := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have ht0 : 0 ≤ t := ht.le
  have ht1 : t ≤ 1 := by nlinarith
  have hwt : ‖w * t‖ ≤ T * t := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right hw ht0
  have htaut : ‖tau * t‖ ≤ T * t := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right htau ht0
  have hs : ‖(t : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using ht1
  have hrw : ‖Complex.sinh (w * t) - w * t‖ ≤ (T * t) ^ 3 :=
    (norm_sinh_sub_self_le (hwt.trans htT)).trans (by gcongr)
  have hrtau : ‖Complex.sinh (tau * t) - tau * t‖ ≤ (T * t) ^ 3 :=
    (norm_sinh_sub_self_le (htaut.trans htT)).trans (by gcongr)
  have hrs : ‖Complex.sinh (t : ℂ) - t‖ ≤ t ^ 3 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using
      norm_sinh_sub_self_le hs
  let rw' := Complex.sinh (w * t) - w * t
  let rtau := Complex.sinh (tau * t) - tau * t
  let rs := Complex.sinh (t : ℂ) - t
  have h1 : ‖tau * t * rw'‖ ≤ T ^ 4 * t ^ 4 := by
    simp only [rw', Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc
      ‖tau‖ * t * ‖Complex.sinh (w * t) - w * t‖ ≤ T * t * (T * t) ^ 3 := by
        gcongr
      _ = T ^ 4 * t ^ 4 := by ring
  have h2 : ‖w * rtau * t‖ ≤ T ^ 4 * t ^ 4 := by
    simp only [rtau, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc
      ‖w‖ * ‖Complex.sinh (tau * t) - tau * t‖ * t ≤ T * (T * t) ^ 3 * t := by
        gcongr
      _ = T ^ 4 * t ^ 4 := by ring
  have h3 : ‖w * (tau * t) * rs‖ ≤ T ^ 4 * t ^ 4 := by
    simp only [rs, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc
      ‖w‖ * (‖tau‖ * t) * ‖Complex.sinh (t : ℂ) - t‖ ≤ T * (T * t) * t ^ 3 := by
        gcongr
      _ ≤ T ^ 4 * t ^ 4 := by
        have hsq : 1 ≤ T ^ 2 := by nlinarith [sq_nonneg (T - 1)]
        have hpow : T ^ 2 ≤ T ^ 4 := by
          nlinarith [mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hsq)]
        calc
          T * (T * t) * t ^ 3 = T ^ 2 * t ^ 4 := by ring
          _ ≤ T ^ 4 * t ^ 4 := by gcongr
  have h4 : ‖w * rtau * rs‖ ≤ T ^ 4 * t ^ 4 := by
    simp only [rtau, rs, Complex.norm_mul]
    calc
      ‖w‖ * ‖Complex.sinh (tau * t) - tau * t‖ *
          ‖Complex.sinh (t : ℂ) - t‖ ≤ T * (T * t) ^ 3 * t ^ 3 := by
        gcongr
      _ ≤ T ^ 4 * t ^ 4 := by
        have ht_sq : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (t - 1)]
        calc
          T * (T * t) ^ 3 * t ^ 3 = (T ^ 4 * t ^ 4) * t ^ 2 := by ring
          _ ≤ (T ^ 4 * t ^ 4) * 1 := by gcongr
          _ = T ^ 4 * t ^ 4 := mul_one _
  have hid :
      tau * t * Complex.sinh (w * t) - w * Complex.sinh (tau * t) * Complex.sinh t =
        tau * t * rw' - w * rtau * t - w * (tau * t) * rs - w * rtau * rs := by
    simp only [rw', rtau, rs]
    ring
  rw [hid]
  calc
    ‖tau * t * rw' - w * rtau * t - w * (tau * t) * rs - w * rtau * rs‖ ≤
        ‖tau * t * rw'‖ + ‖w * rtau * t‖ + ‖w * (tau * t) * rs‖ +
          ‖w * rtau * rs‖ := by
      grw [norm_sub_le, norm_sub_le, norm_sub_le]
    _ ≤ 4 * (T ^ 4 * t ^ 4) := by linarith
    _ ≤ 7 * T ^ 4 * t ^ 4 := by
      have hnon : 0 ≤ T ^ 4 * t ^ 4 := by positivity
      nlinarith
lemma norm_doubleSineComplexKernel_le_of_mul_le_one (z tau : ℂ) {a T : ℝ} (ha : 0 < a)
    (htau : a ≤ tau.re) (hT : 1 ≤ T) (htauT : ‖tau‖ ≤ T) (hw : ‖tau + 1 - 2 * z‖ ≤ T)
    (t : ℝ) (ht : 0 < t) (htT : T * t ≤ 1) :
    ‖doubleSineComplexKernel z tau t‖ ≤ 8 * T ^ 4 / a ^ 2 := by
  let w := tau + 1 - 2 * z
  have htauRe : 0 < tau.re := ha.trans_le htau
  have htau0 : tau ≠ 0 := fun h => by simpa [h] using htauRe.ne'
  have hat : 0 < a * t := mul_pos ha ht
  have htaut : 0 < tau.re * t := mul_pos htauRe ht
  have hsinh_at : 0 < Real.sinh (a * t) := Real.sinh_pos_iff.mpr hat
  have hsinh_t : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hsinh_tau_lower : Real.sinh (a * t) ≤ ‖Complex.sinh (tau * t)‖ :=
    sinh_mul_le_norm_sinh_mul_ofReal tau htau ht.le
  have hsinh_tau0 : Complex.sinh (tau * t) ≠ 0 := sinh_mul_ofReal_ne_zero_of_re_pos tau htauRe ht
  have hsinh_t0 : Complex.sinh (t : ℂ) ≠ 0 := sinh_ofReal_ne_zero ht.ne'
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hid :
      doubleSineComplexKernel z tau t =
        (tau * t * Complex.sinh (w * t) -
          w * Complex.sinh (tau * t) * Complex.sinh t) /
          (tau * t ^ 2 * Complex.sinh (tau * t) * Complex.sinh t) := by
    simp only [doubleSineComplexKernel, w]
    field_simp [htau0, htC, hsinh_tau0, hsinh_t0]
  have hden : a ^ 2 * t ^ 4 ≤
      ‖tau * t ^ 2 * Complex.sinh (tau * t) * Complex.sinh t‖ := by
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_mul, Complex.norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_sinh_ofReal, abs_of_pos hsinh_t]
    have ht_sinh : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht.le
    have hat_sinh : a * t ≤ Real.sinh (a * t) := Real.self_le_sinh_iff.mpr hat.le
    have htau_norm : a ≤ ‖tau‖ := htau.trans (Complex.re_le_norm tau)
    calc
      a ^ 2 * t ^ 4 = a * t ^ 2 * (a * t) * t := by ring
      _ ≤ ‖tau‖ * t ^ 2 * Real.sinh (a * t) * Real.sinh t := by gcongr
      _ ≤ ‖tau‖ * t ^ 2 * ‖Complex.sinh (tau * t)‖ * Real.sinh t := by gcongr
  have hden_pos : 0 < a ^ 2 * t ^ 4 := by positivity
  rw [hid, Complex.norm_div]
  calc
    ‖tau * t * Complex.sinh (w * t) -
        w * Complex.sinh (tau * t) * Complex.sinh t‖ /
        ‖tau * t ^ 2 * Complex.sinh (tau * t) * Complex.sinh t‖ ≤
      (7 * T ^ 4 * t ^ 4) / (a ^ 2 * t ^ 4) := by
        apply div_le_div₀ (by positivity)
          (norm_kernel_numerator_le w tau hT htauT hw t ht htT) hden_pos hden
    _ ≤ 8 * T ^ 4 / a ^ 2 := by
      field_simp
      nlinarith [mul_nonneg (by positivity : 0 ≤ T ^ 4) (by positivity : 0 ≤ a ^ 2)]
set_option maxHeartbeats 800000 in
lemma integrableOn_doubleSineKernelTailBound {a c W t₀ : ℝ} (ha : 0 < a) (hc : |c| < a + 1)
    (ht₀ : 0 < t₀) :
    IntegrableOn (fun t : ℝ =>
      (Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t) + W / (a * t)) / t) (Ioi t₀) := by
  let t₁ := max t₀ (max 1 (1 / a))
  let d := a + 1 - |c|
  have hd : 0 < d := by simp only [d]; linarith
  have ht₀t₁ : t₀ ≤ t₁ := le_max_left _ _
  have ht₁ : 0 < t₁ := ht₀.trans_le ht₀t₁
  have hat : Continuous (fun t : ℝ => a * t) := continuous_const.mul continuous_id
  have hnum : Continuous (fun t : ℝ => Real.cosh (c * t)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  have hden : Continuous (fun t : ℝ => Real.sinh (a * t) * Real.sinh t) :=
    (Real.continuous_sinh.comp hat).mul Real.continuous_sinh
  have hfrac : ContinuousOn (fun t : ℝ =>
      Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t)) (Ioi 0) :=
    hnum.continuousOn.div hden.continuousOn (fun t ht =>
      mul_ne_zero (ne_of_gt (Real.sinh_pos_iff.mpr (mul_pos ha ht)))
        (ne_of_gt (Real.sinh_pos_iff.mpr ht)))
  have hlin : ContinuousOn (fun t : ℝ => W / (a * t)) (Ioi 0) :=
    continuousOn_const.div hat.continuousOn (fun t ht => mul_ne_zero ha.ne' ht.ne')
  have hcont : ContinuousOn (fun t : ℝ =>
      (Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t) + W / (a * t)) / t)
      (Ioi 0) :=
    (hfrac.add hlin).div continuousOn_id (fun t ht => ht.ne')
  have hbounded : IntegrableOn (fun t : ℝ =>
      (Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t) + W / (a * t)) / t)
      (Ioc t₀ t₁) := by
    apply IntegrableOn.mono_set
      ((hcont.mono fun t (ht : t ∈ Icc t₀ t₁) => ht₀.trans_le ht.1).integrableOn_Icc)
    exact Ioc_subset_Icc_self
  have hfirst : IntegrableOn (fun t : ℝ =>
      Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t) / t) (Ioi t₁) := by
    have hdom : IntegrableOn (fun t : ℝ => 16 * Real.exp (-d * t)) (Ioi t₁) :=
      (exp_neg_integrableOn_Ioi t₁ hd).const_mul 16
    apply hdom.mono'
    · have hfirstCont : ContinuousOn (fun t : ℝ =>
          Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t) / t) (Ioi t₁) :=
        (hfrac.div continuousOn_id (fun t ht => ht.ne')).mono
          (fun _ ht => ht₁.trans ht)
      exact hfirstCont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [mem_Ioi] at ht
      have ht_one : 1 ≤ t := (show 1 ≤ t₁ by simp [t₁]).trans ht.le
      have ht_inv : 1 / a ≤ t := (show 1 / a ≤ t₁ by simp [t₁]).trans ht.le
      have hat : 1 ≤ a * t := by
        calc
          1 = a * (1 / a) := by field_simp
          _ ≤ a * t := mul_le_mul_of_nonneg_left ht_inv ha.le
      have hpos : 0 ≤ Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t) / t ≤
            Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t) / 1 :=
          div_le_div_of_nonneg_left hpos zero_lt_one ht_one
        _ ≤ 16 * Real.exp ((|c| - a - 1) * t) := by
          rw [div_one]
          exact cosh_div_sinh_mul_sinh_le_exp ht_one hat
        _ = 16 * Real.exp (-d * t) := by
          congr 2
          simp only [d]
          ring
  have hsecond : IntegrableOn (fun t : ℝ => W / (a * t) / t) (Ioi t₁) := by
    have hpow := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht₁
    apply (hpow.const_mul (W / a)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [mem_Ioi] at ht
    rw [rpow_neg (le_of_lt (ht₁.trans ht)), rpow_two]
    field_simp [ha.ne', (ht₁.trans ht).ne']
  have htail : IntegrableOn (fun t : ℝ =>
      (Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t) + W / (a * t)) / t)
      (Ioi t₁) := by
    apply (hfirst.add hsecond).congr
    filter_upwards with t
    simp only [Pi.add_apply]
    ring
  rw [← Ioc_union_Ioi_eq_Ioi ht₀t₁]
  exact hbounded.union htail
lemma doubleSineComplexKernel_dominated {a c T : ℝ} (ha : 0 < a) (hc0 : 0 ≤ c)
    (hc : c < a + 1) (hT : 1 ≤ T) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ z tau : ℂ, a ≤ tau.re → ‖tau‖ ≤ T →
      ‖tau + 1 - 2 * z‖ ≤ T → |(tau + 1 - 2 * z).re| ≤ c → ∀ t ∈ Ioi (0 : ℝ),
        ‖doubleSineComplexKernel z tau t‖ ≤ g t := by
  let u := 1 / T
  let g := fun t : ℝ => if t ≤ u then 8 * T ^ 4 / a ^ 2 else
    (Real.cosh (c * t) / (Real.sinh (a * t) * Real.sinh t) + T / (a * t)) / t
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hu : 0 < u := one_div_pos.mpr hT0
  have hcabs : |c| < a + 1 := by simpa [abs_of_nonneg hc0] using hc
  have htail := integrableOn_doubleSineKernelTailBound ha hcabs hu (W := T)
  have hsmall : IntegrableOn (fun _ : ℝ => 8 * T ^ 4 / a ^ 2) (Ioc 0 u) :=
    integrableOn_const (ne_of_lt measure_Ioc_lt_top)
  have hgsmall : IntegrableOn g (Ioc 0 u) := by
    apply hsmall.congr_fun _ measurableSet_Ioc
    intro t ht
    simp [g, ht.2]
  have hgtail : IntegrableOn g (Ioi u) := by
    apply htail.congr_fun _ measurableSet_Ioi
    intro t ht
    simp only [mem_Ioi] at ht
    simp [g, not_le.mpr ht]
  refine ⟨g, ?_, ?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi hu.le]
    exact hgsmall.union hgtail
  · intro z tau hatau htauT hw hrew t ht
    simp only [mem_Ioi] at ht
    have htaure : 0 < tau.re := ha.trans_le hatau
    by_cases htu : t ≤ u
    · simp only [g, ite_eq_left htu]
      apply norm_doubleSineComplexKernel_le_of_mul_le_one z tau ha hatau hT htauT hw t ht
      change t ≤ 1 / T at htu
      simpa [mul_comm] using (le_div_iff₀ hT0).mp htu
    · simp only [g, ite_eq_right htu]
      have hexact := norm_doubleSineComplexKernel_le z tau htaure t ht
      have hsinh_at : 0 < Real.sinh (a * t) := Real.sinh_pos_iff.mpr (mul_pos ha ht)
      have hsinh_t : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
      have hatt : a * t ≤ tau.re * t := mul_le_mul_of_nonneg_right hatau ht.le
      apply hexact.trans
      apply div_le_div_of_nonneg_right _ ht.le
      apply add_le_add
      · refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
        · apply Real.cosh_le_cosh.mpr
          rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_pos ht]
          exact mul_le_mul_of_nonneg_right hrew ht.le
        · exact mul_le_mul_of_nonneg_right (Real.sinh_le_sinh.mpr hatt) hsinh_t.le
      · exact div_le_div₀ (by linarith) hw (mul_pos ha ht) hatt
set_option maxHeartbeats 800000 in
lemma continuousOn_doubleSineComplexKernel (z tau : ℂ) (htau : 0 < tau.re) :
    ContinuousOn (doubleSineComplexKernel z tau) (Ioi 0) := by
  have harg : Continuous (fun t : ℝ => (tau + 1 - 2 * z) * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have htauarg : Continuous (fun t : ℝ => tau * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hnum : Continuous (fun t : ℝ => Complex.sinh ((tau + 1 - 2 * z) * t)) :=
    Complex.continuous_sinh.comp harg
  have hden : Continuous (fun t : ℝ => Complex.sinh (tau * t) * Complex.sinh t) :=
    (Complex.continuous_sinh.comp htauarg).mul
      (Complex.continuous_sinh.comp Complex.continuous_ofReal)
  have hfrac : ContinuousOn (fun t : ℝ =>
      Complex.sinh ((tau + 1 - 2 * z) * t) /
        (Complex.sinh (tau * t) * Complex.sinh t)) (Ioi 0) :=
    hnum.continuousOn.div hden.continuousOn (fun t ht =>
      mul_ne_zero (sinh_mul_ofReal_ne_zero_of_re_pos tau htau ht)
        (sinh_ofReal_ne_zero ht.ne'))
  have hlin : ContinuousOn (fun t : ℝ => (tau + 1 - 2 * z) / (tau * t)) (Ioi 0) :=
    continuousOn_const.div htauarg.continuousOn (fun t ht =>
      mul_ne_zero (fun h => by simpa [h] using htau.ne') (by exact_mod_cast ht.ne'))
  exact (hfrac.sub hlin).div Complex.continuous_ofReal.continuousOn
    (fun t ht => by exact_mod_cast ht.ne')
theorem doubleSineComplexKernel_integrableOn (z tau : ℂ) (htau : 0 < tau.re) (hz : 0 < z.re)
    (hzUpper : z.re < tau.re + 1) :
    IntegrableOn (doubleSineComplexKernel z tau) (Ioi 0) := by
  let w := tau + 1 - 2 * z
  let T := max ‖tau‖ (max ‖w‖ 1)
  let c := |w.re|
  have hc0 : 0 ≤ c := abs_nonneg _
  have hc : c < tau.re + 1 := by
    have hwre : w.re = tau.re + 1 - 2 * z.re := by
      simp [w, Complex.mul_re]
    simp only [c, hwre]
    rw [abs_lt]
    constructor <;> linarith
  have hT : 1 ≤ T := le_max_of_le_right (le_max_right _ _)
  have htauT : ‖tau‖ ≤ T := le_max_left _ _
  have hwT : ‖w‖ ≤ T := le_max_of_le_right (le_max_left _ _)
  obtain ⟨g, hg, hbound⟩ :=
    doubleSineComplexKernel_dominated htau hc0 hc hT
  apply hg.mono'
  · exact (continuousOn_doubleSineComplexKernel z tau htau).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hbound z tau le_rfl htauT (by simpa [w] using hwT) (by simp [c, w]) t ht
theorem differentiableOn_doubleSineComplexLogIntegral (tau : ℂ) (htau : 0 < tau.re) :
    DifferentiableOn ℂ (fun z => doubleSineComplexLogIntegral z tau)
      {z : ℂ | 0 < z.re ∧ z.re < tau.re + 1} := by
  let U := {z : ℂ | 0 < z.re ∧ z.re < tau.re + 1}
  unfold doubleSineComplexLogIntegral
  apply differentiableOn_integral_of_locally_bounded
  · intro z hz
    exact (doubleSineComplexKernel_integrableOn z tau htau hz.1 hz.2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    unfold doubleSineComplexKernel
    fun_prop
  · intro z₀ hz₀
    let A := tau.re + 1
    let r := min z₀.re (A - z₀.re) / 4
    have hz₀A : z₀.re < A := hz₀.2
    have hr : 0 < r := div_pos (lt_min hz₀.1 (sub_pos.mpr hz₀A)) (by norm_num)
    have hrz : r ≤ z₀.re / 4 := by
      exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hrA : r ≤ (A - z₀.re) / 4 := by
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have hball : Metric.closedBall z₀ r ⊆ U := by
      intro z hz
      have hre := abs_re_sub_le_of_mem_closedBall hz
      rw [abs_le] at hre
      change 0 < z.re ∧ z.re < A
      constructor <;> linarith
    let c := max (A - 2 * (z₀.re - r)) (2 * (z₀.re + r) - A)
    let T := max ‖tau‖ (max (‖tau + 1 - 2 * z₀‖ + 2 * r) 1)
    have hc0 : 0 ≤ c := by
      have hleft : A - 2 * (z₀.re - r) ≤ c := le_max_left _ _
      have hright : 2 * (z₀.re + r) - A ≤ c := le_max_right _ _
      linarith
    have hc : c < tau.re + 1 := by
      change c < A
      rw [max_lt_iff]
      constructor <;> linarith
    have hT : 1 ≤ T := le_max_of_le_right (le_max_right _ _)
    have htauT : ‖tau‖ ≤ T := le_max_left _ _
    obtain ⟨g, hg, hdom⟩ :=
      doubleSineComplexKernel_dominated htau hc0 hc hT
    refine ⟨r, hr, hball, g, hg, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    have hre := abs_re_sub_le_of_mem_closedBall hz
    have hdist : ‖z - z₀‖ ≤ r := mem_closedBall_iff_norm.mp hz
    have hw : ‖tau + 1 - 2 * z‖ ≤ T := by
      have hid : tau + 1 - 2 * z = (tau + 1 - 2 * z₀) - 2 * (z - z₀) := by ring
      calc
        ‖tau + 1 - 2 * z‖ ≤ ‖tau + 1 - 2 * z₀‖ + ‖2 * (z - z₀)‖ := by
          rw [hid]
          exact norm_sub_le _ _
        _ ≤ ‖tau + 1 - 2 * z₀‖ + 2 * r := by
          rw [Complex.norm_mul, Complex.norm_ofNat]
          gcongr
        _ ≤ T := le_max_of_le_right (le_max_left _ _)
    have hrew : |(tau + 1 - 2 * z).re| ≤ c := by
      rw [abs_le]
      rw [abs_le] at hre
      have hleft : A - 2 * (z₀.re - r) ≤ c := le_max_left _ _
      have hright : 2 * (z₀.re + r) - A ≤ c := le_max_right _ _
      have hwre : (tau + 1 - 2 * z).re = A - 2 * z.re := by
        simp [A, Complex.mul_re]
      rw [hwre]
      constructor <;> linarith
    exact hdom z tau le_rfl htauT hw hrew t ht
theorem differentiableOn_doubleSineComplexIntegral (tau : ℂ) (htau : 0 < tau.re) :
    DifferentiableOn ℂ (fun z => doubleSineComplexIntegral z tau)
      {z : ℂ | 0 < z.re ∧ z.re < tau.re + 1} := by
  unfold doubleSineComplexIntegral
  exact ((differentiableOn_doubleSineComplexLogIntegral tau htau).neg.div_const 2).cexp
theorem continuousAt_doubleSineComplexLogIntegral {z tau : ℂ} (htau : 0 < tau.re)
    (hz : 0 < z.re) (hzUpper : z.re < tau.re + 1) :
    ContinuousAt (fun p : ℂ × ℂ => doubleSineComplexLogIntegral p.1 p.2) (z, tau) := by
  have hwre : (tau + 1 - 2 * z).re = tau.re + 1 - 2 * z.re := by simp [Complex.mul_re]
  set m := |(tau + 1 - 2 * z).re| with hm
  have hm0 : 0 ≤ m := abs_nonneg _
  have hmlt : m < tau.re + 1 := by
    rw [hm, hwre, abs_lt]
    constructor <;> linarith
  set δ := min ((tau.re + 1 - m) / 4) (tau.re / 2) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ4 : δ ≤ (tau.re + 1 - m) / 4 := min_le_left _ _
  have hδhalf : δ ≤ tau.re / 2 := min_le_right _ _
  set a := tau.re - δ with ha'
  have ha : 0 < a := by simp only [ha']; linarith
  have halt : a < tau.re := by simp only [ha']; linarith
  set c := m + δ with hc'
  have hc0 : 0 ≤ c := by simp only [hc']; linarith
  have hca : c < a + 1 := by simp only [hc', ha']; linarith
  have hmc : m < c := by simp only [hc']; linarith
  set T := max 1 (max (‖tau‖ + 1) (‖tau + 1 - 2 * z‖ + 1)) with hT'
  have hT : 1 ≤ T := le_max_left _ _
  have hTtau : ‖tau‖ < T := by
    have : ‖tau‖ + 1 ≤ T := le_max_of_le_right (le_max_left _ _)
    linarith
  have hTw : ‖tau + 1 - 2 * z‖ < T := by
    have : ‖tau + 1 - 2 * z‖ + 1 ≤ T := le_max_of_le_right (le_max_right _ _)
    linarith
  obtain ⟨g, hg, hdom⟩ := doubleSineComplexKernel_dominated ha hc0 hca hT
  have hnbhd : ∀ᶠ p : ℂ × ℂ in nhds (z, tau),
      a ≤ p.2.re ∧ ‖p.2‖ ≤ T ∧ ‖p.2 + 1 - 2 * p.1‖ ≤ T ∧ |(p.2 + 1 - 2 * p.1).re| ≤ c := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => p.2.re) (z, tau) := by fun_prop
    have h2 : ContinuousAt (fun p : ℂ × ℂ => ‖p.2‖) (z, tau) := by fun_prop
    have h3 : ContinuousAt (fun p : ℂ × ℂ => ‖p.2 + 1 - 2 * p.1‖) (z, tau) := by fun_prop
    have h4 : ContinuousAt (fun p : ℂ × ℂ => |(p.2 + 1 - 2 * p.1).re|) (z, tau) := by fun_prop
    filter_upwards [h1.eventually_const_le halt, h2.eventually_le_const hTtau,
      h3.eventually_le_const hTw, h4.eventually_le_const hmc] with p hp1 hp2 hp3 hp4
    exact ⟨hp1, hp2, hp3, hp4⟩
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := nhds (z, tau))
    (F := fun p : ℂ × ℂ => fun t : ℝ => doubleSineComplexKernel p.1 p.2 t)
    (f := fun t : ℝ => doubleSineComplexKernel z tau t) g ?_ ?_ hg ?_
  · simp only [doubleSineComplexLogIntegral]
    exact hlim
  · filter_upwards [hnbhd] with p hp
    exact (continuousOn_doubleSineComplexKernel p.1 p.2 (ha.trans_le hp.1)).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [hnbhd] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hdom p.1 p.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 t ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [mem_Ioi] at ht
    exact (continuousAt_doubleSineComplexKernel z tau t (fun h => by simpa [h] using htau.ne')
      ht.ne' (sinh_mul_ofReal_ne_zero_of_re_pos tau htau ht)).tendsto
theorem continuousAt_doubleSineComplexIntegral {z tau : ℂ} (htau : 0 < tau.re)
    (hz : 0 < z.re) (hzUpper : z.re < tau.re + 1) :
    ContinuousAt (fun p : ℂ × ℂ => doubleSineComplexIntegral p.1 p.2) (z, tau) := by
  unfold doubleSineComplexIntegral
  exact Complex.continuous_exp.continuousAt.comp
    (((continuousAt_doubleSineComplexLogIntegral htau hz hzUpper).neg).div_const 2)
end SIC
end
end
