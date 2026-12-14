import Mathlib

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal Convolution

noncomputable section
namespace TF086b

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev μ : Measure (X × X) := (volume : Measure X).prod volume
def near (f g : X → ℝ) (z : X × X) : ℝ :=
  if ‖z.1-z.2‖ < 1 then
    ((f z.1 - f z.2)*(g z.1 - g z.2))/‖z.1-z.2‖^3 else 0
def far (f g : X → ℝ) (z : X × X) : ℝ :=
  if 1 ≤ ‖z.1-z.2‖ then f z.1*g z.2/‖z.1-z.2‖^3 else 0
def radial (f : X → ℝ) : Prop := ∃ g : ℝ → ℝ, ∀ᵐ x ∂volume, f x = g ‖x‖
def Espace (f : X → ℝ) : Prop :=
  MemLp f 2 volume ∧ Integrable (near f f) μ ∧
    Integrable (fun x => (f x)^2 * (1 + Real.log (2 + ‖x‖))) volume

def rk (R r : ℝ) : ℝ :=
  (Icc 1 R).indicator (fun t : ℝ => (t ^ 3)⁻¹) r +
  (Ioi R).indicator (fun t : ℝ => R * (t ^ 4)⁻¹) r

theorem rk_nonneg {R r : ℝ} (hR : 1 ≤ R) (hr : 0 ≤ r) : 0 ≤ rk R r := by
  have h : 0 < R := by linarith
  unfold rk
  apply add_nonneg <;> simp only [indicator] <;> split <;> positivity

theorem rk_math {R : ℝ} (hR : 1 ≤ R) :
    Integrable (fun x : X => rk R ‖x‖) volume ∧
    (∫ x : X, rk R ‖x‖) = 3 * volume.real (ball (0 : X) 1) * (Real.log R + 1) := by
  have hp : 0 < R := by linarith
  let a := (Icc 1 R).indicator (fun t : ℝ => t⁻¹)
  let b := (Ioi R).indicator (fun t : ℝ => R * t ^ (-2 : ℝ))
  have ha : Integrable a volume := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_id.inv₀ fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
  have hb : Integrable b volume := by
    apply (integrable_indicator_iff measurableSet_Ioi).2
    exact ((integrableOn_Ioi_rpow_iff hp).2 (by norm_num : (-2 : ℝ) < -1)).const_mul _
  have he : (fun r : ℝ => r ^ (Module.finrank ℝ X - 1) • rk R r) = a + b := by
    funext r
    simp only [X, finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, rk,
      Pi.add_apply, a, b, mul_add, indicator]
    congr 1
    · split
      · next hr =>
          have h : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
          field_simp
      · simp
    · split
      · next hr =>
          have h := hp.trans (show R < r from hr)
          rw [Real.rpow_neg h.le, Real.rpow_two]
          field_simp
      · simp
  have ea : (∫ r, a r) = Real.log R := by
    unfold a
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hR, integral_inv_of_pos zero_lt_one hp, div_one]
  have eb : (∫ r, b r) = 1 := by
    unfold b
    rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_Ioi_rpow_of_lt
      (by norm_num : (-2 : ℝ) < -1) hp]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  have sub : support (a + b) ⊆ Ioi (0 : ℝ) := by
    intro r hr
    change 0 < r
    by_contra! hn
    have h1 : r < 1 := by linarith
    have h2 : r ≤ R := by linarith
    simp [mem_support, a, b, h1.not_ge, h2.not_gt] at hr
  constructor
  · rw [integrable_fun_norm_addHaar volume (f := rk R), he]
    exact (ha.add hb).integrableOn
  · rw [integral_fun_norm_addHaar volume (rk R), he, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun r hr => notMem_support.mp (mt (@sub r) hr)), integral_add' ha hb, ea, eb]
    simp [X, smul_eq_mul, mul_assoc]

def rwgt (x : X) := 2 + ‖x‖
def Rrow (x y : X) := rk ((rwgt x)^2) ‖x - y‖
def Rmain (h : X → ℝ) (z : X × X) := h z.1 ^ 2 * Rrow z.1 z.2

theorem rwgt_ge (x : X) : 1 ≤ rwgt x := by
  unfold rwgt
  linarith [norm_nonneg x]

theorem rkZ (x : X) : 1 ≤ rwgt x ^ 2 := one_le_pow₀ (rwgt_ge x)

theorem rrow_meas : Measurable (fun z : X × X => Rrow z.1 z.2) := by
  simp only [Rrow, rwgt, rk, indicator, mem_Icc, mem_Ioi]
  apply Measurable.add
  · exact Measurable.ite (by measurability) (by fun_prop) measurable_const
  · exact Measurable.ite (by measurability) (by fun_prop) measurable_const

set_option maxHeartbeats 900000 in
theorem rmain_int {h : X → ℝ} (hh : Espace h) : Integrable (Rmain h) μ := by
  have hm : AEStronglyMeasurable (Rmain h) μ :=
    (hh.1.aestronglyMeasurable.comp_fst.pow 2).mul rrow_meas.aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro x
    change Integrable (fun y : X => h x ^ 2 * rk (rwgt x ^ 2) ‖x - y‖) volume
    exact ((rk_math (rkZ x)).1.comp_sub_left x).const_mul (h x ^ 2)
  · have he : (fun x : X => ∫ y : X, ‖Rmain h (x,y)‖) =
        fun x => 3 * volume.real (ball (0 : X) 1) *
         (2 * (h x ^ 2 * (1 + Real.log (2 + ‖x‖))) - h x ^ 2) := by
      funext x
      have hn : ∀ y : X, 0 ≤ Rmain h (x,y) :=
        fun y => mul_nonneg (sq_nonneg (h x)) (rk_nonneg (rkZ x) (norm_nonneg (x-y)))
      simp_rw [Real.norm_eq_abs, fun y => abs_of_nonneg (hn y)]
      change (∫ y : X, h x ^ 2 * rk (rwgt x ^ 2) ‖x - y‖) = _
      rw [integral_const_mul, integral_sub_left_eq_self (fun z : X => rk (rwgt x ^ 2) ‖z‖)
        volume x, (rk_math (rkZ x)).2, Real.log_pow]
      norm_num [rwgt]
      ring
    rw [he]
    exact (((hh.2.2.const_mul 2).sub hh.1.integrable_sq).const_mul _)

def rw_inv (x : X) : ℝ := (rwgt x ^ 4)⁻¹

theorem rw_inv_int : Integrable rw_inv volume := by
  have h : Integrable ((closedBall (0 : X) 1).indicator (fun _ : X => (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine (h.add (rk_math le_rfl).1).mono' (by unfold rw_inv rwgt; fun_prop) ?_
  filter_upwards with x
  have hg := rwgt_ge x
  have hp : 0 < rwgt x := by linarith
  have hx : ‖x‖ ≤ rwgt x := by unfold rwgt; linarith
  rw [Pi.add_apply, Real.norm_eq_abs, rw_inv, abs_of_nonneg (by positivity)]
  by_cases hr : ‖x‖ ≤ 1
  · rw [indicator_of_mem (show x ∈ closedBall (0 : X) 1 by simpa using hr)]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hg)).trans
      (le_add_of_nonneg_right (rk_nonneg le_rfl (norm_nonneg x)))
  · have ht : 1 < ‖x‖ := lt_of_not_ge hr
    have hx0 : 0 < ‖x‖ := by linarith
    simp [rk, indicator, hr, ht, ht.ne']
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (norm_nonneg x) hx 4) |>.trans_eq (one_div _) |> (one_div _).symm.trans_le

theorem mul_le_add_sq (a b : ℝ) : a * b ≤ a^2 + b^2 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg a, sq_nonneg b]

theorem far_trick {A r : ℝ} (hA : 1 ≤ A) (hr : A ^ 2 < r) (a b : ℝ) :
    |a * b| / r^3 ≤ a^2 * rk (A^2) r + b^2 * (A^4)⁻¹ := by
  have hp : 0 < A := by linarith
  have hq : A ≤ r := by nlinarith
  have hrp := hp.trans_le hq
  rw [abs_mul, show rk (A^2) r = A^2 * (r^4)⁻¹ by simp [rk, indicator, hr, hr.not_ge]]
  calc
    _ = (A * |a| / r ^ 2) * (|b| / (A * r)) := by field_simp
    _ ≤ (A * |a| / r ^ 2)^2 + (|b| / (A * r))^2 := by
      exact mul_le_add_sq _ _
    _ ≤ _ := by
      rw [div_pow, div_pow, mul_pow, sq_abs, sq_abs, ← pow_mul, mul_pow]
      norm_num
      rw [show A ^ 2 * a ^ 2 / r ^ 4 = a ^ 2 * (A ^ 2 * (r ^ 4)⁻¹) by ring]
      apply add_le_add le_rfl
      rw [← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      rw [show A ^ 4 = A ^ 2 * A ^ 2 by ring]
      gcongr

def major (h : X → ℝ) (z : X × X) := Rmain h z + h z.1 ^ 2 * rw_inv z.2

theorem major_nn (h : X → ℝ) (z : X × X) : 0 ≤ major h z := by
  exact add_nonneg (mul_nonneg (sq_nonneg (h z.1))
    (rk_nonneg (rkZ z.1) (norm_nonneg (z.1-z.2))))
      (mul_nonneg (sq_nonneg _) (by unfold rw_inv; positivity))

theorem major_int {h : X → ℝ} (hh : Espace h) : Integrable (major h) μ :=
  (rmain_int hh).add (hh.1.integrable_sq.mul_prod rw_inv_int)

theorem far_bound (h k : X → ℝ) (z : X × X) :
    ‖far h k z‖ ≤ major h z + major k z.swap := by
  have h0 := major_nn h z
  have k0 := major_nn k z.swap
  unfold far
  split
  · next hr =>
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      have hx := rk_nonneg (rkZ z.1) (norm_nonneg (z.1-z.2))
      have hy := rk_nonneg (rkZ z.2) (norm_nonneg (z.1-z.2))
      simp only [major, Rmain, Rrow, Prod.fst_swap, Prod.snd_swap, rw_inv,
        norm_sub_rev z.2 z.1]
      by_cases ha : rwgt z.1 ^ 2 < ‖z.1 - z.2‖
      · apply (far_trick (rwgt_ge z.1) ha (h z.1) (k z.2)).trans
        have p := mul_nonneg (sq_nonneg (k z.2)) hy
        have u : 0 ≤ (h z.1)^2 * (rwgt z.2 ^ 4)⁻¹ := by positivity
        linarith only [p, u]
      by_cases hb : rwgt z.2 ^ 2 < ‖z.1 - z.2‖
      · rw [mul_comm (h z.1)]
        apply (far_trick (rwgt_ge z.2) hb (k z.2) (h z.1)).trans
        have p := mul_nonneg (sq_nonneg (h z.1)) hx
        have u : 0 ≤ (k z.2)^2 * (rwgt z.1 ^ 4)⁻¹ := by positivity
        linarith only [p, u]
      have he : ∀ R : ℝ, ¬ R < ‖z.1-z.2‖ → rk R ‖z.1-z.2‖ = (‖z.1-z.2‖ ^ 3)⁻¹ :=
        fun R hR => by simp [rk, indicator, hr, le_of_not_gt hR, hR]
      rw [he _ ha, he _ hb, abs_mul, div_eq_mul_inv]
      have hle : |h z.1| * |k z.2| ≤ (h z.1)^2 + (k z.2)^2 := by
        simpa only [sq_abs] using mul_le_add_sq |h z.1| |k z.2|
      apply (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (‖z.1-z.2‖ ^ 3)⁻¹)).trans
      rw [add_mul]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  · simpa only [norm_zero] using add_nonneg h0 k0

theorem far_meas {h k : X → ℝ} (hh : AEStronglyMeasurable h volume)
    (hk : AEStronglyMeasurable k volume) : AEStronglyMeasurable (far h k) μ := by
  have hd : Measurable (fun z : X × X => (‖z.1-z.2‖ ^ 3)⁻¹) := by fun_prop
  unfold far
  simp only [div_eq_mul_inv]
  exact ((hh.comp_fst.mul hk.comp_snd).mul hd.aestronglyMeasurable).indicator
    (s := {z : X × X | 1 ≤ ‖z.1 - z.2‖}) (by measurability)

theorem far_int {h k : X → ℝ} (hh : Espace h) (hk : Espace k) : Integrable (far h k) μ := by
  exact ((major_int hh).add (integrable_swap_iff.mpr (major_int hk))).mono'
    (far_meas hh.1.aestronglyMeasurable hk.1.aestronglyMeasurable)
    (.of_forall (far_bound h k))

theorem near_meas {h k : X → ℝ} (hh : AEStronglyMeasurable h volume)
    (hk : AEStronglyMeasurable k volume) : AEStronglyMeasurable (near h k) μ := by
  have hd : Measurable (fun z : X × X => (‖z.1-z.2‖ ^ 3)⁻¹) := by fun_prop
  unfold near
  simp only [div_eq_mul_inv]
  exact (((hh.comp_fst.sub hh.comp_snd).mul (hk.comp_fst.sub hk.comp_snd)).mul
      hd.aestronglyMeasurable).indicator (s := {z : X × X | ‖z.1 - z.2‖ < 1}) (by measurability)

theorem near_nn (h : X → ℝ) (z : X × X) : 0 ≤ near h h z := by
  unfold near
  split
  · rw [← sq]
    positivity
  · exact le_rfl

theorem near_bound (h k : X → ℝ) (z : X × X) {d : ℝ} (hd : 0 < d) :
    ‖near h k z‖ ≤ d⁻¹ * near h h z + d * near k k z := by
  unfold near
  by_cases hr : ‖z.1-z.2‖ < 1
  · simp only [hr, ite_true, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg
      (pow_nonneg (norm_nonneg _) _), ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    generalize h z.1 - h z.2 = a
    generalize k z.1 - k z.2 = b
    field_simp
    nlinarith [sq_nonneg (|a| - d * |b|), sq_abs a, sq_abs b,
      mul_nonneg (mul_nonneg hd.le (abs_nonneg a)) (abs_nonneg b),
      show (d * |b|)^2 = d^2 * b^2 by rw [mul_pow, sq_abs]]
  · simp [hr]

theorem near_int {h k : X → ℝ} (hm : AEStronglyMeasurable h volume)
    (km : AEStronglyMeasurable k volume) (hh : Integrable (near h h) μ)
    (hk : Integrable (near k k) μ) : Integrable (near h k) μ := by
  refine (hh.add hk).mono' (near_meas hm km) (.of_forall fun z => ?_)
  simpa only [inv_one, one_mul, Pi.add_apply] using near_bound h k z zero_lt_one

theorem weak_aux {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {f : ℕ → Y → ℝ} {g : Y → ℝ} {e : ℕ → Y → ℝ} {M : ℝ}
    (hf : ∀ n, Integrable (f n) ν) (hg : Integrable g ν)
    (he : ∀ n, Integrable (e n) ν) (hp : ∀ n y, 0 ≤ e n y)
    (hb : ∀ n, (∫ y, e n y ∂ν) ≤ M)
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (hw : ∀ d : ℝ, 0 < d → ∃ w : Y → ℝ, Integrable w ν ∧
      ∀ n y, ‖f n y - g y‖ ≤ w y + d * e n y) :
    Tendsto (fun n => ∫ y, f n y ∂ν) atTop (𝓝 (∫ y, g y ∂ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm : 0 ≤ M := (integral_nonneg (hp 0)).trans (hb 0)
  let d := ε / 2 / (M + 1)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d * M ≤ ε / 2 := by
    apply (mul_le_mul_of_nonneg_left (show M ≤ M + 1 by linarith) hd.le).trans
    exact (div_mul_cancel₀ _ (by positivity : M + 1 ≠ 0)).le
  obtain ⟨w, hw', hwf⟩ := hw d hd
  let a := fun n y => max (‖f n y - g y‖ - d * e n y) 0
  have ha : ∀ n, AEStronglyMeasurable (a n) ν := fun n =>
    (((hf n).sub hg).norm.sub ((he n).const_mul d)).aestronglyMeasurable.sup
      aestronglyMeasurable_const
  have ha' : ∀ n, ∀ᵐ y ∂ν, ‖a n y‖ ≤ ‖w y‖ := by
    intro n
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_iff_le_add.mpr (hwf n y)).trans (le_abs_self _)) (abs_nonneg _)
  have lim : Tendsto (fun n => ∫ y, a n y ∂ν) atTop (𝓝 (∫ _ : Y, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖w y‖) ha hw'.norm ha' ?_
    filter_upwards [hlim] with y hy
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_norm_sub_tendsto_zero.mp hy)
      (fun n => le_max_right _ _) (fun n => max_le ?_ (norm_nonneg _))
    exact sub_le_self _ (mul_nonneg hd.le (hp n y))
  rw [integral_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [dist_eq_norm_sub, ← integral_sub (hf n) hg]
  apply (norm_integral_le_integral_norm _).trans_lt
  have ai := hw'.norm.mono' (ha n) (ha' n)
  calc
    _ ≤ ∫ y, a n y + d * e n y ∂ν := by
      apply integral_mono ((hf n).sub hg).norm (ai.add ((he n).const_mul d))
      exact fun y => sub_le_iff_le_add.mp (le_max_left _ _)
    _ = (∫ y, a n y ∂ν) + d * ∫ y, e n y ∂ν := by
      rw [integral_add ai ((he n).const_mul d), integral_const_mul]
    _ < ε := by
      change (∫ y, a n y ∂ν) < ε / 2 at hn
      linarith only [hn, (mul_le_mul_of_nonneg_left (hb n) hd.le).trans hd']

def form (κ σ : ℝ) (h v : X → ℝ) : ℝ :=
  κ * (∫ x : X, h x * v x) -
    (∫ z, near h v z ∂μ) / (2 * σ) + (∫ z, far h v z ∂μ) / σ

def trim (s : ℝ) : ℝ := min 1 (max 0 (s - 1))

def gate (R : ℝ) (n : ℕ) (x : X) : ℝ :=
  trim (((n : ℝ) + 1) * ‖x‖) * trim (((n : ℝ) + 1) * |‖x‖ - R|) *
    trim (((n : ℝ) + 1) - ‖x‖)

def trimFn (R : ℝ) (n : ℕ) (u : X → ℝ) (x : X) : ℝ := gate R n x * u x

def clip (k : ℕ) (h : X → ℝ) (x : X) : ℝ := min (k : ℝ) (max (-(k : ℝ)) (h x))

def Qpot (A τ : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  A - (2/3)*(Real.log (f x)+1) +
    (τ/2)*((Real.log (f x))^2 + 3*Real.log (f x)+1)

def goodQ (R : ℝ) (q : X → ℝ) : Prop :=
  ∀ N δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᵐ x ∂volume, ‖x‖ ≤ N → δ ≤ |‖x‖ - R| → |q x| ≤ C

def test (φ : X → ℝ) : Prop :=
  radial φ ∧ (∀ k : ℕ, ContDiff ℝ k φ) ∧ HasCompactSupport φ ∧ (0 : X) ∉ tsupport φ

def band (R a b : ℝ) (x : X) : Prop := a ≤ ‖x‖ ∧ a ≤ |‖x‖ - R| ∧ ‖x‖ ≤ b

def moll (φ u : X → ℝ) : X → ℝ :=
  (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)

def gsing (R : ℝ) (x : X) : ℝ :=
  if ‖x‖ ≤ R + 3 then (Real.sqrt |‖x‖ - R|)⁻¹ else 0

def nsing (x : X) : ℝ := if ‖x‖ < 1 then Real.sqrt ‖x‖ / ‖x‖ ^ 3 else 0

theorem mixed_near_lim {h v : X → ℝ} {u : ℕ → X → ℝ} {M : ℝ}
    (hh : Espace h)
    (hv : AEStronglyMeasurable v volume) (ev : Integrable (near v v) μ)
    (hu : ∀ n, AEStronglyMeasurable (u n) volume)
    (eu : ∀ n, Integrable (near (u n) (u n)) μ)
    (bu : ∀ n, (∫ z, near (u n) (u n) z ∂μ) ≤ M)
    (tu : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => ∫ z, near h (u n) z ∂μ) atTop (𝓝 (∫ z, near h v z ∂μ)) := by
  have hg := near_int hh.1.aestronglyMeasurable hv hh.2.1 ev
  apply weak_aux (f := fun n => near h (u n)) (g := near h v)
    (fun n => near_int hh.1.aestronglyMeasurable (hu n) hh.2.1 (eu n))
    hg eu (fun n => near_nn (u n)) bu
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae tu,
        Measure.quasiMeasurePreserving_snd.ae tu] with z hx hy
    by_cases hr : ‖z.1-z.2‖ < 1
    · simp only [near, hr, ite_true]
      exact ((hx.sub hy).const_mul _).div_const _
    · simp only [near, hr, ite_false]; exact tendsto_const_nhds
  · intro d hd
    refine ⟨fun z => d⁻¹ * near h h z + ‖near h v z‖,
      (hh.2.1.const_mul _).add hg.norm, fun n z => ?_⟩
    exact (norm_sub_le _ _).trans (by
      linarith only [near_bound h (u n) z hd])

theorem form_lim (κ σ : ℝ) {h v w : X → ℝ} {u : ℕ → X → ℝ} {M : ℝ}
    (hh : Espace h)
    (hv : AEStronglyMeasurable v volume) (ev : Integrable (near v v) μ)
    (hu : ∀ n, AEStronglyMeasurable (u n) volume)
    (eu : ∀ n, Integrable (near (u n) (u n)) μ)
    (bu : ∀ n, (∫ z, near (u n) (u n) z ∂μ) ≤ M)
    (tu : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hw : MemLp w 2 volume) (iw : Integrable (far h w) μ)
    (bw : ∀ n x, |u n x| ≤ |w x|) :
    Tendsto (fun n => form κ σ h (u n)) atTop (𝓝 (form κ σ h v)) := by
  have hn := mixed_near_lim hh hv ev hu eu bu tu
  have hm : Tendsto (fun n => ∫ x, h x * u n x) atTop (𝓝 (∫ x, h x * v x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖h x * w x‖)
      (fun n => hh.1.aestronglyMeasurable.mul (hu n)) (hh.1.integrable_mul hw).norm
    · intro n
      apply Eventually.of_forall
      intro x
      simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs (u n x), Real.norm_eq_abs (w x)]
      exact mul_le_mul_of_nonneg_left (bw n x) (norm_nonneg _)
    · filter_upwards [tu] with x hx using hx.const_mul _
  have hf : Tendsto (fun n => ∫ z, far h (u n) z ∂μ) atTop (𝓝 (∫ z, far h v z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖far h w z‖)
      (fun n => far_meas hh.1.aestronglyMeasurable (hu n)) iw.norm
    · intro n
      apply Eventually.of_forall
      intro z
      unfold far
      split
      · simp only [Real.norm_eq_abs, abs_div, abs_mul]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bw n z.2) (abs_nonneg _))
          (abs_nonneg _)
      · exact le_rfl
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae tu] with z hy
      by_cases hr : 1 ≤ ‖z.1-z.2‖
      · simp only [far, hr, ite_true]
        exact (hy.const_mul _).div_const _
      · simp only [far, hr, ite_false]; exact tendsto_const_nhds
  exact ((hm.const_mul κ).sub (hn.div_const (2 * σ))).add (hf.div_const σ)

def sat (κ σ : ℝ) (q h v : X → ℝ) : Prop :=
  Integrable (fun x => q x * h x * v x) volume ∧
  form κ σ h v = ∫ x, q x * h x * v x

theorem sat_shift {κ σ : ℝ} {q h v : X → ℝ} (hs : sat κ σ q h v)
    (hh : MemLp h 2 volume) (hv : MemLp v 2 volume) (C : ℝ) :
    sat (κ+C) σ (fun x => q x + C) h v := by
  have e : (fun x => (q x+C)*h x*v x) = (fun x => q x*h x*v x + C*(h x*v x)) := by
    funext x
    ring
  have hc : Integrable (fun x => C * (h x * v x)) volume :=
    (hh.integrable_mul hv).const_mul _
  unfold sat
  rw [e]
  refine ⟨hs.1.add hc, ?_⟩
  rw [integral_add hs.1 hc, integral_const_mul C, ← hs.2]
  unfold form
  ring

theorem sat_unshift {κ σ C : ℝ} {q h v : X → ℝ}
    (hs : sat (κ+C) σ (fun x => q x + C) h v)
    (hh : MemLp h 2 volume) (hv : MemLp v 2 volume) : sat κ σ q h v := by
  simpa only [add_neg_cancel_right] using sat_shift hs hh hv (-C)

theorem band_potential {h q : X → ℝ} {R a b C : ℝ}
    (hh : Espace h) (_hq : AEStronglyMeasurable q volume) (hg : goodQ R q)
    (ha : 0 < a) (hc : 0 ≤ C) :
    ∃ w : X → ℝ, Integrable w volume ∧
    ∀ u : X → ℝ, (∀ x, |u x| ≤ C) → (∀ x, u x ≠ 0 → band R a b x) →
      ∀ᵐ x ∂volume, ‖q x * h x * u x‖ ≤ w x := by
  obtain ⟨D, hD, hqD⟩ := hg b a ha
  have hi := (hh.1.locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall (0 : X) b)
  refine ⟨fun x => D * ‖(closedBall (0 : X) b).indicator h x‖ * C,
    (((hi.integrable_indicator measurableSet_closedBall).norm).const_mul D).mul_const C, ?_⟩
  intro u hu hu'
  filter_upwards [hqD] with x hx
  by_cases ux : u x = 0
  · rw [ux, mul_zero, norm_zero]
    positivity
  obtain ⟨-, hs, hr⟩ := hu' x ux
  rw [indicator_of_mem (show x ∈ closedBall (0 : X) b by simpa using hr)]
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hx hr hs) (abs_nonneg _)) (hu x)
    (abs_nonneg _) (mul_nonneg hD (abs_nonneg _))

theorem band_bound {v : X → ℝ} {R a b C : ℝ}
    (hb : ∀ x, |v x| ≤ C) (hs : ∀ x, v x ≠ 0 → band R a b x) :
    ∀ x, |v x| ≤ |(closedBall (0 : X) b).indicator (fun _ => C) x| := by
  intro x
  by_cases hx : v x = 0
  · simp [hx]
  · rw [indicator_of_mem (show x ∈ closedBall (0 : X) b by simpa using (hs x hx).2.2)]
    exact (hb x).trans (le_abs_self C)

def raw086 (r : ℝ) (x : X) := smoothTransition (2 - (2 * ‖x‖ ^ 2) / r ^ 2)

def ker086 (r : ℝ) (x : X) := raw086 r x / (∫ y, raw086 r y)

theorem raw086_diff (r : ℝ) (n : ℕ) : ContDiff ℝ n (raw086 r) := by
  exact smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_id.norm_sq ℝ)).div_const _))

theorem raw086_supp {r : ℝ} (hr : 0 < r) : support (raw086 r) ⊆ ball 0 r := by
  apply support_subset_iff'.mpr
  intro x hx
  rw [mem_ball_zero_iff, not_lt] at hx
  apply smoothTransition.zero_of_nonpos
  rw [sub_nonpos, le_div_iff₀ (by positivity : 0 < r ^ 2)]
  gcongr

theorem ker086_supp {r : ℝ} (hr : 0 < r) : support (ker086 r) ⊆ ball 0 r := by
  apply support_subset_iff'.mpr
  intro x hx
  rw [ker086, support_subset_iff'.mp (raw086_supp hr) x hx, zero_div]

theorem ker086_diff (r : ℝ) (n : ℕ) : ContDiff ℝ n (ker086 r) :=
  (raw086_diff r n).div_const _

theorem ker086_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (ker086 r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) r)
    ((ker086_supp hr).trans ball_subset_closedBall)

theorem raw086_int {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall (0 : X) (r/2)) ≤ ∫ x, raw086 r x := by
  have hi : Integrable (raw086 r) volume :=
    (raw086_diff r 1).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) r)
        ((raw086_supp hr).trans ball_subset_closedBall))
  calc
    _ = ∫ _x in closedBall (0 : X) (r/2), (1:ℝ) := by simp
    _ = ∫ x in closedBall (0 : X) (r/2), raw086 r x := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro x hx
      rw [mem_closedBall_zero_iff] at hx
      symm
      apply smoothTransition.one_of_one_le
      have hc := pow_le_pow_left₀ (norm_nonneg x) hx 2
      have hd : 2 * ‖x‖ ^ 2 / r ^ 2 ≤ 1 := by
        rw [div_le_iff₀ (by positivity : 0 < r ^ 2)]
        nlinarith [sq_nonneg r]
      linarith
    _ ≤ _ := setIntegral_le_integral hi (.of_forall fun _ => smoothTransition.nonneg _)

theorem raw086_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ x, raw086 r x := by
  apply lt_of_lt_of_le _ (raw086_int hr)
  exact ENNReal.toReal_pos
    (measure_closedBall_pos _ _ (by positivity : 0 < r/2)).ne' measure_closedBall_lt_top.ne

theorem ker086_integral {r : ℝ} (hr : 0 < r) : (∫ x, ker086 r x) = 1 := by
  unfold ker086
  rw [integral_div, div_self (raw086_pos hr).ne']

theorem ker086_nn {r : ℝ} (hr : 0 < r) (x : X) : 0 ≤ ker086 r x :=
  div_nonneg (smoothTransition.nonneg _) (raw086_pos hr).le

theorem ker086_bound {r : ℝ} (hr : 0 < r) (x : X) :
    ker086 r x ≤ 2 ^ Module.finrank ℝ X / volume.real (closedBall (0 : X) r) := by
  have hb : volume.real (closedBall (0 : X) r) =
      2 ^ Module.finrank ℝ X * volume.real (closedBall (0 : X) (r / 2)) := by
    rw [Measure.addHaar_real_closedBall' _ _ hr.le,
      Measure.addHaar_real_closedBall' _ _ (by positivity : 0 ≤ r / 2),
      ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hp : 0 < volume.real (closedBall (0 : X) r) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' measure_closedBall_lt_top.ne
  rw [ker086, div_le_div_iff₀ (raw086_pos hr) hp]
  calc
    _ ≤ 1 * volume.real (closedBall (0 : X) r) :=
      mul_le_mul_of_nonneg_right (smoothTransition.le_one _) hp.le
    _ ≤ _ := by rw [one_mul, hb]; exact mul_le_mul_of_nonneg_left (raw086_int hr) (by positivity)

theorem ker086_rad {u : X → ℝ} (hr : radial u) (r : ℝ) : radial (moll (ker086 r) u) := by
  obtain ⟨f,hf⟩ := hr
  have hg : IsRadial (moll (ker086 r) u) := by
    rw [isRadial_iff_comp_linearIsometryEquiv]
    intro e
    funext x
    simp only [comp_apply, moll, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
    rw [← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
      (fun t => ker086 r (e x - t) • u t)]
    apply integral_congr_ae
    filter_upwards [hf, e.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually hf]
      with t ht he
    change u (e t) = f ‖e t‖ at he
    simp only [← map_sub, ker086, raw086, e.norm_map, he, ht]
  obtain ⟨g,hg'⟩ := (factorsThrough_iff (moll (ker086 r) u) (f := fun x : X => ‖x‖)).mp hg
  exact ⟨g,.of_forall fun x => congrFun hg' x⟩

theorem ker086_band {R a b r : ℝ} {u : X → ℝ}
    (hr : 0 < r) (hra : r ≤ a/2) (hs : ∀ x, u x ≠ 0 → band R a b x)
    (x : X) (hx : moll (ker086 r) u x ≠ 0) : band R (a/2) (b + a/2) x := by
  obtain ⟨v, hv, y, hy, rfl⟩ :=
    support_convolution_subset (f := ker086 r) (g := u)
      (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ) (show x ∈ support (moll (ker086 r) u) from hx)
  have hv' := (mem_ball_zero_iff.mp (ker086_supp hr hv)).le.trans hra
  have hdist := abs_norm_sub_norm_le (v + y) y
  rw [add_sub_cancel_right] at hdist
  obtain ⟨h₁,h₂,h₃⟩ := hs y hy
  have h := abs_abs_sub_abs_le_abs_sub (‖v + y‖ - R) (‖y‖ - R)
  rw [sub_sub_sub_cancel_right] at h
  exact ⟨by linarith [(abs_le.mp hdist).1],
    by linarith [(abs_le.mp (h.trans hdist)).1], by linarith [(abs_le.mp hdist).2]⟩

theorem ker086_test {R a b r : ℝ} {u : X → ℝ} (hr : 0 < r)
    (hra : r ≤ a/2) (hu : LocallyIntegrable u volume) (huR : radial u)
    (hs : ∀ x, u x ≠ 0 → band R a b x) : test (moll (ker086 r) u) := by
  have hb := ker086_band hr hra hs
  refine ⟨ker086_rad huR r, fun k => ?_, ?_, ?_⟩
  · exact (ker086_compact hr).contDiff_convolution_left (n := k) _ (ker086_diff r k) hu
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) (b+a/2))
    intro x hx
    exact mem_closedBall_zero_iff.mpr (hb x hx).2.2
  · have hs' : support (moll (ker086 r) u) ⊆ {x | a/2 ≤ ‖x‖} := fun x hx => (hb x hx).1
    intro h0
    have h : a/2 ≤ ‖(0 : X)‖ := closure_minimal hs' (isClosed_le continuous_const continuous_norm) h0
    rw [norm_zero] at h
    linarith

theorem ker086_bdd {C r : ℝ} {u : X → ℝ} (hr : 0 < r)
    (hu : LocallyIntegrable u volume) (hc : ∀ x, |u x| ≤ C) (x : X) :
    |moll (ker086 r) u x| ≤ C := by
  have hh := dist_convolution_le (x₀ := x) (z₀ := (0:ℝ))
    ((abs_nonneg _).trans (hc 0)) (ker086_supp hr) (ker086_nn hr) (ker086_integral hr)
    hu.aestronglyMeasurable (fun t _ => by simpa using hc t)
  simpa [moll] using hh

theorem ker086_ae {u : X → ℝ} {r : ℕ → ℝ} (hp : ∀ i, 0 < r i)
    (hr : Tendsto r atTop (𝓝 0)) (hu : LocallyIntegrable u volume) :
    ∀ᵐ x ∂volume, Tendsto (fun n => moll (ker086 (r n)) u x) atTop (𝓝 (u x)) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hu] with x hx
  simp only [moll, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr, Eventually.of_forall hp⟩
  have ht := (hx.comp (Besicovitch.tendsto_filterAt volume x)).comp hr'
  apply tendsto_integral_smul_of_tendsto_average_norm_sub (2 ^ Module.finrank ℝ X) ht
  · filter_upwards with i using hu.integrableOn_isCompact (isCompact_closedBall _ _)
  · apply tendsto_const_nhds.congr (fun i => ?_)
    rw [← integral_neg_eq_self]
    simp only [sub_neg_eq_add, integral_add_left_eq_self, ker086_integral (hp i)]
  · filter_upwards with i
    intro t ht
    have hb : x - t ∈ ball (0 : X) (r i) := ker086_supp (hp i) ht
    simpa [dist_eq_norm_sub'] using (mem_ball_zero_iff.mp hb).le
  · filter_upwards with i hi
    rw [abs_of_nonneg (ker086_nn (hp i) _), Measure.addHaar_real_closedBall_center]
    exact ker086_bound (hp i) _

theorem moll_seq {R a b C : ℝ} {u : X → ℝ} (ha : 0 < a)
    (hu : LocallyIntegrable u volume) (hr : radial u) (hc : ∀ x, |u x| ≤ C)
    (hs : ∀ x, u x ≠ 0 → band R a b x) :
    ∃ φ : ℕ → X → ℝ, (∀ n, Continuous (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n x, 0 ≤ φ n x) ∧ (∀ n, (∫ x, φ n x) = 1) ∧ (∀ n, test (moll (φ n) u)) ∧
      (∀ n x, |moll (φ n) u x| ≤ C) ∧
      (∀ n x, moll (φ n) u x ≠ 0 → band R (a/2) (b+a/2) x) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => moll (φ n) u x) atTop (𝓝 (u x))) := by
  let r : ℕ → ℝ := fun n => (a/2) * (1 / ((n : ℝ) + 1))
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  have hb (n : ℕ) : r n ≤ a/2 := by
    apply mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ a/2)
    exact div_le_self (by norm_num) (by simp)
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (a/2)
  exact ⟨fun n => ker086 (r n), fun n => (ker086_diff _ 1).continuous,
    fun n => ker086_compact (hp n), fun n => ker086_nn (hp n),
    fun n => ker086_integral (hp n), fun n => ker086_test (hp n) (hb n) hu hr hs,
    fun n => ker086_bdd (hp n) hu hc, fun n => ker086_band (hp n) (hb n) hs,
    ker086_ae hp hlim hu⟩

theorem square_moll_aux {w v : X → ℝ} {a : ℝ}
    (hw : Integrable w volume) (hp : ∀ y, 0 ≤ w y) (hn : (∫ y, w y) = 1)
    (hv : Integrable (fun y => w y * v y) volume)
    (ha : 0 ≤ a) (he : Integrable (fun y => w y * (v y * v y / a)) volume) :
    (∫ y, w y * v y) * (∫ y, w y * v y) / a ≤ ∫ y, w y * (v y * v y / a) := by
  let m := ∫ y, w y * v y
  calc
    _ = ∫ y, ((2 * m) * (w y * v y) - (m * m) * w y) / a := by
      rw [integral_div, integral_sub (hv.const_mul _) (hw.const_mul _),
        integral_const_mul, integral_const_mul, hn]
      unfold m
      ring
    _ ≤ _ := by
      refine integral_mono (((hv.const_mul _).sub (hw.const_mul _)).div_const a) he ?_
      intro y
      change ((2 * m) * (w y * v y) - (m * m) * w y) / a ≤ w y * (v y * v y / a)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg (hp y) (sq_nonneg (v y - m))]) ha

theorem moll_near {φ : X → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hp : ∀ x, 0 ≤ φ x) (hn : (∫ x, φ x) = 1) {u : X → ℝ} (hu : LocallyIntegrable u volume)
    (hE : Integrable (near u u) μ) :
    Integrable (near (moll φ u) (moll φ u)) μ ∧
    (∫ z, near (moll φ u) (moll φ u) z ∂μ) ≤ ∫ z, near u u z ∂μ := by
  have hw : Integrable φ volume := hφ.integrable_of_hasCompactSupport hc
  have hP : MeasurePreserving (fun p : X × (X × X) => (p.1, p.2 - (p.1,p.1)))
      (volume.prod μ) (volume.prod μ) := by
    exact MeasurePreserving.skew_product (g := fun y z => z - (y,y))
      (MeasurePreserving.id volume) (by unfold uncurry; fun_prop)
      (.of_forall fun y => map_sub_right_eq_self μ (y,y))
  let B := fun (y : X) (z : X × X) => φ y * near u u (z - (y,y))
  have hB : Integrable (uncurry B) (volume.prod μ) :=
    hP.integrable_comp_of_integrable (hw.mul_prod hE)
  have hmoll : Continuous (moll φ u) :=
    hc.continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hφ hu
  have hi (x : X) : Integrable (fun y => φ y * u (x-y)) volume :=
    hc.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hφ hu x
  have hj : ∀ᵐ z ∂μ, near (moll φ u) (moll φ u) z ≤ ∫ y, B y z := by
    filter_upwards [hB.prod_left_ae] with z hz
    change Integrable (fun y => B y z) volume at hz
    by_cases hr : ‖z.1-z.2‖ < 1
    · simp only [B, near, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right,
        hr, ite_true] at hz ⊢
      have hd : Integrable (fun y => φ y * (u (z.1 - y) - u (z.2 - y))) volume := by
        simp_rw [mul_sub]
        exact (hi _).sub (hi _)
      have he : moll φ u z.1 - moll φ u z.2 = ∫ y, φ y * (u (z.1-y) - u (z.2-y)) := by
        simp_rw [mul_sub]
        rw [integral_sub (hi _) (hi _)]
        rfl
      rw [he]
      exact square_moll_aux hw hp hn hd (by positivity) hz
    · simp [B, near, sub_sub_sub_cancel_right, hr]
  have hm : Integrable (near (moll φ u) (moll φ u)) μ := by
    refine hB.integral_prod_right.mono'
      (near_meas hmoll.aestronglyMeasurable hmoll.aestronglyMeasurable) ?_
    filter_upwards [hj] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (near_nn _ _)]
    exact hz
  refine ⟨hm, (integral_mono_ae hm hB.integral_prod_right hj).trans_eq ?_⟩
  change (∫ z, ∫ y, B y z ∂volume ∂μ) = _
  rw [← integral_integral_swap hB]
  simp only [B, integral_const_mul, integral_sub_right_eq_self, integral_mul_const, hn, one_mul]

theorem box_mem (C N : ℝ) :
    MemLp ((closedBall (0 : X) N).indicator (fun _ => C)) 2 volume :=
  memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet C (Or.inr measure_closedBall_lt_top.ne)

theorem rmain_box_int {h : X → ℝ} (hh : MemLp h 2 volume)
    (hw : Integrable (fun x => (h x)^2 * (1 + Real.log (2 + ‖x‖))) volume) :
    Integrable (Rmain h) μ := by
  have hm : AEStronglyMeasurable (Rmain h) μ :=
    (hh.aestronglyMeasurable.comp_fst.pow 2).mul rrow_meas.aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro x
    change Integrable (fun y : X => h x ^ 2 * rk (rwgt x ^ 2) ‖x - y‖) volume
    exact ((rk_math (rkZ x)).1.comp_sub_left x).const_mul (h x ^ 2)
  · have he : (fun x : X => ∫ y : X, ‖Rmain h (x,y)‖) =
        fun x => 3 * volume.real (ball (0 : X) 1) *
         (2 * (h x ^ 2 * (1 + Real.log (2 + ‖x‖))) - h x ^ 2) := by
      funext x
      have hn : ∀ y : X, 0 ≤ Rmain h (x,y) :=
        fun y => mul_nonneg (sq_nonneg (h x)) (rk_nonneg (rkZ x) (norm_nonneg (x-y)))
      simp_rw [Real.norm_eq_abs, fun y => abs_of_nonneg (hn y)]
      change (∫ y : X, h x ^ 2 * rk (rwgt x ^ 2) ‖x - y‖) = _
      rw [integral_const_mul, integral_sub_left_eq_self (fun z : X => rk (rwgt x ^ 2) ‖z‖)
        volume x, (rk_math (rkZ x)).2, Real.log_pow]
      norm_num [rwgt]
      ring
    rw [he]
    exact (((hw.const_mul 2).sub hh.integrable_sq).const_mul _)

theorem far_box {h : X → ℝ} (hh : Espace h) (C N : ℝ) :
    Integrable (far h ((closedBall (0 : X) N).indicator (fun _ => C))) μ := by
  let k := (closedBall (0 : X) N).indicator (fun _ => C)
  have hk : MemLp k 2 volume := box_mem C N
  have hw : Integrable (fun x => (k x)^2 * (1 + Real.log (2 + ‖x‖))) volume := by
    have hc : Continuous (fun x : X => C^2 * (1 + Real.log (2 + ‖x‖))) := by
      fun_prop (disch := intro x; positivity)
    have hu : IntegrableOn (fun x : X => C^2 * (1 + Real.log (2 + ‖x‖)))
        (closedBall (0 : X) N) volume := hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    refine ((integrable_indicator_iff measurableSet_closedBall).mpr hu).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ closedBall (0 : X) N <;> simp [k, indicator, hx]
  have major_k : Integrable (major k) μ :=
    (rmain_box_int hk hw).add (hk.integrable_sq.mul_prod rw_inv_int)
  exact ((major_int hh).add (integrable_swap_iff.mpr major_k)).mono'
    (far_meas hh.1.aestronglyMeasurable hk.aestronglyMeasurable)
    (.of_forall (far_bound h k))

def weak (κ σ : ℝ) (q h : X → ℝ) : Prop :=
  ∀ φ : X → ℝ, test φ → form κ σ h φ = ∫ x, q x * h x * φ x

theorem band_sat {κ σ R a b C : ℝ} {q h u : X → ℝ}
    (hh : Espace h) (hq : AEStronglyMeasurable q volume) (hg : goodQ R q)
    (hw : weak κ σ q h)
    (ha : 0 < a) (hu : MemLp u 2 volume) (he : Integrable (near u u) μ)
    (hr : radial u) (hc : ∀ x, |u x| ≤ C) (hs : ∀ x, u x ≠ 0 → band R a b x) :
    sat κ σ q h u := by
  have hC := (abs_nonneg _).trans (hc (0 : X))
  have hl := hu.locallyIntegrable (by norm_num)
  obtain ⟨φ, hcφ, hsφ, hpφ, heφ, htφ, hbφ, hband, ht⟩ := moll_seq ha hl hr hc hs
  let v (n : ℕ) := moll (φ n) u
  have hv (n : ℕ) : AEStronglyMeasurable (v n) volume :=
    ((htφ n).2.1 0).continuous.aestronglyMeasurable
  have hev (n : ℕ) := moll_near (hcφ n) (hsφ n) (hpφ n) (heφ n) hl he
  have htL := form_lim κ σ hh hu.aestronglyMeasurable he hv
    (fun n => (hev n).1) (fun n => (hev n).2) ht (box_mem C (b+a/2))
    (far_box hh C (b+a/2)) (fun n => band_bound (hbφ n) (hband n))
  obtain ⟨w, iw, bw⟩ := band_potential (b := b+a/2) hh hq hg (half_pos ha) hC
  have hm := hq.mul hh.1.aestronglyMeasurable
  have hi : Integrable (fun x => q x * h x * u x) volume := by
    obtain ⟨w', iw', bw'⟩ := band_potential (b := b) hh hq hg ha hC
    exact iw'.mono' (hm.mul hu.aestronglyMeasurable) (bw' u hc hs)
  refine ⟨hi, tendsto_nhds_unique htL ?_⟩
  have hrhs : Tendsto (fun n => ∫ x, q x * h x * v n x) atTop (𝓝 (∫ x, q x * h x * u x)) := by
    refine tendsto_integral_of_dominated_convergence w (fun n => hm.mul (hv n)) iw
      (fun n => bw (v n) (hbφ n) (hband n)) ?_
    filter_upwards [ht] with x hx using hx.const_mul _
  exact hrhs.congr (fun n => (hw (v n) (htφ n)).symm)

theorem dtrim_range (x : ℝ) : 0 ≤ trim x ∧ trim x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem dtrim_one {x : ℝ} (hx : 2 ≤ x) : trim x = 1 :=
  min_eq_left ((show 1 ≤ x - 1 by linarith).trans (le_max_right _ _))

theorem dtrim_diff (x y : ℝ) : |trim x - trim y| ≤ |x - y| := by
  unfold trim
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simp
    · rw [sub_sub_sub_cancel_right]

theorem dmul_range {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a * b ∧ a * b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

theorem gate_bounds (R : ℝ) (n : ℕ) (x : X) : 0 ≤ gate R n x ∧ gate R n x ≤ 1 :=
  dmul_range (dmul_range (dtrim_range _) (dtrim_range _)) (dtrim_range _)

theorem gate_one {R : ℝ} {x : X} (hx : ‖x‖ ≠ 0) (hR : ‖x‖ ≠ R) :
    ∀ᶠ n in atTop, gate R n x = 1 := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 := lt_of_le_of_ne (norm_nonneg x) hx.symm
  have h2 := abs_pos.mpr (sub_ne_zero.mpr hR)
  filter_upwards [hlim.eventually (eventually_ge_atTop (2 / ‖x‖)),
    hlim.eventually (eventually_ge_atTop (2 / |‖x‖ - R|)),
    hlim.eventually (eventually_ge_atTop (2 + ‖x‖))] with n ha hb hc
  unfold gate
  rw [dtrim_one ((div_le_iff₀ h1).mp ha), dtrim_one ((div_le_iff₀ h2).mp hb),
    dtrim_one (le_sub_iff_add_le.mpr hc), one_mul, one_mul]

theorem dtrim_est {a b c r : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (hr : 0 ≤ r)
    (hab : |a - b| ≤ r) :
    (trim (c * a) - trim (c * b)) ^ 2 ≤ 2 * (Real.sqrt a)⁻¹ * Real.sqrt r := by
  let D := trim (c * a) - trim (c * b)
  have hd1 : |D| ≤ 1 := by
    obtain ⟨ha0, ha1⟩ := dtrim_range (c * a)
    obtain ⟨hb0, hb1⟩ := dtrim_range (c * b)
    unfold D
    rw [abs_le]
    constructor <;> linarith
  have hda : |D| * a ≤ 4 * r := by
    by_cases h : a ≤ 4 * r
    · exact (mul_le_of_le_one_left ha.le hd1).trans h
    by_cases h' : c * a ≤ 4
    · have hl : |D| ≤ c * r := by
        refine (dtrim_diff _ _).trans ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ c by linarith)]
        exact mul_le_mul_of_nonneg_left hab (by linarith)
      exact (mul_le_mul_of_nonneg_right hl ha.le).trans
        (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h' hr)
    · have hl := mul_le_mul_of_nonneg_left (show a ≤ 2 * b by
          linarith [(abs_le.mp hab).2]) (show 0 ≤ c by linarith)
      unfold D
      rw [dtrim_one (show 2 ≤ c * a by linarith), dtrim_one (show 2 ≤ c * b by linarith)]
      simp [hr]
  change D ^ 2 ≤ _
  have hd2 : D ^ 2 ≤ |D| := by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) hd1
  apply hd2.trans
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, inv_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hr]
  field_simp
  nlinarith only [hda, mul_le_mul_of_nonneg_right hd2 ha.le]

theorem dtrim_gsing {R : ℝ} (_hR : 0 ≤ R) {x y : X} (hx : ‖x‖ ≠ R)
    (hr : ‖x - y‖ < 1) {c : ℝ} (hc : 1 ≤ c) :
    (trim (c * |‖x‖ - R|) - trim (c * |‖y‖ - R|)) ^ 2 ≤
      2 * gsing R x * Real.sqrt ‖x - y‖ := by
  unfold gsing
  split
  · apply dtrim_est (abs_pos.mpr (sub_ne_zero.mpr hx)) hc (norm_nonneg _)
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans
      (by rw [sub_sub_sub_cancel_right]; exact abs_norm_sub_norm_le _ _)
  · next h =>
    have hxy := norm_sub_norm_le x y
    have h1 : 2 ≤ |‖x‖ - R| := by linarith [le_abs_self (‖x‖ - R)]
    have h2 : 2 ≤ |‖y‖ - R| := by linarith [le_abs_self (‖y‖ - R)]
    rw [dtrim_one (h1.trans (le_mul_of_one_le_left (abs_nonneg _) hc)),
        dtrim_one (h2.trans (le_mul_of_one_le_left (abs_nonneg _) hc))]
    simp

theorem dmul_delta {a b u v : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) :
    (a * u - b * v) ^ 2 ≤ 2 * (u - v) ^ 2 + 2 * u ^ 2 * (a - b) ^ 2 := by
  have b2 := (sq_le_sq₀ hb.1 zero_le_one).mpr hb.2
  have h := mul_le_mul_of_nonneg_right b2 (sq_nonneg (u - v))
  linarith only [h, sq_nonneg ((a - b) * u - b * (u - v))]

theorem dmul_delta' {a b u v : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) :
    (a * u - b * v) ^ 2 ≤ 2 * (u - v) ^ 2 + 2 * (a - b) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hu.1 zero_le_one).mpr hu.2) (sq_nonneg (a - b))
  linarith only [h, dmul_delta (a := a) (u := u) (v := v) hb]

theorem dtrim_last (c : ℝ) {x y : X} (hr : ‖x - y‖ < 1) :
    (trim (c - ‖x‖) - trim (c - ‖y‖)) ^ 2 ≤ Real.sqrt ‖x - y‖ := by
  have h := dtrim_diff (c - ‖x‖) (c - ‖y‖)
  rw [sub_sub_sub_cancel_left, abs_sub_comm ‖y‖ ‖x‖] at h
  have hu := h.trans (abs_norm_sub_norm_le x y)
  have hs := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hu
  rw [sq_abs] at hs
  have ht : ‖x - y‖ ^ 2 ≤ ‖x - y‖ := by
    rw [sq]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.le
  exact (hs.trans ht).trans ((Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).2 ht)

theorem dgate_delta {R : ℝ} (hR : 0 ≤ R) (n : ℕ) {x y : X}
    (hx : ‖x‖ ≠ 0) (hxR : ‖x‖ ≠ R) (hr : ‖x - y‖ < 1) :
    (gate R n x - gate R n y) ^ 2 ≤ 2 * Real.sqrt ‖x - y‖ +
      8 * ((gsing 0 x + gsing R x) * Real.sqrt ‖x - y‖) := by
  let c := (n : ℝ) + 1
  have hc : 1 ≤ c := by unfold c; simp
  let A := fun x : X => trim (c * ‖x‖)
  let B := fun x : X => trim (c * |‖x‖ - R|)
  let C := fun x : X => trim (c - ‖x‖)
  have ha : (A x - A y) ^ 2 ≤ 2 * gsing 0 x * Real.sqrt ‖x - y‖ := by
    simpa only [sub_zero, abs_of_nonneg (norm_nonneg _), A] using
      dtrim_gsing le_rfl hx hr hc
  have hb : (B x - B y) ^ 2 ≤ 2 * gsing R x * Real.sqrt ‖x - y‖ :=
    dtrim_gsing hR hxR hr hc
  have he : (A x * B x - A y * B y) ^ 2 ≤ 2 * (B x - B y) ^ 2 + 2 * (A x - A y) ^ 2 :=
    dmul_delta' (dtrim_range _) (dtrim_range _)
  have hf : (gate R n x - gate R n y) ^ 2 ≤ 2 * (C x - C y) ^ 2 +
      2 * (A x * B x - A y * B y) ^ 2 :=
    dmul_delta' (dmul_range (dtrim_range _) (dtrim_range _)) (dtrim_range _)
  have hl : (C x - C y) ^ 2 ≤ Real.sqrt ‖x - y‖ := dtrim_last c hr
  linarith only [ha, hb, he, hf, hl]

theorem dgsing_nn (R : ℝ) (x : X) : 0 ≤ gsing R x := by
  unfold gsing
  split <;> positivity

theorem gate_dom {R k : ℝ} (hR : 0 ≤ R) {u : X → ℝ} (hu : ∀ x, |u x| ≤ k)
    (n : ℕ) (z : X × X) (hz : ‖z.1‖ ≠ 0) (hzR : ‖z.1‖ ≠ R) :
    near (trimFn R n u) (trimFn R n u) z ≤ 8 * near u u z +
      32 * k ^ 2 * ((gsing 0 z.1 + gsing R z.1) * nsing (z.1 - z.2)) +
      8 * (u z.1 ^ 2 * nsing (z.1 - z.2)) := by
  unfold near nsing
  by_cases hr : ‖z.1-z.2‖ < 1
  · simp only [hr, ite_true, ← sq, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he := dmul_delta (a := gate R n z.1) (u := u z.1) (v := u z.2) (gate_bounds R n z.2)
    have hf := mul_le_mul_of_nonneg_left (dgate_delta hR n hz hzR hr) (sq_nonneg (u z.1))
    have hk := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hu z.1))).mpr (hu z.1)
    rw [sq_abs] at hk
    have hg := mul_nonneg (add_nonneg (dgsing_nn 0 z.1) (dgsing_nn R z.1))
        (Real.sqrt_nonneg ‖z.1-z.2‖)
    unfold trimFn
    linarith only [he, hf, mul_le_mul_of_nonneg_right hk hg, sq_nonneg (u z.1 - u z.2),
      mul_nonneg (sq_nonneg k) hg, mul_nonneg (sq_nonneg (u z.1)) (Real.sqrt_nonneg ‖z.1-z.2‖)]
  · simp [hr]

theorem gsing_int {R : ℝ} (hR : 0 ≤ R) : Integrable (gsing R) volume := by
  let w := fun t : ℝ => (Real.sqrt |t|)⁻¹
  have hw : LocallyIntegrable w volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1/2) (by simp)
      (by norm_num) (ae_of_all _ fun t => ?_) ?_
    · simp only [w, Real.norm_eq_abs, one_mul]
      rw [abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt |t|)⁻¹),
        Real.rpow_neg (abs_nonneg t), Real.sqrt_eq_rpow]
    · exact (show Measurable w by unfold w; fun_prop).aestronglyMeasurable
  have iw : IntervalIntegrable w volume (-R) 3 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -R ≤ 3)).mpr
      (hw.integrableOn_isCompact isCompact_Icc)
  have iw' : IntervalIntegrable (fun t => w (t-R)) volume 0 (R+3) := by
    simpa only [neg_add_cancel, add_comm (3 : ℝ) R] using iw.comp_sub_right R
  have iseg := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : 0 ≤ R+3)).mp iw'
  have ip : IntegrableOn (fun t => t^2 * w (t-R)) (Icc 0 (R+3)) := by
    exact iseg.continuousOn_mul (by fun_prop) isCompact_Icc
  let f := fun r : ℝ => if r ≤ R+3 then w (r-R) else 0
  apply (integrable_fun_norm_addHaar (volume : Measure X) (f := f)).mpr
  simp only [X, finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
  have hi : IntegrableOn ((Iic (R+3)).indicator (fun t => t^2 * w (t-R))) (Ioi 0) :=
    (integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet).mpr
      (ip.mono_set (fun t ht => ⟨le_of_lt ht.2,ht.1⟩))
  apply hi.congr_fun _ measurableSet_Ioi
  intro t _
  simp only [indicator, mem_Iic, f, mul_ite, mul_zero]

theorem nsing_int : Integrable nsing volume := by
  let g := fun x : X => Real.sqrt ‖x‖ / ‖x‖^3
  have hi : IntegrableOn g (ball (0 : X) 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 5/2)
      (by simp [X]) (by norm_num [X]) (ae_of_all _ fun x => ?_) ?_
    · simp only [g, Real.norm_eq_abs, one_mul]
      rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt ‖x‖ / ‖x‖^3)]
      by_cases hx : ‖x‖ = 0
      · simp only [hx, Real.sqrt_zero, zero_div]
        exact Real.rpow_nonneg (by norm_num) _
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_natCast hx (1 / 2) 3]
      norm_num
    · exact (show Measurable g by unfold g; fun_prop).aestronglyMeasurable
  have h : nsing = (ball (0 : X) 1).indicator g := by
    funext x
    simp only [nsing, indicator, Metric.mem_ball, dist_zero_right, g]
  rw [h]
  exact (integrable_indicator_iff measurableSet_ball).mpr hi

theorem sing_pair {v : X → ℝ} (hv : Integrable v volume) :
    Integrable (fun z : X × X => v z.1 * nsing (z.1-z.2)) μ := by
  have tmp := (measurePreserving_prod_sub (volume : Measure X) volume).integrable_comp_of_integrable
    (hv.mul_prod nsing_int)
  refine tmp.congr (ae_of_all _ fun z => ?_)
  simp only [comp_apply, nsing, norm_sub_rev z.2 z.1]

theorem norm_ne_ae (R : ℝ) : ∀ᵐ x : X ∂volume, ‖x‖ ≠ R := by
  rw [ae_iff]
  have h : {x : X | ¬ ‖x‖ ≠ R} = sphere (0 : X) R := by
    ext x
    simp
  rw [h, Measure.addHaar_sphere]

theorem trim_properties {R k : ℝ} (hR : 0 ≤ R) {u : X → ℝ}
    (hm : AEStronglyMeasurable u volume) (hr : radial u) (hu : ∀ x, |u x| ≤ k) (n : ℕ) :
    AEStronglyMeasurable (trimFn R n u) volume ∧ radial (trimFn R n u) ∧
      (∀ x, |trimFn R n u x| ≤ |u x|) ∧
      ∃ a b : ℝ, 0 < a ∧ ∀ x, trimFn R n u x ≠ 0 → band R a b x := by
  have hg : Measurable (gate R n) := by unfold gate trim; fun_prop
  refine ⟨hg.aestronglyMeasurable.mul hm, ?_, ?_, ?_⟩
  · obtain ⟨g, h⟩ := hr
    refine ⟨fun t => trim (((n : ℝ) + 1) * t) * trim (((n : ℝ) + 1) * |t - R|) *
        trim (((n : ℝ) + 1) - t) * g t, ?_⟩
    filter_upwards [h] with x hx
    unfold trimFn gate
    rw [hx]
  · intro x
    rw [trimFn, abs_mul, abs_of_nonneg (gate_bounds R n x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (gate_bounds R n x).2
  · have ht {s : ℝ} (hs : trim s ≠ 0) : 1 ≤ s := by
      by_contra! h
      exact hs (by unfold trim; rw [max_eq_left (by linarith : s - 1 ≤ 0), min_eq_right zero_le_one])
    have hc : 0 < (n : ℝ) + 1 := by positivity
    refine ⟨1 / ((n : ℝ) + 1), (n : ℝ) + 1 + R + k, by positivity, ?_⟩
    intro x hx
    simp only [trimFn, gate, mul_ne_zero_iff] at hx
    exact ⟨(div_le_iff₀' hc).mpr (ht hx.1.1.1), (div_le_iff₀' hc).mpr (ht hx.1.1.2),
      by linarith only [ht hx.1.2, hR, (abs_nonneg _).trans (hu x)]⟩

theorem gate_energy {R k : ℝ} (hR : 0 ≤ R) {u : X → ℝ}
    (hm : MemLp u 2 volume) (he : Integrable (near u u) μ) (hr : radial u)
    (hu : ∀ x, |u x| ≤ k) :
    ∃ M : ℝ, ∀ n, Integrable (near (trimFn R n u) (trimFn R n u)) μ ∧
      (∫ z, near (trimFn R n u) (trimFn R n u) z ∂μ) ≤ M := by
  let W := fun z : X × X => 8 * near u u z +
      32 * k ^ 2 * ((gsing 0 z.1 + gsing R z.1) * nsing (z.1 - z.2)) +
      8 * (u z.1 ^ 2 * nsing (z.1 - z.2))
  have hW : Integrable W μ :=
    ((he.const_mul 8).add ((sing_pair ((gsing_int le_rfl).add (gsing_int hR))).const_mul
      (32 * k ^ 2))).add ((sing_pair hm.integrable_sq).const_mul 8)
  refine ⟨∫ z, W z ∂μ, fun n => ?_⟩
  have hfn := (trim_properties hR hm.aestronglyMeasurable hr hu n).1
  have hdom : near (trimFn R n u) (trimFn R n u) ≤ᵐ[μ] W := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (norm_ne_ae 0),
      Measure.quasiMeasurePreserving_fst.ae (norm_ne_ae R)] with z hz hzR
    exact gate_dom hR hu n z hz hzR
  have hi : Integrable (near (trimFn R n u) (trimFn R n u)) μ := by
    refine hW.mono' (near_meas hfn hfn) ?_
    filter_upwards [hdom] with z hz
    rwa [Real.norm_eq_abs, abs_of_nonneg (near_nn _ _)]
  exact ⟨hi, integral_mono_ae hi hW hdom⟩

theorem clip_lim (h : X → ℝ) (x : X) : ∀ᶠ k in atTop, clip k h x = h x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |h x|
  filter_upwards [eventually_ge_atTop N] with k hk
  have hb := abs_le.mp (hN.le.trans (Nat.cast_le.mpr hk))
  rw [clip, max_eq_right hb.1, min_eq_right hb.2]

theorem clip_contract (k a b : ℝ) :
    |min k (max (-k) a) - min k (max (-k) b)| ≤ |a - b| := by
  have hx := le_abs_self (a - b)
  have hy := neg_le_abs (a - b)
  apply abs_le.mpr
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (a - b)]

theorem clip_properties {h : X → ℝ} (hh : Espace h) (hr : radial h) (k : ℕ) :
    AEStronglyMeasurable (clip k h) volume ∧
    Integrable (near (clip k h) (clip k h)) μ ∧
    (∫ z, near (clip k h) (clip k h) z ∂μ) ≤ (∫ z, near h h z ∂μ) ∧
    radial (clip k h) ∧ (∀ x, |clip k h x| ≤ (k : ℝ)) ∧
    (∀ x, |clip k h x| ≤ |h x|) ∧ ∀ x, 0 ≤ h x * clip k h x := by
  have hcont : Continuous (fun y : ℝ => min (k : ℝ) (max (-(k : ℝ)) y)) := by fun_prop
  have hm : AEStronglyMeasurable (clip k h) volume :=
    hcont.comp_aestronglyMeasurable hh.1.aestronglyMeasurable
  have hb (z : X × X) : near (clip k h) (clip k h) z ≤ near h h z := by
    unfold near
    split
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← sq, ← sq, ← sq_abs, ← sq_abs (h z.1 - h z.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (clip_contract k _ _) 2
    · exact le_rfl
  have hi : Integrable (near (clip k h) (clip k h)) μ := by
    refine hh.2.1.mono' (near_meas hm hm) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (near_nn _ _)]
    exact hb z
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hbd (x : X) : |clip k h x| ≤ (k : ℝ) :=
    abs_le.mpr ⟨le_min (neg_le_self hk) (le_max_left _ _), min_le_left _ _⟩
  refine ⟨hm, hi, integral_mono hi hh.2.1 hb, ?_, hbd, ?_, ?_⟩
  · obtain ⟨g,hg⟩ := hr
    refine ⟨fun r => min (k : ℝ) (max (-(k : ℝ)) (g r)), ?_⟩
    filter_upwards [hg] with x hx
    rw [clip, hx]
  · intro x
    simpa only [clip, max_eq_right (neg_nonpos.mpr hk), min_eq_right hk, sub_zero] using
      clip_contract k (h x) 0
  · intro x
    rcases le_total 0 (h x) with hx | hx
    · exact mul_nonneg hx (le_min hk (le_max_of_le_right hx))
    · exact mul_nonneg_of_nonpos_of_nonpos hx
        (min_le_of_right_le (max_le (neg_nonpos.mpr hk) hx))

theorem positive_pass {F : ℕ → X → ℝ} {f : X → ℝ} {L : ℝ}
    (hi : ∀ n, Integrable (F n) volume) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ n x, 0 ≤ F n x ∧ F n x ≤ f x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hl : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 L)) :
    Integrable f volume ∧ (∫ x, f x) = L := by
  have hnorm (n : ℕ) (x : X) : ‖F n x‖ = F n x := Real.norm_of_nonneg (hb n x).1
  have hlim : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ) atTop (𝓝 (ENNReal.ofReal L)) := by
    refine (ENNReal.tendsto_ofReal hl).congr' (Eventually.of_forall fun n => ?_)
    simpa only [hnorm] using ofReal_integral_norm_eq_lintegral_eNorm (hi n)
  have hfi : Integrable f volume := by
    refine ⟨hf, ?_⟩
    change (∫⁻ x, ‖f x‖ₑ) < ∞
    calc
      _ = ∫⁻ x, liminf (fun n => ‖F n x‖ₑ) atTop := by
        apply lintegral_congr_ae
        filter_upwards [ht] with x hx using hx.eNorm.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ‖F n x‖ₑ) atTop :=
        lintegral_liminf_le' (fun n => (hi n).aestronglyMeasurable.eNorm)
      _ = ENNReal.ofReal L := hlim.liminf_eq
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ⟨hfi, tendsto_nhds_unique ?_ hl⟩
  apply tendsto_integral_of_dominated_convergence f
    (fun n => (hi n).aestronglyMeasurable) hfi _ ht
  intro n
  exact Eventually.of_forall fun x => (hnorm n x).le.trans (hb n x).2
theorem radial_positive_floor {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Ici 0)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ N δ : ℝ, 0 < δ →
      ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 ≤ r → r ≤ N → δ ≤ |r - R| → 0 < g r → c ≤ g r := by
  let S := {r : ℝ | 0 ≤ r ∧ g r ≤ 0}
  by_cases hS : S.Nonempty
  · have hb : BddBelow S := ⟨0, fun _ h => h.1⟩
    have hR : 0 ≤ sInf S := le_csInf hS (fun _ h => h.1)
    refine ⟨sInf S, hR, ?_⟩
    intro N δ hδ
    by_cases hi : 0 ≤ sInf S - δ
    · have hp : 0 < g (sInf S - δ) := by
        by_contra! h
        exact (not_le.mpr (sub_lt_self (sInf S) hδ)) (csInf_le hb ⟨hi,h⟩)
      refine ⟨_, hp, ?_⟩
      intro r hr _ hd hgr
      have hle : r ≤ sInf S := by
        by_contra! h
        obtain ⟨a, ha, har⟩ := exists_lt_of_csInf_lt hS h
        exact hgr.not_ge ((hg ha.1 hr har.le).trans ha.2)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hd
      exact hg hr hi (by linarith)
    · refine ⟨1, zero_lt_one, ?_⟩
      intro r hr _ hd hgr
      have hle : r ≤ sInf S := by
        by_contra! h
        obtain ⟨a, ha, har⟩ := exists_lt_of_csInf_lt hS h
        exact hgr.not_ge ((hg ha.1 hr har.le).trans ha.2)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hd
      linarith
  · refine ⟨0, le_rfl, ?_⟩
    intro N δ _
    have hp : 0 < g (max N 0) := by
      by_contra! h
      exact hS ⟨max N 0, le_max_right _ _, h⟩
    exact ⟨_, hp, fun r hr hN _ _ => hg hr (Set.mem_Ici.mpr (le_max_right N 0)) (hN.trans (le_max_left _ _))⟩

theorem q_facts (A : ℝ) {τ : ℝ} (ht : 0 < τ) {f : X → ℝ} (hf : MemLp f 2 volume)
    (hn : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hg : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x‖) :
    AEStronglyMeasurable (Qpot A τ f) volume ∧
    (∃ C : ℝ, ∀ x, 0 ≤ Qpot A τ f x + C) ∧ ∃ R : ℝ, 0 ≤ R ∧ goodQ R (Qpot A τ f) := by
  let p := fun z : ℝ => A - (2/3)*(z+1) + (τ/2)*(z^2 + 3*z+1)
  have hp : Continuous p := by unfold p; fun_prop
  refine ⟨?_, ?_, ?_⟩
  · exact (hp.measurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable.log).aestronglyMeasurable
  · let d : ℝ := 3/2 - 2/(3*τ)
    refine ⟨-A + 2/3 - τ/2 + (τ/2) * d^2, ?_⟩
    intro x
    have h : Qpot A τ f x + (-A + 2/3 - τ/2 + (τ/2)*d^2) =
        τ/2 * (Real.log (f x) + d)^2 := by
      unfold Qpot d
      field_simp
      ring
    rw [h]
    positivity
  · obtain ⟨g, hdec, he⟩ := hg
    obtain ⟨R,hR,hfloor⟩ := radial_positive_floor hdec
    refine ⟨R,hR,?_⟩
    intro N δ hδ
    obtain ⟨c,hc,hc'⟩ := hfloor N δ hδ
    let L := min 0 (Real.log c)
    let U := max 0 (Real.log (g 0))
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := L) (b := U)).bddAbove_image hp.abs.continuousOn
    refine ⟨max C 0,le_max_right _ _,?_⟩
    filter_upwards [hn,he] with x hx heq
    intro hN hd
    have hku : Real.log (f x) ∈ Icc L U := by
      rcases hx.eq_or_lt with hz | hx'
      · rw [← hz, Real.log_zero]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
      · have hcx : c ≤ f x := by
          rw [heq] at hx' ⊢
          exact hc' _ (norm_nonneg _) hN hd hx'
        have hfx : f x ≤ g 0 := heq.le.trans (hdec (Set.mem_Ici.mpr (le_refl (0:ℝ))) (norm_nonneg x) (norm_nonneg x))
        exact ⟨(min_le_right _ _).trans (Real.log_le_log hc hcx),
          (Real.log_le_log hx' hfx).trans (le_max_right _ _)⟩
    exact (hC (Set.mem_image_of_mem _ hku)).trans (le_max_left _ _)


theorem sat_limit {κ σ : ℝ} {q h v : X → ℝ} {u : ℕ → X → ℝ} {M : ℝ}
    (hh : Espace h)
    (hq : AEStronglyMeasurable q volume) (hp : ∀ x, 0 ≤ q x)
    (hv : AEStronglyMeasurable v volume) (ev : Integrable (near v v) μ)
    (hu : ∀ n, AEStronglyMeasurable (u n) volume)
    (eu : ∀ n, Integrable (near (u n) (u n)) μ)
    (bu : ∀ n, (∫ z, near (u n) (u n) z ∂μ) ≤ M)
    (tu : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (bw : ∀ n x, |u n x| ≤ |h x|)
    (bp : ∀ n x, 0 ≤ h x * u n x ∧ h x * u n x ≤ h x * v x)
    (hs : ∀ n, sat κ σ q h (u n)) :
    sat κ σ q h v := by
  have hl := form_lim κ σ hh hv ev hu eu bu tu hh.1 (far_int hh hh) bw
  have he : Tendsto (fun n => ∫ x, q x * h x * u n x) atTop (𝓝 (form κ σ h v)) :=
    hl.congr (fun n => (hs n).2)
  have hbp (n : ℕ) (x : X) :
      0 ≤ q x * h x * u n x ∧ q x * h x * u n x ≤ q x * h x * v x := by
    rw [mul_assoc, mul_assoc]
    exact ⟨mul_nonneg (hp x) (bp n x).1, mul_le_mul_of_nonneg_left (bp n x).2 (hp x)⟩
  have ht : ∀ᵐ x ∂volume, Tendsto (fun n => q x * h x * u n x) atTop (𝓝 (q x * h x * v x)) := by
    filter_upwards [tu] with x hx using hx.const_mul _
  have hr := positive_pass (F := fun n x => q x * h x * u n x)
    (f := fun x => q x * h x * v x) (fun n => (hs n).1)
    ((hq.mul hh.1.aestronglyMeasurable).mul hv) hbp ht he
  exact ⟨hr.1, hr.2.symm⟩

theorem sat_clipped {κ σ R C : ℝ} {q h : X → ℝ}
    (hh : Espace h) (hr : radial h)
    (hq : AEStronglyMeasurable q volume) (hg : goodQ R q) (hR : 0 ≤ R)
    (hp : ∀ x, 0 ≤ q x + C)
    (hw : weak κ σ q h) (k : ℕ) :
    sat (κ+C) σ (fun x => q x + C) h (clip k h) := by
  obtain ⟨hm, he, -, hr', hkb, hk, hnn⟩ := clip_properties hh hr k
  have hlp : MemLp (clip k h) 2 volume := hh.1.mono hm
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hk x)
  obtain ⟨M, hM⟩ := gate_energy hR hlp he hr' hkb
  have ht (n : ℕ) := trim_properties hR hm hr' hkb n
  apply sat_limit (u := fun n => trimFn R n (clip k h)) hh
    (hq.add aestronglyMeasurable_const) hp hm he (fun n => (ht n).1)
    (fun n => (hM n).1) (fun n => (hM n).2)
  · filter_upwards [norm_ne_ae 0, norm_ne_ae R] with x hx hxR
    apply tendsto_const_nhds.congr'
    filter_upwards [gate_one hx hxR] with n hn
    simp only [trimFn, hn, one_mul]
  · exact fun n x => ((ht n).2.2.1 x).trans (hk x)
  · intro n x
    unfold trimFn
    rw [mul_left_comm]
    exact ⟨mul_nonneg (gate_bounds R n x).1 (hnn x),
      mul_le_of_le_one_left (hnn x) (gate_bounds R n x).2⟩
  · intro n
    obtain ⟨htm, htr, hbc, a, b, ha, hband⟩ := ht n
    have htLp : MemLp (trimFn R n (clip k h)) 2 volume := hlp.mono htm
      (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hbc x)
    have hb : ∀ x, |trimFn R n (clip k h) x| ≤ (k : ℝ) := fun x => (hbc x).trans (hkb x)
    exact sat_shift (band_sat hh hq hg hw ha htLp (hM n).1 htr hb hband) hh.1 htLp C

theorem final_sat {κ σ R C : ℝ} {q h : X → ℝ}
    (hh : Espace h) (hr : radial h)
    (hq : AEStronglyMeasurable q volume) (hg : goodQ R q) (hR : 0 ≤ R)
    (hp : ∀ x, 0 ≤ q x + C) (hw : weak κ σ q h) :
    Integrable (fun x => |q x| * (h x)^2) volume ∧ form κ σ h h = ∫ x, q x*(h x)^2 := by
  have ht (k : ℕ) := clip_properties hh hr k
  have tl : ∀ᵐ x ∂volume, Tendsto (fun k => clip k h x) atTop (𝓝 (h x)) :=
    .of_forall fun x => tendsto_const_nhds.congr' ((clip_lim h x).mono fun _ h' => h'.symm)
  have hbp (k : ℕ) (x : X) :
      0 ≤ h x * clip k h x ∧ h x * clip k h x ≤ h x * h x := by
    obtain ⟨-, -, -, -, -, ha, hn⟩ := ht k
    refine ⟨hn x, ?_⟩
    calc
      _ ≤ |h x * clip k h x| := le_abs_self _
      _ = |h x| * |clip k h x| := abs_mul _ _
      _ ≤ |h x| * |h x| := mul_le_mul_of_nonneg_left (ha x) (abs_nonneg _)
      _ = _ := by rw [← sq, sq_abs, sq]
  have hsat : sat (κ+C) σ (fun x => q x + C) h h :=
    sat_limit (u := fun k => clip k h) hh (hq.add aestronglyMeasurable_const) hp
      hh.1.aestronglyMeasurable hh.2.1 (fun k => (ht k).1) (fun k => (ht k).2.1)
      (fun k => (ht k).2.2.1) tl (fun k => (ht k).2.2.2.2.2.1) hbp
      (sat_clipped hh hr hq hg hR hp hw)
  obtain ⟨hi, he⟩ := sat_unshift hsat hh.1 hh.1
  constructor
  · simpa only [abs_mul, mul_assoc, ← sq, sq_abs, abs_sq] using hi.abs
  · simpa only [mul_assoc, sq] using he

end TF086b
end

theorem Conjectures.Tfc.Tf086Part02SmoothTests : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3);
    let σ := 4*Real.pi;
    let κ := deriv (fun a : ℝ => Real.Gamma ((3-a)/2) /
      ((2:ℝ)^a * Real.Gamma (3/2) * Real.Gamma (1+a/2))) 0;
    let near := fun (f g : X → ℝ) (z : X × X) =>
      if ‖z.1-z.2‖ < 1 then
        ((f z.1 - f z.2)*(g z.1 - g z.2))/‖z.1-z.2‖^3 else 0;
    let far := fun (f g : X → ℝ) (z : X × X) =>
      if 1 ≤ ‖z.1-z.2‖ then f z.1*g z.2/‖z.1-z.2‖^3 else 0;
    let μ := (MeasureTheory.volume : MeasureTheory.Measure X).prod MeasureTheory.volume;
    let space := fun f : X → ℝ => MeasureTheory.MemLp f 2 MeasureTheory.volume ∧ MeasureTheory.Integrable (near f f) μ ∧
      MeasureTheory.Integrable (fun x => (f x)^2*(1+Real.log (2+‖x‖))) MeasureTheory.volume;
    let J := fun f g : X → ℝ => κ * (∫ x : X, f x*g x) -
      (∫ z, near f g z ∂μ)/(2*σ)+(∫ z, far f g z ∂μ)/σ;
    let B := fun f : X → ℝ => ∫ x : X, (f x)^2;
    let E := fun f : X → ℝ => ∫ x : X, (f x)^2*Real.log (f x);
    let M := fun f : X → ℝ => ∫ x : X, (f x)^2*(Real.log (f x))^2;
    let adm := fun f : X → ℝ => space f ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      B f = 1 ∧ E f = 0 ∧ MeasureTheory.Integrable (fun x => (f x)^2*(Real.log (f x))^2) MeasureTheory.volume;
    let radial := fun f : X → ℝ => ∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x‖;
    ∃ β : ℝ, 0 < β ∧ ∀ τ : ℝ, 0 < τ → τ < β →
      let F := fun f : X → ℝ => J f f - τ*M f/2;
      ∀ f : X → ℝ, adm f → (∀ j, adm j → F j ≤ F f) →
        (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x‖) →
      let q := fun x => F f - (2/3)*(Real.log (f x)+1) +
        (τ/2)*((Real.log (f x))^2 + 3*Real.log (f x)+1);
      ∀ h : X → ℝ, space h → radial h →
        (∀ φ : X → ℝ, radial φ → (∀ k : ℕ, ContDiff ℝ k φ) → HasCompactSupport φ →
          (0 : X) ∉ tsupport φ → J h φ = ∫ x : X, q x*h x*φ x) →

        MeasureTheory.Integrable (fun x => |q x| * (h x)^2) MeasureTheory.volume ∧ J h h = ∫ x : X, q x*(h x)^2) := by
  intro X σ κ near far μ space J B E M adm radial
  refine ⟨1, zero_lt_one, ?_⟩
  intro τ ht _ F f hf _ hg q h hh hr hw
  obtain ⟨hq, ⟨C, hC⟩, R, hR, hqR⟩ := TF086b.q_facts (F f) ht hf.1.1 hf.2.1 hg
  exact TF086b.final_sat (κ := κ) (σ := σ) (q := q) (h := h) hh hr hq hqR hR hC
    (fun φ hφ => hw φ hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2)
