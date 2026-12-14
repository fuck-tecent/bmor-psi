import Conjectures.Goldbach.ZwsCentral.Part01
import Conjectures.Goldbach.ZwsCentral.Part02
import Conjectures.Goldbach.ZwsCentral.Part03
import Conjectures.Goldbach.ZwsCentral.Part05
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.Bochner.Basic

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- Perturbation.lean
section
noncomputable section
namespace SpectralChen

def penalty (s x : ℝ) := response s x + response s x ^ 2 * (5/6)

theorem penalty_sub_le {s t x y : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : penalty s x - penalty t y ≤ |x-y| + |t-s| * y := by
  have hu := response_nonneg hs hx
  have hv := response_nonneg ht hy
  have hv' : response t y ≤ y := by
    have hp := (response_cost ht hy).2
    linarith only [hp, sq_nonneg (response t y)]
  unfold penalty
  rcases le_total (response s x) (response t y) with h | h
  · have hsq := pow_le_pow_left₀ hu h 2
    linarith only [hsq, h, abs_nonneg (x-y), mul_nonneg (abs_nonneg (t-s)) hy]
  · have h₁ := mul_le_mul (le_abs_self (t-s)) hv' hv (abs_nonneg _)
    have h₂ := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)
    linarith only [h₁, h₂, response_eq hs hx, response_eq ht hy, le_abs_self (x-y)]

def charge (s A B : ℝ) := A ^ 2 * penalty s (max (B/A) 0)

lemma scaled_positive_part (A B : ℝ) : A ^ 2 * max (B/A) 0 = max (A*B) 0 := by
  rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
  by_cases h : A = 0
  · simp [h]
  · congr 1
    field_simp

theorem charge_sub_le {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (A B B' : ℝ) :
    charge s A B' - charge t A B ≤ |A * (B'-B)| + |t-s| * |A*B| := by
  unfold charge
  rw [← mul_sub]
  have h := mul_le_mul_of_nonneg_left (penalty_sub_le hs ht
    (le_max_right (B'/A) 0) (le_max_right (B/A) 0)) (sq_nonneg A)
  apply h.trans
  rw [mul_add, mul_left_comm (A ^ 2) |t-s|, scaled_positive_part]
  apply add_le_add
  · rw [← abs_of_nonneg (sq_nonneg A), ← abs_mul,
      mul_sub, scaled_positive_part, scaled_positive_part, mul_sub]
    exact abs_max_sub_max_le_abs _ _ _
  · exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _)

theorem WaveData.cost_eq_charge (w : WaveData) (m : ℕ) :
    w.G m + w.G₂ m =
      if 3 ≤ m.primeFactorsList.length then charge w.s (w.A m) (w.B m) else 0 := by
  unfold G G₂ h ratio charge penalty
  split
  · ring
  · simp [response]

namespace Wave

def limitRatio : ℝ := (73/250) / c

lemma limitRatio_ge : 1 ≤ limitRatio := by norm_num [limitRatio, c]

lemma ratio_error : |limitRatio - ratio| ≤ 0.000000000000001 := by
  norm_num [limitRatio, ratio, d₀, c, e, gap, j, beta, abs_le]


theorem charge_upper (u v v' : ℝ) :
    charge ratio u v' ≤ charge limitRatio u v +
      (0.000000021 * u^2 + 0.000000001 * v^2 + 12500000 * (v'-v)^2) := by
  have hh := charge_sub_le ratio_ge limitRatio_ge u v v'
  have he := mul_le_mul_of_nonneg_right ratio_error (abs_nonneg (u*v))
  have h₁ : |u * (v'-v)| ≤ 0.00000002 * u^2 + 12500000 * (v'-v)^2 := by
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg (u + 25000000 * (v'-v))]
    · linarith only [sq_nonneg (u - 25000000 * (v'-v))]
  have h₂ : |u*v| ≤ (u^2 + v^2) / 2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (u+v), sq_nonneg (u-v)]
  linarith only [hh, he, h₁, h₂, sq_nonneg u, sq_nonneg v]


theorem square_upper (z z' : ℝ) :
    z'^2 ≤ z^2 + (0.00000002 * z^2 + 50000001 * (z'-z)^2) := by
  linarith only [sq_nonneg (z - 50000000 * (z'-z))]

end Wave
end SpectralChen
end
end

-- Regularity.lean
section
noncomputable section
namespace SpectralChen

def radicand (s A B : ℝ) := s^2 * A^4 + (10/3) * A^2 * max (A*B) 0
def firstMass (s A B : ℝ) := A^2 * response s (max (B/A) 0)
def secondMass (s A B : ℝ) := A^2 * response s (max (B/A) 0) ^ 2 * (5/6)

theorem firstMass_eq {s : ℝ} (hs : 1 ≤ s) (A B : ℝ) :
    firstMass s A B = 3/5 * (Real.sqrt (radicand s A B) - s*A^2) := by
  let r := max (B/A) 0
  have hr : 0 ≤ r := le_max_right _ _
  have hsp : 0 < s := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ s ^ 2 + 10*r/3 by positivity)
  have he : response s r = 3/5 * (Real.sqrt (s ^ 2 + 10*r/3) - s) := by
    unfold response
    apply (div_eq_iff (by positivity)).mpr
    linarith only [hsq]
  have hd : Real.sqrt (radicand s A B) = A^2 * Real.sqrt (s ^ 2 + 10*r/3) := by
    have h : radicand s A B = (A^2 * Real.sqrt (s ^ 2 + 10*r/3))^2 := by
      rw [mul_pow, hsq, radicand, ← scaled_positive_part]
      dsimp [r]
      ring
    rw [h, Real.sqrt_sq (by positivity)]
  change A^2 * response s r = _
  rw [he, hd]
  ring

theorem secondMass_eq {s : ℝ} (hs : 1 ≤ s) (A B : ℝ) :
    secondMass s A B = max (A*B) 0 - s * firstMass s A B := by
  rw [← scaled_positive_part, firstMass, secondMass]
  linarith only [congrArg (fun t => A^2 * t)
    (response_eq hs (le_max_right (B/A) 0))]

theorem charge_eq (s A B : ℝ) : charge s A B = firstMass s A B + secondMass s A B := by
  unfold charge penalty firstMass secondMass
  ring

theorem masses_bound {s : ℝ} (hs : 1 ≤ s) (A B : ℝ) :
    0 ≤ firstMass s A B ∧ 0 ≤ secondMass s A B ∧ charge s A B ≤ |A*B| := by
  have hf : 0 ≤ firstMass s A B :=
    mul_nonneg (sq_nonneg _) (response_nonneg hs (le_max_right _ _))
  refine ⟨hf, by unfold secondMass; positivity, ?_⟩
  rw [charge_eq, secondMass_eq hs]
  have hu := max_le (le_abs_self (A*B)) (abs_nonneg _)
  linarith only [hu, le_mul_of_one_le_left hf hs]

theorem sqrt_difference {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u-v| := by
  suffices h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Real.sqrt x - Real.sqrt y ≤ Real.sqrt |x-y| by
    rw [abs_le]
    refine ⟨?_, h u v hu hv⟩
    have h' := h v u hv hu
    rw [abs_sub_comm] at h'
    linarith only [h']
  intro x y hx hy
  rw [sub_le_iff_le_add]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt hy]
  linarith only [le_abs_self (x-y),
    mul_nonneg (Real.sqrt_nonneg |x-y|) (Real.sqrt_nonneg y)]


theorem firstMass_modulus {s : ℝ} (hs : 1 ≤ s) (A B A' B' : ℝ) :
    |firstMass s A B - firstMass s A' B'| ≤
      3/5 * (Real.sqrt |radicand s A B - radicand s A' B'| + |s*A^2 - s*A'^2|) := by
  have hn (a b : ℝ) : 0 ≤ radicand s a b := by
    unfold radicand
    have := le_max_right (a*b) (0:ℝ)
    positivity
  rw [firstMass_eq hs, firstMass_eq hs, ← mul_sub, sub_sub_sub_comm,
    abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/5)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (abs_sub _ _).trans (add_le_add_left
    (sqrt_difference (hn A B) (hn A' B')) _)

theorem firstMass_continuous {X : Type*} [TopologicalSpace X] {A B : X → ℝ}
    {s : ℝ} (hs : 1 ≤ s) (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => firstMass s (A x) (B x)) := by
  simp_rw [firstMass_eq hs, radicand]
  fun_prop

theorem secondMass_continuous {X : Type*} [TopologicalSpace X] {A B : X → ℝ}
    {s : ℝ} (hs : 1 ≤ s) (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => secondMass s (A x) (B x)) := by
  simp_rw [secondMass_eq hs]
  exact ((ha.mul hb).max continuous_const).sub
    (continuous_const.mul (firstMass_continuous hs ha hb))

open MeasureTheory Filter

theorem charge_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : X → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (ha : Measurable A) (hb : Measurable B)
    (ha₂ : Integrable (fun x => A x ^ 2) μ) (hb₂ : Integrable (fun x => B x ^ 2) μ) :
    Integrable (fun x => charge s (A x) (B x)) μ := by
  have hc : Continuous (fun p : ℝ × ℝ => charge s p.1 p.2) := by
    simp_rw [charge_eq]
    exact (firstMass_continuous hs continuous_fst continuous_snd).add
      (secondMass_continuous hs continuous_fst continuous_snd)
  have hm := hc.measurable.comp (ha.prodMk hb)
  simp only [Function.comp_def] at hm
  apply (ha₂.add hb₂).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  obtain ⟨h₁,h₂,h₃⟩ := masses_bound hs (A x) (B x)
  have h₀ : 0 ≤ charge s (A x) (B x) := by rw [charge_eq]; exact add_nonneg h₁ h₂
  rw [Real.norm_eq_abs, abs_of_nonneg h₀]
  apply h₃.trans
  simp only [Pi.add_apply]
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (A x + B x), sq_nonneg (A x - B x)]

end SpectralChen
end
end

-- IsometryProfile.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SpectralChen.Shape
open Wave

def wave (F : List ℝ → ℝ) (w : Sample) :=
  F (lengths w.1 w.2 1) / Real.sqrt (residual w.1 w.2 1)

theorem wave_product (F G : List ℝ → ℝ) :
    (fun w => wave F w * wave G w) = liftShape 1 (fun l => F l * G l) := by
  ext w
  rw [wave, wave, div_mul_div_comm, ← sq, Real.sq_sqrt (residual_nonneg zero_lt_one w),
    liftShape, div_eq_mul_inv, mul_comm]

theorem wave_X (t d : ℝ) (ht : 0 ≤ t) (w : Sample) :
    wave (fun l => X l t / Real.sqrt d) w =
      observe 1 w (stepClass 1 t) / Real.sqrt d := by
  rw [step_observation zero_lt_one ht, wave]
  ring

theorem divisor {f : Sample → ℝ} (hf : MemLp f 2 law) (u : ℝ) :
    MemLp (fun w => f w / u) 2 law := by
  simpa only [div_eq_inv_mul] using hf.const_mul u⁻¹

theorem mem_A : MemLp (wave A) 2 law := by
  unfold A
  exact (divisor (observation_mem zero_lt_one (stepClass 1 a)) (Real.sqrt a)).ae_eq
    (Eventually.of_forall fun w => (wave_X a a a_pos.le w).symm)

theorem mem_B : MemLp (wave B) 2 law := by
  unfold B
  exact (divisor (observation_mem zero_lt_one (stepClass 1 b)) (Real.sqrt a)).ae_eq
    (Eventually.of_forall fun w => (wave_X b a b_pos.le w).symm)

theorem mem_U : MemLp (wave U) 2 law := by
  unfold U
  exact (divisor (observation_mem zero_lt_one (stepClass 1 c)) (Real.sqrt c)).ae_eq
    (Eventually.of_forall fun w => (wave_X c c c_pos.le w).symm)

theorem norm_X {t d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 < d) :
    (∫ w, wave (fun l => X l t / Real.sqrt d) w ^ 2 ∂law) = t / d := by
  simp only [wave_X t d ht, div_pow, Real.sq_sqrt hd.le]
  rw [integral_div]
  simp only [sq, step_gram zero_lt_one ht ht, min_eq_right ht', min_self]

theorem norm_B : (∫ w, wave B w ^ 2 ∂law) = b/a :=
  norm_X b_pos.le (b_le.trans (by norm_num)) a_pos

theorem norm_A : (∫ w, wave A w ^ 2 ∂law) = 1 := by
  unfold A
  rw [norm_X a_pos.le (by norm_num [a]) a_pos, div_self a_pos.ne']

theorem norm_U : (∫ w, wave U w ^ 2 ∂law) = 1 := by
  unfold U
  rw [norm_X c_pos.le (by norm_num [c]) c_pos, div_self c_pos.ne']

theorem norm_AB : (∫ w, wave A w * wave B w ∂law) = 1 := by
  unfold A B
  simp only [wave_X a a a_pos.le, wave_X b a b_pos.le, div_mul_div_comm,
    Real.mul_self_sqrt a_pos.le]
  rw [integral_div, step_gram zero_lt_one a_pos.le b_pos.le, min_eq_right (show a ≤ 1 by norm_num [a]),
    min_eq_left (by norm_num [a,b,gap]), div_self a_pos.ne']


def longProfileAt (e t : ℝ) :=
  (Iic e).indicator (fun t => alpha - beta*t) t - j * step c t

theorem mem_long (e : ℝ) : MemLp (longProfileAt e) 2 (seg 1) := by
  have hm : MemLp (fun t => alpha - beta*t) 2 (seg 1) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    exact (show Continuous (fun t : ℝ => (alpha - beta*t)^2) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  exact (hm.indicator measurableSet_Iic.nullMeasurableSet).sub
    ((step_mem 1 c).const_mul j)

private theorem affine_integral {u p q : ℝ} (hu : 0 ≤ u) :
    (∫ t, p - q*t ∂seg u) = p*u - q*u^2/2 := by
  rw [seg, ← intervalIntegral.integral_of_le hu, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) ((show Continuous (fun t => q*t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

def longRampAt (e u : ℝ) := (alpha-beta*e) * ramp (u+e) + beta/2 * ramp (u+e)^2 - j * ramp (u+c)

theorem primitive_long {e : ℝ} (he : 0 < e) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ⟪stepClass 1 t, (mem_long e).toLp _⟫ = -longRampAt e (-t) + (alpha*e-beta*e^2/2-j*c) := by
  rw [step_inner, min_eq_right ht.2]
  have hi : Integrable (fun u => alpha - beta*u) (seg t) :=
    (show Continuous (fun u : ℝ => alpha - beta*u) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hj := ((step_mem t c).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).const_mul j
  unfold longProfileAt
  rw [integral_sub (hi.indicator measurableSet_Iic) hj, integral_const_mul, step, seg,
    setIntegral_indicator measurableSet_Iic, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, Ioc_inter_Iic, setIntegral_const, Real.volume_real_Ioc]
  change (∫ u, alpha-beta*u ∂seg (min t e)) - j * (max (min t c - 0) 0 • (1:ℝ)) = _
  rw [affine_integral (le_min ht.1 he.le), sub_zero, max_eq_left (le_min ht.1 c_pos.le),
    smul_eq_mul, mul_one]
  have hr (u : ℝ) : ramp (-t+u) = u - min t u := by
    simp only [ramp, min_def, max_def]
    split_ifs <;> linarith
  rw [longRampAt, hr, hr]
  ring

def numeratorAt (e : ℝ) (l : List ℝ) :=
  (alpha-beta*e)*X l e + beta/2*Y l e - j*X l c

def columnAt (e : ℝ) (l : List ℝ) := numeratorAt e l / Real.sqrt c

theorem wave_long {e : ℝ} (he₀ : 0 < e) (w : Sample) :
    wave (numeratorAt e) w = observe 1 w ((mem_long e).toLp _) := by
  rw [observe_apply]
  have he : stopped w.1 w.2 1 (fun t => ⟪stepClass 1 t, (mem_long e).toLp _⟫) =
      stopped w.1 w.2 1 (fun t => -longRampAt e (0-t)) := by
    apply stopped_congr _ _ zero_le_one (c := alpha*e-beta*e^2/2-j*c)
    intro t ht
    rw [zero_sub, primitive_long he₀ t ht]
  rw [he, stopped_difference, wave]
  have hd (φ ψ : ℝ → ℝ) (l : List ℝ) :
      diff (fun u => φ u - ψ u) l 0 = diff φ l 0 - diff ψ l 0 := by
    simp_rw [show (fun u => φ u - ψ u) = fun u => φ u + (-1)*ψ u by ext; ring,
      diff_add, diff_smul]
    ring
  unfold longRampAt
  simp only [hd, diff_add, diff_smul, numeratorAt, X, Y]
  rw [diff_shift ramp, diff_shift ramp, diff_shift (fun t => ramp t ^ 2)]
  simp

theorem column_observation {e : ℝ} (he : 0 < e) (w : Sample) :
    wave (columnAt e) w = observe 1 w ((mem_long e).toLp _) / Real.sqrt c := by
  rw [← wave_long he]
  unfold wave columnAt
  ring

theorem mem_column {e : ℝ} (he : 0 < e) : MemLp (wave (columnAt e)) 2 law :=
  (divisor (observation_mem zero_lt_one ((mem_long e).toLp _)) (Real.sqrt c)).ae_eq
    (Eventually.of_forall fun w => (column_observation he w).symm)

theorem mem_V : MemLp (wave V) 2 law := mem_column (c_pos.trans_le c_le_e)

def longProfile := longProfileAt e
def longRamp := longRampAt e

def normAt (e : ℝ) := (alpha^2*e - alpha*beta*e^2 + beta^2*e^3/3 -
  2*j*alpha*c + j*beta*c^2 + j^2*c) / c

private theorem integral_quad {e : ℝ} (he : 0 ≤ e) :
    (∫ t, (alpha-beta*t)^2 ∂seg e) = alpha^2*e-alpha*beta*e^2+beta^2*e^3/3 := by
  have hi (f : ℝ → ℝ) (h : Continuous f) : Integrable f (seg e) :=
    h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp (x : ℝ) : (alpha-beta*x)^2 = (alpha^2 - (2*alpha*beta)*x) + beta^2*x^2 := by ring
  simp_rw [hp]
  rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)), affine_integral he,
    integral_const_mul, seg, ← intervalIntegral.integral_of_le he, integral_pow]
  norm_num
  ring

theorem norm_column {e : ℝ} (hc : c ≤ e) (he : e ≤ 1) :
    (∫ w, wave (columnAt e) w ^ 2 ∂law) = normAt e := by
  simp_rw [column_observation (c_pos.trans_le hc), div_pow, Real.sq_sqrt c_pos.le]
  rw [integral_div]
  have h := gram zero_lt_one (mem_long e) (mem_long e)
  simp only [← sq] at h
  rw [h, normAt]
  congr 1
  let P := fun t : ℝ => (alpha-beta*t)^2
  let Q := fun t : ℝ => (j^2-2*j*alpha) - (-2*j*beta)*t
  have hsplit (t : ℝ) : longProfileAt e t ^ 2 =
      (Iic e).indicator P t + (Iic c).indicator Q t := by
    by_cases ht : t ≤ c
    · simp [longProfileAt, step, P, Q, ht, ht.trans hc]; ring
    · by_cases ht' : t ≤ e <;> simp [longProfileAt, step, P, Q, ht, ht']
  have hp : Integrable P (seg 1) := (show Continuous P by unfold P; fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hq : Integrable Q (seg 1) := (show Continuous Q by unfold Q; fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  simp_rw [hsplit]
  rw [integral_add (hp.indicator measurableSet_Iic) (hq.indicator measurableSet_Iic),
    seg, setIntegral_indicator measurableSet_Iic, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, Ioc_inter_Iic, inf_eq_right.mpr he,
    inf_eq_right.mpr (show c ≤ 1 by norm_num [c])]
  change (∫ t, (alpha-beta*t)^2 ∂seg e) +
    (∫ t, (j^2-2*j*alpha) - (-2*j*beta)*t ∂seg c) = _
  rw [integral_quad (c_pos.le.trans hc), affine_integral c_pos.le]
  ring

def K := normAt e

theorem norm_V : (∫ w, wave V w ^ 2 ∂law) = K :=
  norm_column c_le_e (by norm_num [e,gap])

theorem norm_UV : (∫ w, wave U w * wave V w ∂law) = 1 := by
  change (∫ w, wave U w * wave (columnAt e) w ∂law) = 1
  unfold U
  have he := c_pos.trans_le c_le_e
  simp_rw [column_observation he, wave_X c c c_pos.le, div_mul_div_comm, Real.mul_self_sqrt c_pos.le]
  rw [integral_div, isometry zero_lt_one, primitive_long he c ⟨c_pos.le, by norm_num [c]⟩]
  norm_num [longRampAt, ramp, alpha, beta, e, gap, c, j]

end SpectralChen.Shape
end
end

-- MellinProfiles.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Wave

def hatA (s : ℝ) := (Real.sqrt a : ℂ)⁻¹ * ramp a s
def hatB (s : ℝ) := (Real.sqrt a : ℂ)⁻¹ * ramp b s
def hatU (s : ℝ) := (Real.sqrt c : ℂ)⁻¹ * ramp c s
def hatV (s : ℝ) := (Real.sqrt c : ℂ)⁻¹ *
  ((((alpha-beta*e:ℝ):ℂ) * ramp e s + (beta:ℂ) * curve e s) + (-(j:ℂ)) * ramp c s)

theorem hatA_integrable : Integrable hatA := (ramp_integrable a).const_mul _
theorem hatB_integrable : Integrable hatB := (ramp_integrable b).const_mul _
theorem hatU_integrable : Integrable hatU := (ramp_integrable c).const_mul _
theorem hatV_integrable : Integrable hatV :=
  ((((ramp_integrable e).const_mul ((alpha-beta*e:ℝ):ℂ)).add
    ((curve_integrable e).const_mul (beta:ℂ))).add
    ((ramp_integrable c).const_mul (-(j:ℂ)))).const_mul _

lemma inverse_sum {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    inverse (fun s => f s+g s) x = inverse f x + inverse g x := by
  unfold inverse
  simp only [add_mul]
  rw [contour_add (inverse_integrable hf x) (inverse_integrable hg x)]

lemma inverse_scale (u : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    inverse (fun s => u*f s) x = u*inverse f x := by
  unfold inverse
  simp only [mul_assoc]
  rw [contour_mul]

theorem hatA_inverse {x : ℝ} (_hx : 0 ≤ x) : inverse hatA x = (Cut.pA.phi x : ℂ) := by
  unfold hatA
  rw [inverse_scale,inverse,ramp_inverse]
  simp [Cut.pA,Cut.linear,div_eq_mul_inv,mul_comm]

theorem hatB_inverse {x : ℝ} (_hx : 0 ≤ x) : inverse hatB x = (Cut.pB.phi x : ℂ) := by
  unfold hatB
  rw [inverse_scale,inverse,ramp_inverse]
  simp [Cut.pB,Cut.linear,div_eq_mul_inv,mul_comm]

theorem hatU_inverse {x : ℝ} (_hx : 0 ≤ x) : inverse hatU x = (Cut.pU.phi x : ℂ) := by
  unfold hatU
  rw [inverse_scale,inverse,ramp_inverse]
  simp [Cut.pU,Cut.linear,div_eq_mul_inv,mul_comm]

theorem hatV_inverse {x : ℝ} (hx : 0 ≤ x) : inverse hatV x = (Cut.pV.phi x : ℂ) := by
  unfold hatV
  have h₁ := (ramp_integrable e).const_mul ((alpha-beta*e:ℝ):ℂ)
  have h₂ := (curve_integrable e).const_mul (beta:ℂ)
  have h₃ := (ramp_integrable c).const_mul (-(j:ℂ))
  have h12 : Integrable (fun s => ((alpha-beta*e:ℝ):ℂ)*ramp e s + (beta:ℂ)*curve e s) :=
    h₁.add h₂
  rw [inverse_scale,inverse_sum h12 h₃,inverse_sum h₁ h₂,
    inverse_scale,inverse_scale,inverse_scale]
  unfold inverse
  rw [ramp_inverse,curve_inverse (c_pos.le.trans c_le_e) hx,ramp_inverse]
  simp only [Cut.pV]
  push_cast
  ring

lemma sqrt_sq {r : ℝ} (hr : 0 < r) (x : ℂ) :
    (Real.sqrt r : ℂ)⁻¹*((Real.sqrt r : ℂ)⁻¹*x) = x/(r:ℂ) := by
  rw [← mul_assoc,← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt hr.le,
    mul_comm,div_eq_mul_inv]

theorem pairAA : Pair hatA hatA 1 := by
  have h := ((rr a_pos.le a_pos.le le_rfl).scale_left (Real.sqrt a : ℂ)⁻¹).scale_right
    (Real.sqrt a : ℂ)⁻¹
  rw [sqrt_sq a_pos,div_self (by exact_mod_cast a_pos.ne')] at h
  exact h

theorem pairAB : Pair hatA hatB 1 := by
  have h := ((rr a_pos.le b_pos.le (by norm_num [a,b,gap])).scale_left
    (Real.sqrt a : ℂ)⁻¹).scale_right (Real.sqrt a : ℂ)⁻¹
  rw [sqrt_sq a_pos,div_self (by exact_mod_cast a_pos.ne')] at h
  exact h

theorem pairUU : Pair hatU hatU 1 := by
  have h := ((rr c_pos.le c_pos.le le_rfl).scale_left (Real.sqrt c : ℂ)⁻¹).scale_right
    (Real.sqrt c : ℂ)⁻¹
  rw [sqrt_sq c_pos,div_self (by exact_mod_cast c_pos.ne')] at h
  exact h

theorem pairBB : Pair hatB hatB ((b/a:ℝ):ℂ) := by
  have h := ((rr b_pos.le b_pos.le le_rfl).scale_left (Real.sqrt a : ℂ)⁻¹).scale_right
    (Real.sqrt a : ℂ)⁻¹
  rw [sqrt_sq a_pos] at h
  rw [Complex.ofReal_div]
  exact h

lemma rr_rev {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    Pair (ramp x) (ramp y) y := by
  have hh := pair_ramp (ramp_integrable x) hy
  rw [inverse,inverse,ramp_inverse,ramp_inverse,sub_zero,max_eq_left (hy.trans h),
    max_eq_left (sub_nonneg.mpr h),← Complex.ofReal_sub,sub_sub_cancel] at hh
  exact hh

def rawHat (s : ℝ) :=
  (((alpha-beta*e:ℝ):ℂ) * ramp e s + (beta:ℂ) * curve e s) + (-(j:ℂ)) * ramp c s

def combine (x y z : ℂ) := ((alpha-beta*e:ℝ):ℂ)*x + (beta:ℂ)*y + (-(j:ℂ))*z

lemma right_comb {f : ℝ → ℂ} {x y z : ℂ} (h : Pair f (ramp e) x)
    (h' : Pair f (curve e) y) (h'' : Pair f (ramp c) z) :
    Pair f rawHat (combine x y z) :=
  ((h.scale_right _).add_right (h'.scale_right _)).add_right (h''.scale_right _)

lemma left_comb {f : ℝ → ℂ} {x y z : ℂ} (h : Pair (ramp e) f x)
    (h' : Pair (curve e) f y) (h'' : Pair (ramp c) f z) :
    Pair rawHat f (combine x y z) :=
  ((h.scale_left _).add_left (h'.scale_left _)).add_left (h''.scale_left _)

theorem pairUV : Pair hatU hatV 1 := by
  have he := c_pos.le.trans c_le_e
  have h := ((right_comb (rr c_pos.le he c_le_e) (rc c_pos.le c_le_e)
    (rr c_pos.le c_pos.le le_rfl)).scale_left (Real.sqrt c : ℂ)⁻¹).scale_right (Real.sqrt c : ℂ)⁻¹
  rw [sqrt_sq c_pos] at h
  convert h using 1 <;> try rfl
  unfold combine alpha
  push_cast
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast c_pos.ne'
  field_simp
  ring

theorem pairVV : Pair hatV hatV (Shape.K:ℂ) := by
  have he := c_pos.le.trans c_le_e
  have h₁ := right_comb (rr he he le_rfl) (rc he le_rfl) (rr_rev c_pos.le c_le_e)
  have h₂ := right_comb (cr he he le_rfl) (cc he) (cr he c_pos.le c_le_e)
  have h₃ := right_comb (rr c_pos.le he c_le_e) (rc c_pos.le c_le_e)
    (rr c_pos.le c_pos.le le_rfl)
  have h := ((left_comb h₁ h₂ h₃).scale_left
    (Real.sqrt c : ℂ)⁻¹).scale_right (Real.sqrt c : ℂ)⁻¹
  rw [sqrt_sq c_pos] at h
  convert h using 1 <;> try rfl
  unfold combine Shape.K Shape.normAt
  push_cast
  ring

end SpectralChen.Mellin
end
end

-- MellinMean.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def R₀ (t : ℝ) (x y : ℂ) := (1+(t:ℂ)*B x y)/Zp t x y

lemma Local.R₀_delta {t : ℝ} {x y : ℂ} (h : Local t x y) :
    ‖R₀ t x y - 1‖ ≤ 4*t^2*‖S x y‖ := by
  have hid : R₀ t x y-1 = -(t:ℂ)^2*S x y*(x*y)/D t x y := by
    rw [R₀,Zp,div_div_eq_mul_div,div_sub_one h.D_ne]
    unfold D S B
    ring
  rw [hid,norm_div,norm_mul,norm_mul,norm_neg,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg h.nonneg]
  apply (div_le_iff₀ (by linarith [h.D_lower] : 0 < ‖D t x y‖)).mpr
  have hxy : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.left).trans h.right
  calc
    _ ≤ t^2*‖S x y‖ := mul_le_of_le_one_right (by positivity) hxy
    _ = 4*t^2*‖S x y‖*(1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.D_lower (by positivity)

def meanTerm (N : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1 else R₀ (1/p.val) (phase p u) (phase p v)
def meanTail (N : ℕ) (u v : ℂ) := ∏' p, meanTerm N u v p
def meanResidue (N : ℕ) (u v : ℂ) := (Kernel.single u v).part N * meanTail N u v
def raw₀ (N : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1 else 1 + Bp p u v / p
def K₀ (N : ℕ) (u v : ℂ) := (N.totient:ℂ) / N * ∏' p, raw₀ N u v p

variable {N : ℕ} {u v : ℂ}

lemma mean_bound (N : ℕ) (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (p : Nat.Primes) :
    ‖meanTerm N u v p-1‖ ≤ Kernel.major p := by
  have h := phase_local p.prop.two_le hu hv
  unfold meanTerm Kernel.major
  split
  · simp only [sub_self,norm_zero]; positivity
  apply h.R₀_delta.trans
  apply le_trans (mul_le_mul_of_nonneg_left h.S_bound (by positivity))
  rw [div_pow,one_pow]
  linarith only [show 0 ≤ 1/(p:ℝ)^2 by positivity]

lemma mean_multipliable (N : ℕ) (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    Multipliable (meanTerm N u v) := by
  have hs := Kernel.major_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (mean_bound N hu hv)
  simpa using multipliable_one_add_of_summable hs

theorem mean_vertical : ∀ᶠ N : ℕ in atTop, ∀ u v : ℂ, 0 ≤ u.re → 0 ≤ v.re →
    ‖meanResidue N u v‖ ≤ Kernel.lineBound N * Kernel.tailConstant := by
  filter_upwards [Kernel.part_vertical] with N hN
  intro u v hu hv
  rw [meanResidue,norm_mul]
  have h := hN (.single u v) ⟨hu,hv⟩
  apply mul_le_mul h _ (norm_nonneg _) ((norm_nonneg _).trans h)
  apply le_of_tendsto (Tendsto.norm (mean_multipliable N hu hv).hasProd)
  filter_upwards with s
  apply (Kernel.prod_norm s _).trans
  exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun p _ => mean_bound N hu hv p).trans
    (Kernel.major_summable.sum_le_tsum s (by intros; unfold Kernel.major; positivity)))

theorem mean_product (hN : N ≠ 0) (hu : 0 < u.re) (hv : 0 < v.re) :
    HasProd (fun p => raw₀ N u v p * tot N p) (meanResidue N u v * Z u v) := by
  have ha := primes_of_modulus hN (fun p => A (1/p) (phase p u) (phase p v))
  have hb := (mean_multipliable N hu.le hv.le).hasProd
  apply ((ha.mul hb).mul (Z_product hu hv)).congr_fun
  intro p
  have h := phase_local p.prop.two_le hu.le hv.le
  by_cases hp : p.val ∣ N
  · simp only [raw₀,tot,meanTerm,hp,ite_true,one_mul,mul_one,h.A_cancel]
    simp
  · simp only [raw₀,tot,meanTerm,hp,ite_false,one_mul,mul_one,R₀,div_mul_cancel₀ _ h.Zp_ne,Bp]
    simp [div_eq_mul_inv,mul_comm]

theorem K₀_eq (hN : N ≠ 0) (hu : 0 < u.re) (hv : 0 < v.re) :
    K₀ N u v = meanResidue N u v * Z u v := by
  have h : (N.totient:ℂ)/N ≠ 0 := div_ne_zero
    (by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN)).ne')
    (by exact_mod_cast hN)
  have hc := (mean_product hN hu hv).div₀ (tot_product hN) h
  have heq := hc.congr_fun (g := raw₀ N u v)
    (fun p => (mul_div_cancel_right₀ _ (tot_ne N p)).symm)
  rw [K₀,heq.tprod_eq,mul_div_cancel₀ _ h]

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}

theorem mean_limit {a b : ι → ℂ} (h : Tendsto n l atTop)
    (ha : ∀ᶠ i in l, Central (Real.log (n i)) (a i))
    (hb : ∀ᶠ i in l, Central (Real.log (n i)) (b i)) :
    Tendsto (fun i => meanResidue (n i) (a i) (b i)) l (𝓝 1) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)
  have hc (p : Nat.Primes) : Tendsto (fun i => meanTerm (n i) (a i) (b i) p-1) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun i => 4*(1/(p:ℝ))^2*16*Real.log p^2/Real.log (n i))
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [ha,hb,hl.eventually (eventually_gt_atTop 0)] with i hi hj ht
      change 0 < Real.log (n i) at ht
      unfold meanTerm
      split
      · rw [sub_self,norm_zero]; positivity
      apply (phase_local p.prop.two_le hi.1 hj.1).R₀_delta.trans
      apply le_trans (mul_le_mul_of_nonneg_left (center_S p ht hi hj) (by positivity))
      exact le_of_eq (by ring)
    · exact tendsto_const_nhds.div_atTop hl
  have hd := tendsto_tprod_one_add_of_dominated_convergence
    (f := fun i p => meanTerm (n i) (a i) (b i) p - 1) (g := fun _ => 0)
    Kernel.major_summable hc ((ha.and hb).mono fun i hi => mean_bound (n i) hi.1.1 hi.2.1)
  have he := Kernel.part_limit (K := fun i => .single (a i) (b i)) h (ha.and hb)
  simpa [meanResidue,meanTail] using he.mul hd

theorem K₀_limit (h : Tendsto n l atTop) (s t : ℝ) :
    Tendsto (fun i => (Real.log (n i) : ℂ)*K₀ (n i) (shift (n i) s) (shift (n i) t))
      l (𝓝 (form s t)) := by
  have ht := (mean_limit h (shift_small h s) (shift_small h t)).mul (shift_Z h s t)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 1)] with i hn
  rw [K₀_eq (by omega) (shift_pos hn s) (shift_pos hn t)]
  ring

end SpectralChen.Mellin
end
end

-- MellinForced.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def forced (r : ℕ) (u v : ℂ) :=
  ∏ p ∈ r.primeFactors, star (1/p) (phase p u) (phase p v)

def forcedResidue (N r : ℕ) (u v : ℂ) :=
  (Kernel.single u v).part N *
    (Kernel.single u v).tail (fun p => p ∣ N ∨ p ∣ r) * forced r u v

def rawStar (N r : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ r then Bp p u v / ((p:ℂ)-1) else raw₁ N u v p

variable {N r : ℕ} {u v : ℂ}

lemma coprime_skip (hc : r.Coprime N) {p : ℕ} (hp : p.Prime) (hr : p ∣ r) : ¬p ∣ N := by
  intro h
  have ht : p ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd hr h
  exact hp.ne_one (Nat.eq_one_of_dvd_one ht)

theorem forced_product (hN : N ≠ 0) (he : 2 ∣ N) (hr : r ≠ 0) (hc : r.Coprime N)
    (hu : 0 < u.re) (hv : 0 < v.re) :
    HasProd (rawStar N r u v)
      (forcedResidue N r u v * Z u v * (singularSeries N : ℂ)) := by
  let k := Kernel.single u v
  have ha := primes_of_modulus hN (fun p => k.excluded p)
  have hb := (Kernel.term_multipliable (k := k) ⟨hu.le,hv.le⟩
    (fun p => p ∣ N ∨ p ∣ r)).hasProd
  have hd := primes_of_modulus hr (fun p => star (1/p) (phase p u) (phase p v))
  apply ((((ha.mul hb).mul hd).mul (Z_product hu hv)).mul (series_product hN he)).congr_fun
  intro p
  have h := phase_local p.prop.two_le hu.le hv.le
  by_cases hp : p.val ∣ N
  · have hn : ¬p.val ∣ r := fun ht => coprime_skip hc p.prop ht hp
    simp only [rawStar,raw₁,k,Kernel.term,seriesFactor,hp,hn,ite_true,ite_false,
      true_or,not_true_eq_false,and_false,mul_one,Kernel.excluded,h.A_cancel,
      mul_inv_cancel₀ h.one_sub_ne]
  have hodd := prime_odd he hp
  have ht : 1/(p:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hodd)
  by_cases hn : p.val ∣ r
  · simp only [rawStar,Bp,k,Kernel.term,seriesFactor,hp,hn,ite_true,ite_false,
      or_true,not_true_eq_false,and_false,one_mul,h.star_cancel ht,recast]
  · simp only [rawStar,raw₁,Bp,k,Kernel.term,seriesFactor,hp,hn,hodd,ite_true,ite_false,
      or_self,not_false_eq_true,and_self,one_mul,mul_one,Kernel.away,h.R₁_cancel ht,recast]

def smallPrimeConstant := ∏ p ∈ Finset.range 5184, max 1 (5184/(p:ℝ))

theorem forced_bound (he : 2 ∣ N) (hr : Squarefree r) (hc : r.Coprime N)
    (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    ‖forced r u v‖^2 * r ≤ smallPrimeConstant := by
  rw [forced,norm_prod,← Finset.prod_pow]
  have heq : (r:ℝ) = ∏ p ∈ r.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hr]
  rw [heq,← Finset.prod_mul_distrib]
  let f (p : ℕ) := max 1 (5184/(p:ℝ))
  have h1 (p : ℕ) : 1 ≤ f p := le_max_left _ _
  have h0 (p : ℕ) : 0 ≤ f p := zero_le_one.trans (h1 p)
  calc
    _ ≤ ∏ p ∈ r.primeFactors, f p := by
      refine Finset.prod_le_prod₀ (by intros; positivity) ?_
      intro p hp
      have ht := Nat.prime_of_mem_primeFactors hp
      have hno := coprime_skip hc ht (Nat.dvd_of_mem_primeFactors hp)
      have hodd : 2 < p := lt_of_le_of_ne ht.two_le (by rintro hh; exact hno (hh ▸ he))
      have hpl : 1/(p:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hodd)
      have hpos : 0 < (p:ℝ) := by exact_mod_cast ht.pos
      apply le_trans _ (le_max_right _ _)
      calc
        _ ≤ (72*(1/(p:ℝ)))^2*p := by
          gcongr
          exact (phase_local ht.two_le hu hv).star_bound hpl
        _ = _ := by field_simp; ring
    _ = ∏ p ∈ r.primeFactors.filter (· < 5184), f p := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro p hp hn
      have hp' : (5184:ℝ) ≤ p := by
        exact_mod_cast not_lt.mp (fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩))
      exact max_eq_left ((div_le_one (by linarith : 0 < (p:ℝ))).mpr hp')
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => h0 p) (fun p _ _ => h1 p)


def KStar (N r : ℕ) (u v : ℂ) := ∏' p, rawStar N r u v p

lemma forced_norm (he : 2 ∣ N) (hr : Squarefree r) (hc : r.Coprime N)
    (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    ‖forced r u v‖ ≤ Real.sqrt (smallPrimeConstant / r) := by
  have h := forced_bound he hr hc hu hv
  have ht : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr.ne_zero
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ ht).mpr h)

theorem KStar_limit {ι : Type*} {l : Filter ι} {n d : ι → ℕ}
    (h : Tendsto n l atTop) (hd : Tendsto d l atTop)
    (he : ∀ᶠ i in l, 2 ∣ n i ∧ Squarefree (d i) ∧ (d i).Coprime (n i)) (s t : ℝ) :
    Tendsto (fun i => (Real.log (n i) : ℂ) *
      KStar (n i) (d i) (shift (n i) s) (shift (n i) t) / singularSeries (n i)) l (𝓝 0) := by
  let k (i : ι) := Kernel.single (shift (n i) s) (shift (n i) t)
  have hh : ∀ᶠ i in l, (k i).Small (Real.log (n i)) := (shift_small h s).and (shift_small h t)
  have ha := Kernel.part_limit h hh
  have hb := Kernel.tail_limit (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h))
    hh (fun i p => p ∣ n i ∨ p ∣ d i)
  have hf : Tendsto (fun i => forced (d i) (shift (n i) s) (shift (n i) t)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hm : Tendsto (fun i => smallPrimeConstant/(d i:ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
    apply squeeze_zero' (g := fun i => Real.sqrt (smallPrimeConstant/(d i:ℝ)))
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [he,hh] with i hi hk
      exact forced_norm hi.1 hi.2.1 hi.2.2 hk.1.1 hk.2.1
    · simpa using hm.sqrt
  have hc := (((ha.mul hb).mul hf).mul (shift_Z h s t))
  rw [mul_zero,zero_mul] at hc
  apply hc.congr'
  filter_upwards [he,h.eventually (eventually_gt_atTop 1)] with i hi hn
  rw [KStar,(forced_product (by omega) hi.1 hi.2.1.ne_zero hi.2.2
    (shift_pos hn s) (shift_pos hn t)).tprod_eq,← mul_assoc _ _ (singularSeries _ : ℂ),
    mul_div_cancel_right₀ _ (series_ne _),forcedResidue]
  unfold k
  ring

end SpectralChen.Mellin
end
end
