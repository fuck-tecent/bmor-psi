import Conjectures.Goldbach.ZwsSpectral.EnergyGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Conjectures.Goldbach.ZwsSpectral.IsometryCutoffGroup
import Conjectures.Goldbach.ZwsSpectral.IsometryVarianceGroup
import Mathlib.Data.List.Sort

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- Budget.lean
section
noncomputable section
namespace SpectralChen.Wave
open MeasureTheory

section Displacement

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem shifted_charge {u v v' : X → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ) (hv : Integrable (fun x => v x ^ 2) μ)
    (hd : Integrable (fun x => (v' x - v x) ^ 2) μ)
    (hp : Integrable (fun x => charge limitRatio (u x) (v x)) μ)
    (hp' : Integrable (fun x => charge ratio (u x) (v' x)) μ)
    (hA : (∫ x, u x ^ 2 ∂μ) ≤ 1) (hB : (∫ x, v x ^ 2 ∂μ) ≤ 4)
    (hdiff : (∫ x, (v' x - v x) ^ 2 ∂μ) ≤ gap / a)
    (hcert : (∫ x, charge limitRatio (u x) (v x) ∂μ) ≤ 0.08449 + 0.04312) :
    (∫ x, charge ratio (u x) (v' x) ∂μ) < 0.12762 := by
  have h₁ := hu.const_mul (0.000000021 : ℝ)
  have h₂ := hv.const_mul (0.000000001 : ℝ)
  have h₃ := hd.const_mul (12500000 : ℝ)
  have h := integral_mono hp' (hp.add ((h₁.add h₂).add h₃))
    (fun x => charge_upper (u x) (v x) (v' x))
  simp only [Pi.add_apply] at h
  erw [integral_add hp ((h₁.add h₂).add h₃), integral_add (h₁.add h₂) h₃,
    integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_const_mul] at h
  norm_num [gap, a] at hdiff
  linarith only [hA, hB, hdiff, hcert, h]

theorem shifted_square {z z' : X → ℝ}
    (hz : Integrable (fun x => z x ^ 2) μ) (hz' : Integrable (fun x => z' x ^ 2) μ)
    (hd : Integrable (fun x => (z' x - z x) ^ 2) μ)
    (hdiff : (∫ x, (z' x - z x) ^ 2 ∂μ) ≤ alpha ^ 2 * gap / c)
    (hcert : (∫ x, z x ^ 2 ∂μ) ≤ 0.06925284) :
    (∫ x, z' x ^ 2 ∂μ) < 0.06926 := by
  have h₁ := hz.const_mul (0.00000002 : ℝ)
  have h₂ := hd.const_mul (50000001 : ℝ)
  have h := integral_mono hz' (hz.add (h₁.add h₂)) (fun x => square_upper (z x) (z' x))
  simp only [Pi.add_apply] at h
  erw [integral_add hz (h₁.add h₂), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul] at h
  norm_num [alpha, j, beta, gap, c] at hdiff
  linarith only [hdiff, hcert, h]

end Displacement

def secondDensity (x : ℝ) : ℝ := a * penalty ratio (x/a) / (x * (1-x))

lemma ab_le : a ≤ b := by norm_num [a, b, gap]

lemma secondDomain {x : ℝ} (hx : x ∈ Set.Icc a b) : 0 < x ∧ 0 < 1-x ∧ b ≤ 1-x := by
  have hx' := hx.2
  exact ⟨a_pos.trans_le hx.1, by linarith [b_le], by linarith [b_le]⟩

theorem secondDensity_eq {x : ℝ} (hx : x ∈ Set.Icc a b) :
    secondDensity x =
      charge ratio (A [x,1-x]) (B [x,1-x]) / (x * (1-x)) := by
  obtain ⟨h₁, h₂⟩ := two_factor_reading hx.1 hx.2 (secondDomain hx).2.2
  have h₃ : A [x,1-x] ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at h₁
    exact a_pos.ne h₁
  have h₄ : B [x,1-x] / A [x,1-x] = x / a := by
    conv_rhs => rw [← h₂, ← h₁]
    field_simp
  unfold secondDensity charge
  rw [h₄, h₁, max_eq_left (div_nonneg (secondDomain hx).1.le a_pos.le)]

theorem secondDensity_lower {x : ℝ} (hx : x ∈ Set.Icc a b) :
    c / d₀ ≤ secondDensity x := by
  obtain ⟨hx₀, hx₁, _⟩ := secondDomain hx
  have hs : 0 < ratio := lt_of_lt_of_le zero_lt_one ratio_ge
  have hp : x/a/ratio ≤ penalty ratio (x/a) :=
    (response_cost ratio_ge (div_nonneg hx₀.le a_pos.le)).1
  have he : c / d₀ = 1 / ratio := by simp [ratio]
  rw [secondDensity, he, le_div_iff₀ (mul_pos hx₀ hx₁)]
  calc
    _ ≤ 1 / ratio * x := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg x]
    _ = a * (x/a/ratio) := by
      have ha := a_pos.ne'
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hp a_pos.le

theorem secondDensity_continuous : ContinuousOn secondDensity (Set.Icc a b) := by
  have hs : 0 < ratio := lt_of_lt_of_le zero_lt_one ratio_ge
  have hh : Continuous (fun x : ℝ => response ratio (x/a)) := by
    unfold response
    have hx : Continuous (fun x : ℝ => x/a) := continuous_id.div_const _
    exact (continuous_const.mul hx).div
      ((continuous_const.add ((continuous_const.mul hx).div_const _)).sqrt.add continuous_const)
      (fun _ => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hs).ne')
  have hp : Continuous (fun x : ℝ => penalty ratio (x/a)) := by
    unfold penalty
    exact hh.add ((hh.pow 2).mul continuous_const)
  unfold secondDensity
  apply ContinuousOn.div (continuous_const.mul hp).continuousOn
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  intro x hx
  exact (mul_pos (secondDomain hx).1 (secondDomain hx).2.1).ne'

theorem second_integral_exceeds : c < ∫ x in a..b, secondDensity x := by
  have hint : IntervalIntegrable secondDensity volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc ab_le secondDensity_continuous
  have hm := intervalIntegral.integral_mono_on ab_le
    (intervalIntegrable_const (c := c/d₀)) hint (fun _ hx => secondDensity_lower hx)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
  exact second_layer_exceeds.trans_le hm

end SpectralChen.Wave
end
end

-- EndpointProfiles.lean
section
noncomputable section
open MeasureTheory Set Filter
namespace SpectralChen.Endpoint
open Wave Shape

def b₀ : ℝ := 2/5
def e₀ : ℝ := 7/20
def B₀ (l : List ℝ) := X l b₀ / Real.sqrt a
def V₀ := columnAt e₀

lemma b₀_pos : 0 < b₀ := by norm_num [b₀]
lemma e₀_pos : 0 < e₀ := by norm_num [e₀]

theorem mem_B₀ : MemLp (wave B₀) 2 law :=
  (divisor (observation_mem zero_lt_one (stepClass 1 b₀)) (Real.sqrt a)).ae_eq
    (Eventually.of_forall fun w => (wave_X b₀ a b₀_pos.le w).symm)

theorem mem_V₀ : MemLp (wave V₀) 2 law := mem_column e₀_pos

theorem norm_B₀ : (∫ w, wave B₀ w ^ 2 ∂law) = 4 := by
  unfold B₀
  rw [norm_X b₀_pos.le (by norm_num [b₀]) a_pos]
  norm_num [b₀,a]

theorem norm_V₀ : (∫ w, wave V₀ w ^ 2 ∂law) = normAt e₀ :=
  norm_column (by norm_num [c,e₀]) (by norm_num [e₀])

private theorem distance {f g : ℝ → ℝ} (hf : MemLp f 2 (seg 1)) (hg : MemLp g 2 (seg 1))
    {d : ℝ} (hd : 0 < d) :
    (∫ w, (observe 1 w (hf.toLp _) / Real.sqrt d -
      observe 1 w (hg.toLp _) / Real.sqrt d)^2 ∂law) = (∫ t, (f t - g t)^2 ∂seg 1) / d := by
  simp_rw [← sub_div, ← map_sub, ← MemLp.toLp_sub, div_pow, Real.sq_sqrt hd.le]
  rw [integral_div]
  simpa only [Pi.sub_apply, ← sq] using congrArg (fun r => r / d)
    (gram zero_lt_one (hf.sub hg) (hf.sub hg))

private theorem strip_integral {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) (p : ℝ → ℝ) :
    (∫ t, ((Iic u).indicator p t - (Iic v).indicator p t)^2 ∂seg 1) =
      ∫ t in Ioc u v, (p t)^2 := by
  · have hr (t : ℝ) : ((Iic u).indicator p t - (Iic v).indicator p t)^2 =
        (Ioc u v).indicator (fun t => p t ^ 2) t := by
      by_cases h : t ≤ u
      · simp [h, h.trans huv, Set.indicator, not_lt.mpr h]
      · simp [h, Set.indicator, lt_of_not_ge h]
    simp_rw [hr]
    rw [seg, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc hu hv)]

theorem row_difference :
    (∫ w, (wave B w - wave B₀ w)^2 ∂law) = gap/a := by
  unfold B B₀
  simp_rw [wave_X b a b_pos.le, wave_X b₀ a b₀_pos.le]
  rw [stepClass, stepClass, distance _ _ a_pos]
  unfold step
  rw [strip_integral b_pos.le (by norm_num [b₀]) (show b ≤ b₀ from b_le), setIntegral_const,
    Real.volume_real_Ioc, smul_eq_mul]
  norm_num [b₀, b, gap]

theorem column_difference :
    (∫ w, (wave V w - wave V₀ w)^2 ∂law) ≤ alpha^2 * gap / c := by
  change (∫ w, (wave (columnAt e) w - wave (columnAt e₀) w)^2 ∂law) ≤ _
  have he := c_pos.trans_le c_le_e
  simp_rw [column_observation he, column_observation e₀_pos]
  rw [distance _ _ c_pos]
  apply div_le_div_of_nonneg_right _ c_pos.le
  simp only [longProfileAt, sub_sub_sub_cancel_right]
  rw [strip_integral he.le (by norm_num [e₀]) (by norm_num [e,e₀,gap])]
  have hm : IntegrableOn (fun t : ℝ => (alpha-beta*t)^2) (Ioc e e₀) :=
    (show Continuous (fun t : ℝ => (alpha-beta*t)^2) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  calc
    _ ≤ ∫ _ in Ioc e e₀, alpha^2 := by
      apply setIntegral_mono_on hm (integrable_const _) measurableSet_Ioc
      intro t ht
      have h₁ : 0 ≤ alpha-beta*t := by
        have h := ht.2
        norm_num [alpha,beta,j,c,e₀] at *
        linarith
      exact pow_le_pow_left₀ h₁
        (sub_le_self _ (mul_nonneg (by norm_num [beta]) (he.le.trans ht.1.le))) _
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_comm]
      norm_num [e₀,e,gap]

def cost₀ (w : Sample) := charge limitRatio (wave A w) (wave B₀ w)

theorem cost₀_integrable : Integrable cost₀ law := by
  have hm : Measurable (wave B₀) :=
    measurable_wave fun {_} _ {_} h => (regular_wave h measurable_const).div_const _
  exact charge_integrable limitRatio_ge measurable_A hm
    ((memLp_two_iff_integrable_sq mem_A.aestronglyMeasurable).mp mem_A)
    ((memLp_two_iff_integrable_sq mem_B₀.aestronglyMeasurable).mp mem_B₀)

def rows := {w : Sample | 2 ≤ w.1}
def cols := {w : Sample | 3 ≤ w.1}

theorem rows_measurable : MeasurableSet rows := measurableSet_le measurable_const measurable_fst
theorem cols_measurable : MeasurableSet cols := measurableSet_le measurable_const measurable_fst

theorem row_displacement (h : (∫ w in rows, cost₀ w ∂law) ≤ 0.08449 + 0.04312) :
    (∫ w, rowCost w ∂law) < 0.12762 := by
  let f := fun w => charge ratio (wave A w) (wave B w)
  have he : rowCost = rows.indicator f := by
    ext w
    by_cases hw : 2 ≤ w.1 <;> simp [rowCost, rows, Set.indicator, hw, f]
  have ha := (memLp_two_iff_integrable_sq mem_A.aestronglyMeasurable).mp mem_A
  have hb := (memLp_two_iff_integrable_sq mem_B₀.aestronglyMeasurable).mp mem_B₀
  have hd : Integrable (fun w => (wave B w-wave B₀ w)^2) law :=
    (memLp_two_iff_integrable_sq (mem_B.sub mem_B₀).aestronglyMeasurable).mp (mem_B.sub mem_B₀)
  have hf := charge_integrable (μ := law) ratio_ge measurable_A measurable_B ha
    ((memLp_two_iff_integrable_sq mem_B.aestronglyMeasurable).mp mem_B)
  rw [he, integral_indicator rows_measurable]
  exact shifted_charge ha.integrableOn hb.integrableOn hd.integrableOn
    cost₀_integrable.integrableOn hf.integrableOn
    ((setIntegral_le_integral ha (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq norm_A)
    ((setIntegral_le_integral hb (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq norm_B₀)
    ((setIntegral_le_integral hd (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq row_difference)
    h

theorem column_displacement (h : (∫ w in cols, wave V₀ w ^ 2 ∂law) ≤ 0.06925284) :
    (∫ w, longCost w ∂law) < 0.06926 := by
  have he : longCost = cols.indicator (fun w => wave V w ^ 2) := by
    ext w
    by_cases hw : 3 ≤ w.1 <;> simp [longCost, cols, Set.indicator, hw]
  have hd : Integrable (fun w => (wave V w-wave V₀ w)^2) law :=
    (memLp_two_iff_integrable_sq (mem_V.sub mem_V₀).aestronglyMeasurable).mp (mem_V.sub mem_V₀)
  rw [he, integral_indicator cols_measurable]
  exact shifted_square
    ((memLp_two_iff_integrable_sq mem_V₀.aestronglyMeasurable).mp mem_V₀).integrableOn
    ((memLp_two_iff_integrable_sq mem_V.aestronglyMeasurable).mp mem_V).integrableOn
    hd.integrableOn
    ((setIntegral_le_integral hd (Eventually.of_forall fun _ => sq_nonneg _)).trans column_difference) h

end SpectralChen.Endpoint
end
end

-- Isometry.lean
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SpectralChen.Shape

variable {s : ℝ}

private theorem step_pair (hs : 0 < s) {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :
    ⟪stepClass s a,stepClass s b⟫ = min a b := by
  rw [← isometry hs, step_gram hs ha.1 hb.1, min_eq_right ha.2]

private theorem reverse_pair (hs : 0 < s) {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :
    ⟪stepClass s a,reflect s (stepClass s b)⟫ = max (a+b-s) 0 := by
  rw [reflect_step, inner_sub_right, step_pair hs ha ⟨hs.le,le_rfl⟩,
    step_pair hs ha ⟨sub_nonneg.mpr hb.2,sub_le_self _ hb.1⟩, min_eq_left ha.2]
  simp only [max_def, min_def]
  split_ifs <;> linarith

abbrev Mask := Bool × Bool × Bool

def weight (j : Mask) : ℝ :=
  (if j.1 then -1 else 1) * (if j.2.1 then -1 else 1) * (if j.2.2 then -1 else 1)

def shifted (x y z t : ℝ) (j : Mask) : ℝ :=
  t - (if j.1 then x else 0) - (if j.2.1 then y else 0) - (if j.2.2 then z else 0)

def cut (s x y z t : ℝ) (j : Mask) := min s (max (shifted x y z t j) 0)

theorem cut_mem (hs : 0 < s) (x y z t : ℝ) (j : Mask) : cut s x y z t j ∈ Icc 0 s :=
  ⟨le_min hs.le (le_max_right _ _), min_le_left _ _⟩

def markedProfile (s x y z t : ℝ) : Profile s :=
  ∑ j : Mask, weight j • stepClass s (cut s x y z t j)

def massTable (s x y z t : ℝ) :=
  ∑ j : Mask, weight j * cut s x y z t j

def gramTable (s x y z t u : ℝ) :=
  ∑ j : Mask, ∑ k : Mask, weight j * weight k * min (cut s x y z t j) (cut s x y z u k)

def reverseTable (s x y z t u : ℝ) :=
  ∑ j : Mask, ∑ k : Mask,
    weight j * weight k * max (cut s x y z t j + cut s x y z u k - s) 0

theorem marked_mass (hs : 0 < s) (x y z t : ℝ) :
    mass (markedProfile s x y z t) = massTable s x y z t := by
  rw [mass, markedProfile, inner_sum, massTable]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := cut_mem hs x y z t j
  rw [real_inner_smul_right, step_pair hs ⟨hs.le,le_rfl⟩ hj, min_eq_right hj.2]

theorem marked_gram (hs : 0 < s) (x y z t u : ℝ) :
    ⟪markedProfile s x y z t, markedProfile s x y z u⟫ = gramTable s x y z t u := by
  rw [markedProfile, markedProfile, sum_inner, gramTable]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right,
    step_pair hs (cut_mem hs _ _ _ _ _) (cut_mem hs _ _ _ _ _), mul_assoc]

theorem marked_reverse (hs : 0 < s) (x y z t u : ℝ) :
    ⟪markedProfile s x y z t, reflect s (markedProfile s x y z u)⟫ =
    reverseTable s x y z t u := by
  rw [markedProfile, markedProfile, map_sum, sum_inner, reverseTable]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right,
    reverse_pair hs (cut_mem hs _ _ _ _ _) (cut_mem hs _ _ _ _ _), mul_assoc]

theorem trimmed_observation (hs : 0 < s) (t : ℝ) (w : Sample) :
    observe s w (stepClass s (min s (max t 0))) =
      Wave.X (lengths w.1 w.2 s) t / Real.sqrt (residual w.1 w.2 s) := by
  unfold Wave.X
  rw [observe_apply, ← stopped_difference _ _ _ _ Wave.ramp]
  apply stopped_congr _ _ hs.le (c := max t 0)
  intro a ha
  rw [step_pair hs ha ⟨le_min hs.le (le_max_right _ _), min_le_left _ _⟩,
      ← min_assoc, min_eq_left ha.2]
  have ha' := ha.1
  unfold Wave.ramp
  simp only [min_def, max_def]
  split_ifs <;> linarith

def markedWave (s x y z t : ℝ) (w : Sample) :=
  Wave.X (x :: y :: z :: lengths w.1 w.2 s) t / Real.sqrt (residual w.1 w.2 s)

theorem marked_observation (hs : 0 < s) (x y z t : ℝ) (w : Sample) :
    observe s w (markedProfile s x y z t) = markedWave s x y z t w := by
  simp only [markedProfile, map_sum, map_smul, cut, trimmed_observation hs, smul_eq_mul]
  simp only [Mask, Fintype.sum_prod_type, Fintype.sum_bool, weight, shifted, Bool.false_eq_true,
    ite_true, ite_false, sub_zero, markedWave, Wave.X, Wave.diff]
  ring

def markedProduct (s x y z a t u : ℝ) (w : Sample) :=
  markedWave s x y z t w * markedWave s x y z u w / a

theorem three_even (hs : 0 < s) (x y z a t u : ℝ) :
    (∫ w in negativeParity, markedProduct s x y z a t u w ∂law) =
    (gramTable s x y z t u - reverseTable s x y z t u) / (2*a) := by
  simp only [markedProduct, ← marked_observation hs]
  rw [integral_div, projection_even hs, marked_gram hs, marked_reverse hs]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem three_odd (hs : 0 < s) (x y z a t u : ℝ) :
    (∫ w in positiveTail, markedProduct s x y z a t u w ∂law) =
    (gramTable s x y z t u + reverseTable s x y z t u) / (2*a) -
      massTable s x y z t * massTable s x y z u / (a*s) := by
  simp only [markedProduct, ← marked_observation hs]
  rw [integral_div, projection_odd hs, marked_gram hs, marked_reverse hs,
    marked_mass hs, marked_mass hs, sub_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem three_covariance (hs : 0 < s) (x y z a t u : ℝ) :
    (∫ w in {w : Sample | w.1 ≠ 0}, markedProduct s x y z a t u w ∂law) =
    (gramTable s x y z t u - massTable s x y z t * massTable s x y z u / s) / a := by
  have hm : MeasurableSet {w : Sample | w.1 = 0} := measurable_fst (measurableSet_singleton 0)
  have h (f g : Profile s) :
      (∫ w in {w : Sample | w.1 ≠ 0}, observe s w f * observe s w g ∂law) =
      ⟪f,g⟫ - mass f * mass g / s := by
    have hi : Integrable (fun w => observe s w f * observe s w g) law :=
      (observation_mem hs f).integrable_mul (observation_mem hs g)
    have he := integral_add_compl hm hi
    rw [singleton_mass, integral_dirac, terminal_inner hs, terminal_inner hs,
      div_mul_div_comm, ← sq, Real.sq_sqrt hs.le, isometry hs] at he
    exact eq_sub_of_add_eq' he
  simp only [markedProduct, ← marked_observation hs]
  rw [integral_div, h, marked_gram hs, marked_mass hs, marked_mass hs]

open scoped ENNReal

theorem measurable_prepend (u : ℝ) : Measurable (prepend u) :=
  (measurable_fst.add_const 1).prodMk
    (measurable_push.comp (measurable_const.prodMk measurable_snd))

private theorem unmark (d : ℕ) {F : Sample → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w in {w : Sample | d+1 ≤ w.1}, F w ∂law) =
    ∫⁻ u, ∫⁻ w in {w : Sample | d ≤ w.1}, F (prepend u w) ∂law ∂seg 1 := by
  have hm (n : ℕ) : MeasurableSet {w : Sample | n ≤ w.1} :=
    measurableSet_le measurable_const measurable_fst
  rw [← lintegral_indicator (hm _), restart (hf.indicator (hm _))]
  simp only [Set.indicator, mem_ofPred_eq, show ¬ d+1 ≤ 0 by omega, ite_false, zero_add]
  apply lintegral_congr
  intro u
  rw [← lintegral_indicator (hm _)]
  simp only [Set.indicator, mem_ofPred_eq, prepend, add_le_add_iff_right]
  apply lintegral_congr
  intro w
  by_cases hw : d ≤ w.1 <;> simp [hw]

theorem three_marks {F : Sample → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w in {w : Sample | 4 ≤ w.1}, F w ∂law) =
    ∫⁻ u, ∫⁻ v, ∫⁻ r, ∫⁻ w in {w : Sample | 1 ≤ w.1},
      F (prepend u (prepend v (prepend r w))) ∂law ∂seg 1 ∂seg 1 ∂seg 1 := by
  rw [unmark 3 hf]
  apply lintegral_congr
  intro u
  have hu : Measurable (fun w => F (prepend u w)) := hf.comp (measurable_prepend u)
  rw [unmark 2 hu]
  apply lintegral_congr
  intro v
  exact unmark 1 (hu.comp (measurable_prepend v))

theorem lengths_prepend (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (w : Sample) :
    lengths (prepend u w).1 (prepend u w).2 s =
      s*u :: lengths w.1 w.2 (s-s*u) := by
  simp only [prepend, lengths, push, clip, max_eq_left hu.1, min_eq_left hu.2]

theorem residual_prepend (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (w : Sample) :
    residual (prepend u w).1 (prepend u w).2 s = residual w.1 w.2 (s-s*u) := by
  simp only [prepend, residual, push, clip, max_eq_left hu.1, min_eq_left hu.2]

theorem three_wave {u v r : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (w : Sample) {t : ℝ} (ht : 0 ≤ t) :
    let x := u
    let y := (1-x)*v
    let z := (1-x-y)*r
    observe 1 (prepend u (prepend v (prepend r w))) (stepClass 1 t) =
      markedWave (1-x-y-z) x y z t w := by
  simp only [step_observation zero_lt_one ht, lengths_prepend _ hu, lengths_prepend _ hv,
    lengths_prepend _ hr, residual_prepend _ hu, residual_prepend _ hv,
    residual_prepend _ hr, one_mul, markedWave]

instance : SFinite law := by unfold law; infer_instance

private theorem prepend_joint : Measurable (Function.uncurry prepend) :=
  ((measurable_fst.comp measurable_snd).add_const 1).prodMk
    (measurable_push.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem tail_law (d : ℕ) :
    law.restrict {w : Sample | d+1 ≤ w.1} =
    ((seg 1).prod (law.restrict {w : Sample | d ≤ w.1})).map (Function.uncurry prepend) := by
  rw [Measure.ext_iff_lintegral]
  intro f hf
  rw [lintegral_map hf prepend_joint, unmark d hf]
  exact (lintegral_prod _ (hf.comp prepend_joint).aemeasurable).symm

private theorem signed_unmark (d : ℕ) {f : Sample → ℝ}
    (hf : IntegrableOn f {w : Sample | d+1 ≤ w.1} law) :
    (∫ w in {w : Sample | d+1 ≤ w.1}, f w ∂law) =
      (∫ u, ∫ w in {w : Sample | d ≤ w.1}, f (prepend u w) ∂law ∂seg 1) ∧
    ∀ᵐ u ∂seg 1, IntegrableOn (fun w => f (prepend u w)) {w : Sample | d ≤ w.1} law := by
  rw [IntegrableOn, tail_law] at hf
  have hi := (integrable_map_measure hf.aestronglyMeasurable
    prepend_joint.aemeasurable).mp hf
  refine ⟨?_, hi.prod_right_ae⟩
  rw [tail_law, integral_map prepend_joint.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ hi

theorem three_marks_signed {f : Sample → ℝ}
    (hf : IntegrableOn f {w : Sample | 4 ≤ w.1} law) :
    (∫ w in {w : Sample | 4 ≤ w.1}, f w ∂law) =
    ∫ u, ∫ v, ∫ r, ∫ w in {w : Sample | 1 ≤ w.1},
      f (prepend u (prepend v (prepend r w))) ∂law ∂seg 1 ∂seg 1 ∂seg 1 := by
  refine (signed_unmark 3 hf).1.trans (integral_congr_ae ?_)
  filter_upwards [(signed_unmark 3 hf).2] with u hu
  refine (signed_unmark 2 hu).1.trans (integral_congr_ae ?_)
  filter_upwards [(signed_unmark 2 hu).2] with v hv
  exact (signed_unmark 1 hv).1

theorem high_gram (a : ℝ) {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) :
    (∫ w in {w : Sample | 4 ≤ w.1},
      observe 1 w (stepClass 1 t) * observe 1 w (stepClass 1 b) / a ∂law) =
    ∫ x, ∫ v, ∫ r,
      let y := (1-x)*v
      let z := (1-x-y)*r
      let s := 1-x-y-z
      (gramTable s x y z t b - massTable s x y z t * massTable s x y z b / s) / a
      ∂seg 1 ∂seg 1 ∂seg 1 := by
  have hi : Integrable (fun w =>
      observe 1 w (stepClass 1 t) * observe 1 w (stepClass 1 b)) law :=
    (observation_mem zero_lt_one _).integrable_mul (observation_mem zero_lt_one _)
  have hu : ∀ᵐ u ∂seg 1, u ∈ Ioo (0:ℝ) 1 := by
    rw [seg, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  refine (three_marks_signed (hi.div_const a).integrableOn).trans (integral_congr_ae ?_)
  filter_upwards [hu] with x hx
  apply integral_congr_ae
  filter_upwards [hu] with v hv
  apply integral_congr_ae
  filter_upwards [hu] with r hr
  have hy := sub_pos.mpr (mul_lt_of_lt_one_right (sub_pos.mpr hx.2) hv.2)
  have hs := sub_pos.mpr (mul_lt_of_lt_one_right hy hr.2)
  have hset : {w : Sample | 1 ≤ w.1} = {w : Sample | w.1 ≠ 0} := by
    ext w; exact Nat.one_le_iff_ne_zero
  rw [← three_covariance hs, hset]
  apply integral_congr_ae
  filter_upwards with w
  rw [three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w ht,
    three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w hb]
  rfl

end SpectralChen.Shape
end
end

-- Tangent.lean
section
noncomputable section
namespace SpectralChen

def tangentH (s z : ℝ) := (z+1)^2 / (4 * (3/10) * z * (z+2) * (s+z)^2)
def tangentU (s z : ℝ) := (3/10) * z * (z^2 + 3*z + 2*s) / (z+1)

variable {s z : ℝ}

theorem tangentH_pos (hs : 1 ≤ s) (hz : 0 < z) : 0 < tangentH s z := by
  have : 0 < s := by linarith
  unfold tangentH
  positivity

theorem tangentU_pos (hs : 1 ≤ s) (hz : 0 < z) : 0 < tangentU s z := by
  have : 0 < s := by linarith
  unfold tangentU
  positivity

theorem tangent_factorization (s z t : ℝ) :
    ((z+1) * (t * (t+2*s)) + z * (z^2 + 3*z + 2*s))^2 -
      4 * z * (z+2) * (s+z)^2 * t * (t+2) =
    (t-z)^2 * ((z+1)^2 * t^2 + (4*s+2*z) * (z+1)^2 * t +
      (z^2 + 3*z + 2*s)^2) := by
  ring

theorem tangent_support (hs : 1 ≤ s) (hz : 0 < z) {r : ℝ} (hr : 0 ≤ r) :
    penalty s r ≤ tangentH s z * (r + tangentU s z)^2 := by
  let t := 5/3 * response s r
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (response_nonneg hs hr)
  have hs' : 0 < s := by linarith
  have he : r = 3/10 * t * (t + 2*s) := by
    dsimp [t]
    linarith only [response_eq hs hr]
  have hp : penalty s r = 3/10 * t * (t+2) := by
    unfold penalty
    dsimp [t]
    ring
  have hl : (z+1) * (r + tangentU s z) =
      3/10 * ((z+1) * (t * (t+2*s)) + z * (z^2 + 3*z + 2*s)) := by
    rw [he, tangentU]
    have hz' : 0 < z+1 := by positivity
    field_simp
  rw [tangentH, div_mul_eq_mul_div, ← mul_pow, hl, hp]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← sub_nonneg]
  have h : 0 ≤ ((z+1) * (t * (t+2*s)) + z * (z^2 + 3*z + 2*s))^2 -
      4 * z * (z+2) * (s+z)^2 * t * (t+2) := by
    rw [tangent_factorization]
    positivity
  linarith only [h]

theorem tangent_charge (hs : 1 ≤ s) (hz : 0 < z) (A B : ℝ) :
    charge s A B ≤ tangentH s z * (tangentU s z * A + B)^2 := by
  have hr := mul_nonneg (tangentH_pos hs hz).le (sq_nonneg (tangentU s z * A + B))
  by_cases ha : A = 0
  · simpa [charge, ha] using hr
  rcases le_total (B/A) 0 with h | h
  · simpa [charge, max_eq_right h, penalty, response] using hr
  rw [charge, max_eq_left h]
  refine (mul_le_mul_of_nonneg_left (tangent_support hs hz h) (sq_nonneg A)).trans_eq ?_
  rw [mul_left_comm, ← mul_pow, mul_add, mul_div_cancel₀ B ha]
  ring

theorem tangent_rounded {K : ℝ} (hs : 1 ≤ s) (hz : 0 < z) (hK : tangentH s z ≤ K)
    (A B : ℝ) : charge s A B ≤ K * (tangentU s z * A + B)^2 :=
  (tangent_charge hs hz A B).trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))

end SpectralChen
end
end

-- IsometryHigh.lean
section
noncomputable section
open MeasureTheory Set Filter
namespace SpectralChen.Shape
open Wave

def highShape (l : List ℝ) := if 5 ≤ l.length then charge ratio (A l) (B l) else 0

private theorem high_cut :
    liftShape 1 highShape = {w : Sample | 4 ≤ w.1}.indicator rowCost := by
  ext w
  rw [rowCost_eq, liftShape, highShape, lengths_count]
  by_cases hn : 4 ≤ w.1
  · rw [indicator_of_mem (show w ∈ {w : Sample | 4 ≤ w.1} from hn), liftShape,
      rowShape, lengths_count, ite_eq_left (by omega : 5 ≤ w.1+1),
      ite_eq_left (by omega : 3 ≤ w.1+1)]
  · rw [indicator_of_notMem (show w ∉ {w : Sample | 4 ≤ w.1} from hn),
      ite_eq_right (by omega : ¬ 5 ≤ w.1+1), mul_zero]

private theorem regular_high : regularReal highShape := by
  intro α _ L hL
  have hm : Measurable (fun x => (L x).length) := by
    induction hL with
    | nil => exact measurable_const
    | cons _ _ ih => exact ih.add_const 1
  have hA : Measurable fun x => A (L x) := (regular_wave hL measurable_const).div_const _
  have hB : Measurable fun x => B (L x) := (regular_wave hL measurable_const).div_const _
  have hc : Continuous fun p : ℝ × ℝ => charge ratio p.1 p.2 := by
    simp_rw [charge_eq]
    exact (firstMass_continuous ratio_ge continuous_fst continuous_snd).add
      (secondMass_continuous ratio_ge continuous_fst continuous_snd)
  have hd := hc.measurable.comp (hA.prodMk hB)
  simp only [Function.comp_def] at hd
  exact Measurable.ite (measurableSet_le (measurable_const (a := (5:ℕ))) hm) hd measurable_const

theorem high_cost :
    shapeIntegral 1 highShape = ∫ w in {w : Sample | 4 ≤ w.1}, rowCost w ∂law := by
  have hp : symmetricReal highShape := by
    intro l k h
    simp only [highShape, h.length_eq, A, B, X, diff_perm _ h]
  have hm : MeasurableSet {w : Sample | 4 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  have hi : Integrable (liftShape 1 highShape) law := by
    rw [high_cut]
    exact rowCost_integrable.indicator hm
  rw [(symmetrization_signed zero_lt_one regular_high hp hi).2, high_cut, integral_indicator hm]

def highAB (l : List ℝ) := if 5 ≤ l.length then A l * B l else 0

theorem unordered_high_gram :
    shapeIntegral 1 highAB =
    ∫ x, ∫ v, ∫ r,
      let y := (1-x)*v
      let z := (1-x-y)*r
      let s := 1-x-y-z
      (gramTable s x y z a b - massTable s x y z a * massTable s x y z b / s) / a
      ∂seg 1 ∂seg 1 ∂seg 1 := by
  have hm : MeasurableSet {w : Sample | 4 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  have he : liftShape 1 highAB =
      {w : Sample | 4 ≤ w.1}.indicator (fun w => wave A w * wave B w) := by
    rw [wave_product]
    ext w
    rw [liftShape, highAB, lengths_count]
    by_cases hn : 4 ≤ w.1
    · rw [indicator_of_mem (show w ∈ {w : Sample | 4 ≤ w.1} from hn),
        liftShape, ite_eq_left (by omega : 5 ≤ w.1+1)]
    · rw [indicator_of_notMem (show w ∉ {w : Sample | 4 ≤ w.1} from hn),
        ite_eq_right (by omega : ¬ 5 ≤ w.1+1), mul_zero]
  have hi : Integrable (liftShape 1 highAB) law := by
    rw [he]
    exact (mem_A.integrable_mul mem_B).indicator hm
  have hp : symmetricReal highAB := by
    intro l k h
    simp only [highAB, h.length_eq, A, B, X, diff_perm _ h]
  have hr : regularReal highAB := by
    intro α _ L hL
    have hL' : Measurable (fun x => (L x).length) := by
      induction hL with
      | nil => exact measurable_const
      | cons _ _ ih => exact ih.add_const 1
    have hA : Measurable fun x => A (L x) := (regular_wave hL measurable_const).div_const _
    have hB : Measurable fun x => B (L x) := (regular_wave hL measurable_const).div_const _
    exact Measurable.ite (measurableSet_le (measurable_const (a := (5:ℕ))) hL') (hA.mul hB)
      measurable_const
  rw [(symmetrization_signed zero_lt_one hr hp hi).2, he, integral_indicator hm,
    ← high_gram a a_pos.le b_pos.le]
  apply integral_congr_ae
  filter_upwards with w
  rw [step_observation zero_lt_one a_pos.le, step_observation zero_lt_one b_pos.le,
    wave, wave, A, B, div_mul_div_comm, div_mul_div_comm,
    Real.mul_self_sqrt a_pos.le, div_mul_div_comm]
  ring

def conditioned (s x y z t : ℝ) (w : Sample) := markedWave s x y z t w / Real.sqrt a

def fiberCharge (τ d s x y z : ℝ) (w : Sample) :=
  charge τ (conditioned s x y z a w) (conditioned s x y z d w)

def fiberCost (s x y z : ℝ) (w : Sample) :=
  charge ratio (conditioned s x y z a w) (conditioned s x y z b w)

def fiberMean (s x y z : ℝ) :=
  ∫ w in {w : Sample | 1 ≤ w.1}, fiberCost s x y z w ∂law

theorem conditioned_mem {s : ℝ} (hs : 0 < s) (x y z t : ℝ) :
    MemLp (conditioned s x y z t) 2 law := by
  have h := (observation_mem hs (markedProfile s x y z t)).const_mul (Real.sqrt a)⁻¹
  exact h.ae_eq (Eventually.of_forall fun w => by
    rw [marked_observation hs, conditioned, div_eq_inv_mul])

theorem conditioned_measurable (s x y z t : ℝ) : Measurable (conditioned s x y z t) := by
  apply measurable_from_prod_countable_right
  intro n
  have hl : Coordinates (fun r : Stream => x::y::z::lengths n r s) :=
    .cons measurable_const (.cons measurable_const (.cons measurable_const
      (lengths_coords n measurable_const measurable_id)))
  exact ((regular_wave hl (measurable_const (a := t))).div
    (residual_measurable n (measurable_const (a := s)) measurable_id).sqrt).div_const _

theorem fiberCharge_integrable {τ s : ℝ} (d : ℝ) (hτ : 1 ≤ τ) (hs : 0 < s) (x y z : ℝ) :
    Integrable (fiberCharge τ d s x y z) law := by
  have h (t : ℝ) := conditioned_mem hs x y z t
  exact charge_integrable hτ (conditioned_measurable s x y z a)
    (conditioned_measurable s x y z d)
    ((memLp_two_iff_integrable_sq (h a).aestronglyMeasurable).mp (h a))
    ((memLp_two_iff_integrable_sq (h d).aestronglyMeasurable).mp (h d))

theorem fiber_integrable {s : ℝ} (hs : 0 < s) (x y z : ℝ) :
    Integrable (fiberCost s x y z) law :=
  fiberCharge_integrable b ratio_ge hs x y z

theorem high_cost_table :
    shapeIntegral 1 highShape =
    ∫ x, ∫ v, ∫ r,
      let y := (1-x)*v
      let z := (1-x-y)*r
      fiberMean (1-x-y-z) x y z ∂seg 1 ∂seg 1 ∂seg 1 := by
  rw [high_cost, three_marks_signed rowCost_integrable.integrableOn]
  apply integral_congr_ae
  filter_upwards [ae_interior 1] with x hx
  apply integral_congr_ae
  filter_upwards [ae_interior 1] with v hv
  apply integral_congr_ae
  filter_upwards [ae_interior 1] with r hr
  unfold fiberMean
  apply integral_congr_ae
  filter_upwards with w
  have hA (t : ℝ) (ht : 0 ≤ t) (p : Sample) :
      wave (fun l => X l t / Real.sqrt a) p = observe 1 p (stepClass 1 t) / Real.sqrt a := by
    rw [wave, step_observation zero_lt_one ht]
    ring
  rw [rowCost, ite_eq_left (by simp [prepend] :
    2 ≤ (prepend x (prepend v (prepend r w))).1)]
  unfold A B
  rw [hA a a_pos.le, hA b b_pos.le,
    three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w a_pos.le,
    three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w b_pos.le]
  rfl

def evenTable (s x y z t u : ℝ) :=
  (gramTable s x y z t u - reverseTable s x y z t u) / (2*a)

def oddTable (s x y z t u : ℝ) :=
  (gramTable s x y z t u + reverseTable s x y z t u) / (2*a) -
    massTable s x y z t * massTable s x y z u / (a*s)

def supportAt (τ d p : ℝ) (Q : ℝ → ℝ → ℝ) :=
  tangentH τ p * (tangentU τ p ^ 2 * Q a a + 2 * tangentU τ p * Q a d + Q d d)

def supportValue (p : ℝ) (Q : ℝ → ℝ → ℝ) :=
  tangentH ratio p * (tangentU ratio p ^ 2 * Q a a + 2 * tangentU ratio p * Q a b + Q b b)

private theorem product_eq (s x y z t u : ℝ) (w : Sample) :
    markedProduct s x y z a t u w =
      conditioned s x y z t w * conditioned s x y z u w := by
  rw [markedProduct, conditioned, conditioned, div_mul_div_comm, Real.mul_self_sqrt a_pos.le]

theorem tangent_average_at {τ s x y z p : ℝ} (d : ℝ) (hτ : 1 ≤ τ) (hs : 0 < s) (hp : 0 < p)
    (S : Set Sample) (Q : ℝ → ℝ → ℝ)
    (hQ : ∀ t u, (∫ w in S, markedProduct s x y z a t u w ∂law) = Q t u) :
    (∫ w in S, fiberCharge τ d s x y z w ∂law) ≤ supportAt τ d p Q := by
  let P := markedProduct s x y z a
  let U := tangentU τ p
  let H := tangentH τ p
  have hi (t u : ℝ) : Integrable (P t u) (law.restrict S) := by
    have he : P t u = fun w => conditioned s x y z t w * conditioned s x y z u w :=
      funext (product_eq _ _ _ _ _ _)
    rw [he]
    exact ((conditioned_mem hs x y z t).integrable_mul
      (conditioned_mem hs x y z u)).integrableOn
  have h1 := (hi a a).const_mul (U^2)
  have h2 := (hi a d).const_mul (2*U)
  have h3 := hi d d
  have h4 := ((h1.add h2).add h3).const_mul H
  refine (integral_mono (fiberCharge_integrable d hτ hs x y z).integrableOn h4 ?_).trans_eq ?_
  · intro w
    simp only [Pi.add_apply, P, product_eq, fiberCharge]
    refine (tangent_charge hτ hp _ _).trans_eq ?_
    unfold U H
    ring
  · rw [integral_const_mul, integral_add' (h1.add h2) h3, integral_add' h1 h2,
      integral_const_mul, integral_const_mul]
    unfold P
    rw [hQ, hQ, hQ]
    rfl

theorem tangent_average {s x y z p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (S : Set Sample) (Q : ℝ → ℝ → ℝ)
    (hQ : ∀ t u, (∫ w in S, markedProduct s x y z a t u w ∂law) = Q t u) :
    (∫ w in S, fiberCost s x y z w ∂law) ≤ supportValue p Q :=
  tangent_average_at b ratio_ge hs hp S Q hQ

theorem fiber_split {F : Sample → ℝ} (hi : Integrable F law) :
    (∫ w in {w : Sample | 1 ≤ w.1}, F w ∂law) =
    (∫ w in negativeParity, F w ∂law) + (∫ w in positiveTail, F w ∂law) := by
  have he : {w : Sample | 1 ≤ w.1} = negativeParity ∪ positiveTail := by
    ext w
    simp only [mem_union, negativeParity, positiveTail, mem_compl_iff, Set.mem_sdiff,
      positiveParity, mem_ofPred_eq, Nat.one_le_iff_ne_zero]
    by_cases hw : w.1 = 0
    · simp [hw]
    · simp only [hw, not_false_eq_true, and_true]
      exact iff_of_true hw (Classical.em _).symm
  have hd : Disjoint positiveTail negativeParity :=
    disjoint_left.mpr fun _ hw h' => h' hw.1
  rw [he, union_comm,
    setIntegral_union hd measurable_positive.compl hi.integrableOn hi.integrableOn, add_comm]

theorem fiber_bound {s p q : ℝ} (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) (x y z : ℝ) :
    fiberMean s x y z ≤ supportValue p (evenTable s x y z) +
      supportValue q (oddTable s x y z) := by
  rw [fiberMean, fiber_split (fiber_integrable hs x y z)]
  exact add_le_add
    (tangent_average hs hp _ _ (three_even hs x y z a))
    (tangent_average hs hq _ _ (three_odd hs x y z a))

theorem fiber_nonneg (s x y z : ℝ) : 0 ≤ fiberMean s x y z := by
  apply integral_nonneg
  intro w
  have h := masses_bound ratio_ge (conditioned s x y z a w) (conditioned s x y z b w)
  rw [fiberCost, charge_eq]
  exact add_nonneg h.1 h.2.1

abbrev unitCube := (seg 1).prod ((seg 1).prod (seg 1))

theorem high_certificate {G : ℝ × ℝ × ℝ → ℝ} (hi : Integrable G unitCube)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo (0:ℝ) 1,
      let y := (1-x)*v
      let z := (1-x-y)*r
      let s := 1-x-y-z
      ∃ p > 0, ∃ q > 0, supportValue p (evenTable s x y z) +
        supportValue q (oddTable s x y z) ≤ G (x,v,r)) :
    shapeIntegral 1 highShape ≤ ∫ u, G u ∂unitCube := by
  rw [high_cost_table, unitCube, integral_prod G hi]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    integral_nonneg fun v => integral_nonneg fun r => fiber_nonneg _ _ _ _) hi.integral_prod_left ?_
  filter_upwards [hi.prod_right_ae, ae_interior 1] with x hix hx
  rw [integral_prod _ hix]
  refine integral_mono_of_nonneg (Eventually.of_forall fun v =>
    integral_nonneg fun r => fiber_nonneg _ _ _ _) hix.integral_prod_left ?_
  filter_upwards [hix.prod_right_ae, ae_interior 1] with v hiv hv
  refine integral_mono_of_nonneg (Eventually.of_forall fun r => fiber_nonneg _ _ _ _) hiv ?_
  filter_upwards [ae_interior 1] with r hr
  have hy := sub_pos.mpr (mul_lt_of_lt_one_right (sub_pos.mpr hx.2) hv.2)
  have hs := sub_pos.mpr (mul_lt_of_lt_one_right hy hr.2)
  obtain ⟨p,hp,q,hq,hpq⟩ := h x hx v hv r hr
  exact (fiber_bound hs hp hq _ _ _).trans hpq

end SpectralChen.Shape
end
end

-- IsometryFour.lean
section
noncomputable section
open MeasureTheory Set Filter
namespace SpectralChen.Shape
open Wave

private theorem sign_three {x y z t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (ht : 0 ≤ t) (hs : x+y+z ≤ 2*t) :
    X [z,y,x] t ≤ 0 := by
  by_cases h : t ≤ z
  · rw [X_inert (show ∀ u ∈ [y,x], 0 ≤ u by simp [hx,hx.trans hxy]) h,
      (pair_done (hx.trans hxy) hx (by linarith : y+x ≤ t)).1]
  simp only [X, diff, ramp_pos ht, ramp_pos (show 0 ≤ t-z by linarith),
    ramp_pos (show 0 ≤ t-y by linarith), ramp_pos (show 0 ≤ t-x by linarith)]
  simp only [ramp, max_def]
  split_ifs <;> linarith

private theorem done_three {x y z t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hs : x+y+z ≤ t) : X [z,y,x] t = 0 := by
  change X [y,x] t - X [y,x] (t-z) = 0
  rw [(pair_done (hx.trans hxy) hx (by linarith : y+x ≤ t)).1,
    (pair_done (hx.trans hxy) hx (by linarith : y+x ≤ t-z)).1, sub_zero]

private theorem sign_four {x y z w t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hzw : z ≤ w) (hs : w+z+y+x = 1) (ht : 1/3 ≤ t) (hu : t ≤ 2/5) :
    X [w,z,y,x] t ≤ 0 := by
  by_cases h : t ≤ w
  · rw [X_inert (show ∀ u ∈ [z,y,x], 0 ≤ u by
      simp [hx,hx.trans hxy,(hx.trans hxy).trans hyz]) h]
    exact sign_three hx hxy hyz (by linarith) (by linarith)
  simp only [X, diff, ramp_pos (show 0 ≤ t by linarith),
    ramp_pos (show 0 ≤ t-x by linarith), ramp_pos (show 0 ≤ t-y by linarith),
    ramp_pos (show 0 ≤ t-z by linarith), ramp_pos (show 0 ≤ t-w by linarith),
    ramp_neg (show t-w-z ≤ 0 by linarith), ramp_neg (show t-w-y ≤ 0 by linarith),
    ramp_neg (show t-w-z-y ≤ 0 by linarith), ramp_neg (show t-w-z-x ≤ 0 by linarith),
    ramp_neg (show t-w-y-x ≤ 0 by linarith), ramp_neg (show t-z-y-x ≤ 0 by linarith),
    ramp_neg (show t-w-z-y-x ≤ 0 by linarith)]
  simp only [ramp, max_def]
  split_ifs <;> linarith

theorem four_sorted_at {b x y z w : ℝ} (hb : 1/3 ≤ b) (hbu : b ≤ 2/5) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hzw : z ≤ w) (hs : w+z+y+x = 1) :
    X [w,z,y,x] a * X [w,z,y,x] b ≤ 0 := by
  have hp : ∀ u ∈ [z,y,x], 0 ≤ u := by simp [hx,hx.trans hxy,(hx.trans hxy).trans hyz]
  by_cases h : a ≤ z
  · have ha : 0 ≤ X [w,z,y,x] a := by
      rw [X_inert hp (h.trans hzw), X_inert
        (show ∀ u ∈ [y,x], 0 ≤ u by simp [hx,hx.trans hxy]) h]
      exact (X_two a_pos.le (hx.trans hxy) hx).1
    exact mul_nonpos_of_nonneg_of_nonpos ha (sign_four hx hxy hyz hzw hs hb hbu)
  have he : x+y+z ≤ b := by unfold a at h; linarith
  rw [X_inert hp (show b ≤ w by unfold a at h; linarith [hbu]),
    done_three hx hxy hyz he, mul_zero]

theorem four_sorted {x y z w : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hzw : z ≤ w) (hs : w+z+y+x = 1) :
    X [w,z,y,x] a * X [w,z,y,x] b ≤ 0 :=
  four_sorted_at (by norm_num [b,gap]) b_le hx hxy hyz hzw hs

theorem four_sign_at {b : ℝ} (hb : 1/3 ≤ b) (hbu : b ≤ 2/5) {l : List ℝ} (hl : l.length = 4) (hp : ∀ x ∈ l, 0 ≤ x)
    (hs : l.sum = 1) : X l a * X l b ≤ 0 := by
  have he := List.mergeSort_perm l (fun x y => decide (x ≥ y))
  have ho := List.pairwise_mergeSort' (· ≥ ·) l
  obtain ⟨w,z,y,x,hsort⟩ := List.length_eq_four.mp (he.length_eq.trans hl)
  rw [hsort] at he ho
  have hx : 0 ≤ x := hp x (he.mem_iff.mp (by simp))
  have ht := he.sum_eq.trans hs
  simp only [List.sum_cons, List.sum_nil, add_zero] at ht
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, List.Pairwise.nil] at ho
  rw [← show X [w,z,y,x] a = X l a from diff_perm _ he a,
    ← show X [w,z,y,x] b = X l b from diff_perm _ he b]
  exact four_sorted_at hb hbu hx ho.2.2 ho.2.1.1 ho.1.1 (by linarith)

theorem four_sign {l : List ℝ} (hl : l.length = 4) (hp : ∀ x ∈ l, 0 ≤ x)
    (hs : l.sum = 1) : A l * B l ≤ 0 := by
  rw [AB]
  exact div_nonpos_of_nonpos_of_nonneg
    (four_sign_at (by norm_num [b,gap]) b_le hl hp hs) a_pos.le

theorem zero_charge_of_nonpos {u v : ℝ} (h : u*v ≤ 0) : charge ratio u v = 0 := by
  have he : u^2 * max (v/u) 0 = 0 := by
    rw [scaled_positive_part, max_eq_right h]
  rcases mul_eq_zero.mp he with h₁ | h₂
  · rw [charge, h₁, zero_mul]
  · simp [charge, h₂, penalty, response]

theorem four_cost {l : List ℝ} (hl : l.length = 4) (hp : ∀ x ∈ l, 0 ≤ x)
    (hs : l.sum = 1) : charge ratio (A l) (B l) = 0 :=
  zero_charge_of_nonpos (four_sign hl hp hs)

private theorem split_ae :
    rowCost =ᵐ[law] {w : Sample | w.1 = 2}.indicator rowCost +
      {w : Sample | 4 ≤ w.1}.indicator rowCost := by
  filter_upwards [compact_exhaustion] with w hw
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  have hp : ∀ x ∈ lengths w.1 w.2 1, 0 ≤ x :=
    fun x hx => le_trans (by positivity) (hj.2.2 x hx)
  have h4 (h : w.1 = 3) : rowCost w = 0 := by
    have hn : (lengths w.1 w.2 1).length = 4 := by rw [lengths_count, h]
    rw [rowCost_eq, liftShape, rowShape, hn, ite_eq_left (by decide : 3 ≤ 4),
      four_cost hn hp (lengths_sum _ _ _), mul_zero]
  rcases lt_trichotomy w.1 2 with h | h | h
  · simp [Set.indicator, rowCost, h.ne, h.not_ge, show ¬4 ≤ w.1 by omega]
  · simp [Set.indicator, h]
  · by_cases he : w.1 = 3
    · simp [Set.indicator, h4 he]
    · simp [Set.indicator, h.ne', show 4 ≤ w.1 by omega]

def thirdCost := ∫ w in {w : Sample | w.1 = 2}, rowCost w ∂law

theorem rowCost_split : (∫ w, rowCost w ∂law) = thirdCost + shapeIntegral 1 highShape := by
  have h3 : MeasurableSet {w : Sample | w.1 = 2} := measurable_fst (measurableSet_singleton 2)
  have h5 : MeasurableSet {w : Sample | 4 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  rw [integral_congr_ae split_ae, integral_add' (rowCost_integrable.indicator h3)
    (rowCost_integrable.indicator h5), integral_indicator h3, integral_indicator h5,
    high_cost, thirdCost]

theorem row_certificate {G : ℝ × ℝ × ℝ → ℝ} (hi : Integrable G unitCube)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo (0:ℝ) 1,
      let y := (1-x)*v
      let z := (1-x-y)*r
      let s := 1-x-y-z
      ∃ p > 0, ∃ q > 0, supportValue p (evenTable s x y z) +
        supportValue q (oddTable s x y z) ≤ G (x,v,r))
    {C D : ℝ} (hc : thirdCost ≤ C) (hd : (∫ u, G u ∂unitCube) ≤ D) :
    (∫ w, rowCost w ∂law) ≤ C + D := by
  rw [rowCost_split]
  exact add_le_add hc ((high_certificate hi h).trans hd)

open scoped ENNReal

def level (n : ℕ) := {w : Sample | w.1 = n}

theorem measurable_level (n : ℕ) : MeasurableSet (level n) :=
  measurable_fst (measurableSet_singleton n)

theorem level_measure (n : ℕ) :
    law.restrict (level n) = (cube n).map (Prod.mk n) := by
  have hm (i : ℕ) : Measurable (Prod.mk i : Stream → Sample) :=
    measurable_const.prodMk measurable_id
  ext S hs
  rw [Measure.restrict_apply hs, law, Measure.sum_apply _ (hs.inter (measurable_level _)),
    tsum_eq_single n]
  · rw [Measure.map_apply (hm n) (hs.inter (measurable_level _)), Measure.map_apply (hm n) hs]
    congr 1
    ext r
    simp [level]
  · intro i hi
    rw [Measure.map_apply (hm i) (hs.inter (measurable_level _))]
    have he : Prod.mk i ⁻¹' (S ∩ level n) = ∅ := by ext r; simp [level, hi]
    rw [he, measure_empty]

def simplexMass (n : ℕ) (F : List ℝ → ℝ) :=
  (unordered n 1 (fun l => ENNReal.ofReal (F l))).toReal

theorem level_integral (n : ℕ) {F : List ℝ → ℝ} (hr : regularReal F)
    (hp : symmetricReal F) (hn : ∀ l, 0 ≤ F l)
    (hi : IntegrableOn (liftShape 1 F) (level n) law) :
    (∫ w in level n, liftShape 1 F w ∂law) = simplexMass n F := by
  let H := fun l => ENNReal.ofReal (F l)
  have hm : Regular H := fun {_} _ {_} hl => (hr hl).ennreal_ofReal
  have hs : Symmetric H := fun h => congrArg ENNReal.ofReal (hp h)
  have h₀ (w : Sample) : 0 ≤ liftShape 1 F w :=
    mul_nonneg (inv_nonneg.mpr (residual_nonneg zero_lt_one w)) (hn _)
  rw [← ENNReal.toReal_ofReal (integral_nonneg h₀), ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall h₀), simplexMass, ← symmetrization n zero_lt_one hm hs]
  congr 1
  have he : Measurable (fun w => ENNReal.ofReal (liftShape 1 F w)) := by
    apply measurable_from_prod_countable_right
    intro k
    exact ((residual_measurable k measurable_const measurable_id).inv.mul
      (hr (lengths_coords k measurable_const measurable_id))).ennreal_ofReal
  rw [level_measure, lintegral_map he (show Measurable (Prod.mk n : Stream → Sample)
    from measurable_const.prodMk measurable_id), ordered]
  exact lintegral_congr fun r => ENNReal.ofReal_mul
    (inv_nonneg.mpr (residual_nonneg zero_lt_one (n,r)))

def thirdDensity (l : List ℝ) := charge ratio (A l) (B l)

theorem third_simplex : thirdCost = simplexMass 2 thirdDensity := by
  have hr : regularReal thirdDensity := by
    intro α _ L hl
    have hA : Measurable fun u => A (L u) := (regular_wave hl measurable_const).div_const _
    have hB : Measurable fun u => B (L u) := (regular_wave hl measurable_const).div_const _
    have hc : Continuous fun p : ℝ × ℝ => charge ratio p.1 p.2 := by
      simp_rw [charge_eq]
      exact (firstMass_continuous ratio_ge continuous_fst continuous_snd).add
        (secondMass_continuous ratio_ge continuous_fst continuous_snd)
    have h := hc.measurable.comp (hA.prodMk hB)
    simp only [Function.comp_def] at h
    exact h
  have hp : symmetricReal thirdDensity := by
    intro l k h
    simp only [thirdDensity, A, B, X, diff_perm _ h]
  have hn (l : List ℝ) : 0 ≤ thirdDensity l := by
    have h := masses_bound ratio_ge (A l) (B l)
    rw [thirdDensity, charge_eq]
    exact add_nonneg h.1 h.2.1
  have he : rowCost =ᵐ[law.restrict (level 2)] liftShape 1 thirdDensity := by
    filter_upwards [ae_restrict_mem (measurable_level 2)] with w hw
    have he : w.1 = 2 := hw
    rw [rowCost_eq, liftShape, rowShape, lengths_count,
      ite_eq_left (by omega : 3 ≤ w.1+1)]
    rfl
  exact (integral_congr_ae he).trans (level_integral 2 hr hp hn
    (Integrable.congr rowCost_integrable.integrableOn he))

theorem long_simplex (n : ℕ) :
    (∫ w in level n, wave V w ^ 2 ∂law) = simplexMass n (fun l => V l ^ 2) := by
  have hr : regularReal (fun l => V l ^ 2) := fun {_} _ {_} hl => (regular_V hl).pow_const 2
  have hp : symmetricReal (fun l => V l ^ 2) := by
    intro l k h
    simp only [V, rawV, X, Y, diff_perm _ h]
  have hi := (memLp_two_iff_integrable_sq mem_V.aestronglyMeasurable).mp mem_V
  have he : (fun w => wave V w ^ 2) = liftShape 1 (fun l => V l ^ 2) := by
    simp only [sq, wave_product]
  rw [he] at hi ⊢
  exact level_integral n hr hp (fun _ => sq_nonneg _) hi.integrableOn

theorem tail_from_four {f : Sample → ℝ} (hi : Integrable f law) :
    (∫ w in {w : Sample | 3 ≤ w.1}, f w ∂law) =
    (∫ w, f w ∂law) - ((∫ w in level 0, f w ∂law) + (∫ w in level 1, f w ∂law) +
      ∫ w in level 2, f w ∂law) := by
  let S := level 0 ∪ level 1 ∪ level 2
  have hm : MeasurableSet S :=
    ((measurable_level 0).union (measurable_level 1)).union (measurable_level 2)
  have h₀ : Disjoint (level 0) (level 1) := by
    rw [Set.disjoint_left]; intro w h h'; simp [level] at h h'; omega
  have h₁ : Disjoint (level 0 ∪ level 1) (level 2) := by
    rw [Set.disjoint_left]; intro w h h'; simp [level] at h h'; omega
  have he : {w : Sample | 3 ≤ w.1} = Sᶜ := by
    ext w
    simp only [S, level, mem_compl_iff, mem_union, mem_ofPred_eq]
    omega
  rw [he]
  have h := integral_add_compl hm hi
  conv_lhs at h => lhs; unfold S; rw [setIntegral_union h₁ (measurable_level 2) hi.integrableOn
    hi.integrableOn, setIntegral_union h₀ (measurable_level 1) hi.integrableOn hi.integrableOn]
  exact eq_sub_of_add_eq' h

theorem longCost_split :
    (∫ w, longCost w ∂law) =
      K - (simplexMass 0 (fun l => V l ^ 2) + simplexMass 1 (fun l => V l ^ 2) +
        simplexMass 2 (fun l => V l ^ 2)) := by
  have hm : MeasurableSet {w : Sample | 3 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  have he : longCost = {w : Sample | 3 ≤ w.1}.indicator (fun w => wave V w ^ 2) := by
    ext w
    by_cases h : 3 ≤ w.1 <;> simp [longCost, Set.indicator, h]
  rw [he, integral_indicator hm, ← long_simplex, ← long_simplex, ← long_simplex, ← norm_V]
  exact tail_from_four ((memLp_two_iff_integrable_sq mem_V.aestronglyMeasurable).mp mem_V)

end SpectralChen.Shape
end
end
