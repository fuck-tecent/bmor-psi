import Conjectures.Goldbach.ZwsCentral.Part05
import Conjectures.Goldbach.ZwsCentral.Part06
import Conjectures.Goldbach.ZwsCentral.Part18
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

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
