import Mathlib

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.LonelyRunner.ShortRelationsLowerDensityProof

lemma complex_ofReal_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ((∫ x, f x ∂μ : ℝ) : ℂ) = ∫ x, (f x : ℂ) ∂μ :=
  (integral_ofReal).symm

abbrev T1 := AddCircle (1 : ℝ)
abbrev Td (d : ℕ) := Fin d → T1

scoped instance factOnePos : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

lemma volume_T1_eq_haar : (volume : Measure T1) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

scoped instance isProb_T1 : IsProbabilityMeasure (volume : Measure T1) := by
  rw [volume_T1_eq_haar]
  infer_instance

scoped instance isProb_Td (d : ℕ) : IsProbabilityMeasure (volume : Measure (Td d)) := by
  change IsProbabilityMeasure (Measure.pi fun _ : Fin d => (volume : Measure T1))
  infer_instance

lemma integrable_indicator_one {α : Type*} [MeasureSpace α] [IsFiniteMeasure (volume : Measure α)]
    {S : Set α} (hS : MeasurableSet S) :
    Integrable (S.indicator (fun _ => (1 : ℝ))) volume :=
  (integrable_const (1 : ℝ)).indicator hS

lemma indicator_mul_indicator_one {α : Type*} (S T : Set α) (x : α) :
    S.indicator (fun _ => (1 : ℝ)) x * T.indicator (fun _ => (1 : ℝ)) x =
      (S ∩ T).indicator (fun _ => (1 : ℝ)) x := by
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [h1, h2]

lemma integrable_mul_indicators {α : Type*} [MeasureSpace α] [IsFiniteMeasure (volume : Measure α)]
    {S T : Set α} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    Integrable (fun x => S.indicator (fun _ => (1 : ℝ)) x * T.indicator (fun _ => (1 : ℝ)) x) volume := by
  have heq : (fun x => S.indicator (fun _ => (1 : ℝ)) x * T.indicator (fun _ => (1 : ℝ)) x) =
      (S ∩ T).indicator (fun _ => (1 : ℝ)) := funext (indicator_mul_indicator_one S T)
  rw [heq]; exact integrable_indicator_one (hS.inter hT)

/-! ### Section 1: Distance to integers `rho`, descent to `T1`, and surjective homomorphisms -/

noncomputable def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

lemma rho_nonneg (x : ℝ) : 0 ≤ rho x := by
  unfold rho
  exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

lemma rho_le_half (x : ℝ) : rho x ≤ 1 / 2 := by
  unfold rho
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

lemma rho_add_int (x : ℝ) (n : ℤ) : rho (x + n) = rho x := by
  simp [rho, Int.fract_add_intCast]

lemma rho_periodic : Function.Periodic rho 1 := fun x => by
  simpa using rho_add_int x 1

lemma rho_eq_abs_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    rho x = |x| := by
  unfold rho
  rcases hx with ⟨hlo, hhi⟩
  by_cases h0 : 0 ≤ x
  · have hf : Int.fract x = x := Int.fract_eq_self.mpr ⟨h0, by linarith⟩
    rw [hf, abs_of_nonneg h0, min_eq_left (by linarith)]
  · push Not at h0
    have hf : Int.fract x = x + 1 := by
      have h1 : Int.fract (x + 1) = x + 1 :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      simpa [Int.fract_add_one] using h1
    rw [hf, abs_of_neg h0, min_eq_right (by linarith)]
    ring

lemma exists_rep_Icc (x : ℝ) : ∃ n : ℤ, x - n ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  by_cases h : Int.fract x ≤ 1 / 2
  · refine ⟨⌊x⌋, ?_, ?_⟩
    · change -(1 / 2 : ℝ) ≤ Int.fract x; linarith [Int.fract_nonneg x]
    · exact h
  · refine ⟨⌊x⌋ + 1, ?_, ?_⟩
    · have heq : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = Int.fract x - 1 := by
        rw [Int.fract]; push_cast; ring
      rw [heq]; linarith
    · have heq : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = Int.fract x - 1 := by
        rw [Int.fract]; push_cast; ring
      rw [heq]; linarith [Int.fract_lt_one x]

lemma rho_le_abs (x : ℝ) : rho x ≤ |x| := by
  by_cases h : |x| ≤ 1 / 2
  · rw [rho_eq_abs_of_mem_Icc (abs_le.mp h)]
  · exact le_trans (rho_le_half x) (by linarith)

lemma rho_neg (x : ℝ) : rho (-x) = rho x := by
  obtain ⟨n, hn⟩ := exists_rep_Icc x
  have h1 : rho x = |x - n| := by
    rw [← rho_add_int x (-n)]
    simpa [sub_eq_add_neg] using rho_eq_abs_of_mem_Icc hn
  have h2 : rho (-x) = |-(x - n)| := by
    rw [← rho_add_int (-x) n]
    have hneg : -(x - n) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      constructor <;> linarith [hn.1, hn.2]
    have heq : -x + (n : ℝ) = -(x - n) := by ring
    rw [heq]
    exact rho_eq_abs_of_mem_Icc hneg
  rw [h1, h2, abs_neg]

lemma rho_add_le (x y : ℝ) : rho (x + y) ≤ rho x + rho y := by
  obtain ⟨nx, hnx⟩ := exists_rep_Icc x
  obtain ⟨ny, hny⟩ := exists_rep_Icc y
  have hx : rho x = |x - nx| := by
    rw [← rho_add_int x (-nx)]
    simpa [sub_eq_add_neg] using rho_eq_abs_of_mem_Icc hnx
  have hy : rho y = |y - ny| := by
    rw [← rho_add_int y (-ny)]
    simpa [sub_eq_add_neg] using rho_eq_abs_of_mem_Icc hny
  have hxy : rho (x + y) = rho ((x - nx) + (y - ny)) := by
    rw [← rho_add_int (x + y) (-(nx + ny))]
    congr 1; push_cast; ring
  rw [hxy, hx, hy]
  exact le_trans (rho_le_abs _) (abs_add_le _ _)

lemma rho_sub_le (x y : ℝ) : rho (x - y) ≤ rho x + rho y := by
  simpa [sub_eq_add_neg, rho_neg] using rho_add_le x (-y)

lemma abs_rho_sub_rho_le (x y : ℝ) : |rho x - rho y| ≤ |x - y| := by
  rw [abs_le]
  constructor
  · have h1 : rho y ≤ rho x + rho (y - x) := by
      simpa [add_sub_cancel] using rho_add_le x (y - x)
    have h2 : rho (y - x) ≤ |x - y| := by
      rw [abs_sub_comm]; exact rho_le_abs _
    linarith
  · have h1 : rho x ≤ rho y + rho (x - y) := by
      simpa [add_sub_cancel] using rho_add_le y (x - y)
    have h2 : rho (x - y) ≤ |x - y| := rho_le_abs _
    linarith

lemma continuous_rho : Continuous rho := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (abs_rho_sub_rho_le y x) hy

lemma two_mul_rho_le_abs_sin_pi (x : ℝ) : 2 * rho x ≤ |Real.sin (Real.pi * x)| := by
  obtain ⟨n, hn⟩ := exists_rep_Icc x
  have hrx : rho x = |x - n| := by
    rw [← rho_add_int x (-n)]
    simpa [sub_eq_add_neg] using rho_eq_abs_of_mem_Icc hn
  have hsin : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * (x - n))| := by
    have hx : Real.pi * x = Real.pi * (x - n) + n * Real.pi := by ring
    rw [hx, Real.sin_add_int_mul_pi]
    simp
  rw [hrx, hsin]
  have habs_sin : |Real.sin (Real.pi * (x - n))| = Real.sin (Real.pi * |x - n|) := by
    by_cases h0 : 0 ≤ x - n
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le h0)
        (by nlinarith [Real.pi_pos, hn.2])
    · push Not at h0
      rw [abs_of_neg h0, mul_neg, Real.sin_neg]
      have hpos : 0 ≤ Real.sin (Real.pi * -(x - n)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le (by linarith))
          (by nlinarith [Real.pi_pos, hn.1])
      rw [mul_neg, Real.sin_neg] at hpos
      rw [abs_of_nonpos (by linarith)]
  rw [habs_sin]
  have hle : Real.pi * |x - n| ≤ Real.pi / 2 := by
    have : |x - n| ≤ 1 / 2 := abs_le.mpr hn
    nlinarith [Real.pi_pos]
  have hmul := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg _)) hle
  have hsimp : 2 / Real.pi * (Real.pi * |x - n|) = 2 * |x - n| := by
    field_simp [Real.pi_ne_zero]
  linarith

noncomputable def rhoC (z : T1) : ℝ :=
  Quotient.liftOn' z rho (fun x y h => by
    rw [QuotientAddGroup.leftRel_apply] at h
    rcases AddSubgroup.mem_zmultiples_iff.mp h with ⟨k, hk⟩
    have hy : y = x + (k : ℝ) := by
      have : -x + y = (k : ℝ) := by simpa [zsmul_eq_mul] using hk.symm
      linarith
    rw [hy, rho_add_int])

@[simp]
lemma rhoC_coe (x : ℝ) : rhoC (x : T1) = rho x := rfl

lemma continuous_rhoC : Continuous rhoC :=
  continuous_quot_lift _ continuous_rho

lemma rhoC_nonneg (z : T1) : 0 ≤ rhoC z := by
  induction z using QuotientAddGroup.induction_on with
  | H x => exact rho_nonneg x

lemma rhoC_le_half (z : T1) : rhoC z ≤ 1 / 2 := by
  induction z using QuotientAddGroup.induction_on with
  | H x => exact rho_le_half x

lemma rhoC_neg (z : T1) : rhoC (-z) = rhoC z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    change rhoC ((-x : ℝ) : T1) = rhoC (x : T1)
    exact rho_neg x

lemma rhoC_add_le (z w : T1) : rhoC (z + w) ≤ rhoC z + rhoC w := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    induction w using QuotientAddGroup.induction_on with
    | H y =>
      change rhoC ((x + y : ℝ) : T1) ≤ rhoC (x : T1) + rhoC (y : T1)
      exact rho_add_le x y

lemma rhoC_sub_le (z w : T1) : rhoC (z - w) ≤ rhoC z + rhoC w := by
  simpa [sub_eq_add_neg, rhoC_neg] using rhoC_add_le z (-w)

lemma sixteen_mul_rhoC_sq_le_norm_sub_fourier_sq (z : T1) :
    16 * (rhoC z) ^ 2 ≤ ‖(1 : ℂ) - fourier 1 z‖ ^ 2 := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [rhoC_coe, fourier_coe_apply]
    have hnorm : ‖(1 : ℂ) - Complex.exp (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑x / ↑(1 : ℝ))‖ ^ 2 =
        4 * (Real.sin (Real.pi * x)) ^ 2 := by
      have harg : (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑x / ↑(1 : ℝ) : ℂ) =
          ↑(2 * Real.pi * x) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        sub_zero, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
        mul_one, zero_add, zero_sub]
      have hcos : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
        have := Real.cos_two_mul' (Real.pi * x)
        have h2 := Real.sin_sq_add_cos_sq (Real.pi * x)
        have heq : 2 * (Real.pi * x) = 2 * Real.pi * x := by ring
        rw [heq] at this
        linarith
      have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
      nlinarith
    rw [hnorm]
    have h1 := two_mul_rho_le_abs_sin_pi x
    have h2 := rho_nonneg x
    have h3 : (2 * rho x) ^ 2 ≤ |Real.sin (Real.pi * x)| ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    rw [sq_abs] at h3
    nlinarith

def badSetT : Set T1 := {z | rhoC z < 1 / 20}
def goodSetT : Set T1 := {z | 1 / 20 ≤ rhoC z}
def halfBadSetT : Set T1 := {z | rhoC z < 1 / 40}

lemma isOpen_badSetT : IsOpen badSetT :=
  isOpen_lt continuous_rhoC continuous_const

lemma isClosed_goodSetT : IsClosed goodSetT :=
  isClosed_le continuous_const continuous_rhoC

lemma isOpen_halfBadSetT : IsOpen halfBadSetT :=
  isOpen_lt continuous_rhoC continuous_const

lemma measurableSet_badSetT : MeasurableSet badSetT := isOpen_badSetT.measurableSet
lemma measurableSet_goodSetT : MeasurableSet goodSetT := isClosed_goodSetT.measurableSet
lemma measurableSet_halfBadSetT : MeasurableSet halfBadSetT := isOpen_halfBadSetT.measurableSet

lemma integral_indicator_ball_T1 (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∫ z : T1, ({w : T1 | rhoC w < r}).indicator (fun _ => (1 : ℝ)) z = 2 * r := by
  rw [← AddCircle.integral_preimage (1 : ℝ) (-(1 / 2 : ℝ))]
  have hset : ∀ a ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1),
      ({w : T1 | rhoC w < r}).indicator (fun _ => (1 : ℝ)) (a : T1) =
      (Set.Ioo (-r) r).indicator (fun _ => (1 : ℝ)) a := by
    intro a ha
    have ha' : a ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨le_of_lt ha.1, by linarith [ha.2]⟩
    simp only [Set.indicator, Set.mem_ofPred_eq, rhoC_coe, rho_eq_abs_of_mem_Icc ha',
      Set.mem_Ioo, abs_lt]
  rw [setIntegral_congr_fun measurableSet_Ioc hset]
  rw [MeasureTheory.integral_indicator measurableSet_Ioo]
  rw [Measure.restrict_restrict measurableSet_Ioo]
  have hsub : Set.Ioo (-r) r ⊆ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Set.inter_eq_left.mpr hsub]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (by linarith)]
  ring

lemma integral_badSetT :
    ∫ z : T1, badSetT.indicator (fun _ => (1 : ℝ)) z = 1 / 10 := by
  have h := integral_indicator_ball_T1 (1 / 20) (by norm_num) (by norm_num)
  simpa [badSetT] using h.trans (by norm_num)

lemma integral_halfBadSetT :
    ∫ z : T1, halfBadSetT.indicator (fun _ => (1 : ℝ)) z = 1 / 20 := by
  have h := integral_indicator_ball_T1 (1 / 40) (by norm_num) (by norm_num)
  simpa [halfBadSetT] using h.trans (by norm_num)

lemma integral_goodSetT :
    ∫ z : T1, goodSetT.indicator (fun _ => (1 : ℝ)) z = 9 / 10 := by
  have hadd : ∀ z : T1, goodSetT.indicator (fun _ => (1 : ℝ)) z +
      badSetT.indicator (fun _ => (1 : ℝ)) z = 1 := by
    intro z
    by_cases h : rhoC z < 1 / 20
    · have hg : z ∉ goodSetT := by simp [goodSetT]; linarith
      have hb : z ∈ badSetT := h
      rw [Set.indicator_of_notMem hg, Set.indicator_of_mem hb]; norm_num
    · have hg : z ∈ goodSetT := not_lt.mp h
      have hb : z ∉ badSetT := h
      rw [Set.indicator_of_mem hg, Set.indicator_of_notMem hb]; norm_num
  have hint_g : Integrable (goodSetT.indicator (fun _ => (1 : ℝ))) (volume : Measure T1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_goodSetT
  have hint_b : Integrable (badSetT.indicator (fun _ => (1 : ℝ))) (volume : Measure T1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_badSetT
  have hsum : (∫ z : T1, goodSetT.indicator (fun _ => (1 : ℝ)) z) +
      (∫ z : T1, badSetT.indicator (fun _ => (1 : ℝ)) z) = 1 := by
    rw [← integral_add hint_g hint_b]
    simp [hadd]
  linarith [integral_badSetT]

lemma boundary_shift_bad_good (y : T1) :
    ∫ s : T1, (badSetT.indicator (fun _ => (1 : ℝ)) s *
      goodSetT.indicator (fun _ => (1 : ℝ)) (s + y)) ≤ rhoC y := by
  induction y using QuotientAddGroup.induction_on with
  | H y0 =>
    obtain ⟨n, hn⟩ := exists_rep_Icc y0
    have hy_eq : (y0 : T1) = ((y0 - n : ℝ) : T1) := by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-n, ?_⟩
      simp [zsmul_eq_mul]; ring
    rw [hy_eq]
    set t := y0 - n
    have ht : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := hn
    rw [rhoC_coe, rho_eq_abs_of_mem_Icc ht]
    by_cases hbig : 1 / 10 ≤ |t|
    · calc ∫ s : T1, badSetT.indicator (fun _ => (1 : ℝ)) s *
              goodSetT.indicator (fun _ => (1 : ℝ)) (s + (t : T1))
          ≤ ∫ s : T1, badSetT.indicator (fun _ => (1 : ℝ)) s := by
            apply integral_mono_of_nonneg
            · exact Filter.Eventually.of_forall fun s =>
                mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) s)
                  (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
            · exact (integrable_const (1 : ℝ)).indicator measurableSet_badSetT
            · exact Filter.Eventually.of_forall fun s => by
                have hle : goodSetT.indicator (fun _ => (1 : ℝ)) (s + (t : T1)) ≤ 1 := by
                  by_cases h : s + (t : T1) ∈ goodSetT <;> simp [h]
                nlinarith [Set.indicator_nonneg (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) s (s := badSetT)]
        _ = 1 / 10 := integral_badSetT
        _ ≤ |t| := hbig
    · push Not at hbig
      rw [← AddCircle.integral_preimage (1 : ℝ) (-(1 / 2 : ℝ))]
      have ht_abs : -(1 / 10 : ℝ) < t ∧ t < 1 / 10 := abs_lt.mp hbig
      have hfinIoc : IsFiniteMeasure (volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))) :=
        ⟨by simp [Real.volume_Ioc]⟩
      have hint_lhs : IntegrableOn (fun a : ℝ => badSetT.indicator (fun _ => (1 : ℝ)) (a : T1) *
            goodSetT.indicator (fun _ => (1 : ℝ)) ((a : T1) + (t : T1)))
            (Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) volume := by
        refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun a => ?_)
        · exact (((measurable_const.indicator measurableSet_badSetT).mul
            ((measurable_const.indicator measurableSet_goodSetT).comp (measurable_add_const _))).comp
            QuotientAddGroup.continuous_mk.measurable).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          have h1 : |badSetT.indicator (fun _ => (1 : ℝ)) (a : T1)| ≤ 1 := by
            by_cases h : (a : T1) ∈ badSetT <;> simp [h]
          have h2 : |goodSetT.indicator (fun _ => (1 : ℝ)) ((a : T1) + (t : T1))| ≤ 1 := by
            by_cases h : (a : T1) + (t : T1) ∈ goodSetT <;> simp [h]
          nlinarith [abs_nonneg (badSetT.indicator (fun _ => (1 : ℝ)) (a : T1)),
            abs_nonneg (goodSetT.indicator (fun _ => (1 : ℝ)) ((a : T1) + (t : T1)))]
      by_cases ht0 : 0 ≤ t
      · have hle_ind : ∀ a ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1),
            badSetT.indicator (fun _ => (1 : ℝ)) (a : T1) *
              goodSetT.indicator (fun _ => (1 : ℝ)) ((a : T1) + (t : T1)) ≤
            (Set.Ico (1 / 20 - t) (1 / 20)).indicator (fun _ => (1 : ℝ)) a := by
          intro a ha
          have ha' : a ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨le_of_lt ha.1, by linarith [ha.2]⟩
          by_cases hbad : (a : T1) ∈ badSetT
          · have habs : |a| < 1 / 20 := by
              have hlt : rhoC (a : T1) < 1 / 20 := hbad
              rwa [rhoC_coe, rho_eq_abs_of_mem_Icc ha'] at hlt
            have hat' : a + t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
              rcases abs_lt.mp habs with ⟨h1, h2⟩
              constructor <;> linarith
            by_cases hgood : (a : T1) + (t : T1) ∈ goodSetT
            · have hgt : 1 / 20 ≤ |a + t| := by
                have hge : 1 / 20 ≤ rhoC ((a + t : ℝ) : T1) := hgood
                rwa [rhoC_coe, rho_eq_abs_of_mem_Icc hat'] at hge
              rcases abs_lt.mp habs with ⟨h1, h2⟩
              have hmem : a ∈ Set.Ico (1 / 20 - t) (1 / 20) := by
                refine ⟨?_, h2⟩
                rcases le_or_gt 0 (a + t) with hpos | hneg
                · rw [abs_of_nonneg hpos] at hgt; linarith
                · rw [abs_of_neg hneg] at hgt; linarith
              rw [Set.indicator_of_mem hbad, Set.indicator_of_mem hgood, Set.indicator_of_mem hmem]
              norm_num
            · rw [Set.indicator_of_notMem hgood, mul_zero]
              exact Set.indicator_nonneg (fun _ _ => zero_le_one) a
          · rw [Set.indicator_of_notMem hbad, zero_mul]
            exact Set.indicator_nonneg (fun _ _ => zero_le_one) a
        calc ∫ a in Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1),
              badSetT.indicator (fun _ => (1 : ℝ)) (a : T1) *
                goodSetT.indicator (fun _ => (1 : ℝ)) ((a : T1) + (t : T1))
            ≤ ∫ a in Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1),
              (Set.Ico (1 / 20 - t) (1 / 20)).indicator (fun _ => (1 : ℝ)) a := by
              apply setIntegral_mono_on hint_lhs
              · exact (integrable_const (1 : ℝ)).indicator measurableSet_Ico
              · exact measurableSet_Ioc
              · exact hle_ind
          _ = t := by
              rw [MeasureTheory.integral_indicator measurableSet_Ico,
                Measure.restrict_restrict measurableSet_Ico]
              have hsub : Set.Ico (1 / 20 - t) (1 / 20) ⊆ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
                intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
              rw [Set.inter_eq_left.mpr hsub]
              simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico]
              rw [ENNReal.toReal_ofReal (by linarith)]; ring
          _ = |t| := (abs_of_nonneg ht0).symm
      · push Not at ht0
        have hle_ind : ∀ a ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1),
            badSetT.indicator (fun _ => (1 : ℝ)) (a : T1) *
              goodSetT.indicator (fun _ => (1 : ℝ)) ((a : T1) + (t : T1)) ≤
            (Set.Ioc (-(1 / 20 : ℝ)) (-(1 / 20 : ℝ) - t)).indicator (fun _ => (1 : ℝ)) a := by
          intro a ha
          have ha' : a ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨le_of_lt ha.1, by linarith [ha.2]⟩
          by_cases hbad : (a : T1) ∈ badSetT
          · have habs : |a| < 1 / 20 := by
              have hlt : rhoC (a : T1) < 1 / 20 := hbad
              rwa [rhoC_coe, rho_eq_abs_of_mem_Icc ha'] at hlt
            have hat' : a + t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
              rcases abs_lt.mp habs with ⟨h1, h2⟩
              constructor <;> linarith
            by_cases hgood : (a : T1) + (t : T1) ∈ goodSetT
            · have hgt : 1 / 20 ≤ |a + t| := by
                have hge : 1 / 20 ≤ rhoC ((a + t : ℝ) : T1) := hgood
                rwa [rhoC_coe, rho_eq_abs_of_mem_Icc hat'] at hge
              rcases abs_lt.mp habs with ⟨h1, h2⟩
              have hmem : a ∈ Set.Ioc (-(1 / 20 : ℝ)) (-(1 / 20 : ℝ) - t) := by
                refine ⟨h1, ?_⟩
                rcases le_or_gt 0 (a + t) with hpos | hneg
                · rw [abs_of_nonneg hpos] at hgt; linarith
                · rw [abs_of_neg hneg] at hgt; linarith
              rw [Set.indicator_of_mem hbad, Set.indicator_of_mem hgood, Set.indicator_of_mem hmem]
              norm_num
            · rw [Set.indicator_of_notMem hgood, mul_zero]
              exact Set.indicator_nonneg (fun _ _ => zero_le_one) a
          · rw [Set.indicator_of_notMem hbad, zero_mul]
            exact Set.indicator_nonneg (fun _ _ => zero_le_one) a
        calc ∫ a in Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1),
              badSetT.indicator (fun _ => (1 : ℝ)) (a : T1) *
                goodSetT.indicator (fun _ => (1 : ℝ)) ((a : T1) + (t : T1))
            ≤ ∫ a in Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1),
              (Set.Ioc (-(1 / 20 : ℝ)) (-(1 / 20 : ℝ) - t)).indicator (fun _ => (1 : ℝ)) a := by
              apply setIntegral_mono_on hint_lhs
              · exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
              · exact measurableSet_Ioc
              · exact hle_ind
          _ = -t := by
              rw [MeasureTheory.integral_indicator measurableSet_Ioc,
                Measure.restrict_restrict measurableSet_Ioc]
              have hsub : Set.Ioc (-(1 / 20 : ℝ)) (-(1 / 20 : ℝ) - t) ⊆
                  Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
                intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
              rw [Set.inter_eq_left.mpr hsub]
              simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc]
              rw [ENNReal.toReal_ofReal (by linarith)]; ring
          _ = |t| := (abs_of_neg ht0).symm

lemma boundary_shift_good_bad (y : T1) :
    ∫ s : T1, (goodSetT.indicator (fun _ => (1 : ℝ)) s *
      badSetT.indicator (fun _ => (1 : ℝ)) (s + y)) ≤ rhoC y := by
  have hshift := integral_add_right_eq_self (μ := (volume : Measure T1))
    (fun s : T1 => badSetT.indicator (fun _ => (1 : ℝ)) s *
      goodSetT.indicator (fun _ => (1 : ℝ)) (s + (-y))) y
  have heq : (fun s : T1 => goodSetT.indicator (fun _ => (1 : ℝ)) s *
      badSetT.indicator (fun _ => (1 : ℝ)) (s + y)) =
      (fun s : T1 => badSetT.indicator (fun _ => (1 : ℝ)) (s + y) *
        goodSetT.indicator (fun _ => (1 : ℝ)) (s + y + (-y))) := by
    ext s; rw [add_neg_cancel_right, mul_comm]
  rw [heq, hshift]
  simpa [rhoC_neg] using boundary_shift_bad_good (-y)

/-! ### Master Measure-Preserving Lemma for Surjective Continuous `AddMonoidHom`s -/

lemma measurePreserving_of_surjective_addMonoidHom
    {G H : Type*} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [MeasureSpace G] [BorelSpace G] [IsProbabilityMeasure (volume : Measure G)]
    [Measure.IsAddLeftInvariant (volume : Measure G)]
    [TopologicalSpace H] [AddCommGroup H] [IsTopologicalAddGroup H]
    [MeasureSpace H] [BorelSpace H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [Measure.IsAddHaarMeasure (volume : Measure H)]
    [IsProbabilityMeasure (volume : Measure H)]
    (φ : G →+ H) (hcont : Continuous φ) (hsurj : Function.Surjective φ) :
    MeasurePreserving φ volume volume := by
  refine ⟨hcont.measurable, ?_⟩
  set μ' : Measure H := Measure.map φ volume
  have hprob : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hlinv : μ'.IsAddLeftInvariant := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hsurj y
    have hm1 : Measurable (fun z : H => φ x + z) := by fun_prop
    have hm2 : Measurable (fun z : G => x + z) := by fun_prop
    change Measure.map (fun z : H => φ x + z) (Measure.map φ volume) = Measure.map φ volume
    rw [Measure.map_map hm1 hcont.measurable]
    have hcomp : ((fun z : H => φ x + z) ∘ φ) = φ ∘ (fun z : G => x + z) := by
      ext g; simp [Function.comp, map_add]
    rw [hcomp, ← Measure.map_map hcont.measurable hm2]
    rw [Measure.IsAddLeftInvariant.map_add_left_eq_self]
  have hsmul := Measure.isAddLeftInvariant_eq_smul μ' (volume : Measure H)
  have h1 : μ' Set.univ = 1 := measure_univ
  have h2 : (volume : Measure H) Set.univ = 1 := measure_univ
  have hc : μ'.addHaarScalarFactor volume = 1 := by
    have := congrArg (fun m : Measure H => m Set.univ) hsmul
    simp only [smul_apply, h1, h2] at this
    rw [ENNReal.smul_def, smul_eq_mul, mul_one] at this
    exact ENNReal.coe_injective this.symm
  rw [hsmul, hc, one_smul]

lemma measurePreserving_zsmul (k : ℤ) (hk : k ≠ 0) :
    MeasurePreserving (fun z : T1 => k • z) volume volume := by
  let φ : T1 →+ T1 :=
    { toFun := fun z => k • z
      map_zero' := by simp
      map_add' := fun x y => smul_add k x y }
  have hcont : Continuous φ := continuous_zsmul k
  have hsurj : Function.Surjective φ := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H r =>
      refine ⟨((r / (k : ℝ) : ℝ) : T1), ?_⟩
      change k • ((r / (k : ℝ) : ℝ) : T1) = (r : T1)
      rw [← QuotientAddGroup.mk_zsmul]
      congr 1
      have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      simp [zsmul_eq_mul]; field_simp [hkR]
  exact measurePreserving_of_surjective_addMonoidHom φ hcont hsurj

lemma measurePreserving_dot {d : ℕ} (r : Fin d → ℤ) (hr : r ≠ 0) :
    MeasurePreserving (fun u : Td d => ∑ j : Fin d, r j • u j) volume volume := by
  let φ : Td d →+ T1 :=
    { toFun := fun u => ∑ j : Fin d, r j • u j
      map_zero' := by simp
      map_add' := fun u v => by simp [smul_add, Finset.sum_add_distrib] }
  have hcont : Continuous φ := by
    change Continuous (fun u : Td d => ∑ j : Fin d, r j • u j)
    fun_prop
  have hsurj : Function.Surjective φ := by
    have hex : ∃ j₀ : Fin d, r j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hr (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H t =>
      set z : T1 := ((t / (r j₀ : ℝ) : ℝ) : T1)
      have hz : r j₀ • z = (t : T1) := by
        rw [← QuotientAddGroup.mk_zsmul]
        congr 1
        have hne : (r j₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj₀
        simp [zsmul_eq_mul]; field_simp [hne]
      refine ⟨Pi.single j₀ z, ?_⟩
      change ∑ j : Fin d, r j • Pi.single j₀ z j = (t : T1)
      rw [Finset.sum_eq_single j₀]
      · simpa using hz
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
  exact measurePreserving_of_surjective_addMonoidHom φ hcont hsurj

lemma measurePreserving_pair_dot {p₁ p₂ : Fin 2 → ℤ}
    (hdet : p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0 ≠ 0) :
    MeasurePreserving (fun u : Td 2 => ![p₁ 0 • u 0 + p₁ 1 • u 1, p₂ 0 • u 0 + p₂ 1 • u 1])
      volume volume := by
  let φ : Td 2 →+ Td 2 :=
    { toFun := fun u => ![p₁ 0 • u 0 + p₁ 1 • u 1, p₂ 0 • u 0 + p₂ 1 • u 1]
      map_zero' := by ext i; fin_cases i <;> simp
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [smul_add] <;> abel }
  have hcont : Continuous φ := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact ((continuous_zsmul (p₁ 0)).comp (continuous_apply 0)).add
        ((continuous_zsmul (p₁ 1)).comp (continuous_apply 1))
    · exact ((continuous_zsmul (p₂ 0)).comp (continuous_apply 0)).add
        ((continuous_zsmul (p₂ 1)).comp (continuous_apply 1))
  have hsurj : Function.Surjective φ := by
    intro y
    induction y0 : y 0 using QuotientAddGroup.induction_on with
    | H r0 =>
      induction y1 : y 1 using QuotientAddGroup.induction_on with
      | H r1 =>
        set D : ℝ := (p₁ 0 : ℝ) * (p₂ 1 : ℝ) - (p₁ 1 : ℝ) * (p₂ 0 : ℝ)
        have hD : D ≠ 0 := by
          have : (D : ℝ) = ((p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0 : ℤ) : ℝ) := by push_cast; rfl
          rw [this]; exact Int.cast_ne_zero.mpr hdet
        set x0 : ℝ := ((p₂ 1 : ℝ) * r0 - (p₁ 1 : ℝ) * r1) / D
        set x1 : ℝ := (-(p₂ 0 : ℝ) * r0 + (p₁ 0 : ℝ) * r1) / D
        refine ⟨![(x0 : T1), (x1 : T1)], ?_⟩
        ext i; fin_cases i
        · change p₁ 0 • (x0 : T1) + p₁ 1 • (x1 : T1) = y 0
          rw [y0, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
          congr 1
          simp only [zsmul_eq_mul, x0, x1]
          field_simp [hD]; simp only [D]; ring
        · change p₂ 0 • (x0 : T1) + p₂ 1 • (x1 : T1) = y 1
          rw [y1, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
          congr 1
          simp only [zsmul_eq_mul, x0, x1]
          field_simp [hD]; simp only [D]; ring
  exact measurePreserving_of_surjective_addMonoidHom φ hcont hsurj

/-! ### Section 2: Squared Fejér Kernel and First Moment Bound -/

lemma integrable_sum_finset {α β E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [DecidableEq β]
    (s : Finset β) (f : β → α → E) (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun a => ∑ b ∈ s, f b a) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hnot ih =>
    simp only [Finset.sum_insert hnot]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih (fun c hc => hf c (Finset.mem_insert_of_mem hc)))

lemma integral_sum_finset {α β E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq β]
    (s : Finset β) (f : β → α → E) (hf : ∀ b ∈ s, Integrable (f b) μ) :
    ∫ a, ∑ b ∈ s, f b a ∂μ = ∑ b ∈ s, ∫ a, f b a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hnot ih =>
    simp only [Finset.sum_insert hnot]
    have h1 : Integrable (f b) μ := hf b (Finset.mem_insert_self b s)
    have h2 : Integrable (fun a => ∑ c ∈ s, f c a) μ :=
      integrable_sum_finset s f fun c hc => hf c (Finset.mem_insert_of_mem hc)
    rw [integral_add h1 h2, ih (fun c hc => hf c (Finset.mem_insert_of_mem hc))]

lemma integral_fourier_T1 (n : ℤ) :
    ∫ z : T1, fourier n z = if n = 0 then (1 : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]
    rw [← AddCircle.integral_preimage (1 : ℝ) 0]
    have heq : ∫ a in Set.Ioc (0 : ℝ) (0 + 1), fourier n (a : T1) =
        ∫ a in (0 : ℝ)..1, Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑a) := by
      rw [zero_add, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro a _; dsimp only; rw [fourier_coe_apply]; simp
    rw [heq]
    set c : ℂ := 2 * ↑Real.pi * Complex.I * ↑n
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hn]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * ↑t) / c) (Complex.exp (c * ↑x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * ↑t)) volume 0 1 :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp c = 1 := by
      simp only [c]
      have : (2 * ↑Real.pi * Complex.I * ↑n : ℂ) = ↑n * (2 * ↑Real.pi * Complex.I) := by ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]

lemma integral_norm_sq_trigPoly (s : Finset ℤ) (a : ℤ → ℝ) :
    ∫ z : T1, ‖∑ k ∈ s, (a k : ℂ) * fourier k z‖ ^ 2 = ∑ k ∈ s, (a k) ^ 2 := by
  have hpt : ∀ z : T1, ((‖∑ k ∈ s, (a k : ℂ) * fourier k z‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ s, ∑ l ∈ s, ((a k * a l : ℝ) : ℂ) * fourier (k - l) z := by
    intro z
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    rw [map_mul, Complex.conj_ofReal, ← fourier_neg]
    rw [show k - l = k + (-l) from sub_eq_add_neg k l, fourier_add]
    push_cast; ring
  have hC : ((∫ z : T1, ‖∑ k ∈ s, (a k : ℂ) * fourier k z‖ ^ 2 : ℝ) : ℂ) =
      ∫ z : T1, ((‖∑ k ∈ s, (a k : ℂ) * fourier k z‖ ^ 2 : ℝ) : ℂ) :=
    (integral_ofReal).symm
  apply Complex.ofReal_injective
  rw [hC]
  simp_rw [hpt]
  rw [integral_sum_finset]
  · rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro k hk
    rw [integral_sum_finset _ (fun l z => ((a k * a l : ℝ) : ℂ) * fourier (k - l) z) (fun l _ =>
      ((continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)))]
    simp_rw [integral_const_mul, integral_fourier_T1]
    rw [Finset.sum_eq_single k]
    · simp [sq]
    · intro l _ hne
      have hne' : k - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne'), mul_zero]
    · intro h; exact absurd hk h
  · intro k _
    exact integrable_sum_finset _ _ fun l _ =>
      (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

noncomputable def fejerCoeff (M : ℕ) (k : ℤ) : ℝ :=
  max 0 (1 - |(k : ℝ)| / (M : ℝ))

noncomputable def fejerTrig (M : ℕ) (z : T1) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), (fejerCoeff M k : ℂ) * fourier k z

lemma continuous_fejerTrig (M : ℕ) : Continuous (fejerTrig M) := by
  unfold fejerTrig; fun_prop

lemma fejerCoeff_neg (M : ℕ) (k : ℤ) : fejerCoeff M (-k) = fejerCoeff M k := by
  simp [fejerCoeff]

lemma fejerCoeff_eq_of_abs_le {M : ℕ} (hM : 1 ≤ M) {k : ℤ} (hk : |k| ≤ M) :
    fejerCoeff M k = 1 - |(k : ℝ)| / (M : ℝ) := by
  unfold fejerCoeff
  apply max_eq_right
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  rw [sub_nonneg, div_le_one hMpos]
  exact_mod_cast hk

lemma fejerCoeff_eq_zero_of_le_abs {M : ℕ} (hM : 1 ≤ M) {k : ℤ} (hk : (M : ℤ) ≤ |k|) :
    fejerCoeff M k = 0 := by
  unfold fejerCoeff
  apply max_eq_left
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  rw [sub_nonpos, one_le_div hMpos]
  exact_mod_cast hk

lemma fejerTrig_conj (M : ℕ) (z : T1) : starRingEnd ℂ (fejerTrig M z) = fejerTrig M z := by
  unfold fejerTrig
  rw [map_sum]
  refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ _ k₂ _ h; omega
  · intro k hk; refine ⟨-k, ?_, by ring⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k _
    rw [map_mul, Complex.conj_ofReal, ← fourier_neg, fejerCoeff_neg]

noncomputable def fejerNorm (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), (fejerCoeff M k) ^ 2

lemma fejerNorm_eq (M : ℕ) (hM : 1 ≤ M) :
    fejerNorm M = (2 * (M : ℝ) ^ 2 + 1) / (3 * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  unfold fejerNorm
  have hsplit : ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), (fejerCoeff M k) ^ 2 =
      1 + 2 * ∑ j ∈ Finset.range (M - 1), (1 - ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by
    have hbij : ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), (fejerCoeff M k) ^ 2 =
        (fejerCoeff M 0) ^ 2 +
        ∑ k ∈ Finset.Icc (1 : ℤ) ((M : ℤ) - 1), (fejerCoeff M k) ^ 2 +
        ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) (-1), (fejerCoeff M k) ^ 2 := by
      have hdisj1 : Disjoint ({0} : Finset ℤ) (Finset.Icc (1 : ℤ) ((M : ℤ) - 1)) := by
        simp [Finset.mem_Icc]
      have hdisj2 : Disjoint ({0} ∪ Finset.Icc (1 : ℤ) ((M : ℤ) - 1))
          (Finset.Icc (-(M : ℤ) + 1) (-1)) := by
        rw [Finset.disjoint_left]; intro x hx hx2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hx hx2
        omega
      have hunion : Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) =
          ({0} ∪ Finset.Icc (1 : ℤ) ((M : ℤ) - 1)) ∪ Finset.Icc (-(M : ℤ) + 1) (-1) := by
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
      rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    rw [hbij]
    have h0 : fejerCoeff M 0 = 1 := by simp [fejerCoeff]
    have hneg : ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) (-1), (fejerCoeff M k) ^ 2 =
        ∑ k ∈ Finset.Icc (1 : ℤ) ((M : ℤ) - 1), (fejerCoeff M k) ^ 2 := by
      refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro k hk; refine ⟨-k, ?_, by ring⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k _; rw [fejerCoeff_neg]
    rw [h0, one_pow, hneg]
    have hpos : ∑ k ∈ Finset.Icc (1 : ℤ) ((M : ℤ) - 1), (fejerCoeff M k) ^ 2 =
        ∑ j ∈ Finset.range (M - 1), (1 - ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by
      refine Finset.sum_bij (fun k _ => (k - 1).toNat) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        refine ⟨(j : ℤ) + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc]; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hkm : |k| ≤ M := by rw [abs_of_nonneg (by omega)]; omega
        rw [fejerCoeff_eq_of_abs_le hM hkm]
        have hkR : |(k : ℝ)| = (((k - 1).toNat + 1 : ℕ) : ℝ) := by
          rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k))]
          have : ((k - 1).toNat + 1 : ℤ) = k := by omega
          exact_mod_cast this.symm
        rw [hkR]
    rw [hpos]; ring
  rw [hsplit]
  have hsum_sq : ∀ n : ℕ, 6 * ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  have hsum_id : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  have hexp : ∑ j ∈ Finset.range (M - 1), (1 - ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 =
      ((M - 1 : ℕ) : ℝ) - (2 / (M : ℝ)) * (∑ j ∈ Finset.range (M - 1), ((j + 1 : ℕ) : ℝ)) +
      (1 / (M : ℝ) ^ 2) * (∑ j ∈ Finset.range (M - 1), ((j + 1 : ℕ) : ℝ) ^ 2) := by
    have : ∀ j ∈ Finset.range (M - 1),
        (1 - ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 =
        1 - (2 / (M : ℝ)) * ((j + 1 : ℕ) : ℝ) + (1 / (M : ℝ) ^ 2) * ((j + 1 : ℕ) : ℝ) ^ 2 := by
      intro j _; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp]
  have h1 := hsum_id (M - 1)
  have h2 := hsum_sq (M - 1)
  have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub hM, Nat.cast_one]
  rw [hMsub] at h1 h2 ⊢
  field_simp [hMpos.ne']
  nlinarith

lemma fejerNorm_pos (M : ℕ) (hM : 1 ≤ M) : 0 < fejerNorm M := by
  rw [fejerNorm_eq M hM]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  positivity

noncomputable def fejerKernel (M : ℕ) (z : T1) : ℝ :=
  ‖fejerTrig M z‖ ^ 2 / fejerNorm M

lemma continuous_fejerKernel (M : ℕ) : Continuous (fejerKernel M) := by
  unfold fejerKernel
  exact ((continuous_fejerTrig M).norm.pow 2).div_const _

lemma fejerKernel_nonneg (M : ℕ) (hM : 1 ≤ M) (z : T1) : 0 ≤ fejerKernel M z :=
  div_nonneg (sq_nonneg _) (fejerNorm_pos M hM).le

lemma integral_fejerKernel (M : ℕ) (hM : 1 ≤ M) : ∫ z : T1, fejerKernel M z = 1 := by
  unfold fejerKernel
  rw [integral_div]
  have h := integral_norm_sq_trigPoly (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)) (fejerCoeff M)
  change (∫ z : T1, ‖fejerTrig M z‖ ^ 2) / fejerNorm M = 1
  unfold fejerTrig at *
  rw [h]
  exact div_self (fejerNorm_pos M hM).ne'

lemma integral_rhoC_sq_mul_fejerKernel_le (M : ℕ) (hM : 1 ≤ M) :
    ∫ z : T1, (rhoC z) ^ 2 * fejerKernel M z ≤ 3 / (16 * (M : ℝ) ^ 2) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hZpos : 0 < fejerNorm M := fejerNorm_pos M hM
  have hdiff : ∀ z : T1, ((1 : ℂ) - fourier 1 z) * fejerTrig M z =
      ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ),
        ((fejerCoeff M k - fejerCoeff M (k - 1) : ℝ) : ℂ) * fourier k z := by
    intro z
    rw [sub_mul, one_mul]
    unfold fejerTrig
    rw [Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        fourier 1 z * ((fejerCoeff M k : ℂ) * fourier k z) =
        ∑ k ∈ Finset.Icc (-(M : ℤ) + 2) (M : ℤ),
          (fejerCoeff M (k - 1) : ℂ) * fourier k z := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro k hk; refine ⟨k - 1, ?_, by ring⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k _
        rw [show k + 1 - 1 = k by ring]
        have hf : fourier 1 z * fourier k z = fourier (k + 1) z := by
          rw [mul_comm, ← fourier_add]
        calc fourier 1 z * ((fejerCoeff M k : ℂ) * fourier k z)
            = (fejerCoeff M k : ℂ) * (fourier 1 z * fourier k z) := by ring
          _ = (fejerCoeff M k : ℂ) * fourier (k + 1) z := by rw [hf]
    rw [hshift]
    have h1 : ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), (fejerCoeff M k : ℂ) * fourier k z =
        ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ), (fejerCoeff M k : ℂ) * fourier k z := by
      apply Finset.sum_subset
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k hk hnot
        simp only [Finset.mem_Icc] at hk hnot
        have hkM : k = M := by omega
        subst hkM
        have hz : fejerCoeff M M = 0 := fejerCoeff_eq_zero_of_le_abs hM (by simp)
        simp [hz]
    have h2 : ∑ k ∈ Finset.Icc (-(M : ℤ) + 2) (M : ℤ), (fejerCoeff M (k - 1) : ℂ) * fourier k z =
        ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ), (fejerCoeff M (k - 1) : ℂ) * fourier k z := by
      apply Finset.sum_subset
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k hk hnot
        simp only [Finset.mem_Icc] at hk hnot
        have hkM : k = -(M : ℤ) + 1 := by omega
        subst hkM
        have hz : fejerCoeff M (-(M : ℤ)) = 0 := fejerCoeff_eq_zero_of_le_abs hM (by simp)
        rw [show -(M : ℤ) + 1 - 1 = -(M : ℤ) by ring, hz]; simp
    rw [h1, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    push_cast; ring
  have hInt_norm : ∫ z : T1, ‖((1 : ℂ) - fourier 1 z) * fejerTrig M z‖ ^ 2 = 2 / (M : ℝ) := by
    simp_rw [hdiff]
    rw [integral_norm_sq_trigPoly]
    have hterm : ∀ k ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ),
        (fejerCoeff M k - fejerCoeff M (k - 1)) ^ 2 = (1 / (M : ℝ)) ^ 2 := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk1 : |k| ≤ M := abs_le.mpr ⟨by omega, hk.2⟩
      have hk2 : |k - 1| ≤ M := abs_le.mpr ⟨by omega, by omega⟩
      rw [fejerCoeff_eq_of_abs_le hM hk1, fejerCoeff_eq_of_abs_le hM hk2]
      by_cases h0 : 1 ≤ k
      · have h0' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k)
        have h0'' : (0 : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k - 1)
        rw [abs_of_nonneg h0', abs_of_nonneg h0'']; push_cast; ring
      · have h0' : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
        have h0'' : ((k - 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : k - 1 ≤ 0)
        rw [abs_of_nonpos h0', abs_of_nonpos h0'']; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    have hcard : (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)).card = 2 * M := by
      rw [Int.card_Icc]; omega
    rw [hcard, nsmul_eq_mul]
    push_cast; field_simp [hMpos.ne']
  have hle : 16 * (∫ z : T1, (rhoC z) ^ 2 * fejerKernel M z) ≤ (2 / (M : ℝ)) / fejerNorm M := by
    rw [← integral_const_mul, ← hInt_norm, ← integral_div]
    apply integral_mono
    · exact (continuous_const.mul ((continuous_rhoC.pow 2).mul (continuous_fejerKernel M))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((((continuous_const.sub (fourier 1).continuous).mul
        (continuous_fejerTrig M)).norm.pow 2).div_const _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro z
      change 16 * ((rhoC z) ^ 2 * fejerKernel M z) ≤
        ‖((1 : ℂ) - fourier 1 z) * fejerTrig M z‖ ^ 2 / fejerNorm M
      unfold fejerKernel
      rw [norm_mul, mul_pow]
      have h16 := sixteen_mul_rhoC_sq_le_norm_sub_fourier_sq z
      have hsq : 0 ≤ ‖fejerTrig M z‖ ^ 2 := sq_nonneg _
      have hmul : 16 * (rhoC z) ^ 2 * ‖fejerTrig M z‖ ^ 2 ≤
          ‖(1 : ℂ) - fourier 1 z‖ ^ 2 * ‖fejerTrig M z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h16 hsq
      calc 16 * ((rhoC z) ^ 2 * (‖fejerTrig M z‖ ^ 2 / fejerNorm M))
          = (16 * (rhoC z) ^ 2 * ‖fejerTrig M z‖ ^ 2) / fejerNorm M := by ring
        _ ≤ (‖(1 : ℂ) - fourier 1 z‖ ^ 2 * ‖fejerTrig M z‖ ^ 2) / fejerNorm M :=
            div_le_div_of_nonneg_right hmul hZpos.le
  rw [fejerNorm_eq M hM] at hle
  have hfrac : (2 / (M : ℝ)) / ((2 * (M : ℝ) ^ 2 + 1) / (3 * (M : ℝ))) ≤ 3 / (M : ℝ) ^ 2 := by
    have hden : 0 < 2 * (M : ℝ) ^ 2 + 1 := by positivity
    rw [div_div_div_eq]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h16le : 16 * (∫ z : T1, (rhoC z) ^ 2 * fejerKernel M z) ≤ 3 / (M : ℝ) ^ 2 :=
    le_trans hle hfrac
  have : 3 / (16 * (M : ℝ) ^ 2) = (3 / (M : ℝ) ^ 2) / 16 := by ring
  linarith

lemma integral_rhoC_mul_fejerKernel_le (M : ℕ) (hM : 1 ≤ M) :
    ∫ z : T1, rhoC z * fejerKernel M z ≤ 7 / (16 * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  set c : ℝ := 1 / (2 * (M : ℝ))
  have hnn : 0 ≤ ∫ z : T1, (rhoC z - c) ^ 2 * fejerKernel M z :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (fejerKernel_nonneg M hM z)
  have hexp : (fun z : T1 => (rhoC z - c) ^ 2 * fejerKernel M z) =
      (fun z : T1 => ((rhoC z) ^ 2 * fejerKernel M z - (2 * c) * (rhoC z * fejerKernel M z)) +
        c ^ 2 * fejerKernel M z) := by
    ext z; ring
  rw [hexp] at hnn
  have hi1 : Integrable (fun z : T1 => (rhoC z) ^ 2 * fejerKernel M z) volume :=
    ((continuous_rhoC.pow 2).mul (continuous_fejerKernel M)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun z : T1 => (2 * c) * (rhoC z * fejerKernel M z)) volume :=
    (continuous_const.mul (continuous_rhoC.mul (continuous_fejerKernel M))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun z : T1 => c ^ 2 * fejerKernel M z) volume :=
    (continuous_const.mul (continuous_fejerKernel M)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h12 : Integrable (fun z : T1 => (rhoC z) ^ 2 * fejerKernel M z -
      (2 * c) * (rhoC z * fejerKernel M z)) volume := hi1.sub hi2
  rw [integral_add h12 hi3, integral_sub hi1 hi2,
    integral_const_mul, integral_const_mul, integral_fejerKernel M hM, mul_one] at hnn
  have h2 := integral_rhoC_sq_mul_fejerKernel_le M hM
  have hc1 : 2 * c = 1 / (M : ℝ) := by simp [c]; field_simp [hMpos.ne']
  have hc2 : c ^ 2 = 1 / (4 * (M : ℝ) ^ 2) := by simp [c]; ring
  rw [hc1, hc2] at hnn
  have hbound : (1 / (M : ℝ)) * (∫ z : T1, rhoC z * fejerKernel M z) ≤ 7 / (16 * (M : ℝ) ^ 2) := by
    have : 3 / (16 * (M : ℝ) ^ 2) + 1 / (4 * (M : ℝ) ^ 2) = 7 / (16 * (M : ℝ) ^ 2) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hbound hMpos.le
  have hl : (M : ℝ) * ((1 / (M : ℝ)) * ∫ z : T1, rhoC z * fejerKernel M z) =
      ∫ z : T1, rhoC z * fejerKernel M z := by field_simp [hMpos.ne']
  have hr : (M : ℝ) * (7 / (16 * (M : ℝ) ^ 2)) = 7 / (16 * (M : ℝ)) := by field_simp [hMpos.ne']
  linarith


end Conjectures.LonelyRunner.ShortRelationsLowerDensityProof
