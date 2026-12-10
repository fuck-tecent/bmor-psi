import Mathlib

open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators Interval

namespace AlpogeSameConductorSymZeroCountAux

noncomputable section

def aG : ℝ := 16 / 9
def dG : ℝ := 3 / 4
def bG : ℝ := 9 / 64
def cG : ℝ := 3 / (8 * Real.exp 1)

def gaussK (x : ℝ) : ℝ :=
  (4 / (3 * Real.sqrt Real.pi)) * Real.exp (-aG * x ^ 2)

lemma aG_pos : (0 : ℝ) < aG := by unfold aG; norm_num
lemma dG_pos : (0 : ℝ) < dG := by unfold dG; norm_num
lemma bG_pos : (0 : ℝ) < bG := by unfold bG; norm_num
lemma cG_pos : (0 : ℝ) < cG := by unfold cG; positivity

lemma gaussK_pos (x : ℝ) : 0 < gaussK x := by
  unfold gaussK; positivity

lemma gaussK_nonneg (x : ℝ) : 0 ≤ gaussK x :=
  (gaussK_pos x).le

lemma gaussK_even (x : ℝ) : gaussK (-x) = gaussK x := by
  simp [gaussK]

lemma continuous_gaussK : Continuous gaussK := by
  unfold gaussK; fun_prop

lemma integrable_gaussK : Integrable gaussK := by
  unfold gaussK
  exact (integrable_exp_neg_mul_sq aG_pos).const_mul _

lemma integral_gaussK : ∫ x : ℝ, gaussK x = 1 := by
  unfold gaussK aG
  rw [MeasureTheory.integral_const_mul, integral_gaussian (16 / 9 : ℝ)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (Real.pi / (16 / 9)) = (3 / 4) * Real.sqrt Real.pi := by
    rw [show Real.pi / (16 / 9 : ℝ) = (3 / 4) ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hsq]
  have hrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  field_simp [hrt]

lemma integral_gaussK_shift (c : ℝ) : ∫ x : ℝ, gaussK (x - c) = 1 := by
  rw [MeasureTheory.integral_sub_right_eq_self gaussK c, integral_gaussK]

lemma gaussK_tail_le {r : ℝ} (hr : 0 ≤ r) :
    ∫ v in Set.Ioi (r + dG), gaussK v ≤ cG * gaussK r := by
  set u : ℝ := r + dG
  have hu : 3 / 4 ≤ u := by dsimp [u, dG]; linarith
  have hu0 : 0 < u := by linarith
  have h1 : IntegrableOn (fun v : ℝ => Real.exp (-aG * v ^ 2)) (Set.Ioi u) :=
    (integrable_exp_neg_mul_sq aG_pos).integrableOn
  have h2 : IntegrableOn (fun v : ℝ => (v / u) * Real.exp (-aG * v ^ 2)) (Set.Ioi u) := by
    have hmul : Integrable (fun v : ℝ => v * Real.exp (-aG * v ^ 2)) :=
      integrable_mul_exp_neg_mul_sq aG_pos
    have hdiv : Integrable (fun v : ℝ => (1 / u) * (v * Real.exp (-aG * v ^ 2))) :=
      hmul.const_mul (1 / u)
    exact hdiv.integrableOn.congr_fun (fun v _ => by ring) measurableSet_Ioi
  have hmono : ∫ v in Set.Ioi u, Real.exp (-aG * v ^ 2) ≤
      ∫ v in Set.Ioi u, (v / u) * Real.exp (-aG * v ^ 2) := by
    refine setIntegral_mono_on h1 h2 measurableSet_Ioi fun v hv => ?_
    have hvu : 1 ≤ v / u := (one_le_div hu0).mpr (le_of_lt hv)
    nlinarith [Real.exp_pos (-aG * v ^ 2)]
  have hderiv : ∀ v ∈ Set.Ici u,
      HasDerivAt (fun x : ℝ => -(9 / (32 * u)) * Real.exp (-aG * x ^ 2))
        ((v / u) * Real.exp (-aG * v ^ 2)) v := by
    intro v _
    have hp : HasDerivAt (fun x : ℝ => -aG * x ^ 2) (-aG * (2 * v)) v := by
      simpa using (hasDerivAt_pow 2 v).const_mul (-aG)
    refine (hp.exp.const_mul (-(9 / (32 * u)))).congr_deriv ?_
    unfold aG
    field_simp [hu0.ne']
    ring
  have hlim : Tendsto (fun x : ℝ => -(9 / (32 * u)) * Real.exp (-aG * x ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => -aG * x ^ 2) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr aG_pos)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(9 / (32 * u)))
  have heval : ∫ v in Set.Ioi u, (v / u) * Real.exp (-aG * v ^ 2) =
      (9 / (32 * u)) * Real.exp (-aG * u ^ 2) := by
    have hi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv h2 hlim
    linarith
  have hfac : 9 / (32 * u) ≤ 3 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hexp_le : Real.exp (-aG * u ^ 2) ≤ Real.exp (-aG * r ^ 2) / Real.exp 1 := by
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    dsimp [u, aG, dG]
    nlinarith
  have hcomb : ∫ v in Set.Ioi u, Real.exp (-aG * v ^ 2) ≤ cG * Real.exp (-aG * r ^ 2) := by
    have hstep1 := hmono.trans_eq heval
    have hstep2 : (9 / (32 * u)) * Real.exp (-aG * u ^ 2) ≤
        (3 / 8) * (Real.exp (-aG * r ^ 2) / Real.exp 1) :=
      mul_le_mul hfac hexp_le (Real.exp_pos _).le (by norm_num)
    refine hstep1.trans (hstep2.trans_eq ?_)
    unfold cG; ring
  unfold gaussK
  rw [MeasureTheory.integral_const_mul]
  have hc : 0 ≤ 4 / (3 * Real.sqrt Real.pi) := by positivity
  calc (4 / (3 * Real.sqrt Real.pi)) * ∫ v in Set.Ioi u, Real.exp (-aG * v ^ 2)
      ≤ (4 / (3 * Real.sqrt Real.pi)) * (cG * Real.exp (-aG * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hcomb hc
    _ = cG * ((4 / (3 * Real.sqrt Real.pi)) * Real.exp (-aG * r ^ 2)) := by ring

lemma integral_gaussK_Iic_eq_Ioi (c : ℝ) :
    ∫ v in Set.Iic (-c), gaussK v = ∫ v in Set.Ioi c, gaussK v := by
  rw [← integral_comp_neg_Ioi c gaussK]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ => gaussK_even v

lemma intervalIntegral_gaussK_eq_sub_tails {a b : ℝ} (hab : a ≤ b) :
    ∫ v in a..b, gaussK v =
      1 - (∫ v in Set.Iic a, gaussK v) - (∫ v in Set.Ioi b, gaussK v) := by
  rw [intervalIntegral.integral_of_le hab]
  have hi := integrable_gaussK
  have hsplit1 : (∫ v in Set.Iic b, gaussK v) + (∫ v in Set.Ioi b, gaussK v) =
      ∫ v : ℝ, gaussK v := by
    rw [← Set.compl_Iic]
    exact MeasureTheory.integral_add_compl measurableSet_Iic hi
  have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.Iic_disjoint_Ioc le_rfl
  have hsplit2 : (∫ v in Set.Iic a, gaussK v) + (∫ v in Set.Ioc a b, gaussK v) =
      ∫ v in Set.Iic b, gaussK v := by
    have hia : IntegrableOn gaussK (Set.Iic a) volume := hi.integrableOn
    have hib : IntegrableOn gaussK (Set.Ioc a b) volume := hi.integrableOn
    have h := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hia hib
    rw [hunion] at h
    exact h.symm
  rw [integral_gaussK] at hsplit1
  linarith

def gTest (A B T x : ℝ) : ℝ :=
  (∫ t in (-A)..A, gaussK (x - t)) + B * (gaussK (x - T) + gaussK (x + T))

def gPlus (T x : ℝ) : ℝ := gTest (T + dG) cG T x
def gMinus (T x : ℝ) : ℝ := gTest (T - dG) (-cG) T x

lemma intervalIntegral_gaussK_shift (A x : ℝ) :
    ∫ t in (-A)..A, gaussK (x - t) = ∫ v in (x - A)..(x + A), gaussK v := by
  have h := intervalIntegral.integral_comp_sub_left gaussK (a := -A) (b := A) x
  rw [sub_neg_eq_add] at h
  exact h

lemma ind_le_gPlus {T : ℝ} (hT : 1 ≤ T) (x : ℝ) :
    (if |x| ≤ T then (1 : ℝ) else 0) ≤ gPlus T x := by
  unfold gPlus gTest
  have hA : 0 ≤ T + dG := by unfold dG; linarith
  have hconv_nonneg : 0 ≤ ∫ t in (-(T + dG))..(T + dG), gaussK (x - t) :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => gaussK_nonneg _
  split_ifs with hx
  · rcases abs_le.mp hx with ⟨hx1, hx2⟩
    rw [intervalIntegral_gaussK_shift, intervalIntegral_gaussK_eq_sub_tails (by linarith)]
    have hright : ∫ v in Set.Ioi (x + (T + dG)), gaussK v ≤ cG * gaussK (x + T) := by
      have heq : x + (T + dG) = (x + T) + dG := by ring
      rw [heq]
      exact gaussK_tail_le (by linarith)
    have hleft : ∫ v in Set.Iic (x - (T + dG)), gaussK v ≤ cG * gaussK (x - T) := by
      have heq : x - (T + dG) = -((T - x) + dG) := by ring
      rw [heq, integral_gaussK_Iic_eq_Ioi]
      have hl := gaussK_tail_le (r := T - x) (by linarith)
      have hge : gaussK (T - x) = gaussK (x - T) := by
        rw [show T - x = -(x - T) by ring, gaussK_even]
      rw [hge] at hl
      exact hl
    linarith
  · have h2 : 0 ≤ cG * (gaussK (x - T) + gaussK (x + T)) :=
      mul_nonneg cG_pos.le (add_nonneg (gaussK_nonneg _) (gaussK_nonneg _))
    linarith

lemma gMinus_le_ind {T : ℝ} (hT : 1 ≤ T) (x : ℝ) :
    gMinus T x ≤ (if |x| ≤ T then (1 : ℝ) else 0) := by
  unfold gMinus gTest
  have hA : 0 ≤ T - dG := by unfold dG; linarith
  have hconv_le_one : ∫ t in (-(T - dG))..(T - dG), gaussK (x - t) ≤ 1 := by
    rw [intervalIntegral_gaussK_shift, intervalIntegral_gaussK_eq_sub_tails (by linarith)]
    have h1 : 0 ≤ ∫ v in Set.Iic (x - (T - dG)), gaussK v :=
      MeasureTheory.setIntegral_nonneg measurableSet_Iic fun v _ => gaussK_nonneg v
    have h2 : 0 ≤ ∫ v in Set.Ioi (x + (T - dG)), gaussK v :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v _ => gaussK_nonneg v
    linarith
  split_ifs with hx
  · have h2 : 0 ≤ cG * (gaussK (x - T) + gaussK (x + T)) :=
      mul_nonneg cG_pos.le (add_nonneg (gaussK_nonneg _) (gaussK_nonneg _))
    linarith
  · have hgt : T < |x| := lt_of_not_ge hx
    rcases lt_abs.mp hgt with hpos | hneg
    · have hle : ∫ t in (-(T - dG))..(T - dG), gaussK (x - t) ≤
          ∫ v in Set.Ioi ((x - T) + dG), gaussK v := by
        rw [intervalIntegral_gaussK_shift, intervalIntegral.integral_of_le (by linarith)]
        refine MeasureTheory.setIntegral_mono_set integrable_gaussK.integrableOn
          (ae_of_all _ fun v => gaussK_nonneg v) (Eventually.of_forall fun v hv => ?_)
        change (x - T) + dG < v
        have hv1 : x - (T - dG) < v := hv.1
        linarith
      have htail := gaussK_tail_le (r := x - T) (by linarith)
      have hnonneg : 0 ≤ cG * gaussK (x + T) := mul_nonneg cG_pos.le (gaussK_nonneg _)
      linarith
    · have hle : ∫ t in (-(T - dG))..(T - dG), gaussK (x - t) ≤
          ∫ v in Set.Iic (-((-x - T) + dG)), gaussK v := by
        rw [intervalIntegral_gaussK_shift, intervalIntegral.integral_of_le (by linarith)]
        refine MeasureTheory.setIntegral_mono_set integrable_gaussK.integrableOn
          (ae_of_all _ fun v => gaussK_nonneg v) (Eventually.of_forall fun v hv => ?_)
        change v ≤ -((-x - T) + dG)
        have hv2 : v ≤ x + (T - dG) := hv.2
        linarith
      rw [integral_gaussK_Iic_eq_Ioi] at hle
      have htail := gaussK_tail_le (r := -x - T) (by linarith)
      have hge : gaussK (-x - T) = gaussK (x + T) := by
        rw [show -x - T = -(x + T) by ring, gaussK_even]
      rw [hge] at htail
      have hnonneg : 0 ≤ cG * gaussK (x - T) := mul_nonneg cG_pos.le (gaussK_nonneg _)
      linarith

lemma abs_gMinus_le_one {T : ℝ} (hT : 1 ≤ T) (x : ℝ) : |gMinus T x| ≤ 1 := by
  rw [abs_le]
  constructor
  · unfold gMinus gTest
    have hA : 0 ≤ T - dG := by unfold dG; linarith
    have hconv : 0 ≤ ∫ t in (-(T - dG))..(T - dG), gaussK (x - t) :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => gaussK_nonneg _
    have hG_le : ∀ z : ℝ, gaussK z ≤ 4 / (3 * Real.sqrt Real.pi) := fun z => by
      unfold gaussK
      have he : Real.exp (-aG * z ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [aG_pos])
      have hc : 0 ≤ 4 / (3 * Real.sqrt Real.pi) := by positivity
      nlinarith
    have h2 : cG * (gaussK (x - T) + gaussK (x + T)) ≤ 1 := by
      have hsum : gaussK (x - T) + gaussK (x + T) ≤ 8 / (3 * Real.sqrt Real.pi) := by
        have h8 : 4 / (3 * Real.sqrt Real.pi) + 4 / (3 * Real.sqrt Real.pi) =
            8 / (3 * Real.sqrt Real.pi) := by ring
        linarith [hG_le (x - T), hG_le (x + T), h8]
      have hmul : cG * (gaussK (x - T) + gaussK (x + T)) ≤
          cG * (8 / (3 * Real.sqrt Real.pi)) :=
        mul_le_mul_of_nonneg_left hsum cG_pos.le
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hsqpi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
        rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
      have hsimp : cG * (8 / (3 * Real.sqrt Real.pi)) = 1 / (Real.exp 1 * Real.sqrt Real.pi) := by
        unfold cG
        have he0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hp0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        field_simp [he0, hp0]
      rw [hsimp] at hmul
      refine hmul.trans ?_
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  · exact (gMinus_le_ind hT x).trans (by split_ifs <;> norm_num)

lemma gPlus_sub_gMinus_nonneg {T : ℝ} (hT : 1 ≤ T) (x : ℝ) : 0 ≤ gPlus T x - gMinus T x := by
  linarith [ind_le_gPlus hT x, gMinus_le_ind hT x]

lemma gPlus_sub_gMinus_eq {T : ℝ} (_hT : 1 ≤ T) (x : ℝ) :
    gPlus T x - gMinus T x =
      (∫ t in (-(T + dG))..(-(T - dG)), gaussK (x - t)) +
      (∫ t in (T - dG)..(T + dG), gaussK (x - t)) +
      2 * cG * (gaussK (x - T) + gaussK (x + T)) := by
  unfold gPlus gMinus gTest
  have hc : Continuous (fun t : ℝ => gaussK (x - t)) :=
    continuous_gaussK.comp (continuous_const.sub continuous_id)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume)
    (hc.intervalIntegrable (-(T + dG)) (-(T - dG)))
    (hc.intervalIntegrable (-(T - dG)) (T - dG))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume)
    (hc.intervalIntegrable (-(T + dG)) (T - dG))
    (hc.intervalIntegrable (T - dG) (T + dG))
  linarith

lemma integrable_gaussK_conv_interval {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ => ∫ t in a..b, gaussK (x - t)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  have hprod : Integrable (fun p : ℝ × ℝ => gaussK (p.1 - p.2))
      (volume.prod (volume.restrict (Set.Ioc a b))) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => gaussK (p.1 - p.2))
        (volume.prod (volume.restrict (Set.Ioc a b))) :=
      (continuous_gaussK.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun t => integrable_gaussK.comp_sub_right t, ?_⟩
    have hconst : (fun t : ℝ => ∫ x : ℝ, ‖gaussK (x - t)‖) = fun _ => (1 : ℝ) := by
      ext t
      simp_rw [Real.norm_of_nonneg (gaussK_nonneg _)]
      exact integral_gaussK_shift t
    rw [hconst]
    exact integrableOn_const (by exact measure_Ioc_lt_top.ne)
  exact hprod.integral_prod_left

lemma integrable_gTest_conv (A : ℝ) :
    Integrable (fun x : ℝ => ∫ t in (-A)..A, gaussK (x - t)) := by
  by_cases hA : 0 ≤ A
  · exact integrable_gaussK_conv_interval (by linarith)
  · simp_rw [intervalIntegral.integral_symm A (-A)]
    exact (integrable_gaussK_conv_interval (by linarith)).neg

lemma integral_gTest_conv {A : ℝ} (hA : 0 ≤ A) :
    ∫ x : ℝ, (∫ t in (-A)..A, gaussK (x - t)) = 2 * A := by
  simp_rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A)]
  have hprod : Integrable (fun p : ℝ × ℝ => gaussK (p.1 - p.2))
      (volume.prod (volume.restrict (Set.Ioc (-A) A))) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => gaussK (p.1 - p.2))
        (volume.prod (volume.restrict (Set.Ioc (-A) A))) :=
      (continuous_gaussK.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun t => integrable_gaussK.comp_sub_right t, ?_⟩
    have hconst : (fun t : ℝ => ∫ x : ℝ, ‖gaussK (x - t)‖) = fun _ => (1 : ℝ) := by
      ext t
      simp_rw [Real.norm_of_nonneg (gaussK_nonneg _)]
      exact integral_gaussK_shift t
    rw [hconst]
    exact integrableOn_const (by exact measure_Ioc_lt_top.ne)
  rw [MeasureTheory.integral_integral_swap hprod]
  simp_rw [integral_gaussK_shift]
  rw [← intervalIntegral.integral_of_le (by linarith : -A ≤ A),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma integrable_gTest (A B T : ℝ) : Integrable (gTest A B T) := by
  have h1 : Integrable (fun x : ℝ => gaussK (x - T)) := integrable_gaussK.comp_sub_right T
  have h2 : Integrable (fun x : ℝ => gaussK (x + T)) := integrable_gaussK.comp_add_right T
  exact (integrable_gTest_conv A).add ((h1.add h2).const_mul B)

lemma integral_gTest {A : ℝ} (hA : 0 ≤ A) (B T : ℝ) :
    ∫ x : ℝ, gTest A B T x = 2 * A + 2 * B := by
  have h1 : Integrable (fun x : ℝ => gaussK (x - T)) := integrable_gaussK.comp_sub_right T
  have h2 : Integrable (fun x : ℝ => gaussK (x + T)) := integrable_gaussK.comp_add_right T
  have h12 : Integrable (fun x : ℝ => gaussK (x - T) + gaussK (x + T)) := h1.add h2
  have hB : Integrable (fun x : ℝ => B * (gaussK (x - T) + gaussK (x + T))) := h12.const_mul B
  have hsplit : (fun x : ℝ => gTest A B T x) =
      fun x => (∫ t in (-A)..A, gaussK (x - t)) + B * (gaussK (x - T) + gaussK (x + T)) := rfl
  rw [hsplit, MeasureTheory.integral_add (integrable_gTest_conv A) hB,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_add h1 h2,
    integral_gTest_conv hA, integral_gaussK_shift,
    MeasureTheory.integral_add_right_eq_self gaussK T, integral_gaussK]
  ring

lemma integral_gPlus_sub_gMinus {T : ℝ} (hT : 1 ≤ T) :
    ∫ x : ℝ, (gPlus T x - gMinus T x) = 3 + 4 * cG := by
  have hp : Integrable (gPlus T) := integrable_gTest (T + dG) cG T
  have hm : Integrable (gMinus T) := integrable_gTest (T - dG) (-cG) T
  rw [MeasureTheory.integral_sub hp hm]
  unfold gPlus gMinus
  rw [integral_gTest (by unfold dG; linarith), integral_gTest (by unfold dG; linarith)]
  unfold dG; ring

lemma integrable_gaussK_mul_abs : Integrable (fun x : ℝ => gaussK x * |x|) := by
  have h1 : Integrable (fun x : ℝ => |x| * Real.exp (-aG * x ^ 2)) := by
    refine (integrable_mul_exp_neg_mul_sq aG_pos).norm.congr (Eventually.of_forall fun x => ?_)
    simp [abs_of_pos (Real.exp_pos _)]
  refine (h1.const_mul (4 / (3 * Real.sqrt Real.pi))).congr (Eventually.of_forall fun x => ?_)
  unfold gaussK; ring

lemma integral_gaussK_mul_abs :
    ∫ x : ℝ, gaussK x * |x| = 3 / (4 * Real.sqrt Real.pi) := by
  have h1 : ∫ x : ℝ, gaussK x * |x| = 2 * ∫ x in Set.Ioi (0 : ℝ), gaussK x * x := by
    have hcomp := integral_comp_abs (f := fun u : ℝ => gaussK u * u)
    have heq : (fun x : ℝ => gaussK |x| * |x|) = fun x => gaussK x * |x| := by
      ext x; simp [gaussK]
    rw [heq] at hcomp
    exact hcomp
  rw [h1]
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun v : ℝ => -(9 / 32 : ℝ) * Real.exp (-aG * v ^ 2))
        (Real.exp (-aG * x ^ 2) * x) x := by
    intro x _
    have hp : HasDerivAt (fun v : ℝ => -aG * v ^ 2) (-aG * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-aG)
    refine (hp.exp.const_mul (-(9 / 32 : ℝ))).congr_deriv ?_
    unfold aG; ring
  have hint_exp : IntegrableOn (fun x : ℝ => Real.exp (-aG * x ^ 2) * x) (Set.Ioi 0) :=
    ((integrable_mul_exp_neg_mul_sq aG_pos).congr (Eventually.of_forall fun x => mul_comm _ _)).integrableOn
  have hlim : Tendsto (fun v : ℝ => -(9 / 32 : ℝ) * Real.exp (-aG * v ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun v : ℝ => -aG * v ^ 2) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr aG_pos)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(9 / 32 : ℝ))
  have heval : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-aG * x ^ 2) * x = 9 / 32 := by
    have hi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_exp hlim
    simpa using hi
  have hfac : ∫ x in Set.Ioi (0 : ℝ), gaussK x * x =
      (4 / (3 * Real.sqrt Real.pi)) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-aG * x ^ 2) * x := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    unfold gaussK; ring
  rw [hfac, heval]
  have hp0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hp0]
  ring

lemma gaussK_mul_sq_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, gaussK x ≤ K / (1 + x ^ 2) := by
  refine ⟨8 / (3 * Real.sqrt Real.pi), by positivity, fun x => ?_⟩
  unfold gaussK aG
  have h1 : 1 + x ^ 2 ≤ 2 * Real.exp ((16 / 9 : ℝ) * x ^ 2) := by
    have he := Real.add_one_le_exp ((16 / 9 : ℝ) * x ^ 2)
    nlinarith [sq_nonneg x]
  rw [le_div_iff₀ (by positivity : 0 < 1 + x ^ 2),
    show -(16 / 9 : ℝ) * x ^ 2 = -((16 / 9) * x ^ 2) by ring, Real.exp_neg]
  have hepos : 0 < Real.exp ((16 / 9 : ℝ) * x ^ 2) := Real.exp_pos _
  have hc : 0 ≤ 4 / (3 * Real.sqrt Real.pi) := by positivity
  calc (4 / (3 * Real.sqrt Real.pi)) * (Real.exp ((16 / 9 : ℝ) * x ^ 2))⁻¹ * (1 + x ^ 2)
      ≤ (4 / (3 * Real.sqrt Real.pi)) * (Real.exp ((16 / 9 : ℝ) * x ^ 2))⁻¹ *
          (2 * Real.exp ((16 / 9 : ℝ) * x ^ 2)) := by gcongr
    _ = 8 / (3 * Real.sqrt Real.pi) := by field_simp [hepos.ne']; ring

lemma continuous_gTest (A B T : ℝ) : Continuous (gTest A B T) := by
  unfold gTest
  have hprim : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..u, gaussK v) :=
    intervalIntegral.continuous_primitive (fun u v => continuous_gaussK.intervalIntegrable u v) 0
  have h1 : Continuous (fun x : ℝ => ∫ t in (-A)..A, gaussK (x - t)) := by
    have heq : (fun x : ℝ => ∫ t in (-A)..A, gaussK (x - t)) =
        fun x => (∫ v in (0 : ℝ)..(x + A), gaussK v) - (∫ v in (0 : ℝ)..(x - A), gaussK v) := by
      ext x
      rw [intervalIntegral_gaussK_shift A x]
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (continuous_gaussK.intervalIntegrable 0 (x - A))
        (continuous_gaussK.intervalIntegrable (x - A) (x + A))
      linarith
    rw [heq]
    exact (hprim.comp (continuous_id.add continuous_const)).sub
      (hprim.comp (continuous_id.sub continuous_const))
  exact h1.add (continuous_const.mul
    ((continuous_gaussK.comp (continuous_id.sub continuous_const)).add
     (continuous_gaussK.comp (continuous_id.add continuous_const))))

lemma integrable_gTest_mul_abs (A B T : ℝ) :
    Integrable (fun x : ℝ => |gTest A B T x| * (1 + |x|)) := by
  have hshift : ∀ t : ℝ, Integrable (fun x : ℝ => gaussK (x - t) * (1 + |x|)) := fun t => by
    have h1 : Integrable (fun x : ℝ => gaussK x * (1 + |x| + |t|)) := by
      have ha : Integrable (fun x : ℝ => gaussK x * (1 + |t|)) := integrable_gaussK.mul_const _
      have hb : Integrable (fun x : ℝ => gaussK x * |x|) := integrable_gaussK_mul_abs
      refine (ha.add hb).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply]; ring
    refine (h1.comp_sub_right t).mono'
      ((continuous_gaussK.comp (continuous_id.sub continuous_const)).mul
        (continuous_const.add continuous_abs)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussK_nonneg _) (by positivity))]
    have htri : |x| ≤ |x - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (x - t) t
    nlinarith [gaussK_nonneg (x - t)]
  have hconv : Integrable (fun x : ℝ => |∫ t in (-A)..A, gaussK (x - t)| * (1 + |x|)) := by
    have hprod : Integrable (fun p : ℝ × ℝ => gaussK (p.1 - p.2) * (1 + |p.1|))
        (volume.prod (volume.restrict (Set.Ioc (-|A|) |A|))) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => gaussK (p.1 - p.2) * (1 + |p.1|))
          (volume.prod (volume.restrict (Set.Ioc (-|A|) |A|))) :=
        ((continuous_gaussK.comp (continuous_fst.sub continuous_snd)).mul
          (continuous_const.add (continuous_abs.comp continuous_fst))).aestronglyMeasurable
      rw [MeasureTheory.integrable_prod_iff' hmeas]
      refine ⟨Eventually.of_forall hshift, ?_⟩
      have hbd : ∀ t ∈ Set.Ioc (-|A|) |A|,
          ∫ x : ℝ, ‖gaussK (x - t) * (1 + |x|)‖ ≤ 1 + 3 / (4 * Real.sqrt Real.pi) + |A| := by
        intro t ht
        have ht_le : |t| ≤ |A| := abs_le.mpr ⟨ht.1.le, ht.2⟩
        have hdom : Integrable (fun x : ℝ => gaussK (x - t) * (1 + |x - t| + |A|)) := by
          have ha := (integrable_gaussK.mul_const (1 + |A|)).comp_sub_right t
          have hb := integrable_gaussK_mul_abs.comp_sub_right t
          refine (ha.add hb).congr (Eventually.of_forall fun x => ?_)
          simp only [Pi.add_apply]; ring
        calc ∫ x : ℝ, ‖gaussK (x - t) * (1 + |x|)‖
            ≤ ∫ x : ℝ, gaussK (x - t) * (1 + |x - t| + |A|) := by
              refine MeasureTheory.integral_mono (hshift t).norm hdom fun x => ?_
              rw [Real.norm_of_nonneg (mul_nonneg (gaussK_nonneg _) (by positivity))]
              have htri : |x| ≤ |x - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (x - t) t
              nlinarith [gaussK_nonneg (x - t)]
          _ = ∫ x : ℝ, gaussK x * (1 + |x| + |A|) :=
              MeasureTheory.integral_sub_right_eq_self (fun x => gaussK x * (1 + |x| + |A|)) t
          _ = 1 + 3 / (4 * Real.sqrt Real.pi) + |A| := by
              have hsp : (fun x : ℝ => gaussK x * (1 + |x| + |A|)) =
                  fun x => gaussK x * (1 + |A|) + gaussK x * |x| := by ext x; ring
              rw [hsp, MeasureTheory.integral_add (integrable_gaussK.mul_const _)
                integrable_gaussK_mul_abs, MeasureTheory.integral_mul_const, integral_gaussK,
                integral_gaussK_mul_abs]
              ring
      have hmeas_int : AEStronglyMeasurable
          (fun t : ℝ => ∫ x : ℝ, ‖gaussK (x - t) * (1 + |x|)‖)
          (volume.restrict (Set.Ioc (-|A|) |A|)) :=
        (((continuous_gaussK.comp (continuous_fst.sub continuous_snd)).mul
          (continuous_const.add (continuous_abs.comp continuous_fst))).norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
      refine (integrableOn_const (C := 1 + 3 / (4 * Real.sqrt Real.pi) + |A|)
        (by exact measure_Ioc_lt_top.ne)).mono' hmeas_int ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
      exact hbd t ht
    have hcont_conv : Continuous (fun x : ℝ => ∫ t in (-A)..A, gaussK (x - t)) := by
      have hsub : (fun x : ℝ => ∫ t in (-A)..A, gaussK (x - t)) =
          fun x => gTest A B T x - B * (gaussK (x - T) + gaussK (x + T)) := by
        ext x; unfold gTest; ring
      rw [hsub]
      exact (continuous_gTest A B T).sub (continuous_const.mul
        ((continuous_gaussK.comp (continuous_id.sub continuous_const)).add
         (continuous_gaussK.comp (continuous_id.add continuous_const))))
    refine hprod.integral_prod_left.mono'
      (hcont_conv.abs.mul (continuous_const.add continuous_abs)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
    change |∫ t in (-A)..A, gaussK (x - t)| * (1 + |x|) ≤
      ∫ t in Set.Ioc (-|A|) |A|, gaussK (x - t) * (1 + |x|)
    rw [MeasureTheory.integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases hA : 0 ≤ A
    · rw [abs_of_nonneg hA, intervalIntegral.integral_of_le (by linarith),
        abs_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => gaussK_nonneg _)]
    · have hA' : A < 0 := lt_of_not_ge hA
      rw [abs_of_neg hA', neg_neg, intervalIntegral.integral_symm A (-A), abs_neg,
        intervalIntegral.integral_of_le (by linarith),
        abs_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => gaussK_nonneg _)]
  have hshifts : Integrable (fun x : ℝ => |B| * (gaussK (x - T) + gaussK (x + T)) * (1 + |x|)) := by
    have h2 : Integrable (fun x : ℝ => gaussK (x + T) * (1 + |x|)) :=
      (hshift (-T)).congr (Eventually.of_forall fun x => by simp [sub_neg_eq_add])
    have h1 := (hshift T).add h2
    refine (h1.const_mul |B|).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have htot : Integrable (fun x : ℝ => |∫ t in (-A)..A, gaussK (x - t)| * (1 + |x|) +
      |B| * (gaussK (x - T) + gaussK (x + T)) * (1 + |x|)) := hconv.add hshifts
  refine htot.mono'
    ((continuous_gTest A B T).abs.mul (continuous_const.add continuous_abs)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
  unfold gTest
  have htri := abs_add_le (∫ t in (-A)..A, gaussK (x - t)) (B * (gaussK (x - T) + gaussK (x + T)))
  rw [abs_mul, abs_of_nonneg (add_nonneg (gaussK_nonneg _) (gaussK_nonneg _))] at htri
  nlinarith [show 0 ≤ 1 + |x| by positivity]

lemma integral_gPlus_sub_gMinus_mul_dist {T : ℝ} (hT : 1 ≤ T) :
    ∫ x : ℝ, (gPlus T x - gMinus T x) * |(|x| - T)| ≤
      9 / 8 + (3 + 4 * cG) * (3 / (4 * Real.sqrt Real.pi)) := by
  have hT0 : 0 < T := by linarith
  have hshift_int : ∀ c0 : ℝ, Integrable (fun x : ℝ => gaussK (x - c0) * |(|x| - T)|) := fun c0 => by
    have h1' := integrable_gaussK_mul_abs.comp_sub_right c0
    have h2' := (integrable_gaussK.mul_const (|c0| + T)).comp_sub_right c0
    have hsum : Integrable (fun x : ℝ => gaussK (x - c0) * |x - c0| + gaussK (x - c0) * (|c0| + T)) :=
      h1'.add h2'
    refine hsum.mono' ((continuous_gaussK.comp (continuous_id.sub continuous_const)).mul
      ((continuous_abs.sub continuous_const).abs)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussK_nonneg _) (abs_nonneg _))]
    have ht1 : |(|x| - T)| ≤ |x| + T := by
      have := abs_sub |x| T
      rwa [abs_abs, abs_of_pos hT0] at this
    have ht2 : |x| ≤ |x - c0| + |c0| := by simpa [sub_add_cancel] using abs_add_le (x - c0) c0
    nlinarith [gaussK_nonneg (x - c0)]
  have hpiece : ∀ a b c0 : ℝ, a ≤ b → |c0| = T →
      Integrable (fun x : ℝ => (∫ t in a..b, gaussK (x - t)) * |(|x| - T)|) ∧
      (∫ x : ℝ, (∫ t in a..b, gaussK (x - t)) * |(|x| - T)|) ≤
        (b - a) * (3 / (4 * Real.sqrt Real.pi)) + ∫ t in a..b, |t - c0| := by
    intro a b c0 hab hc0
    have hinner_le : ∀ t : ℝ,
        ∫ x : ℝ, gaussK (x - t) * |(|x| - T)| ≤ 3 / (4 * Real.sqrt Real.pi) + |t - c0| := fun t => by
      have hdom : Integrable (fun x : ℝ => gaussK (x - t) * (|x - t| + |t - c0|)) := by
        have h1 := integrable_gaussK_mul_abs.comp_sub_right t
        have h2 := (integrable_gaussK.mul_const |t - c0|).comp_sub_right t
        refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply]; ring
      calc ∫ x : ℝ, gaussK (x - t) * |(|x| - T)|
          ≤ ∫ x : ℝ, gaussK (x - t) * (|x - t| + |t - c0|) := by
            refine MeasureTheory.integral_mono (hshift_int t) hdom fun x => ?_
            have ha : |(|x| - T)| ≤ |x - c0| := by rw [← hc0]; exact abs_abs_sub_abs_le_abs_sub x c0
            have hb : |x - c0| ≤ |x - t| + |t - c0| := by
              simpa [sub_add_sub_cancel] using abs_add_le (x - t) (t - c0)
            nlinarith [gaussK_nonneg (x - t)]
        _ = ∫ x : ℝ, gaussK x * (|x| + |t - c0|) :=
            MeasureTheory.integral_sub_right_eq_self (fun x => gaussK x * (|x| + |t - c0|)) t
        _ = 3 / (4 * Real.sqrt Real.pi) + |t - c0| := by
            have hsp : (fun x : ℝ => gaussK x * (|x| + |t - c0|)) =
                fun x => gaussK x * |x| + gaussK x * |t - c0| := by ext x; ring
            rw [hsp, MeasureTheory.integral_add integrable_gaussK_mul_abs
              (integrable_gaussK.mul_const _), integral_gaussK_mul_abs,
              MeasureTheory.integral_mul_const, integral_gaussK, one_mul]
    have hprod : Integrable (fun p : ℝ × ℝ => gaussK (p.1 - p.2) * |(|p.1| - T)|)
        (volume.prod (volume.restrict (Set.Ioc a b))) := by
      have hcont_p : Continuous (fun p : ℝ × ℝ => gaussK (p.1 - p.2) * |(|p.1| - T)|) :=
        (continuous_gaussK.comp (continuous_fst.sub continuous_snd)).mul
          ((continuous_abs.comp continuous_fst).sub continuous_const).abs
      rw [MeasureTheory.integrable_prod_iff' hcont_p.aestronglyMeasurable]
      refine ⟨Eventually.of_forall hshift_int, ?_⟩
      have hdom_t : IntegrableOn (fun t : ℝ => 3 / (4 * Real.sqrt Real.pi) + |t - c0|) (Set.Ioc a b) :=
        ((continuous_const.add ((continuous_id.sub continuous_const).abs)).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      refine hdom_t.mono' hcont_p.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t _ => ?_)
      rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
      have heq_norm : (∫ x : ℝ, ‖gaussK (x - t) * |(|x| - T)|‖) =
          ∫ x : ℝ, gaussK (x - t) * |(|x| - T)| :=
        MeasureTheory.integral_congr_ae (Eventually.of_forall fun x =>
          Real.norm_of_nonneg (mul_nonneg (gaussK_nonneg _) (abs_nonneg _)))
      rw [heq_norm]
      exact hinner_le t
    have hint_f : Integrable (fun x : ℝ => (∫ t in a..b, gaussK (x - t)) * |(|x| - T)|) := by
      refine hprod.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
      change (∫ t in Set.Ioc a b, gaussK (x - t) * |(|x| - T)|) =
        (∫ t in a..b, gaussK (x - t)) * |(|x| - T)|
      rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_mul_const]
    refine ⟨hint_f, ?_⟩
    have hrew : (∫ x : ℝ, (∫ t in a..b, gaussK (x - t)) * |(|x| - T)|) =
        ∫ x : ℝ, ∫ t in Set.Ioc a b, gaussK (x - t) * |(|x| - T)| :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => by
        change (∫ t in a..b, gaussK (x - t)) * |(|x| - T)| =
          ∫ t in Set.Ioc a b, gaussK (x - t) * |(|x| - T)|
        rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_mul_const])
    rw [hrew, MeasureTheory.integral_integral_swap hprod]
    have hstep : ∫ t in Set.Ioc a b, (∫ x : ℝ, gaussK (x - t) * |(|x| - T)|) ≤
        ∫ t in Set.Ioc a b, (3 / (4 * Real.sqrt Real.pi) + |t - c0|) :=
      MeasureTheory.setIntegral_mono_on hprod.integral_prod_right
        ((continuous_const.add (continuous_id.sub continuous_const).abs).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self)
        measurableSet_Ioc fun t _ => hinner_le t
    refine hstep.trans_eq ?_
    have habs_int : IntervalIntegrable (fun t : ℝ => |t - c0|) volume a b :=
      (continuous_id.sub continuous_const).abs.intervalIntegrable a b
    rw [← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_add intervalIntegrable_const habs_int,
      intervalIntegral.integral_const, smul_eq_mul]
  have hshift_dist : ∀ c0 : ℝ, |c0| = T →
      ∫ x : ℝ, gaussK (x - c0) * |(|x| - T)| ≤ 3 / (4 * Real.sqrt Real.pi) := by
    intro c0 hc0
    have hdom : Integrable (fun x : ℝ => gaussK (x - c0) * |x - c0|) :=
      integrable_gaussK_mul_abs.comp_sub_right c0
    calc ∫ x : ℝ, gaussK (x - c0) * |(|x| - T)|
        ≤ ∫ x : ℝ, gaussK (x - c0) * |x - c0| := by
          refine MeasureTheory.integral_mono (hshift_int c0) hdom fun x => ?_
          have ha : |(|x| - T)| ≤ |x - c0| := by rw [← hc0]; exact abs_abs_sub_abs_le_abs_sub x c0
          nlinarith [gaussK_nonneg (x - c0)]
      _ = 3 / (4 * Real.sqrt Real.pi) := by
          rw [MeasureTheory.integral_sub_right_eq_self (fun x => gaussK x * |x|) c0,
            integral_gaussK_mul_abs]
  obtain ⟨hi1, h1⟩ := hpiece (-(T + dG)) (-(T - dG)) (-T) (by unfold dG; linarith)
    (by rw [abs_neg, abs_of_pos hT0])
  obtain ⟨hi2, h2⟩ := hpiece (T - dG) (T + dG) T (by unfold dG; linarith) (abs_of_pos hT0)
  have h3 := hshift_dist T (abs_of_pos hT0)
  have h4 := hshift_dist (-T) (by rw [abs_neg, abs_of_pos hT0])
  have hint_abs : ∀ c0 : ℝ, ∫ t in (c0 - dG)..(c0 + dG), |t - c0| = 9 / 16 := by
    intro c0
    have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ => |u|) c0
      (a := c0 - dG) (b := c0 + dG)
    rw [show c0 - dG - c0 = -dG by ring, show c0 + dG - c0 = dG by ring] at hcomp
    rw [hcomp]
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (continuous_abs.intervalIntegrable (-dG) 0) (continuous_abs.intervalIntegrable 0 dG)
    rw [← hsp]
    have ha : ∫ u in (-dG)..(0 : ℝ), |u| = ∫ u in (-dG)..(0 : ℝ), (-u) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le (by unfold dG; norm_num : -dG ≤ 0)] at hu
        exact abs_of_nonpos hu.2
    have hb : ∫ u in (0 : ℝ)..dG, |u| = ∫ u in (0 : ℝ)..dG, u :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le (by unfold dG; norm_num : (0 : ℝ) ≤ dG)] at hu
        exact abs_of_nonneg hu.1
    rw [ha, hb, intervalIntegral.integral_neg, integral_id, integral_id]
    unfold dG; norm_num
  have h1' : ∫ t in (-(T + dG))..(-(T - dG)), |t - -T| = 9 / 16 := by
    convert hint_abs (-T) using 2 <;> ring
  rw [h1'] at h1
  rw [hint_abs T] at h2
  have heq : (fun x : ℝ => (gPlus T x - gMinus T x) * |(|x| - T)|) =
      fun x => ((∫ t in (-(T + dG))..(-(T - dG)), gaussK (x - t)) * |(|x| - T)| +
        (∫ t in (T - dG)..(T + dG), gaussK (x - t)) * |(|x| - T)|) +
        (2 * cG * (gaussK (x - T) * |(|x| - T)|) + 2 * cG * (gaussK (x - -T) * |(|x| - T)|)) := by
    ext x; rw [gPlus_sub_gMinus_eq hT x]; simp only [sub_neg_eq_add]; ring
  have hi12 : Integrable (fun x : ℝ =>
      (∫ t in (-(T + dG))..(-(T - dG)), gaussK (x - t)) * |(|x| - T)| +
      (∫ t in (T - dG)..(T + dG), gaussK (x - t)) * |(|x| - T)|) := hi1.add hi2
  have hi3 : Integrable (fun x : ℝ => 2 * cG * (gaussK (x - T) * |(|x| - T)|)) :=
    (hshift_int T).const_mul (2 * cG)
  have hi4 : Integrable (fun x : ℝ => 2 * cG * (gaussK (x - -T) * |(|x| - T)|)) :=
    (hshift_int (-T)).const_mul (2 * cG)
  have hi34 : Integrable (fun x : ℝ =>
      2 * cG * (gaussK (x - T) * |(|x| - T)|) + 2 * cG * (gaussK (x - -T) * |(|x| - T)|)) :=
    hi3.add hi4
  rw [heq, MeasureTheory.integral_add hi12 hi34,
    MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_add hi3 hi4,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hd : -(T - dG) - -(T + dG) = 3 / 2 := by unfold dG; ring
  have hd2 : (T + dG) - (T - dG) = 3 / 2 := by unfold dG; ring
  rw [hd] at h1
  rw [hd2] at h2
  nlinarith [cG_pos]

end

end AlpogeSameConductorSymZeroCountAux
