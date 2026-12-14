import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.SymmetricAFE
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.DiagonalContour
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.DoublePoissonWeil
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HeathBrown1979

open Real MeasureTheory Filter

noncomputable section

private lemma continuous_gaussWin (A B G : ℝ) : Continuous (gaussWin A B G) := by
  unfold gaussWin
  refine continuous_const.mul ?_
  have hjoint : Continuous (fun p : ℝ × ℝ => Real.exp (-((p.1 - p.2) / G) ^ 2)) :=
    Real.continuous_exp.comp (((continuous_fst.sub continuous_snd).div_const G).pow 2).neg
  have hint : ∀ x : ℝ, IntervalIntegrable (fun u : ℝ => Real.exp (-((x - u) / G) ^ 2)) volume A B := by
    intro x
    exact (hjoint.comp (continuous_const.prodMk continuous_id)).intervalIntegrable A B
  rw [continuous_iff_continuousAt]
  intro t₀
  have hlim : Tendsto (fun t : ℝ => ∫ u in A..B, Real.exp (-((t - u) / G) ^ 2))
      (nhds t₀) (nhds (∫ u in A..B, Real.exp (-((t₀ - u) / G) ^ 2))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun t => (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun u _ => ?_)
      intervalIntegrable_const
      (Eventually.of_forall fun u _ =>
        (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  exact hlim

private lemma integral_exp_neg_div_sq (t G : ℝ) (hG : 0 < G) :
    (∫ u : ℝ, Real.exp (-((t - u) / G) ^ 2)) = Real.sqrt Real.pi * G := by
  have h1 : (fun u : ℝ => Real.exp (-((t - u) / G) ^ 2)) =
      fun u => Real.exp (-(1 / G ^ 2) * (u - t) ^ 2) := by
    funext u; congr 1; field_simp [hG.ne']; ring
  rw [h1, MeasureTheory.integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(1 / G ^ 2) * y ^ 2)) t,
    integral_gaussian (1 / G ^ 2)]
  rw [show Real.pi / (1 / G ^ 2) = Real.pi * G ^ 2 by field_simp [hG.ne'],
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hG.le]

private lemma integral_exp_neg_half_div_sq (t G : ℝ) (hG : 0 < G) :
    (∫ u : ℝ, Real.exp (-((1 / 2 : ℝ) * ((t - u) / G) ^ 2))) = Real.sqrt 2 * (Real.sqrt Real.pi * G) := by
  have h1 : (fun u : ℝ => Real.exp (-((1 / 2 : ℝ) * ((t - u) / G) ^ 2))) =
      fun u => Real.exp (-(1 / (2 * G ^ 2)) * (u - t) ^ 2) := by
    funext u; congr 1; field_simp [hG.ne']; ring
  rw [h1, MeasureTheory.integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(1 / (2 * G ^ 2)) * y ^ 2)) t,
    integral_gaussian (1 / (2 * G ^ 2))]
  rw [show Real.pi / (1 / (2 * G ^ 2)) = 2 * (Real.pi * G ^ 2) by field_simp [hG.ne'],
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hG.le]

private lemma integrable_exp_neg_div_sq (t G : ℝ) (hG : 0 < G) :
    Integrable (fun u : ℝ => Real.exp (-((t - u) / G) ^ 2)) volume := by
  have h1 : (fun u : ℝ => Real.exp (-((t - u) / G) ^ 2)) =
      fun u => Real.exp (-(1 / G ^ 2) * (u - t) ^ 2) := by
    funext u; congr 1; field_simp [hG.ne']; ring
  rw [h1]
  exact (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / G ^ 2)).comp_sub_right t

private lemma integrable_exp_neg_half_div_sq (t G : ℝ) (hG : 0 < G) :
    Integrable (fun u : ℝ => Real.exp (-((1 / 2 : ℝ) * ((t - u) / G) ^ 2))) volume := by
  have h1 : (fun u : ℝ => Real.exp (-((1 / 2 : ℝ) * ((t - u) / G) ^ 2))) =
      fun u => Real.exp (-(1 / (2 * G ^ 2)) * (u - t) ^ 2) := by
    funext u; congr 1; field_simp [hG.ne']; ring
  rw [h1]
  exact (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * G ^ 2))).comp_sub_right t

private lemma gaussWin_bounds {A B G t : ℝ} (hAB : A ≤ B) (hG : 0 < G) :
    0 ≤ gaussWin A B G t ∧ gaussWin A B G t ≤ 1 := by
  unfold gaussWin
  constructor
  · refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg hAB (fun u _ => (Real.exp_pos _).le)
  · rw [intervalIntegral.integral_of_le hAB]
    have hle : (∫ u in Set.Ioc A B, Real.exp (-((t - u) / G) ^ 2)) ≤
        ∫ u : ℝ, Real.exp (-((t - u) / G) ^ 2) :=
      MeasureTheory.setIntegral_le_integral (integrable_exp_neg_div_sq t G hG)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    rw [integral_exp_neg_div_sq t G hG] at hle
    have hpos : 0 < Real.sqrt Real.pi * G := by positivity
    calc (1 / (Real.sqrt Real.pi * G)) * (∫ u in Set.Ioc A B, Real.exp (-((t - u) / G) ^ 2))
        ≤ (1 / (Real.sqrt Real.pi * G)) * (Real.sqrt Real.pi * G) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := one_div_mul_cancel hpos.ne'

private lemma gaussWin_le_tail {A B G t R : ℝ} (hAB : A ≤ B) (hG : 0 < G) (hR : 0 ≤ R)
    (hsep : ∀ u ∈ Set.Icc A B, R * G ≤ |t - u|) :
    gaussWin A B G t ≤ 2 * Real.exp (-(R ^ 2 / 2)) := by
  unfold gaussWin
  rw [intervalIntegral.integral_of_le hAB]
  have hpt : ∀ u ∈ Set.Ioc A B,
      Real.exp (-((t - u) / G) ^ 2) ≤
        Real.exp (-(R ^ 2 / 2)) * Real.exp (-((1 / 2 : ℝ) * ((t - u) / G) ^ 2)) := by
    intro u hu
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : R ≤ |t - u| / G := (le_div_iff₀ hG).mpr (hsep u ⟨hu.1.le, hu.2⟩)
    have h2 : R ^ 2 ≤ ((t - u) / G) ^ 2 := by
      have hsq := pow_le_pow_left₀ hR h1 2
      rw [div_pow, sq_abs, ← div_pow] at hsq
      exact hsq
    linarith
  have hint_full := (integrable_exp_neg_half_div_sq t G hG).const_mul (Real.exp (-(R ^ 2 / 2)))
  have hle1 : (∫ u in Set.Ioc A B, Real.exp (-((t - u) / G) ^ 2)) ≤
      ∫ u in Set.Ioc A B, Real.exp (-(R ^ 2 / 2)) * Real.exp (-((1 / 2 : ℝ) * ((t - u) / G) ^ 2)) :=
    MeasureTheory.setIntegral_mono_on (integrable_exp_neg_div_sq t G hG).integrableOn
      hint_full.integrableOn measurableSet_Ioc hpt
  have hle2 : (∫ u in Set.Ioc A B, Real.exp (-(R ^ 2 / 2)) * Real.exp (-((1 / 2 : ℝ) * ((t - u) / G) ^ 2))) ≤
      Real.exp (-(R ^ 2 / 2)) * (Real.sqrt 2 * (Real.sqrt Real.pi * G)) := by
    have hfull := MeasureTheory.setIntegral_le_integral (s := Set.Ioc A B) hint_full
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hrhs : (∫ u : ℝ, Real.exp (-(R ^ 2 / 2)) * Real.exp (-((1 / 2 : ℝ) * ((t - u) / G) ^ 2))) =
        Real.exp (-(R ^ 2 / 2)) * (Real.sqrt 2 * (Real.sqrt Real.pi * G)) := by
      rw [MeasureTheory.integral_const_mul, integral_exp_neg_half_div_sq t G hG]
    exact hfull.trans_eq hrhs
  have hle := hle1.trans hle2
  have hpos : 0 < Real.sqrt Real.pi * G := by positivity
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc (1 / (Real.sqrt Real.pi * G)) * (∫ u in Set.Ioc A B, Real.exp (-((t - u) / G) ^ 2))
      ≤ (1 / (Real.sqrt Real.pi * G)) * (Real.exp (-(R ^ 2 / 2)) * (Real.sqrt 2 * (Real.sqrt Real.pi * G))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Real.sqrt 2 * Real.exp (-(R ^ 2 / 2)) := by field_simp [hpos.ne']
    _ ≤ 2 * Real.exp (-(R ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hsqrt2 (Real.exp_pos _).le

private lemma one_sub_gaussWin_le_tail {A B G t R : ℝ} (hG : 0 < G) (hR : 0 ≤ R)
    (hlo : A + R * G ≤ t) (hhi : t ≤ B - R * G) :
    1 - gaussWin A B G t ≤ 2 * Real.exp (-(R ^ 2 / 2)) := by
  have hAB : A ≤ B := by nlinarith [mul_nonneg hR hG.le]
  unfold gaussWin
  rw [intervalIntegral.integral_of_le hAB]
  have htot := integral_exp_neg_div_sq t G hG
  have hpos : 0 < Real.sqrt Real.pi * G := by positivity
  have hcompl : (∫ u : ℝ, Real.exp (-((t - u) / G) ^ 2)) =
      (∫ u in Set.Ioc A B, Real.exp (-((t - u) / G) ^ 2)) +
      (∫ u in (Set.Ioc A B)ᶜ, Real.exp (-((t - u) / G) ^ 2)) :=
    (MeasureTheory.integral_add_compl measurableSet_Ioc (integrable_exp_neg_div_sq t G hG)).symm
  have hsub_eq : 1 - (1 / (Real.sqrt Real.pi * G)) * (∫ u in Set.Ioc A B, Real.exp (-((t - u) / G) ^ 2)) =
      (1 / (Real.sqrt Real.pi * G)) * (∫ u in (Set.Ioc A B)ᶜ, Real.exp (-((t - u) / G) ^ 2)) := by
    have h1 : (∫ u in (Set.Ioc A B)ᶜ, Real.exp (-((t - u) / G) ^ 2)) =
        Real.sqrt Real.pi * G - ∫ u in Set.Ioc A B, Real.exp (-((t - u) / G) ^ 2) := by
      linarith
    rw [h1]; field_simp [hpos.ne']
  rw [hsub_eq]
  have hpt : ∀ u ∈ (Set.Ioc A B)ᶜ,
      Real.exp (-((t - u) / G) ^ 2) ≤
        Real.exp (-(R ^ 2 / 2)) * Real.exp (-((1 / 2 : ℝ) * ((t - u) / G) ^ 2)) := by
    intro u hu
    rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    have hsep : R * G ≤ |t - u| := by
      rcases hu with h1 | h2
      · rw [abs_of_nonneg (by linarith [mul_nonneg hR hG.le])]; linarith
      · rw [abs_of_neg (by linarith [mul_nonneg hR hG.le])]; linarith
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : R ≤ |t - u| / G := (le_div_iff₀ hG).mpr hsep
    have h2 : R ^ 2 ≤ ((t - u) / G) ^ 2 := by
      have hsq := pow_le_pow_left₀ hR h1 2
      rw [div_pow, sq_abs, ← div_pow] at hsq
      exact hsq
    linarith
  have hint_full := (integrable_exp_neg_half_div_sq t G hG).const_mul (Real.exp (-(R ^ 2 / 2)))
  have hle1 : (∫ u in (Set.Ioc A B)ᶜ, Real.exp (-((t - u) / G) ^ 2)) ≤
      ∫ u in (Set.Ioc A B)ᶜ, Real.exp (-(R ^ 2 / 2)) * Real.exp (-((1 / 2 : ℝ) * ((t - u) / G) ^ 2)) :=
    MeasureTheory.setIntegral_mono_on (integrable_exp_neg_div_sq t G hG).integrableOn
      hint_full.integrableOn measurableSet_Ioc.compl hpt
  have hle2 : (∫ u in (Set.Ioc A B)ᶜ, Real.exp (-(R ^ 2 / 2)) * Real.exp (-((1 / 2 : ℝ) * ((t - u) / G) ^ 2))) ≤
      Real.exp (-(R ^ 2 / 2)) * (Real.sqrt 2 * (Real.sqrt Real.pi * G)) := by
    have hfull := MeasureTheory.setIntegral_le_integral (s := (Set.Ioc A B)ᶜ) hint_full
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hrhs : (∫ u : ℝ, Real.exp (-(R ^ 2 / 2)) * Real.exp (-((1 / 2 : ℝ) * ((t - u) / G) ^ 2))) =
        Real.exp (-(R ^ 2 / 2)) * (Real.sqrt 2 * (Real.sqrt Real.pi * G)) := by
      rw [MeasureTheory.integral_const_mul, integral_exp_neg_half_div_sq t G hG]
    exact hfull.trans_eq hrhs
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc (1 / (Real.sqrt Real.pi * G)) * (∫ u in (Set.Ioc A B)ᶜ, Real.exp (-((t - u) / G) ^ 2))
      ≤ (1 / (Real.sqrt Real.pi * G)) * (Real.exp (-(R ^ 2 / 2)) * (Real.sqrt 2 * (Real.sqrt Real.pi * G))) :=
        mul_le_mul_of_nonneg_left (hle1.trans hle2) (by positivity)
    _ = Real.sqrt 2 * Real.exp (-(R ^ 2 / 2)) := by field_simp [hpos.ne']
    _ ≤ 2 * Real.exp (-(R ^ 2 / 2)) := mul_le_mul_of_nonneg_right hsqrt2 (Real.exp_pos _).le

private lemma log_pow_le_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) (k : ℕ) :
    (Real.log x) ^ k ≤ ((k : ℝ) / δ) ^ k * x ^ δ := by
  by_cases hk : k = 0
  · subst hk; simp [Real.one_le_rpow hx hδ.le]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hx_pos : 0 < x := by linarith
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (δ / (k : ℝ)))
    rw [Real.log_rpow hx_pos] at hlog
    have h1 : Real.log x ≤ ((k : ℝ) / δ) * x ^ (δ / (k : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith : (δ / (k : ℝ)) * Real.log x ≤ x ^ (δ / (k : ℝ)))
        (by positivity : (0 : ℝ) ≤ (k : ℝ) / δ)
      have hL : ((k : ℝ) / δ) * ((δ / (k : ℝ)) * Real.log x) = Real.log x := by
        field_simp [hk_pos.ne', hδ.ne']
      linarith
    calc (Real.log x) ^ k
        ≤ (((k : ℝ) / δ) * x ^ (δ / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (Real.log_nonneg hx) h1 k
      _ = ((k : ℝ) / δ) ^ k * (x ^ (δ / (k : ℝ))) ^ k := by rw [mul_pow]
      _ = ((k : ℝ) / δ) ^ k * x ^ δ := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
          congr 1; field_simp [hk_pos.ne']

private lemma integral_cover_steps {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t)
    {a b G M : ℝ} (hG : 0 < G) (hab : a ≤ b) (hM : 0 ≤ M)
    (hstep : ∀ u : ℝ, a ≤ u → u ≤ b → (∫ t in (u - G)..(u + G), f t) ≤ M) :
    (∫ t in a..b, f t) ≤ ((b - a) / G + 1) * M := by
  let K : ℕ := ⌈(b - a) / G⌉₊
  have hK_ge : (b - a) / G ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ (b - a) / G + 1 := (Nat.ceil_lt_add_one (div_nonneg (by linarith) hG.le)).le
  have hind : ∀ m : ℕ, (m : ℝ) * G ≤ b - a + G →
      (∫ t in a..(min b (a + (m : ℝ) * G)), f t) ≤ (m : ℝ) * M := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [min_eq_right hab]
    | succ m ih =>
      intro hm
      by_cases hdone : b ≤ a + (m : ℝ) * G
      · have hdone' : b ≤ a + ((m + 1 : ℕ) : ℝ) * G := by push_cast; linarith
        rw [min_eq_left hdone']
        have hih := ih (by push_cast at hm; linarith)
        rw [min_eq_left hdone] at hih
        push_cast; linarith
      · have hlt : a + (m : ℝ) * G < b := lt_of_not_ge hdone
        have hprev : min b (a + (m : ℝ) * G) = a + (m : ℝ) * G := min_eq_right hlt.le
        have hih := ih (by push_cast at hm; linarith)
        rw [hprev] at hih
        have hsplit : (∫ t in a..(min b (a + ((m + 1 : ℕ) : ℝ) * G)), f t) =
            (∫ t in a..(a + (m : ℝ) * G), f t) +
            (∫ t in (a + (m : ℝ) * G)..(min b (a + ((m + 1 : ℕ) : ℝ) * G)), f t) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
        rw [hsplit]
        set u : ℝ := a + (m : ℝ) * G
        have hu_lo : a ≤ u := by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) m, hG]
        have hu_hi : u ≤ b := hlt.le
        have htop_le : min b (a + ((m + 1 : ℕ) : ℝ) * G) ≤ u + G := by
          refine (min_le_right _ _).trans_eq ?_
          dsimp only [u]; push_cast; ring
        have hbot_le : u - G ≤ u := by linarith
        have hsub : (∫ t in u..(min b (a + ((m + 1 : ℕ) : ℝ) * G)), f t) ≤ ∫ t in (u - G)..(u + G), f t := by
          have hu_le_top : u ≤ min b (a + ((m + 1 : ℕ) : ℝ) * G) :=
            le_min hlt.le (by dsimp only [u]; push_cast; linarith)
          rw [intervalIntegral.integral_of_le hu_le_top, intervalIntegral.integral_of_le (by linarith)]
          exact MeasureTheory.setIntegral_mono_set
            (hf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (Eventually.of_forall hf_nn)
            (Eventually.of_forall (Set.Ioc_subset_Ioc hbot_le htop_le))
        have hpiece : (∫ t in u..(min b (a + ((m + 1 : ℕ) : ℝ) * G)), f t) ≤ M :=
          hsub.trans (hstep u hu_lo hu_hi)
        have hadd := add_le_add hih hpiece
        exact hadd.trans_eq (by push_cast; ring)
  have hKG : b ≤ a + (K : ℝ) * G := by
    have := (div_le_iff₀ hG).mp hK_ge
    linarith
  have hK_bound : (K : ℝ) * G ≤ b - a + G := by
    have := mul_le_mul_of_nonneg_right hK_le hG.le
    have hrew : ((b - a) / G + 1) * G = b - a + G := by field_simp [hG.ne']
    linarith
  have hres := hind K hK_bound
  rw [min_eq_left hKG] at hres
  exact hres.trans (mul_le_mul_of_nonneg_right hK_le hM)

private lemma abs_poly4_le (c4 c3 c2 c1 c0 x : ℝ) (hx : 0 ≤ x) :
    |c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0| ≤
      |c4| * x ^ 4 + |c3| * x ^ 3 + |c2| * x ^ 2 + |c1| * x + |c0| := by
  have h1 := abs_add_le (c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x) c0
  have h2 := abs_add_le (c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2) (c1 * x)
  have h3 := abs_add_le (c4 * x ^ 4 + c3 * x ^ 3) (c2 * x ^ 2)
  have h4 := abs_add_le (c4 * x ^ 4) (c3 * x ^ 3)
  have ha4 : |c4 * x ^ 4| = |c4| * x ^ 4 := by rw [abs_mul, abs_of_nonneg (pow_nonneg hx 4)]
  have ha3 : |c3 * x ^ 3| = |c3| * x ^ 3 := by rw [abs_mul, abs_of_nonneg (pow_nonneg hx 3)]
  have ha2 : |c2 * x ^ 2| = |c2| * x ^ 2 := by rw [abs_mul, abs_of_nonneg (pow_nonneg hx 2)]
  have ha1 : |c1 * x| = |c1| * x := by rw [abs_mul, abs_of_nonneg hx]
  linarith

private lemma poly4_abs_le_one_add (c4 c3 c2 c1 c0 x : ℝ) (hx : 0 ≤ x) :
    |c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0| ≤
      (|c4| + |c3| + |c2| + |c1| + |c0| + 1) * (1 + x) ^ 4 := by
  have h1 : (1 : ℝ) ≤ 1 + x := by linarith
  have hp0 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ h1
  have hp1 : x ≤ (1 + x) ^ 4 := (by linarith : x ≤ 1 + x).trans (le_self_pow₀ h1 (by norm_num))
  have hp2 : x ^ 2 ≤ (1 + x) ^ 4 := (pow_le_pow_left₀ hx (by linarith) 2).trans (pow_le_pow_right₀ h1 (by norm_num))
  have hp3 : x ^ 3 ≤ (1 + x) ^ 4 := (pow_le_pow_left₀ hx (by linarith) 3).trans (pow_le_pow_right₀ h1 (by norm_num))
  have hp4 : x ^ 4 ≤ (1 + x) ^ 4 := pow_le_pow_left₀ hx (by linarith) 4
  have htri := abs_poly4_le c4 c3 c2 c1 c0 x hx
  have ha4 := mul_le_mul_of_nonneg_left hp4 (abs_nonneg c4)
  have ha3 := mul_le_mul_of_nonneg_left hp3 (abs_nonneg c3)
  have ha2 := mul_le_mul_of_nonneg_left hp2 (abs_nonneg c2)
  have ha1 := mul_le_mul_of_nonneg_left hp1 (abs_nonneg c1)
  have ha0 := mul_le_mul_of_nonneg_left hp0 (abs_nonneg c0)
  linarith only [htri, ha4, ha3, ha2, ha1, ha0, hp0]

private lemma one_add_log_three_mul_pow4_le {T η : ℝ} (hT : 4 ≤ T) (hη : 0 < η) :
    (1 + Real.log (3 * T)) ^ 4 ≤ 16 * (1 + (4 / η) ^ 4 * (3 : ℝ) ^ η) * T ^ η := by
  have hl : 0 ≤ Real.log (3 * T) := Real.log_nonneg (by linarith)
  have hsq : (1 + Real.log (3 * T)) ^ 2 ≤ 2 * (1 + (Real.log (3 * T)) ^ 2) := by
    nlinarith only [sq_nonneg (1 - Real.log (3 * T))]
  have h4 : (1 + Real.log (3 * T)) ^ 4 ≤ 4 * (1 + (Real.log (3 * T)) ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) hsq 2
    linarith only [this,
      show (2 * (1 + (Real.log (3 * T)) ^ 2)) ^ 2 = 4 * (1 + (Real.log (3 * T)) ^ 2) ^ 2 by ring,
      show ((1 + Real.log (3 * T)) ^ 2) ^ 2 = (1 + Real.log (3 * T)) ^ 4 by ring]
  have h4' : (1 + (Real.log (3 * T)) ^ 2) ^ 2 ≤ 2 * (1 + (Real.log (3 * T)) ^ 4) := by
    nlinarith only [sq_nonneg (1 - (Real.log (3 * T)) ^ 2)]
  have hnn : 0 ≤ 1 + (Real.log (3 * T)) ^ 4 := by positivity
  have h1 : (1 + Real.log (3 * T)) ^ 4 ≤ 16 * (1 + (Real.log (3 * T)) ^ 4) := by
    linarith only [h4, h4', hnn]
  have h2 := log_pow_le_rpow (x := 3 * T) (δ := η) (by linarith) hη 4
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
  have hTη1 : 1 ≤ T ^ η := Real.one_le_rpow (by linarith) hη.le
  have h2' : (Real.log (3 * T)) ^ 4 ≤ (4 / η) ^ 4 * (3 : ℝ) ^ η * T ^ η := by
    have : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [this] at h2
    linarith only [h2, show (4 / η) ^ 4 * ((3 : ℝ) ^ η * T ^ η) = (4 / η) ^ 4 * (3 : ℝ) ^ η * T ^ η by ring]
  linarith only [h1, h2', hTη1]

set_option maxHeartbeats 800000 in
theorem dyadic_fourth_moment_asymp :
    ∃ p3 p2 p1 p0 : ℝ,
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ T : ℝ, 4 ≤ T →
            |(∫ t in (T / 2)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) -
              (∫ t in (T / 2)..T,
                ((1 / (2 * Real.pi ^ 2)) * (Real.log t) ^ 4 +
                  p3 * (Real.log t) ^ 3 + p2 * (Real.log t) ^ 2 +
                  p1 * Real.log t + p0))| ≤
              C * T ^ (((7 : ℝ) / 8) + ε) := by
  obtain ⟨d3, d2, d1, d0, hdiag⟩ := diagSum_asymp
  obtain ⟨b2, b1, b0, hoff⟩ := shifted_divisor_gauss_window_bound
  let p3 : ℝ := d3
  let p2 : ℝ := d2 + b2
  let p1 : ℝ := d1 + b1
  let p0 : ℝ := d0 + b0
  refine ⟨p3, p2, p1, p0, ?_⟩
  intro ε hε
  let η : ℝ := min (ε / 4) (1 / 16)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ ε / 4 := min_le_left _ _
  have hη_16 : η ≤ 1 / 16 := min_le_right _ _
  obtain ⟨C_diag, hCdiag, hdiag_bd⟩ := hdiag η hη
  obtain ⟨C_off, hCoff, hoff_bd⟩ := hoff ε hε
  obtain ⟨C_sg, hCsg, hsg_bd⟩ := single_gauss_offDiag_bound η hη
  let f : ℝ → ℝ := fun t => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4
  let P_diag : ℝ → ℝ := fun t =>
    (1 / (2 * Real.pi ^ 2)) * (Real.log t) ^ 4 + d3 * (Real.log t) ^ 3 +
      d2 * (Real.log t) ^ 2 + d1 * Real.log t + d0
  let P_off : ℝ → ℝ := fun t => b2 * (Real.log t) ^ 2 + b1 * Real.log t + b0
  let P : ℝ → ℝ := fun t =>
    (1 / (2 * Real.pi ^ 2)) * (Real.log t) ^ 4 + p3 * (Real.log t) ^ 3 +
      p2 * (Real.log t) ^ 2 + p1 * Real.log t + p0
  have hP_eq : ∀ t : ℝ, P t = P_diag t + P_off t := by
    intro t; dsimp only [P, P_diag, P_off, p3, p2, p1, p0]; ring
  have hf_cont : Continuous f := continuous_norm_zeta_half_pow_four
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t => pow_nonneg (norm_nonneg _) 4
  have hP_cont : ContinuousOn P (Set.Ioi (0 : ℝ)) := by
    have hlc : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
      Real.continuousOn_log.mono (fun t ht => ne_of_gt ht)
    exact (((((hlc.pow 4).const_mul _).add ((hlc.pow 3).const_mul _)).add
      ((hlc.pow 2).const_mul _)).add (hlc.const_mul _)).add continuousOn_const
  have hPd_cont : ContinuousOn P_diag (Set.Ioi (0 : ℝ)) := by
    have hlc : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
      Real.continuousOn_log.mono (fun t ht => ne_of_gt ht)
    exact (((((hlc.pow 4).const_mul _).add ((hlc.pow 3).const_mul _)).add
      ((hlc.pow 2).const_mul _)).add (hlc.const_mul _)).add continuousOn_const
  have hPo_cont : ContinuousOn P_off (Set.Ioi (0 : ℝ)) := by
    have hlc : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
      Real.continuousOn_log.mono (fun t ht => ne_of_gt ht)
    exact (((hlc.pow 2).const_mul _).add (hlc.const_mul _)).add continuousOn_const
  -- Choose threshold T₀ ≥ 64 via Tendsto so 4 * log T * T^(7/8) ≤ T / 16 and log T ≥ 2
  have htend : Tendsto (fun T : ℝ => Real.log T / T ^ ((1 : ℝ) / 8)) atTop (nhds 0) :=
    isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8) |>.tendsto_div_nhds_zero
  have hev1 : ∀ᶠ T : ℝ in atTop, Real.log T / T ^ ((1 : ℝ) / 8) < 1 / 64 :=
    htend.eventually (gt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ T : ℝ in atTop, (2 : ℝ) ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  have hev3 : ∀ᶠ T : ℝ in atTop, (64 : ℝ) ≤ T := eventually_ge_atTop 64
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
  have hT0_ge64 : 64 ≤ T₀ := (hT₀ T₀ le_rfl).2.2
  -- Simple bound on [4, T₀] without needing continuity of the parameter-dependent integral
  obtain ⟨M_f, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) T₀) hf_cont.continuousOn
  let M_P : ℝ := (1 / (2 * Real.pi ^ 2)) * (Real.log T₀) ^ 4 + |p3| * (Real.log T₀) ^ 3 +
    |p2| * (Real.log T₀) ^ 2 + |p1| * Real.log T₀ + |p0| + 1
  have hMP_pos : 0 < M_P := by
    have hlogT0 : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
    dsimp only [M_P]; positivity
  let C_small : ℝ := (|M_f| + M_P) * T₀ + 1
  have hCsmall_pos : 0 < C_small := by dsimp only [C_small]; positivity
  -- Polynomial pointwise bounds for P_diag and P on [2, 3*T]
  let K_Pd : ℝ := (1 / (2 * Real.pi ^ 2)) + |d3| + |d2| + |d1| + |d0| + 1
  have hKPd_pos : 0 < K_Pd := by dsimp only [K_Pd]; positivity
  let K_P : ℝ := (1 / (2 * Real.pi ^ 2)) + |p3| + |p2| + |p1| + |p0| + 1
  have hKP_pos : 0 < K_P := by dsimp only [K_P]; positivity
  have hPd_le : ∀ t : ℝ, 2 ≤ t → |P_diag t| ≤ K_Pd * (1 + Real.log t) ^ 4 := by
    intro t ht
    have h := poly4_abs_le_one_add (1 / (2 * Real.pi ^ 2)) d3 d2 d1 d0 (Real.log t) (Real.log_nonneg (by linarith only [ht]))
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi ^ 2))] at h
    exact h
  have hP_le : ∀ t : ℝ, 2 ≤ t → |P t| ≤ K_P * (1 + Real.log t) ^ 4 := by
    intro t ht
    have h := poly4_abs_le_one_add (1 / (2 * Real.pi ^ 2)) p3 p2 p1 p0 (Real.log t) (Real.log_nonneg (by linarith only [ht]))
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi ^ 2))] at h
    exact h
  let K_log : ℝ := 16 * (1 + (4 / η) ^ 4 * (3 : ℝ) ^ η)
  have hKlog_pos : 0 < K_log := by dsimp only [K_log]; positivity
  have hlog4_T : ∀ T : ℝ, 4 ≤ T → (1 + Real.log (3 * T)) ^ 4 ≤ K_log * T ^ η :=
    fun T hT => one_add_log_three_mul_pow4_le hT hη
  let K_L : ℝ := 4 * (1 / η) + 1
  have hKL_pos : 0 < K_L := by dsimp only [K_L]; positivity
  have hlog1_T : ∀ T : ℝ, 4 ≤ T → 4 * Real.log T + 1 ≤ K_L * T ^ η := by
    intro T hT
    have h1 := log_pow_le_rpow (x := T) (δ := η) (by linarith only [hT]) hη 1
    simp only [pow_one, Nat.cast_one] at h1
    have hTη1 : 1 ≤ T ^ η := Real.one_le_rpow (by linarith only [hT]) hη.le
    dsimp only [K_L]
    linarith only [h1, hTη1, show (4 * (1 / η) + 1) * T ^ η = 4 * (1 / η * T ^ η) + T ^ η by ring]
  let C_short : ℝ := Real.exp 1 * ((K_Pd * K_log + C_diag) * Real.sqrt Real.pi + C_sg)
  have hCshort_pos : 0 < C_short := by dsimp only [C_short]; positivity
  let C_big : ℝ := 4 * C_diag + C_off + 20 * (C_short + K_P * K_log) * (2 * K_L + 1) + 40 * (C_short + K_P * K_log)
  have hCbig_pos : 0 < C_big := by dsimp only [C_big]; positivity
  refine ⟨max C_small C_big, lt_of_lt_of_le hCsmall_pos (le_max_left _ _), ?_⟩
  intro T hT4
  by_cases hT_le : T ≤ T₀
  · have hTf : |∫ t in (T / 2)..T, f t| ≤ |M_f| * T₀ := by
      have h1 : ‖∫ t in (T / 2)..T, f t‖ ≤ ∫ t in (T / 2)..T, |M_f| :=
        intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (Eventually.of_forall fun t ht => by
            have hb := hMf t ⟨by linarith [ht.1], by linarith [ht.2]⟩
            exact hb.trans (le_abs_self M_f))
          intervalIntegrable_const
      rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at h1
      nlinarith [abs_nonneg M_f]
    have hTP : |∫ t in (T / 2)..T, P t| ≤ M_P * T₀ := by
      have h1 : ‖∫ t in (T / 2)..T, P t‖ ≤ ∫ t in (T / 2)..T, M_P :=
        intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (Eventually.of_forall fun t ht => by
            have ht2 : 2 ≤ t := by linarith [ht.1]
            have htT0 : t ≤ T₀ := by linarith [ht.2]
            have hl0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
            have hl_le : Real.log t ≤ Real.log T₀ := Real.log_le_log (by linarith) htT0
            rw [Real.norm_eq_abs]
            dsimp only [P, M_P]
            have htri := abs_poly4_le (1 / (2 * Real.pi ^ 2)) p3 p2 p1 p0 (Real.log t) hl0
            rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi ^ 2))] at htri
            have hp4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl_le 4) (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi ^ 2))
            have hp3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl_le 3) (abs_nonneg p3)
            have hp2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl_le 2) (abs_nonneg p2)
            have hp1 := mul_le_mul_of_nonneg_left hl_le (abs_nonneg p1)
            linarith only [htri, hp4, hp3, hp2, hp1])
          intervalIntegrable_const
      rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at h1
      have hlen : T - T / 2 ≤ T₀ := by linarith only [hT4, hT_le]
      exact h1.trans ((mul_le_mul_of_nonneg_right hlen hMP_pos.le).trans_eq (mul_comm _ _))
    have hpow1 : 1 ≤ T ^ (((7 : ℝ) / 8) + ε) := Real.one_le_rpow (by linarith only [hT4]) (by linarith only [hε])
    have htri := abs_sub (∫ t in (T / 2)..T, f t) (∫ t in (T / 2)..T, P t)
    have hbd : |∫ t in (T / 2)..T, f t| + |∫ t in (T / 2)..T, P t| ≤ C_small := by
      dsimp only [C_small]; linarith
    calc |(∫ t in (T / 2)..T, f t) - ∫ t in (T / 2)..T, P t|
        ≤ C_small := htri.trans hbd
      _ ≤ max C_small C_big := le_max_left _ _
      _ ≤ max C_small C_big * T ^ (((7 : ℝ) / 8) + ε) :=
          le_mul_of_one_le_right (le_trans hCsmall_pos.le (le_max_left _ _)) hpow1
  · have hT_big : T₀ ≤ T := le_of_not_ge hT_le
    obtain ⟨hlog_div, hlogT2, hT64⟩ := hT₀ T hT_big
    have hTpos : 0 < T := by linarith
    set G : ℝ := T ^ ((7 : ℝ) / 8)
    have hG_pos : 0 < G := Real.rpow_pos_of_pos hTpos _
    set L : ℝ := 4 * Real.log T
    have hL_pos : 0 < L := by dsimp only [L]; linarith
    have hLG_le : L * G ≤ T / 16 := by
      have hT18_pos : 0 < T ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hTpos _
      have h1 : Real.log T ≤ (1 / 64) * T ^ ((1 : ℝ) / 8) := (div_lt_iff₀ hT18_pos).mp hlog_div |>.le
      have hmul := mul_le_mul_of_nonneg_right (show L ≤ (1 / 16) * T ^ ((1 : ℝ) / 8) by dsimp only [L]; linarith) hG_pos.le
      have hpow : T ^ ((1 : ℝ) / 8) * G = T := by
        dsimp only [G]; rw [← Real.rpow_add hTpos]; norm_num
      linarith
    have hG_le : G ≤ T / 8 := by
      have hL1 : 1 ≤ L := by dsimp only [L]; linarith
      nlinarith
    have hexp_L : Real.exp (-(L ^ 2 / 2)) ≤ T ^ (-(8 : ℝ)) := by
      rw [Real.rpow_def_of_pos hTpos]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [L]; nlinarith
    -- Continuity / integrability of diagSum and offDiagSum on [T/8, 3*T]
    have hdiag_cont : ContinuousOn diagSum (Set.Icc (T / 8) (3 * T)) :=
      continuousOn_diagSum.mono (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))
    have hoff_eq : ∀ t : ℝ, T / 8 ≤ t → offDiagSum t = f t - diagSum t := by
      intro t ht
      have h := norm_zeta_pow_four_eq t (by linarith)
      dsimp only [f]; linarith
    have hoff_cont : ContinuousOn offDiagSum (Set.Icc (T / 8) (3 * T)) := by
      refine (hf_cont.continuousOn.sub hdiag_cont).congr (fun t ht => ?_)
      exact hoff_eq t ht.1
    -- Step 1: Short-interval upper bound for f on [u - G, u + G] for u ∈ [T/4, 2*T]
    have hshort : ∀ u : ℝ, T / 4 ≤ u → u ≤ 2 * T →
        (∫ t in (u - G)..(u + G), f t) ≤ C_short * G * T ^ η := by
      intro u hu1 hu2
      have hsub_lo : T / 8 ≤ u - G := by linarith
      have hsub_hi : u + G ≤ 3 * T := by linarith
      have hgauss_cont : Continuous (fun t : ℝ => Real.exp (-((t - u) / G) ^ 2)) :=
        Real.continuous_exp.comp (((continuous_id.sub continuous_const).div_const G).pow 2).neg
      have h1 : (∫ t in (u - G)..(u + G), f t) ≤
          Real.exp 1 * ∫ t in (u - G)..(u + G), Real.exp (-((t - u) / G) ^ 2) * f t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith) (hf_cont.intervalIntegrable _ _)
          ((hgauss_cont.mul hf_cont).const_mul _ |>.intervalIntegrable _ _) (fun t ht => ?_)
        have hsq : ((t - u) / G) ^ 2 ≤ 1 := by
          have habs : |t - u| ≤ G := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hdiv : |t - u| / G ≤ 1 := (div_le_one hG_pos).mpr habs
          have := pow_le_pow_left₀ (by positivity) hdiv 2
          rwa [div_pow, sq_abs, one_pow, ← div_pow] at this
        have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-((t - u) / G) ^ 2) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
        calc f t = 1 * f t := (one_mul _).symm
          _ ≤ (Real.exp 1 * Real.exp (-((t - u) / G) ^ 2)) * f t :=
              mul_le_mul_of_nonneg_right hexp1 (hf_nn t)
          _ = Real.exp 1 * (Real.exp (-((t - u) / G) ^ 2) * f t) := by ring
      have h2 : (∫ t in (u - G)..(u + G), Real.exp (-((t - u) / G) ^ 2) * f t) ≤
          ∫ t in (T / 8)..(3 * T), Real.exp (-((t - u) / G) ^ 2) * f t := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        exact MeasureTheory.setIntegral_mono_set
          ((hgauss_cont.mul hf_cont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (hf_nn t))
          (Eventually.of_forall (Set.Ioc_subset_Ioc hsub_lo hsub_hi))
      have hsplit_int : (∫ t in (T / 8)..(3 * T), Real.exp (-((t - u) / G) ^ 2) * f t) =
          (∫ t in (T / 8)..(3 * T), Real.exp (-((t - u) / G) ^ 2) * diagSum t) +
          (∫ t in (T / 8)..(3 * T), Real.exp (-((t - u) / G) ^ 2) * offDiagSum t) := by
        have hint1 : IntervalIntegrable (fun t => Real.exp (-((t - u) / G) ^ 2) * diagSum t) volume (T / 8) (3 * T) :=
          (hgauss_cont.continuousOn.mul hdiag_cont).intervalIntegrable_of_Icc (by linarith)
        have hint2 : IntervalIntegrable (fun t => Real.exp (-((t - u) / G) ^ 2) * offDiagSum t) volume (T / 8) (3 * T) :=
          (hgauss_cont.continuousOn.mul hoff_cont).intervalIntegrable_of_Icc (by linarith)
        rw [← intervalIntegral.integral_add hint1 hint2]
        refine intervalIntegral.integral_congr (fun t ht => ?_)
        rw [Set.uIcc_of_le (by linarith)] at ht
        have heq := norm_zeta_pow_four_eq t (by linarith [ht.1])
        dsimp only [f]; rw [heq]; ring
      have hdiag_int : (∫ t in (T / 8)..(3 * T), Real.exp (-((t - u) / G) ^ 2) * diagSum t) ≤
          (K_Pd * K_log + C_diag) * Real.sqrt Real.pi * G * T ^ η := by
        have hpt : ∀ t ∈ Set.Icc (T / 8) (3 * T),
            Real.exp (-((t - u) / G) ^ 2) * diagSum t ≤
              Real.exp (-((t - u) / G) ^ 2) * ((K_Pd * K_log + C_diag) * T ^ η) := by
          intro t ht
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have ht2 : 2 ≤ t := by linarith [ht.1]
          have hd := hdiag_bd t ht2
          have hpd := hPd_le t ht2
          have hl_le : 1 + Real.log t ≤ 1 + Real.log (3 * T) := by
            linarith [Real.log_le_log (by linarith) ht.2]
          have hlog4 : (1 + Real.log t) ^ 4 ≤ K_log * T ^ η :=
            (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : 1 ≤ t)]) hl_le 4).trans (hlog4_T T hT4)
          have ht_neg : t ^ (-(1 / 2 : ℝ) + η) ≤ T ^ η := by
            have h1 : t ^ (-(1 / 2 : ℝ) + η) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
            exact h1.trans (Real.one_le_rpow (by linarith) hη.le)
          have habs_d : diagSum t ≤ |P_diag t| + |diagSum t - P_diag t| := by
            have h1 := le_abs_self (P_diag t)
            have h2 := le_abs_self (diagSum t - P_diag t)
            linarith only [h1, h2]
          have hpd' : |P_diag t| ≤ K_Pd * (K_log * T ^ η) :=
            hpd.trans (mul_le_mul_of_nonneg_left hlog4 hKPd_pos.le)
          have hd' : |diagSum t - P_diag t| ≤ C_diag * T ^ η :=
            hd.trans (mul_le_mul_of_nonneg_left ht_neg hCdiag.le)
          linarith only [habs_d, hpd', hd',
            show K_Pd * (K_log * T ^ η) + C_diag * T ^ η = (K_Pd * K_log + C_diag) * T ^ η by ring]
        have hint_l : IntervalIntegrable (fun t => Real.exp (-((t - u) / G) ^ 2) * diagSum t) volume (T / 8) (3 * T) :=
          (hgauss_cont.continuousOn.mul hdiag_cont).intervalIntegrable_of_Icc (by linarith only [hTpos])
        have hint_r : IntervalIntegrable (fun t => Real.exp (-((t - u) / G) ^ 2) * ((K_Pd * K_log + C_diag) * T ^ η)) volume (T / 8) (3 * T) :=
          (hgauss_cont.mul continuous_const).intervalIntegrable _ _
        have hm := intervalIntegral.integral_mono_on (by linarith only [hTpos]) hint_l hint_r hpt
        rw [intervalIntegral.integral_mul_const] at hm
        have hgauss_le : (∫ t in (T / 8)..(3 * T), Real.exp (-((t - u) / G) ^ 2)) ≤ Real.sqrt Real.pi * G := by
          rw [intervalIntegral.integral_of_le (by linarith only [hTpos])]
          have hsym : (fun t : ℝ => Real.exp (-((t - u) / G) ^ 2)) = fun t => Real.exp (-((u - t) / G) ^ 2) := by
            funext t; congr 1; ring
          rw [hsym]
          have hle := MeasureTheory.setIntegral_le_integral (s := Set.Ioc (T / 8) (3 * T))
            (integrable_exp_neg_div_sq u G hG_pos)
            (Eventually.of_forall fun _ => (Real.exp_pos _).le)
          rwa [integral_exp_neg_div_sq u G hG_pos] at hle
        exact hm.trans ((mul_le_mul_of_nonneg_right hgauss_le (by positivity)).trans_eq (by ring))
      have hoff_int : (∫ t in (T / 8)..(3 * T), Real.exp (-((t - u) / G) ^ 2) * offDiagSum t) ≤ C_sg * G * T ^ η :=
        (le_abs_self _).trans (hsg_bd T u hT4 hu1 hu2)
      have htot_g : (∫ t in (T / 8)..(3 * T), Real.exp (-((t - u) / G) ^ 2) * f t) ≤
          (K_Pd * K_log + C_diag) * Real.sqrt Real.pi * G * T ^ η + C_sg * G * T ^ η := by
        rw [hsplit_int]; exact add_le_add hdiag_int hoff_int
      calc ∫ t in (u - G)..(u + G), f t
          ≤ Real.exp 1 * ∫ t in (T / 8)..(3 * T), Real.exp (-((t - u) / G) ^ 2) * f t :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le)
        _ ≤ Real.exp 1 * ((K_Pd * K_log + C_diag) * Real.sqrt Real.pi * G * T ^ η + C_sg * G * T ^ η) :=
            mul_le_mul_of_nonneg_left htot_g (Real.exp_pos 1).le
        _ = C_short * G * T ^ η := by dsimp only [C_short]; ring
    -- Step 2: Total mass of f and |P| on [T/4, 2*T] and on any transition interval [a, b] of length ≤ 2*L*G
    have hP_interval : ∀ a b : ℝ, T / 4 ≤ a → a ≤ b → b ≤ 2 * T →
        (∫ t in a..b, |P t|) ≤ (b - a) * (K_P * K_log * T ^ η) := by
      intro a b ha hab hb
      have hint_P : IntervalIntegrable (fun t => |P t|) volume a b :=
        (hP_cont.abs.mono (fun t ht => by
          rw [Set.uIcc_of_le hab] at ht; exact Set.mem_Ioi.mpr (by linarith only [ha, ht.1, hTpos]))).intervalIntegrable
      have hm : (∫ t in a..b, |P t|) ≤ ∫ _t in a..b, (K_P * K_log * T ^ η) :=
        intervalIntegral.integral_mono_on hab hint_P intervalIntegrable_const (fun t ht => by
          have ht2 : 2 ≤ t := by linarith only [ha, ht.1, hT64]
          have hl_le : 1 + Real.log t ≤ 1 + Real.log (3 * T) := by
            have h1 := Real.log_le_log (by linarith only [ht2]) (by linarith only [hb, ht.2, hTpos] : t ≤ 3 * T)
            linarith only [h1]
          have hlog4 : (1 + Real.log t) ^ 4 ≤ K_log * T ^ η :=
            (pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by linarith only [ht2] : 1 ≤ t)]) hl_le 4).trans (hlog4_T T hT4)
          exact (hP_le t ht2).trans ((mul_le_mul_of_nonneg_left hlog4 hKP_pos.le).trans_eq (by ring)))
      rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hf_interval : ∀ a b : ℝ, T / 4 ≤ a → a ≤ b → b ≤ 2 * T →
        (∫ t in a..b, f t) ≤ ((b - a) / G + 1) * (C_short * G * T ^ η) := by
      intro a b ha hab hb
      exact integral_cover_steps hf_cont hf_nn hG_pos hab (by positivity)
        (fun u hu1 hu2 => hshort u (ha.trans hu1) (hu2.trans hb))
    have htot_fP : (∫ t in (T / 4)..(2 * T), (f t + |P t|)) ≤ 4 * (C_short + K_P * K_log) * T * T ^ η := by
      have hint_f : IntervalIntegrable f volume (T / 4) (2 * T) := hf_cont.intervalIntegrable _ _
      have hint_P : IntervalIntegrable (fun t => |P t|) volume (T / 4) (2 * T) :=
        (hP_cont.abs.mono (fun t ht => by
          rw [Set.uIcc_of_le (by linarith only [hTpos])] at ht; exact Set.mem_Ioi.mpr (by linarith only [ht.1, hTpos]))).intervalIntegrable
      rw [intervalIntegral.integral_add hint_f hint_P]
      have h1 := hf_interval (T / 4) (2 * T) le_rfl (by linarith only [hTpos]) le_rfl
      have h2 := hP_interval (T / 4) (2 * T) le_rfl (by linarith only [hTpos]) le_rfl
      have hstep : ((2 * T - T / 4) / G + 1) * (C_short * G * T ^ η) ≤ 4 * C_short * T * T ^ η := by
        have hr : ((2 * T - T / 4) / G + 1) * (C_short * G * T ^ η) =
            (7 / 4 * T + G) * (C_short * T ^ η) := by field_simp [hG_pos.ne']; ring
        rw [hr]
        have hle : 7 / 4 * T + G ≤ 4 * T := by linarith only [hG_le, hTpos]
        exact (mul_le_mul_of_nonneg_right hle (mul_nonneg hCshort_pos.le (Real.rpow_nonneg hTpos.le η))).trans_eq (by ring)
      have hstep2 : (2 * T - T / 4) * (K_P * K_log * T ^ η) ≤ 4 * (K_P * K_log) * T * T ^ η := by
        have hle : 2 * T - T / 4 ≤ 4 * T := by linarith only [hTpos]
        exact (mul_le_mul_of_nonneg_right hle (mul_nonneg (mul_nonneg hKP_pos.le hKlog_pos.le) (Real.rpow_nonneg hTpos.le η))).trans_eq (by ring)
      linarith only [h1, h2, hstep, hstep2,
        show 4 * C_short * T * T ^ η + 4 * (K_P * K_log) * T * T ^ η = 4 * (C_short + K_P * K_log) * T * T ^ η by ring]
    -- Step 3: Windowed difference |∫_{T/4}^{2T} W * (f - P)| ≤ (4*C_diag + C_off) * T^(7/8 + ε)
    set W : ℝ → ℝ := gaussWin (T / 2) T G
    have hW_cont : Continuous W := continuous_gaussWin (T / 2) T G
    have hW_bd : ∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1 := fun t => gaussWin_bounds (by linarith) hG_pos
    have hwin_diff : |(∫ t in (T / 4)..(2 * T), W t * f t) - ∫ t in (T / 4)..(2 * T), W t * P t| ≤
        (4 * C_diag + C_off) * T ^ (((7 : ℝ) / 8) + ε) := by
      have hint_Wd : IntervalIntegrable (fun t => W t * diagSum t) volume (T / 4) (2 * T) :=
        (hW_cont.continuousOn.mul (hdiag_cont.mono (Set.Icc_subset_Icc (by linarith only [hTpos]) (by linarith only [hTpos])))).intervalIntegrable_of_Icc (by linarith only [hTpos])
      have hint_Wo : IntervalIntegrable (fun t => W t * offDiagSum t) volume (T / 4) (2 * T) :=
        (hW_cont.continuousOn.mul (hoff_cont.mono (Set.Icc_subset_Icc (by linarith only [hTpos]) (by linarith only [hTpos])))).intervalIntegrable_of_Icc (by linarith only [hTpos])
      have hint_WPd : IntervalIntegrable (fun t => W t * P_diag t) volume (T / 4) (2 * T) :=
        (hW_cont.continuousOn.mul (hPd_cont.mono (fun t ht => Set.mem_Ioi.mpr (by linarith only [ht.1, hTpos])))).intervalIntegrable_of_Icc (by linarith only [hTpos])
      have hint_WPo : IntervalIntegrable (fun t => W t * P_off t) volume (T / 4) (2 * T) :=
        (hW_cont.continuousOn.mul (hPo_cont.mono (fun t ht => Set.mem_Ioi.mpr (by linarith only [ht.1, hTpos])))).intervalIntegrable_of_Icc (by linarith only [hTpos])
      have hsf : (∫ t in (T / 4)..(2 * T), W t * f t) =
          (∫ t in (T / 4)..(2 * T), W t * diagSum t) + ∫ t in (T / 4)..(2 * T), W t * offDiagSum t := by
        rw [← intervalIntegral.integral_add hint_Wd hint_Wo]
        refine intervalIntegral.integral_congr (fun t ht => ?_)
        rw [Set.uIcc_of_le (by linarith only [hTpos])] at ht
        have heq := norm_zeta_pow_four_eq t (by linarith only [ht.1, hT64])
        dsimp only [f]; rw [heq]; ring
      have hsP : (∫ t in (T / 4)..(2 * T), W t * P t) =
          (∫ t in (T / 4)..(2 * T), W t * P_diag t) + ∫ t in (T / 4)..(2 * T), W t * P_off t := by
        rw [← intervalIntegral.integral_add hint_WPd hint_WPo]
        refine intervalIntegral.integral_congr (fun t _ => by rw [hP_eq t]; ring)
      have hdiag_part : |(∫ t in (T / 4)..(2 * T), W t * diagSum t) - ∫ t in (T / 4)..(2 * T), W t * P_diag t| ≤
          4 * C_diag * T ^ (((7 : ℝ) / 8) + ε) := by
        rw [← intervalIntegral.integral_sub hint_Wd hint_WPd]
        have h1 : ‖∫ t in (T / 4)..(2 * T), (W t * diagSum t - W t * P_diag t)‖ ≤
            ∫ t in (T / 4)..(2 * T), C_diag * (T / 4) ^ (-(1 / 2 : ℝ) + η) := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith only [hTpos])
            (Eventually.of_forall fun t ht => ?_) intervalIntegrable_const
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hW_bd t).1]
          have hd := hdiag_bd t (by linarith only [ht.1, hT64])
          have hpow : t ^ (-(1 / 2 : ℝ) + η) ≤ (T / 4) ^ (-(1 / 2 : ℝ) + η) :=
            Real.rpow_le_rpow_of_nonpos (by linarith only [hTpos]) ht.1.le (by linarith only [hη_16])
          calc W t * |diagSum t - P_diag t|
              ≤ 1 * (C_diag * t ^ (-(1 / 2 : ℝ) + η)) := mul_le_mul (hW_bd t).2 hd (abs_nonneg _) zero_le_one
            _ ≤ C_diag * (T / 4) ^ (-(1 / 2 : ℝ) + η) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow hCdiag.le
        rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at h1
        have hpow_T : (2 * T - T / 4) * (T / 4) ^ (-(1 / 2 : ℝ) + η) ≤ 4 * T ^ (((7 : ℝ) / 8) + ε) := by
          have hdiv : (T / 4) ^ (-(1 / 2 : ℝ) + η) ≤ 2 * T ^ (-(1 / 2 : ℝ) + η) := by
            rw [div_eq_mul_inv, Real.mul_rpow hTpos.le (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            have h4 : (4 : ℝ) ^ (-(-(1 / 2 : ℝ) + η)) ≤ 2 := by
              have hle : (4 : ℝ) ^ (1 / 2 - η) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hη])
              have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
                rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              rw [show -(-(1 / 2 : ℝ) + η) = 1 / 2 - η by ring]; linarith only [hle, h4half]
            have hmul := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hTpos.le (-(1 / 2 : ℝ) + η))
            linarith only [hmul]
          have hmul1 : (2 * T - T / 4) * (T / 4) ^ (-(1 / 2 : ℝ) + η) ≤ (2 * T) * (2 * T ^ (-(1 / 2 : ℝ) + η)) :=
            mul_le_mul (by linarith only [hTpos]) hdiv (by positivity) (by positivity)
          have hmul2 : (2 * T) * (2 * T ^ (-(1 / 2 : ℝ) + η)) = 4 * T ^ ((1 / 2 : ℝ) + η) := by
            have hT1 : T * T ^ (-(1 / 2 : ℝ) + η) = T ^ ((1 / 2 : ℝ) + η) := by
              conv_lhs => arg 1; rw [← Real.rpow_one T]
              rw [← Real.rpow_add hTpos]; congr 1; ring
            linarith only [hT1]
          have hle_exp : T ^ ((1 / 2 : ℝ) + η) ≤ T ^ (((7 : ℝ) / 8) + ε) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hT64]) (by linarith only [hη_16, hε])
          linarith only [hmul1, hmul2, hle_exp]
        have hstep := mul_le_mul_of_nonneg_left hpow_T hCdiag.le
        exact h1.trans (by
          calc (2 * T - T / 4) * (C_diag * (T / 4) ^ (-(1 / 2 : ℝ) + η))
              = C_diag * ((2 * T - T / 4) * (T / 4) ^ (-(1 / 2 : ℝ) + η)) := by ring
            _ ≤ C_diag * (4 * T ^ (((7 : ℝ) / 8) + ε)) := hstep
            _ = 4 * C_diag * T ^ (((7 : ℝ) / 8) + ε) := by ring)
      have hoff_part : |(∫ t in (T / 4)..(2 * T), W t * offDiagSum t) - ∫ t in (T / 4)..(2 * T), W t * P_off t| ≤
          C_off * T ^ (((7 : ℝ) / 8) + ε) := hoff_bd T hT4
      rw [hsf, hsP]
      have hrew : ((∫ t in (T / 4)..(2 * T), W t * diagSum t) + ∫ t in (T / 4)..(2 * T), W t * offDiagSum t) -
          ((∫ t in (T / 4)..(2 * T), W t * P_diag t) + ∫ t in (T / 4)..(2 * T), W t * P_off t) =
          ((∫ t in (T / 4)..(2 * T), W t * diagSum t) - ∫ t in (T / 4)..(2 * T), W t * P_diag t) +
          ((∫ t in (T / 4)..(2 * T), W t * offDiagSum t) - ∫ t in (T / 4)..(2 * T), W t * P_off t) := by ring
      rw [hrew]
      exact (abs_add_le _ _).trans ((add_le_add hdiag_part hoff_part).trans_eq (by ring))
    -- Step 4: Bound |(∫_{T/2}^T (f - P)) - (∫_{T/4}^{2T} W * (f - P))| via 5-interval split
    set h : ℝ → ℝ := fun t => f t - P t
    have hh_int : ∀ a b : ℝ, T / 4 ≤ a → a ≤ b → b ≤ 2 * T → IntervalIntegrable h volume a b := by
      intro a b ha hab hb
      exact (hf_cont.intervalIntegrable a b).sub
        ((hP_cont.mono (fun t ht => by
          rw [Set.uIcc_of_le hab] at ht; exact Set.mem_Ioi.mpr (by linarith only [ha, ht.1, hTpos]))).intervalIntegrable)
    have hWh_int : ∀ a b : ℝ, T / 4 ≤ a → a ≤ b → b ≤ 2 * T →
        IntervalIntegrable (fun t => W t * h t) volume a b := by
      intro a b ha hab hb
      exact (hW_cont.continuousOn.mul (hf_cont.continuousOn.sub
        (hP_cont.mono (fun t ht => Set.mem_Ioi.mpr (by linarith only [ha, ht.1, hTpos]))))).intervalIntegrable_of_Icc hab
    have h5split : ∀ g : ℝ → ℝ,
        (∀ a b : ℝ, T / 4 ≤ a → a ≤ b → b ≤ 2 * T → IntervalIntegrable g volume a b) →
        (∫ t in (T / 4)..(2 * T), g t) =
          (∫ t in (T / 4)..(T / 2 - L * G), g t) +
          (∫ t in (T / 2 - L * G)..(T / 2 + L * G), g t) +
          (∫ t in (T / 2 + L * G)..(T - L * G), g t) +
          (∫ t in (T - L * G)..(T + L * G), g t) +
          (∫ t in (T + L * G)..(2 * T), g t) := by
      intro g hg
      have hLG0 : 0 ≤ L * G := mul_nonneg hL_pos.le hG_pos.le
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hg (T / 4) (T / 2 - L * G) le_rfl (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0, hTpos]))
        (hg (T / 2 - L * G) (2 * T) (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0, hTpos]) le_rfl)).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hg (T / 2 - L * G) (T / 2 + L * G) (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0]) (by linarith only [hLG_le, hTpos]))
        (hg (T / 2 + L * G) (2 * T) (by linarith only [hLG0, hTpos]) (by linarith only [hLG_le, hTpos]) le_rfl)).symm
      have h3 := (intervalIntegral.integral_add_adjacent_intervals
        (hg (T / 2 + L * G) (T - L * G) (by linarith only [hLG0, hTpos]) (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0, hTpos]))
        (hg (T - L * G) (2 * T) (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0, hTpos]) le_rfl)).symm
      have h4 := (intervalIntegral.integral_add_adjacent_intervals
        (hg (T - L * G) (T + L * G) (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0]) (by linarith only [hLG_le, hTpos]))
        (hg (T + L * G) (2 * T) (by linarith only [hLG0, hTpos]) (by linarith only [hLG_le, hTpos]) le_rfl)).symm
      linarith only [h1, h2, h3, h4]
    have hsharp_split : (∫ t in (T / 2)..T, h t) =
        (∫ t in (T / 2)..(T / 2 + L * G), h t) +
        (∫ t in (T / 2 + L * G)..(T - L * G), h t) +
        (∫ t in (T - L * G)..T, h t) := by
      have hLG0 : 0 ≤ L * G := mul_nonneg hL_pos.le hG_pos.le
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hh_int (T / 2) (T / 2 + L * G) (by linarith only [hTpos]) (by linarith only [hLG0]) (by linarith only [hLG_le, hTpos]))
        (hh_int (T / 2 + L * G) T (by linarith only [hLG0, hTpos]) (by linarith only [hLG_le, hTpos]) (by linarith only [hTpos]))).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hh_int (T / 2 + L * G) (T - L * G) (by linarith only [hLG0, hTpos]) (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0, hTpos]))
        (hh_int (T - L * G) T (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0]) (by linarith only [hTpos]))).symm
      linarith only [h1, h2]
    -- Tail helper: on any [a, b] ⊆ [T/4, 2*T] where |ψ t| ≤ 2 * T^(-8), |∫_a^b ψ t * h t| ≤ 8*(C_short+K_P*K_log)*T^(7/8+ε)
    have htail_piece : ∀ a b : ℝ, ∀ ψ : ℝ → ℝ, T / 4 ≤ a → a ≤ b → b ≤ 2 * T →
        ContinuousOn ψ (Set.Icc a b) →
        (∀ t ∈ Set.Icc a b, |ψ t| ≤ 2 * T ^ (-(8 : ℝ))) →
        |∫ t in a..b, ψ t * h t| ≤ 8 * (C_short + K_P * K_log) * T ^ (((7 : ℝ) / 8) + ε) := by
      intro a b ψ ha hab hb hψ_c hψ_bd
      have hint_fP : IntervalIntegrable (fun t => f t + |P t|) volume a b :=
        (hf_cont.intervalIntegrable a b).add
          ((hP_cont.abs.mono (fun t ht => by
            rw [Set.uIcc_of_le hab] at ht; exact Set.mem_Ioi.mpr (by linarith only [ha, ht.1, hTpos]))).intervalIntegrable)
      have h1 : ‖∫ t in a..b, ψ t * h t‖ ≤ ∫ t in a..b, (2 * T ^ (-(8 : ℝ))) * (f t + |P t|) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hab
          (Eventually.of_forall fun t ht => ?_) (hint_fP.const_mul _)
        rw [Real.norm_eq_abs, abs_mul]
        have hh_le : |h t| ≤ f t + |P t| := by
          dsimp only [h]
          have := abs_sub (f t) (P t)
          rwa [abs_of_nonneg (hf_nn t)] at this
        exact mul_le_mul (hψ_bd t ⟨ht.1.le, ht.2⟩) hh_le (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h1
      have hsub : (∫ t in a..b, (f t + |P t|)) ≤ ∫ t in (T / 4)..(2 * T), (f t + |P t|) := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (by linarith only [hTpos])]
        exact MeasureTheory.setIntegral_mono_set
          (((hf_cont.continuousOn.add (hP_cont.abs.mono (fun t ht => Set.mem_Ioi.mpr (by linarith only [ht.1, hTpos])))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
          (Eventually.of_forall fun t => add_nonneg (hf_nn t) (abs_nonneg _))
          (Eventually.of_forall (Set.Ioc_subset_Ioc ha hb))
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (hsub.trans htot_fP) (by positivity))
      have hpow_neg : T ^ (-(8 : ℝ)) * (T * T ^ η) ≤ T ^ (((7 : ℝ) / 8) + ε) := by
        have heq : T ^ (-(8 : ℝ)) * (T * T ^ η) = T ^ (-(7 : ℝ) + η) := by
          conv_lhs => arg 2; arg 1; rw [← Real.rpow_one T]
          rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]; congr 1; ring
        rw [heq]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hT64]) (by linarith only [hη_16, hε])
      calc |∫ t in a..b, ψ t * h t|
          ≤ 2 * T ^ (-(8 : ℝ)) * (4 * (C_short + K_P * K_log) * T * T ^ η) := h2
        _ = 8 * (C_short + K_P * K_log) * (T ^ (-(8 : ℝ)) * (T * T ^ η)) := by ring
        _ ≤ 8 * (C_short + K_P * K_log) * T ^ (((7 : ℝ) / 8) + ε) :=
            mul_le_mul_of_nonneg_left hpow_neg (by positivity)
    -- Transition helper: on any [a, b] ⊆ [T/4, 2*T] with b - a ≤ 2*L*G and |ψ t| ≤ 1:
    have htrans_piece : ∀ a b : ℝ, ∀ ψ : ℝ → ℝ, T / 4 ≤ a → a ≤ b → b ≤ 2 * T → b - a ≤ 2 * L * G →
        (∀ t ∈ Set.Icc a b, |ψ t| ≤ 1) →
        |∫ t in a..b, ψ t * h t| ≤ (C_short + K_P * K_log) * (2 * K_L + 1) * T ^ (((7 : ℝ) / 8) + ε) := by
      intro a b ψ ha hab hb hlen hψ_bd
      have hint_fP : IntervalIntegrable (fun t => f t + |P t|) volume a b :=
        (hf_cont.intervalIntegrable a b).add
          ((hP_cont.abs.mono (fun t ht => by
            rw [Set.uIcc_of_le hab] at ht; exact Set.mem_Ioi.mpr (by linarith only [ha, ht.1, hTpos]))).intervalIntegrable)
      have h1 : ‖∫ t in a..b, ψ t * h t‖ ≤ ∫ t in a..b, (f t + |P t|) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hab
          (Eventually.of_forall fun t ht => ?_) hint_fP
        rw [Real.norm_eq_abs, abs_mul]
        have hh_le : |h t| ≤ f t + |P t| := by
          dsimp only [h]; have := abs_sub (f t) (P t); rwa [abs_of_nonneg (hf_nn t)] at this
        calc |ψ t| * |h t| ≤ 1 * (f t + |P t|) := mul_le_mul (hψ_bd t ⟨ht.1.le, ht.2⟩) hh_le (abs_nonneg _) zero_le_one
          _ = f t + |P t| := one_mul _
      rw [Real.norm_eq_abs, intervalIntegral.integral_add (hf_cont.intervalIntegrable a b)
        ((hP_cont.abs.mono (fun t ht => by
          rw [Set.uIcc_of_le hab] at ht; exact Set.mem_Ioi.mpr (by linarith only [ha, ht.1, hTpos]))).intervalIntegrable)] at h1
      have hf_b := hf_interval a b ha hab hb
      have hP_b := hP_interval a b ha hab hb
      have hdiv_le : (b - a) / G + 1 ≤ (2 * K_L + 1) * T ^ η := by
        have hba : (b - a) / G ≤ 2 * L := (div_le_iff₀ hG_pos).mpr (by linarith only [hlen])
        have hL_b := hlog1_T T hT4
        have hTη1 : 1 ≤ T ^ η := Real.one_le_rpow (by linarith only [hT64]) hη.le
        dsimp only [L] at hba
        linarith only [hba, hL_b, hTη1]
      have hlen_le : b - a ≤ (2 * K_L + 1) * G * T ^ η := by
        have hL_b := hlog1_T T hT4
        have hTη1 : 1 ≤ T ^ η := Real.one_le_rpow (by linarith only [hT64]) hη.le
        have h2L : 2 * L ≤ (2 * K_L + 1) * T ^ η := by dsimp only [L]; linarith only [hL_b, hTη1]
        exact hlen.trans ((mul_le_mul_of_nonneg_right h2L hG_pos.le).trans_eq (by ring))
      have hpow_tot : G * T ^ η * T ^ η ≤ T ^ (((7 : ℝ) / 8) + ε) := by
        dsimp only [G]
        rw [mul_assoc, ← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hT64]) (by linarith only [hη_le, hε])
      have hf_b' : (∫ t in a..b, f t) ≤ C_short * (2 * K_L + 1) * T ^ (((7 : ℝ) / 8) + ε) := by
        calc (∫ t in a..b, f t)
            ≤ ((2 * K_L + 1) * T ^ η) * (C_short * G * T ^ η) :=
              hf_b.trans (mul_le_mul_of_nonneg_right hdiv_le (by positivity))
          _ = C_short * (2 * K_L + 1) * (G * T ^ η * T ^ η) := by ring
          _ ≤ C_short * (2 * K_L + 1) * T ^ (((7 : ℝ) / 8) + ε) :=
              mul_le_mul_of_nonneg_left hpow_tot (by positivity)
      have hP_b' : (∫ t in a..b, |P t|) ≤ (K_P * K_log) * (2 * K_L + 1) * T ^ (((7 : ℝ) / 8) + ε) := by
        calc (∫ t in a..b, |P t|)
            ≤ ((2 * K_L + 1) * G * T ^ η) * (K_P * K_log * T ^ η) :=
              hP_b.trans (mul_le_mul_of_nonneg_right hlen_le (by positivity))
          _ = (K_P * K_log) * (2 * K_L + 1) * (G * T ^ η * T ^ η) := by ring
          _ ≤ (K_P * K_log) * (2 * K_L + 1) * T ^ (((7 : ℝ) / 8) + ε) :=
              mul_le_mul_of_nonneg_left hpow_tot (by positivity)
      linarith only [h1, hf_b', hP_b',
        show C_short * (2 * K_L + 1) * T ^ (((7 : ℝ) / 8) + ε) +
          (K_P * K_log) * (2 * K_L + 1) * T ^ (((7 : ℝ) / 8) + ε) =
          (C_short + K_P * K_log) * (2 * K_L + 1) * T ^ (((7 : ℝ) / 8) + ε) by ring]
    -- Apply to all pieces
    have hLG0 : 0 ≤ L * G := mul_nonneg hL_pos.le hG_pos.le
    have hp1 : |∫ t in (T / 4)..(T / 2 - L * G), W t * h t| ≤ 8 * (C_short + K_P * K_log) * T ^ (((7 : ℝ) / 8) + ε) :=
      htail_piece (T / 4) (T / 2 - L * G) W le_rfl (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0, hTpos])
        hW_cont.continuousOn (fun t ht => by
          rw [abs_of_nonneg (hW_bd t).1]
          exact (gaussWin_le_tail (R := L) (by linarith only [hTpos]) hG_pos hL_pos.le (fun u hu => by
            rw [abs_of_nonpos (by linarith only [ht.2, hu.1, hLG0])]; linarith only [ht.2, hu.1])).trans
            (mul_le_mul_of_nonneg_left hexp_L (by norm_num)))
    have hp5 : |∫ t in (T + L * G)..(2 * T), W t * h t| ≤ 8 * (C_short + K_P * K_log) * T ^ (((7 : ℝ) / 8) + ε) :=
      htail_piece (T + L * G) (2 * T) W (by linarith only [hLG0, hTpos]) (by linarith only [hLG_le, hTpos]) le_rfl
        hW_cont.continuousOn (fun t ht => by
          rw [abs_of_nonneg (hW_bd t).1]
          exact (gaussWin_le_tail (R := L) (by linarith only [hTpos]) hG_pos hL_pos.le (fun u hu => by
            rw [abs_of_nonneg (by linarith only [ht.1, hu.2, hLG0])]; linarith only [ht.1, hu.2])).trans
            (mul_le_mul_of_nonneg_left hexp_L (by norm_num)))
    have hp3 : |(∫ t in (T / 2 + L * G)..(T - L * G), h t) - ∫ t in (T / 2 + L * G)..(T - L * G), W t * h t| ≤
        8 * (C_short + K_P * K_log) * T ^ (((7 : ℝ) / 8) + ε) := by
      rw [← intervalIntegral.integral_sub
        (hh_int _ _ (by linarith only [hLG0, hTpos]) (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0, hTpos]))
        (hWh_int _ _ (by linarith only [hLG0, hTpos]) (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0, hTpos]))]
      have hrew : (∫ t in (T / 2 + L * G)..(T - L * G), (h t - W t * h t)) =
          ∫ t in (T / 2 + L * G)..(T - L * G), (1 - W t) * h t :=
        intervalIntegral.integral_congr (fun t _ => by ring)
      rw [hrew]
      exact htail_piece (T / 2 + L * G) (T - L * G) (fun t => 1 - W t)
        (by linarith only [hLG0, hTpos]) (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0, hTpos])
        (continuousOn_const.sub hW_cont.continuousOn) (fun t ht => by
          rw [abs_of_nonneg (by linarith only [(hW_bd t).2])]
          exact (one_sub_gaussWin_le_tail (R := L) hG_pos hL_pos.le ht.1 ht.2).trans
            (mul_le_mul_of_nonneg_left hexp_L (by norm_num)))
    have hp2a : |∫ t in (T / 2 - L * G)..(T / 2 + L * G), W t * h t| ≤
        (C_short + K_P * K_log) * (2 * K_L + 1) * T ^ (((7 : ℝ) / 8) + ε) :=
      htrans_piece (T / 2 - L * G) (T / 2 + L * G) W
        (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0]) (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0])
        (fun t _ => by rw [abs_of_nonneg (hW_bd t).1]; exact (hW_bd t).2)
    have hp4a : |∫ t in (T - L * G)..(T + L * G), W t * h t| ≤
        (C_short + K_P * K_log) * (2 * K_L + 1) * T ^ (((7 : ℝ) / 8) + ε) :=
      htrans_piece (T - L * G) (T + L * G) W
        (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0]) (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0])
        (fun t _ => by rw [abs_of_nonneg (hW_bd t).1]; exact (hW_bd t).2)
    have hp2b : |∫ t in (T / 2)..(T / 2 + L * G), h t| ≤
        (C_short + K_P * K_log) * (2 * K_L + 1) * T ^ (((7 : ℝ) / 8) + ε) := by
      simpa only [one_mul] using htrans_piece (T / 2) (T / 2 + L * G) (fun _ => 1)
        (by linarith only [hTpos]) (by linarith only [hLG0]) (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0])
        (fun _ _ => by norm_num)
    have hp4b : |∫ t in (T - L * G)..T, h t| ≤
        (C_short + K_P * K_log) * (2 * K_L + 1) * T ^ (((7 : ℝ) / 8) + ε) := by
      simpa only [one_mul] using htrans_piece (T - L * G) T (fun _ => 1)
        (by linarith only [hLG_le, hTpos]) (by linarith only [hLG0]) (by linarith only [hTpos]) (by linarith only [hLG0])
        (fun _ _ => by norm_num)
    have hdiff_eq : ((∫ t in (T / 2)..T, f t) - ∫ t in (T / 2)..T, P t) =
        ((∫ t in (T / 4)..(2 * T), W t * f t) - ∫ t in (T / 4)..(2 * T), W t * P t) +
        ((∫ t in (T / 2)..(T / 2 + L * G), h t) +
         (∫ t in (T - L * G)..T, h t) +
         ((∫ t in (T / 2 + L * G)..(T - L * G), h t) - ∫ t in (T / 2 + L * G)..(T - L * G), W t * h t) -
         (∫ t in (T / 4)..(T / 2 - L * G), W t * h t) -
         (∫ t in (T / 2 - L * G)..(T / 2 + L * G), W t * h t) -
         (∫ t in (T - L * G)..(T + L * G), W t * h t) -
         (∫ t in (T + L * G)..(2 * T), W t * h t)) := by
      have hL_eq : (∫ t in (T / 2)..T, f t) - ∫ t in (T / 2)..T, P t = ∫ t in (T / 2)..T, h t :=
        (intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _)
          ((hP_cont.mono (fun t ht => by
            rw [Set.uIcc_of_le (by linarith only [hTpos])] at ht; exact Set.mem_Ioi.mpr (by linarith only [ht.1, hTpos]))).intervalIntegrable)).symm
      have hW_eq : (∫ t in (T / 4)..(2 * T), W t * f t) - ∫ t in (T / 4)..(2 * T), W t * P t =
          ∫ t in (T / 4)..(2 * T), W t * h t := by
        have hint_Wf : IntervalIntegrable (fun t => W t * f t) volume (T / 4) (2 * T) :=
          (hW_cont.mul hf_cont).intervalIntegrable _ _
        have hint_WP : IntervalIntegrable (fun t => W t * P t) volume (T / 4) (2 * T) :=
          (hW_cont.continuousOn.mul (hP_cont.mono (fun t ht => Set.mem_Ioi.mpr (by linarith only [ht.1, hTpos])))).intervalIntegrable_of_Icc (by linarith only [hTpos])
        rw [← intervalIntegral.integral_sub hint_Wf hint_WP]
        exact intervalIntegral.integral_congr (fun t _ => by dsimp only [h]; ring)
      rw [hL_eq, hW_eq, hsharp_split, h5split (fun t => W t * h t) hWh_int]
      ring
    rw [hdiff_eq]
    have htri := abs_add_le
      ((∫ t in (T / 4)..(2 * T), W t * f t) - ∫ t in (T / 4)..(2 * T), W t * P t)
      ((∫ t in (T / 2)..(T / 2 + L * G), h t) +
       (∫ t in (T - L * G)..T, h t) +
       ((∫ t in (T / 2 + L * G)..(T - L * G), h t) - ∫ t in (T / 2 + L * G)..(T - L * G), W t * h t) -
       (∫ t in (T / 4)..(T / 2 - L * G), W t * h t) -
       (∫ t in (T / 2 - L * G)..(T / 2 + L * G), W t * h t) -
       (∫ t in (T - L * G)..(T + L * G), W t * h t) -
       (∫ t in (T + L * G)..(2 * T), W t * h t))
    have hrem : |(∫ t in (T / 2)..(T / 2 + L * G), h t) +
       (∫ t in (T - L * G)..T, h t) +
       ((∫ t in (T / 2 + L * G)..(T - L * G), h t) - ∫ t in (T / 2 + L * G)..(T - L * G), W t * h t) -
       (∫ t in (T / 4)..(T / 2 - L * G), W t * h t) -
       (∫ t in (T / 2 - L * G)..(T / 2 + L * G), W t * h t) -
       (∫ t in (T - L * G)..(T + L * G), W t * h t) -
       (∫ t in (T + L * G)..(2 * T), W t * h t)| ≤
       (4 * (C_short + K_P * K_log) * (2 * K_L + 1) + 24 * (C_short + K_P * K_log)) * T ^ (((7 : ℝ) / 8) + ε) := by
      have ha1 := abs_sub ((∫ t in (T / 2)..(T / 2 + L * G), h t) +
       (∫ t in (T - L * G)..T, h t) +
       ((∫ t in (T / 2 + L * G)..(T - L * G), h t) - ∫ t in (T / 2 + L * G)..(T - L * G), W t * h t) -
       (∫ t in (T / 4)..(T / 2 - L * G), W t * h t) -
       (∫ t in (T / 2 - L * G)..(T / 2 + L * G), W t * h t) -
       (∫ t in (T - L * G)..(T + L * G), W t * h t)) (∫ t in (T + L * G)..(2 * T), W t * h t)
      have ha2 := abs_sub ((∫ t in (T / 2)..(T / 2 + L * G), h t) +
       (∫ t in (T - L * G)..T, h t) +
       ((∫ t in (T / 2 + L * G)..(T - L * G), h t) - ∫ t in (T / 2 + L * G)..(T - L * G), W t * h t) -
       (∫ t in (T / 4)..(T / 2 - L * G), W t * h t) -
       (∫ t in (T / 2 - L * G)..(T / 2 + L * G), W t * h t)) (∫ t in (T - L * G)..(T + L * G), W t * h t)
      have ha3 := abs_sub ((∫ t in (T / 2)..(T / 2 + L * G), h t) +
       (∫ t in (T - L * G)..T, h t) +
       ((∫ t in (T / 2 + L * G)..(T - L * G), h t) - ∫ t in (T / 2 + L * G)..(T - L * G), W t * h t) -
       (∫ t in (T / 4)..(T / 2 - L * G), W t * h t)) (∫ t in (T / 2 - L * G)..(T / 2 + L * G), W t * h t)
      have ha4 := abs_sub ((∫ t in (T / 2)..(T / 2 + L * G), h t) +
       (∫ t in (T - L * G)..T, h t) +
       ((∫ t in (T / 2 + L * G)..(T - L * G), h t) - ∫ t in (T / 2 + L * G)..(T - L * G), W t * h t))
       (∫ t in (T / 4)..(T / 2 - L * G), W t * h t)
      have ha5 := abs_add_le ((∫ t in (T / 2)..(T / 2 + L * G), h t) + (∫ t in (T - L * G)..T, h t))
        ((∫ t in (T / 2 + L * G)..(T - L * G), h t) - ∫ t in (T / 2 + L * G)..(T - L * G), W t * h t)
      have ha6 := abs_add_le (∫ t in (T / 2)..(T / 2 + L * G), h t) (∫ t in (T - L * G)..T, h t)
      linarith only [ha1, ha2, ha3, ha4, ha5, ha6, hp1, hp2a, hp2b, hp3, hp4a, hp4b, hp5]
    have hbig_le : ((4 * C_diag + C_off) + (4 * (C_short + K_P * K_log) * (2 * K_L + 1) + 24 * (C_short + K_P * K_log))) ≤ C_big := by
      have h1 : 0 ≤ (C_short + K_P * K_log) * (2 * K_L + 1) := by positivity
      have h2 : 0 ≤ C_short + K_P * K_log := by positivity
      dsimp only [C_big]
      linarith only [h1, h2]
    have hTpow_nn : 0 ≤ T ^ (((7 : ℝ) / 8) + ε) := Real.rpow_nonneg hTpos.le _
    have hsum_le : |(∫ t in (T / 4)..(2 * T), W t * f t) - ∫ t in (T / 4)..(2 * T), W t * P t| +
        |(∫ t in (T / 2)..(T / 2 + L * G), h t) +
         (∫ t in (T - L * G)..T, h t) +
         ((∫ t in (T / 2 + L * G)..(T - L * G), h t) - ∫ t in (T / 2 + L * G)..(T - L * G), W t * h t) -
         (∫ t in (T / 4)..(T / 2 - L * G), W t * h t) -
         (∫ t in (T / 2 - L * G)..(T / 2 + L * G), W t * h t) -
         (∫ t in (T - L * G)..(T + L * G), W t * h t) -
         (∫ t in (T + L * G)..(2 * T), W t * h t)| ≤
        ((4 * C_diag + C_off) + (4 * (C_short + K_P * K_log) * (2 * K_L + 1) + 24 * (C_short + K_P * K_log))) *
          T ^ (((7 : ℝ) / 8) + ε) := by
      exact (add_le_add hwin_diff hrem).trans_eq (by ring)
    exact (htri.trans hsum_le).trans
      ((mul_le_mul_of_nonneg_right hbig_le hTpow_nn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hTpow_nn))

end

end HeathBrown1979
