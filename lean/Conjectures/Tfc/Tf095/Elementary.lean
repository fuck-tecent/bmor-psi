import Conjectures.Tfc.Tf093SmoothTests

open MeasureTheory Filter Topology Set Metric Real
open scoped ENNReal

noncomputable section

namespace Tf095

abbrev X := Tf093.X
abbrev σ := Tf093.σ
abbrev κ := Tf093.κ
abbrev W := Tf093.W
abbrev H := Tf093.H
abbrev area := Tf093.area
abbrev Ent := Tf093.Ent
abbrev M := Tf093.M
abbrev J := Tf093.J
abbrev A := Tf093.A
abbrev F := Tf093.F
abbrev S := Tf093.S
abbrev R := Tf093.R
abbrev B := Tf093.B
abbrev K := Tf093.K
abbrev Q := Tf093.Q
abbrev c := Tf093.c

def centered (u : X → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂volume, u x = f ‖x‖)

def G (s : ℝ) (f : X → ℝ) : Prop :=
  A f ∧ centered f ∧ (∀ g, A g → F s g ≤ F s f)

def μW : Measure X :=
  volume.withDensity (fun x => ENNReal.ofReal (W x))

/-! ### Part 1: Elementary 1D scalar inequalities for `t * log t` -/

lemma sub_one_le_mul_log {t : ℝ} (ht : 0 < t) : t - 1 ≤ t * Real.log t := by
  have h1 : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ht.le
  have hmul : t * (t⁻¹ - 1) = 1 - t := by field_simp [ht.ne']
  linarith

lemma mul_log_sub_sub_one_le_sq {t : ℝ} (ht : 0 < t) :
    t * Real.log t - (t - 1) ≤ (t - 1) ^ 2 := by
  have h1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht
  have h2 : t * Real.log t ≤ t * (t - 1) := mul_le_mul_of_nonneg_left h1 ht.le
  nlinarith

lemma abs_sub_one_le_two_mul_log {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) :
    |t - 1| ≤ 2 * |t * Real.log t| := by
  have ht0 : 0 < t := by linarith
  rcases le_or_gt 1 t with h1 | h1
  · have hlog : 0 ≤ Real.log t := Real.log_nonneg h1
    have hsub := sub_one_le_mul_log ht0
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (mul_nonneg ht0.le hlog)]
    linarith
  · have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le h1.le
    have hle : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht0.le hlog)]
    nlinarith

lemma small_le_two_mul_abs_log {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    t ≤ 2 * |t * Real.log t| := by
  rcases eq_or_lt_of_le ht0 with rfl | hp
  · simp
  · have hlog : Real.log t ≤ -Real.log 2 := by
      have h := Real.log_le_log hp ht1
      rw [one_div, Real.log_inv] at h
      exact h
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hneg : Real.log t ≤ -(1 / 2 : ℝ) := by linarith
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith))]
    nlinarith

lemma small_sq_le_four_sq_mul_log {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    t ^ 2 ≤ 4 * (t * Real.log t) ^ 2 := by
  have h1 := small_le_two_mul_abs_log ht0 ht1
  have h2 := pow_le_pow_left₀ ht0 h1 2
  rw [mul_pow, sq_abs] at h2
  linarith

lemma small_sq_log_le_two_sq_mul_log {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |t ^ 2 * Real.log t| ≤ 2 * (t * Real.log t) ^ 2 := by
  have h1 := small_le_two_mul_abs_log ht0 ht1
  have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (t * Real.log t))
  have hL : |t ^ 2 * Real.log t| = t * |t * Real.log t| := by
    rw [sq, mul_assoc, abs_mul, abs_of_nonneg ht0]
  have hR : 2 * |t * Real.log t| * |t * Real.log t| = 2 * (t * Real.log t) ^ 2 := by
    rw [mul_assoc, ← sq, sq_abs]
  linarith

lemma sq_sub_one_sub_two_ent_nonpos {t : ℝ} (ht : 0 < t) :
    t ^ 2 - 1 - 2 * (t ^ 2 * Real.log t) ≤ 0 := by
  have h := sub_one_le_mul_log (pow_pos ht 2)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

lemma abs_sq_sub_one_sub_two_ent_le {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) :
    |t ^ 2 - 1 - 2 * (t ^ 2 * Real.log t)| ≤ 16 * (t * Real.log t) ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hnp := sq_sub_one_sub_two_ent_nonpos ht0
  rw [abs_of_nonpos hnp]
  rcases le_or_gt (Real.exp 1) t with he | he
  · have hlog1 : 1 ≤ Real.log t := by
      have h := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at h
    have ht1 : 1 ≤ t := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsq1 : 0 ≤ t ^ 2 - 1 := by nlinarith
    have hlog_sq : Real.log t ≤ (Real.log t) ^ 2 := by nlinarith
    have hmul : t ^ 2 * Real.log t ≤ (t * Real.log t) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hlog_sq (sq_nonneg t)
    linarith
  · have hsq_up := mul_log_sub_sub_one_le_sq (pow_pos ht0 2)
    rw [Real.log_pow] at hsq_up
    push_cast at hsq_up
    have ht_lt3 : t < 3 := by linarith [he, Real.exp_one_lt_d9]
    have htp1 : t + 1 ≤ 4 := by linarith
    have habs := abs_sub_one_le_two_mul_log ht
    have hdiff_sq : (t - 1) ^ 2 ≤ 4 * (t * Real.log t) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, sq_abs] at h
      linarith
    have hfac : (t ^ 2 - 1) ^ 2 = (t + 1) ^ 2 * (t - 1) ^ 2 := by ring
    have htp1_sq : (t + 1) ^ 2 ≤ 16 := by nlinarith
    have h1 : (t ^ 2 - 1) ^ 2 ≤ 16 * (t - 1) ^ 2 := by
      rw [hfac]
      exact mul_le_mul_of_nonneg_right htp1_sq (sq_nonneg _)
    -- Note for 1/2 ≤ t < 3, |t - 1| ≤ 2 |t log t| gives 16 * 4 = 64, wait:
    -- Let's check t ≥ 1 vs t < 1 separately for constant 16!
    rcases le_or_gt 1 t with h1t | h1t
    · have hlog : 0 ≤ Real.log t := Real.log_nonneg h1t
      have hsub := sub_one_le_mul_log ht0
      have hd1 : (t - 1) ^ 2 ≤ (t * Real.log t) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hsub 2
      linarith
    · have htp1_small : (t + 1) ^ 2 ≤ 4 := by nlinarith
      have h1s : (t ^ 2 - 1) ^ 2 ≤ 4 * (t - 1) ^ 2 := by
        rw [hfac]
        exact mul_le_mul_of_nonneg_right htp1_small (sq_nonneg _)
      linarith

/-! ### Part 2: Radial antitone decay and weighted L²(μW) control by M f -/

lemma W_ge_one (x : X) : 1 ≤ W x := by
  unfold W Tf093.W
  have : 0 ≤ Real.log (2 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
  linarith

lemma A_sq_integrable {f : X → ℝ} (hf : A f) : Integrable (fun x => (f x) ^ 2) volume := by
  refine hf.2.2.2.1.mono' (hf.1.pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact le_mul_of_one_le_left (sq_nonneg _) (W_ge_one x)

lemma A_ent_integrable {f : X → ℝ} (hf : A f) :
    Integrable (fun x => (f x) ^ 2 * Real.log (f x)) volume := by
  have hsq := A_sq_integrable hf
  have hM := hf.2.2.2.2.2.2
  have hdom : Integrable (fun x => (f x) ^ 2 + (f x * Real.log (f x)) ^ 2) volume := hsq.add hM
  refine hdom.mono' ((hf.1.pow_const 2).mul (hf.1.log)).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  have h1 : |(f x) ^ 2 * Real.log (f x)| = |f x| * |f x * Real.log (f x)| := by
    rw [sq, mul_assoc, abs_mul]
  rw [h1]
  nlinarith [sq_nonneg (|f x| - |f x * Real.log (f x)|), sq_abs (f x), sq_abs (f x * Real.log (f x))]

lemma volume_real_ball_eq (r : ℝ) (hr : 0 ≤ r) :
    volume.real (ball (0 : X) r) = (r / R) ^ 3 := by
  have hfin : Module.finrank ℝ X = 3 := finrank_euclideanSpace_fin
  have hball : volume (ball (0 : X) r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : X) 1) := by
    have h := Measure.addHaar_ball (μ := (volume : Measure X)) (x := (0 : X)) (r := r)
    rw [hfin] at h
    rw [h hr, ENNReal.ofReal_pow hr 3]
  have hreal : volume.real (ball (0 : X) r) = r ^ 3 * volume.real (ball (0 : X) 1) := by
    unfold Measure.real
    rw [hball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr 3)]
  have hR : volume.real (ball (0 : X) 1) = R ^ (-3 : ℝ) := by
    have hpos : 0 < volume.real (ball (0 : X) 1) := by
      unfold Measure.real
      exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne'
        (measure_ball_lt_top).ne
    have hRdef : R = (volume.real (ball (0 : X) 1)) ^ (-(1 : ℝ) / 3) := rfl
    rw [hRdef, ← Real.rpow_mul hpos.le]
    norm_num
  rw [hreal, hR, div_pow, Real.rpow_neg Tf093.R_pos.le,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]

lemma radial_antitone_nonneg {f : X → ℝ} {g : ℝ → ℝ}
    (hf0 : ∀ᵐ x ∂volume, 0 ≤ f x) (hg : AntitoneOn g (Ici 0))
    (hfg : ∀ᵐ x ∂volume, f x = g ‖x‖) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ g r := by
  by_contra hneg
  push Not at hneg
  have hset : {x : X | r < ‖x‖} ⊆ {x : X | g ‖x‖ < 0} := fun x hx =>
    lt_of_le_of_lt (hg hr (le_trans hr (le_of_lt hx)) (le_of_lt hx)) hneg
  have hpos : 0 < volume {x : X | r < ‖x‖} := by
    let p : X := EuclideanSpace.single (0 : Fin 3) (r + 2)
    have hp : ‖p‖ = r + 2 := by
      dsimp [p]
      rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
    have hsub : ball p 1 ⊆ {x : X | r < ‖x‖} := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      have htri : ‖p‖ - ‖x‖ ≤ ‖p - x‖ := norm_sub_norm_le p x
      rw [norm_sub_rev] at htri
      change r < ‖x‖
      linarith
    exact lt_of_lt_of_le (measure_ball_pos volume p zero_lt_one) (measure_mono hsub)
  have hzero : volume {x : X | g ‖x‖ < 0} = 0 := by
    have hbad : ∀ᵐ (x : X) ∂volume, ¬(g ‖x‖ < 0) := by
      filter_upwards [hf0, hfg] with x h1 h2
      rw [← h2]; exact not_lt.mpr h1
    simpa using ae_iff.mp hbad
  exact hpos.ne' (le_antisymm (hzero ▸ measure_mono hset) zero_le)

lemma radial_antitone_decay {f : X → ℝ} {g : ℝ → ℝ}
    (hf : A f) (hg : AntitoneOn g (Ici 0)) (hfg : ∀ᵐ x ∂volume, f x = g ‖x‖)
    {r : ℝ} (hr : 0 < r) : (g r) ^ 2 ≤ (R / r) ^ 3 := by
  have hgnn : 0 ≤ g r := radial_antitone_nonneg hf.2.1 hg hfg r hr.le
  have hsq_int := A_sq_integrable hf
  have h1 : volume.real (ball (0 : X) r) * (g r) ^ 2 ≤ ∫ x in ball (0 : X) r, (f x) ^ 2 := by
    calc
      volume.real (ball (0 : X) r) * (g r) ^ 2 = ∫ _ in ball (0 : X) r, (g r) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in ball (0 : X) r, (f x) ^ 2 := by
        refine setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
          hsq_int.integrableOn ?_
        filter_upwards [ae_restrict_of_ae hfg, ae_restrict_mem measurableSet_ball] with x hfx hx
        rw [hfx]
        have hle : g r ≤ g ‖x‖ := hg (norm_nonneg x) hr.le (mem_ball_zero_iff.mp hx).le
        exact pow_le_pow_left₀ hgnn hle 2
  have h2 : (∫ x in ball (0 : X) r, (f x) ^ 2) ≤ 1 := by
    calc
      (∫ x in ball (0 : X) r, (f x) ^ 2) ≤ ∫ x : X, (f x) ^ 2 :=
        setIntegral_le_integral hsq_int (.of_forall fun _ => sq_nonneg _)
      _ = 1 := hf.2.2.2.2.1
  have hvol := volume_real_ball_eq r hr.le
  rw [hvol] at h1
  have hpos : 0 < (r / R) ^ 3 := pow_pos (div_pos hr Tf093.R_pos) 3
  have h3 : (g r) ^ 2 ≤ (R / r) ^ 3 := by
    have hmul : (r / R) ^ 3 * (g r) ^ 2 ≤ 1 := h1.trans h2
    have heq : (R / r) ^ 3 = ((r / R) ^ 3)⁻¹ := by rw [← inv_pow, inv_div]
    rw [heq]
    exact le_of_mul_le_mul_left (a := (r / R) ^ 3)
      (by rw [mul_inv_cancel₀ hpos.ne']; exact hmul) hpos
  exact h3

set_option maxHeartbeats 800000 in
/-- For any centered `f ∈ A`, there is a crossing radius `r₁ ∈ [0, 2R]` such that
`1/2 ≤ f` a.e. on `ball 0 r₁`, `f ≤ 1/2` a.e. outside `closedBall 0 r₁`,
and `|volume.real (ball 0 r₁) - 1| ≤ 24 * M f`. -/
lemma centered_crossing_radius {f : X → ℝ} (hf : A f) (hfc : centered f) :
    ∃ r₁ : ℝ, 0 ≤ r₁ ∧ r₁ ≤ 2 * R ∧
      (∀ᵐ x ∂volume, ‖x‖ < r₁ → (1 / 2 : ℝ) ≤ f x) ∧
      (∀ᵐ x ∂volume, r₁ < ‖x‖ → f x ≤ (1 / 2 : ℝ)) ∧
      |volume.real (ball (0 : X) r₁) - 1| ≤ 24 * M f := by
  classical
  obtain ⟨g, hg, hfg⟩ := hfc
  let E : Set ℝ := {r : ℝ | 0 ≤ r ∧ (1 / 2 : ℝ) ≤ g r}
  have hE_bdd : BddAbove E := by
    refine ⟨2 * R, fun r hr => ?_⟩
    by_contra hgt
    push Not at hgt
    have hrpos : 0 < r := lt_trans (by linarith [Tf093.R_pos]) hgt
    have hdec := radial_antitone_decay hf hg hfg hrpos
    have h1 : (1 / 4 : ℝ) ≤ (g r) ^ 2 := by nlinarith [hr.2]
    have h2 : R / r < 1 / 2 := by
      rw [div_lt_div_iff₀ hrpos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h3 : (R / r) ^ 3 < (1 / 2 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h2 (div_nonneg Tf093.R_pos.le hrpos.le) (by decide)
    linarith
  let r₁ : ℝ := if E.Nonempty then sSup E else 0
  have hr₁0 : 0 ≤ r₁ := by
    dsimp [r₁]
    split_ifs with hne
    · obtain ⟨r₀, hr₀⟩ := hne
      exact le_trans hr₀.1 (le_csSup hE_bdd hr₀)
    · exact le_rfl
  have hr₁_le : r₁ ≤ 2 * R := by
    dsimp [r₁]
    split_ifs with hne
    · exact csSup_le hne fun r hr => by
        by_contra hgt; push Not at hgt
        have hrpos : 0 < r := lt_trans (by linarith [Tf093.R_pos]) hgt
        have hdec := radial_antitone_decay hf hg hfg hrpos
        have h1 : (1 / 4 : ℝ) ≤ (g r) ^ 2 := by nlinarith [hr.2]
        have h2 : R / r < 1 / 2 := by
          rw [div_lt_div_iff₀ hrpos (by norm_num : (0 : ℝ) < 2)]; linarith
        have h3 : (R / r) ^ 3 < (1 / 2 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ h2 (div_nonneg Tf093.R_pos.le hrpos.le) (by decide)
        linarith
    · linarith [Tf093.R_pos]
  have hin : ∀ᵐ x ∂volume, ‖x‖ < r₁ → (1 / 2 : ℝ) ≤ f x := by
    filter_upwards [hfg] with x hfx hx
    rw [hfx]
    have hne : E.Nonempty := by
      by_contra hempty
      have hr0 : r₁ = 0 := by dsimp [r₁]; exact ite_eq_right hempty
      linarith [norm_nonneg x]
    have hr1_eq : r₁ = sSup E := by dsimp [r₁]; exact ite_eq_left hne
    rw [hr1_eq] at hx
    obtain ⟨r, hrE, hxr⟩ := exists_lt_of_lt_csSup hne hx
    exact le_trans hrE.2 (hg (norm_nonneg x) hrE.1 hxr.le)
  have hout : ∀ᵐ x ∂volume, r₁ < ‖x‖ → f x ≤ (1 / 2 : ℝ) := by
    filter_upwards [hfg] with x hfx hx
    rw [hfx]
    by_contra hgt
    push Not at hgt
    have hxE : ‖x‖ ∈ E := ⟨norm_nonneg x, hgt.le⟩
    have hne : E.Nonempty := ⟨‖x‖, hxE⟩
    have hr1_eq : r₁ = sSup E := by dsimp [r₁]; exact ite_eq_left hne
    have hle : ‖x‖ ≤ r₁ := hr1_eq ▸ le_csSup hE_bdd hxE
    linarith
  -- Compute |volume.real (ball 0 r₁) - 1| using area f = 1 and Ent f = 0.
  let I₁ : X → ℝ := (ball (0 : X) r₁).indicator (fun _ => (1 : ℝ))
  have hI₁_int : Integrable I₁ volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hsq_int := A_sq_integrable hf
  have hent_int := A_ent_integrable hf
  have hM_int := hf.2.2.2.2.2.2
  have hsphere : ∀ᵐ (x : X) ∂volume, ‖x‖ ≠ r₁ := by
    have : {x : X | ¬‖x‖ ≠ r₁} = sphere (0 : X) r₁ := by ext x; simp
    rw [ae_iff, this, Measure.addHaar_sphere]
  have hdiff_eq : volume.real (ball (0 : X) r₁) - 1 =
      ∫ x : X, (I₁ x - (f x) ^ 2 + 2 * ((f x) ^ 2 * Real.log (f x))) := by
    have h1 : (∫ x : X, I₁ x) = volume.real (ball (0 : X) r₁) := by
      dsimp [I₁]
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
    have h2 : (∫ x : X, (f x) ^ 2) = 1 := hf.2.2.2.2.1
    have h3 : (∫ x : X, (f x) ^ 2 * Real.log (f x)) = 0 := hf.2.2.2.2.2.1
    have hsub1 : Integrable (fun x : X => I₁ x - (f x) ^ 2) volume := hI₁_int.sub hsq_int
    rw [integral_add hsub1 (hent_int.const_mul 2),
      integral_sub hI₁_int hsq_int, integral_const_mul, h1, h2, h3]
    ring
  have hpt : ∀ᵐ x ∂volume,
      |I₁ x - (f x) ^ 2 + 2 * ((f x) ^ 2 * Real.log (f x))| ≤
        24 * (f x * Real.log (f x)) ^ 2 := by
    filter_upwards [hf.2.1, hin, hout, hsphere] with x hfx0 hxin hxout hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hI : I₁ x = 1 := indicator_of_mem (mem_ball_zero_iff.mpr hlt) _
      rw [hI]
      have hge := hxin hlt
      have heq : 1 - (f x) ^ 2 + 2 * ((f x) ^ 2 * Real.log (f x)) =
          -((f x) ^ 2 - 1 - 2 * ((f x) ^ 2 * Real.log (f x))) := by ring
      rw [heq, abs_neg]
      have h16 := abs_sq_sub_one_sub_two_ent_le hge
      linarith [sq_nonneg (f x * Real.log (f x))]
    · have hI : I₁ x = 0 := indicator_of_notMem (by simp [not_lt.mpr hgt.le]) _
      rw [hI, zero_sub]
      have hle := hxout hgt
      have h1 := small_sq_le_four_sq_mul_log hfx0 hle
      have h2 := small_sq_log_le_two_sq_mul_log hfx0 hle
      have htri := abs_add_le (-(f x) ^ 2) (2 * ((f x) ^ 2 * Real.log (f x)))
      rw [abs_neg, abs_of_nonneg (sq_nonneg (f x)), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith [sq_nonneg (f x * Real.log (f x))]
  have hvol_bound : |volume.real (ball (0 : X) r₁) - 1| ≤ 24 * M f := by
    rw [hdiff_eq]
    calc
      |∫ x : X, (I₁ x - (f x) ^ 2 + 2 * ((f x) ^ 2 * Real.log (f x)))|
        ≤ ∫ x : X, |I₁ x - (f x) ^ 2 + 2 * ((f x) ^ 2 * Real.log (f x))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : X, 24 * (f x * Real.log (f x)) ^ 2 := by
          have hsub1 : Integrable (fun x : X => I₁ x - (f x) ^ 2) volume := hI₁_int.sub hsq_int
          have hsum1 : Integrable (fun x : X => I₁ x - (f x) ^ 2 + 2 * ((f x) ^ 2 * Real.log (f x))) volume :=
            hsub1.add (hent_int.const_mul 2)
          exact integral_mono_ae hsum1.abs (hM_int.const_mul 24) hpt
      _ = 24 * M f := integral_const_mul 24 _
  exact ⟨r₁, hr₁0, hr₁_le, hin, hout, hvol_bound⟩

/-- Unweighted L² control: `∫ (f - B)² ≤ 56 * M f` for every centered `f ∈ A`. -/
lemma centered_L2_sub_B_le {f : X → ℝ} (hf : A f) (hfc : centered f) :
    (∫ x : X, (f x - B x) ^ 2) ≤ 56 * M f := by
  obtain ⟨r₁, hr₁0, _, hin, hout, hvol⟩ := centered_crossing_radius hf hfc
  let I₁ : X → ℝ := fun x => if ‖x‖ < r₁ then 1 else 0
  have hI₁_sq_int : Integrable (fun x : X => (I₁ x) ^ 2) volume := by
    have : (fun x : X => (I₁ x) ^ 2) = (ball (0 : X) r₁).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : ‖x‖ < r₁
      · rw [indicator_of_mem (mem_ball_zero_iff.mpr hx)]; dsimp [I₁]; rw [ite_eq_left hx]; norm_num
      · rw [indicator_of_notMem (by simpa [mem_ball_zero_iff] using hx)]; dsimp [I₁]
        rw [ite_eq_right hx]; norm_num
    rw [this]
    exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hB_meas : Measurable Tf093.B := by
    rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
  have hB_sq_int : Integrable (fun x : X => (Tf093.B x) ^ 2) volume := by
    rw [← Tf093.ballTrial_three]
    exact (TfcTf000.AlphaZero.ballTrial_memLp 3 2).integrable_sq
  have hI₁_meas : Measurable I₁ :=
    Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_const measurable_const
  have hI₁_int : Integrable (fun x : X => (I₁ x - B x) ^ 2) volume := by
    refine ((hI₁_sq_int.const_mul 2).add (hB_sq_int.const_mul 2)).mono'
      ((hI₁_meas.sub hB_meas).pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (I₁ x - B x) ^ 2 ≤ 2 * (I₁ x) ^ 2 + 2 * (B x) ^ 2; nlinarith [sq_nonneg (I₁ x + B x)]
  have hsq_int := A_sq_integrable hf
  have hM_int := hf.2.2.2.2.2.2
  have hf_sub_I₁_int : Integrable (fun x : X => (f x - I₁ x) ^ 2) volume := by
    refine ((hsq_int.const_mul 2).add (hI₁_sq_int.const_mul 2)).mono'
      ((hf.1.sub hI₁_meas.aemeasurable).pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (f x - I₁ x) ^ 2 ≤ 2 * (f x) ^ 2 + 2 * (I₁ x) ^ 2; nlinarith [sq_nonneg (f x + I₁ x)]
  have hf_sub_B_int : Integrable (fun x : X => (f x - B x) ^ 2) volume := by
    refine ((hsq_int.const_mul 2).add (hB_sq_int.const_mul 2)).mono'
      ((hf.1.sub hB_meas.aemeasurable).pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (f x - B x) ^ 2 ≤ 2 * (f x) ^ 2 + 2 * (B x) ^ 2; nlinarith [sq_nonneg (f x + B x)]
  -- Step 1: ∫ (f - I₁)² ≤ 4 * M f
  have hsphere : ∀ᵐ (x : X) ∂volume, ‖x‖ ≠ r₁ := by
    have : {x : X | ¬‖x‖ ≠ r₁} = sphere (0 : X) r₁ := by ext x; simp
    rw [ae_iff, this, Measure.addHaar_sphere]
  have hstep1 : (∫ x : X, (f x - I₁ x) ^ 2) ≤ 4 * M f := by
    have hpt : ∀ᵐ x ∂volume, (f x - I₁ x) ^ 2 ≤ 4 * (f x * Real.log (f x)) ^ 2 := by
      filter_upwards [hf.2.1, hin, hout, hsphere] with x hfx0 hxin hxout hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hI : I₁ x = 1 := ite_eq_left hlt
        rw [hI]
        have h2 := abs_sub_one_le_two_mul_log (hxin hlt)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs, mul_pow, sq_abs] at hsq
        linarith
      · have hI : I₁ x = 0 := ite_eq_right (not_lt.mpr hgt.le)
        rw [hI, sub_zero]
        exact small_sq_le_four_sq_mul_log hfx0 (hxout hgt)
    calc
      (∫ x : X, (f x - I₁ x) ^ 2) ≤ ∫ x : X, 4 * (f x * Real.log (f x)) ^ 2 :=
        integral_mono_ae hf_sub_I₁_int (hM_int.const_mul 4) hpt
      _ = 4 * M f := integral_const_mul 4 _
  -- Step 2: ∫ (I₁ - B)² = |volume.real (ball 0 r₁) - 1| ≤ 24 * M f
  have hvol_R : volume.real (ball (0 : X) R) = 1 := by
    rw [volume_real_ball_eq R Tf093.R_pos.le, div_self Tf093.R_pos.ne', one_pow]
  have hstep2 : (∫ x : X, (I₁ x - B x) ^ 2) = |volume.real (ball (0 : X) r₁) - 1| := by
    rcases le_or_gt r₁ R with hle | hgt
    · have hpt : (fun x : X => (I₁ x - B x) ^ 2) =
          fun x => (ball (0 : X) R).indicator (fun _ => (1 : ℝ)) x -
            (ball (0 : X) r₁).indicator (fun _ => (1 : ℝ)) x := by
        funext x; dsimp [I₁]; unfold B Tf093.B
        by_cases h1 : ‖x‖ < r₁
        · have h2 : ‖x‖ < R := lt_of_lt_of_le h1 hle
          simp [h1, h2]
        · by_cases h2 : ‖x‖ < R <;> simp [h1, h2]
      rw [hpt, integral_sub
        ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)
        ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball),
        integral_indicator measurableSet_ball, integral_indicator measurableSet_ball,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hvol_R]
      have hmono : volume.real (ball (0 : X) r₁) ≤ 1 := by
        rw [← hvol_R]; exact measureReal_mono (ball_subset_ball hle) measure_ball_lt_top.ne
      rw [abs_of_nonpos (by linarith)]; ring
    · have hpt : (fun x : X => (I₁ x - B x) ^ 2) =
          fun x => (ball (0 : X) r₁).indicator (fun _ => (1 : ℝ)) x -
            (ball (0 : X) R).indicator (fun _ => (1 : ℝ)) x := by
        funext x; dsimp [I₁]; unfold B Tf093.B
        by_cases h2 : ‖x‖ < R
        · have h1 : ‖x‖ < r₁ := lt_trans h2 hgt
          simp [h1, h2]
        · by_cases h1 : ‖x‖ < r₁ <;> simp [h1, h2]
      rw [hpt, integral_sub
        ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)
        ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball),
        integral_indicator measurableSet_ball, integral_indicator measurableSet_ball,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hvol_R]
      have hmono : 1 ≤ volume.real (ball (0 : X) r₁) := by
        rw [← hvol_R]; exact measureReal_mono (ball_subset_ball hgt.le) measure_ball_lt_top.ne
      rw [abs_of_nonneg (by linarith)]
  -- Step 3: (f - B)² ≤ 2 (f - I₁)² + 2 (I₁ - B)² ⇒ ∫ (f - B)² ≤ 8 M f + 48 M f = 56 M f
  have hcomb : (∫ x : X, (f x - B x) ^ 2) ≤
      2 * (∫ x : X, (f x - I₁ x) ^ 2) + 2 * (∫ x : X, (I₁ x - B x) ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf_sub_I₁_int.const_mul 2) (hI₁_int.const_mul 2)]
    refine integral_mono hf_sub_B_int ((hf_sub_I₁_int.const_mul 2).add (hI₁_int.const_mul 2)) fun x => ?_
    nlinarith [sq_nonneg ((f x - I₁ x) - (I₁ x - B x))]
  calc
    (∫ x : X, (f x - B x) ^ 2) ≤ 2 * (∫ x : X, (f x - I₁ x) ^ 2) + 2 * (∫ x : X, (I₁ x - B x) ^ 2) :=
      hcomb
    _ ≤ 2 * (4 * M f) + 2 * (24 * M f) := by rw [hstep2]; linarith
    _ = 56 * M f := by ring

set_option maxHeartbeats 800000 in
/-- Weighted L²(μW) control: there is a universal constant `C_W > 0` such that
`∫ W * (f - B)² ≤ C_W * M f` for every centered `f ∈ A`. -/
lemma centered_weighted_L2_sub_B_le :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ f : X → ℝ, A f → centered f →
      (∫ x : X, W x * (f x - B x) ^ 2) ≤ C_W * M f := by
  obtain ⟨R₂, hR₂_def⟩ : ∃ R₂ : ℝ, R₂ = max (2 * R) 2 := ⟨_, rfl⟩
  have hR₂_pos : 0 < R₂ := hR₂_def ▸ lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hR₂_ge : 2 * R ≤ R₂ := hR₂_def ▸ le_max_left _ _
  have hR₂_ge2 : 2 ≤ R₂ := hR₂_def ▸ le_max_right _ _
  let C_tail : ℝ := 4 * (1 + |Real.log (2 * R)| + 1)
  let C_in : ℝ := 1 + Real.log (2 + R₂)
  let C_W : ℝ := 56 * C_in + C_tail
  have hC_in_pos : 0 < C_in := by
    have : 0 ≤ Real.log (2 + R₂) := Real.log_nonneg (by linarith)
    linarith
  have hC_tail_pos : 0 < C_tail := by
    have : 0 ≤ |Real.log (2 * R)| := abs_nonneg _
    linarith
  refine ⟨C_W, by positivity, ?_⟩
  intro f hf hfc
  obtain ⟨g, hg, hfg⟩ := hfc
  have hmW : Measurable W := measurable_const.add (measurable_const.add measurable_norm).log
  have hmB : Measurable Tf093.B := by
    rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
  have hW_int : Integrable (fun x : X => W x * (f x - B x) ^ 2) volume := by
    have h1 := hf.2.2.2.1
    have h2 : Integrable (fun x : X => W x * (Tf093.B x) ^ 2) volume := by
      have hBsq : Integrable (fun x : X => (Tf093.B x) ^ 2) volume := by
        rw [← Tf093.ballTrial_three]
        exact (TfcTf000.AlphaZero.ballTrial_memLp 3 2).integrable_sq
      refine (hBsq.const_mul (1 + Real.log (2 + R))).mono'
        (hmW.mul (hmB.pow_const 2)).aestronglyMeasurable (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [W_ge_one x]) (sq_nonneg _))]
      by_cases hx : ‖x‖ < R
      · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        unfold W Tf093.W
        have := Real.log_le_log (by linarith [norm_nonneg x]) (by linarith : 2 + ‖x‖ ≤ 2 + R)
        linarith
      · have hBx : Tf093.B x = 0 := by unfold Tf093.B; exact ite_eq_right hx
        rw [hBx, zero_pow (by decide), mul_zero, mul_zero]
    have hdomW : Integrable (fun x : X => 2 * (W x * (f x) ^ 2) + 2 * (W x * (B x) ^ 2)) volume :=
      (h1.const_mul 2).add (h2.const_mul 2)
    refine hdomW.mono'
      (hmW.aestronglyMeasurable.mul ((hf.1.sub hmB.aemeasurable).pow_const 2).aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [W_ge_one x]) (sq_nonneg _))]
    have hsq : (f x - B x) ^ 2 ≤ 2 * (f x) ^ 2 + 2 * (B x) ^ 2 := by change (f x - B x) ^ 2 ≤ 2 * (f x) ^ 2 + 2 * (B x) ^ 2; nlinarith [sq_nonneg (f x + B x)]
    have hWpos : 0 ≤ W x := by linarith [W_ge_one x]
    have hmul := mul_le_mul_of_nonneg_left hsq hWpos
    change W x * (f x - B x) ^ 2 ≤ 2 * (W x * (f x) ^ 2) + 2 * (W x * (B x) ^ 2)
    linarith
  have hpt : ∀ᵐ x ∂volume,
      W x * (f x - B x) ^ 2 ≤ C_in * (f x - B x) ^ 2 + C_tail * (f x * Real.log (f x)) ^ 2 := by
    filter_upwards [hf.2.1, hfg] with x hfx0 hfx_eq
    by_cases hball : ‖x‖ ≤ R₂
    · have hWx : W x ≤ C_in := by
        unfold W Tf093.W; dsimp [C_in]
        have := Real.log_le_log (by linarith [norm_nonneg x]) (by linarith : 2 + ‖x‖ ≤ 2 + R₂)
        linarith
      have h1 : W x * (f x - B x) ^ 2 ≤ C_in * (f x - B x) ^ 2 :=
        mul_le_mul_of_nonneg_right hWx (sq_nonneg _)
      have h2 : 0 ≤ C_tail * (f x * Real.log (f x)) ^ 2 := mul_nonneg hC_tail_pos.le (sq_nonneg _)
      linarith
    · push Not at hball
      have hnorm_gt_R : R < ‖x‖ := by linarith [Tf093.R_pos]
      have hnorm_pos : 0 < ‖x‖ := lt_trans Tf093.R_pos hnorm_gt_R
      have hBx : B x = 0 := by unfold B Tf093.B; exact ite_eq_right (not_lt.mpr hnorm_gt_R.le)
      rw [hBx, sub_zero]
      have hdec := radial_antitone_decay hf hg hfg hnorm_pos
      rw [← hfx_eq] at hdec
      have hratio_ge2 : (2 : ℝ) ≤ ‖x‖ / R := by
        rw [le_div_iff₀ Tf093.R_pos]; linarith
      have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (‖x‖ / R) := by
        have h1 : Real.log 2 ≤ Real.log (‖x‖ / R) := Real.log_le_log (by norm_num) hratio_ge2
        linarith [Real.log_two_gt_d9]
      have hfx_log_bound : (3 / 2 : ℝ) * Real.log (‖x‖ / R) ≤ |Real.log (f x)| ∨ f x = 0 := by
        rcases eq_or_lt_of_le hfx0 with h0 | hpos
        · exact Or.inr h0.symm
        · left
          have hlog_sq : Real.log ((f x) ^ 2) ≤ Real.log ((R / ‖x‖) ^ 3) :=
            Real.log_le_log (pow_pos hpos 2) hdec
          rw [Real.log_pow, Real.log_pow] at hlog_sq
          push_cast at hlog_sq
          have hinv : Real.log (R / ‖x‖) = -Real.log (‖x‖ / R) := by
            rw [← Real.log_inv, inv_div]
          rw [hinv] at hlog_sq
          have hneg : Real.log (f x) ≤ -(3 / 2 : ℝ) * Real.log (‖x‖ / R) := by linarith
          rw [abs_of_nonpos (by linarith)]
          linarith
      rcases hfx_log_bound with hlog_big | hf0
      · have hW_le : W x ≤ C_tail * (Real.log (‖x‖ / R)) ^ 2 := by
          have h2x : 2 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
          have hlog1 : Real.log (2 + ‖x‖) ≤ Real.log (2 * ‖x‖) :=
            Real.log_le_log (by linarith) h2x
          have h2x_eq : 2 * ‖x‖ = (2 * R) * (‖x‖ / R) := by field_simp [Tf093.R_pos.ne']
          rw [h2x_eq, Real.log_mul (by linarith [Tf093.R_pos]) (by positivity)] at hlog1
          have hsq_ge : (1 : ℝ) ≤ 4 * (Real.log (‖x‖ / R)) ^ 2 := by nlinarith
          have hlin_le : Real.log (‖x‖ / R) ≤ 4 * (Real.log (‖x‖ / R)) ^ 2 := by nlinarith
          have hW_lin : W x ≤ (1 + |Real.log (2 * R)|) * 1 + Real.log (‖x‖ / R) := by
            unfold W Tf093.W
            linarith [le_abs_self (Real.log (2 * R))]
          have h1pos : 0 ≤ 1 + |Real.log (2 * R)| := by positivity
          dsimp [C_tail]
          nlinarith
        have hlog_sq_le : (Real.log (‖x‖ / R)) ^ 2 ≤ (Real.log (f x)) ^ 2 := by
          have h1 : Real.log (‖x‖ / R) ≤ |Real.log (f x)| := by linarith
          have h2 := pow_le_pow_left₀ (by linarith) h1 2
          rwa [sq_abs] at h2
        have hW_mul : W x * (f x) ^ 2 ≤ C_tail * (f x * Real.log (f x)) ^ 2 := by
          calc
            W x * (f x) ^ 2 ≤ (C_tail * (Real.log (‖x‖ / R)) ^ 2) * (f x) ^ 2 :=
              mul_le_mul_of_nonneg_right hW_le (sq_nonneg _)
            _ = C_tail * ((f x) ^ 2 * (Real.log (‖x‖ / R)) ^ 2) := by ring
            _ ≤ C_tail * ((f x) ^ 2 * (Real.log (f x)) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlog_sq_le (sq_nonneg _)) hC_tail_pos.le
            _ = C_tail * (f x * Real.log (f x)) ^ 2 := by ring
        have hcin_nn : 0 ≤ C_in * (f x) ^ 2 := mul_nonneg hC_in_pos.le (sq_nonneg _)
        linarith
      · rw [hf0]; simp
  have hf_sub_B_int : Integrable (fun x : X => (f x - B x) ^ 2) volume := by
    have h1 := A_sq_integrable hf
    have h2 : Integrable (fun x : X => (Tf093.B x) ^ 2) volume := by
      rw [← Tf093.ballTrial_three]
      exact (TfcTf000.AlphaZero.ballTrial_memLp 3 2).integrable_sq
    refine ((h1.const_mul 2).add (h2.const_mul 2)).mono'
      ((hf.1.sub hmB.aemeasurable).pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (f x - B x) ^ 2 ≤ 2 * (f x) ^ 2 + 2 * (B x) ^ 2; nlinarith [sq_nonneg (f x + B x)]
  have hM_int := hf.2.2.2.2.2.2
  have hsum_rhs : Integrable (fun x : X => C_in * (f x - B x) ^ 2 + C_tail * (f x * Real.log (f x)) ^ 2) volume :=
    (hf_sub_B_int.const_mul C_in).add (hM_int.const_mul C_tail)
  calc
    (∫ x : X, W x * (f x - B x) ^ 2)
      ≤ ∫ x : X, (C_in * (f x - B x) ^ 2 + C_tail * (f x * Real.log (f x)) ^ 2) :=
        integral_mono_ae hW_int hsum_rhs hpt
    _ = C_in * (∫ x : X, (f x - B x) ^ 2) + C_tail * M f := by
        rw [integral_add (hf_sub_B_int.const_mul C_in) (hM_int.const_mul C_tail),
          integral_const_mul, integral_const_mul]
        rfl
    _ ≤ C_in * (56 * M f) + C_tail * M f := by
        have := mul_le_mul_of_nonneg_left (centered_L2_sub_B_le hf ⟨g, hg, hfg⟩) hC_in_pos.le
        linarith
    _ = C_W * M f := by dsimp [C_W]; ring

end Tf095
