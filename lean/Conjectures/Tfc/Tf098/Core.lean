import Mathlib
import Conjectures.Tfc.Tf098.Bumps

noncomputable section

namespace Tf098

open MeasureTheory Filter Topology Set Metric Real
open scoped ENNReal

/-! ### Part 5: Threshold radii for centered `f ∈ A` and second variation bound -/

lemma centered_level_radius {f : X → ℝ} (hf : A f) (hfc : centered f)
    {τ : ℝ} (hτ : (1 / 4 : ℝ) ≤ τ) :
    (∃ r_ge : ℝ, 0 ≤ r_ge ∧ r_ge ≤ 3 * R ∧
      (∀ᵐ x ∂volume, ‖x‖ < r_ge → τ ≤ f x) ∧
      (∀ᵐ x ∂volume, r_ge < ‖x‖ → f x < τ) ∧
      (volume {x : X | τ ≤ f x}).toReal = volume.real (ball (0 : X) r_ge)) ∧
    (∃ r_gt : ℝ, 0 ≤ r_gt ∧ r_gt ≤ 3 * R ∧
      (∀ᵐ x ∂volume, ‖x‖ < r_gt → τ < f x) ∧
      (∀ᵐ x ∂volume, r_gt < ‖x‖ → f x ≤ τ) ∧
      (volume {x : X | τ < f x}).toReal = volume.real (ball (0 : X) r_gt)) := by
  classical
  obtain ⟨g, hg, hfg⟩ := hfc
  have hRpos : 0 < R := Tf093.R_pos
  have hrad_bdd : ∀ r : ℝ, 0 ≤ r → τ ≤ g r → r ≤ 3 * R := by
    intro r _ hgr
    by_contra hgt
    push Not at hgt
    have hrpos : 0 < r := by linarith
    have hdec := Tf095.radial_antitone_decay hf hg hfg hrpos
    have h1 : (1 / 16 : ℝ) ≤ (g r) ^ 2 := by nlinarith
    have h2 : R / r < 1 / 3 := by
      rw [div_lt_div_iff₀ hrpos (by norm_num : (0 : ℝ) < 3)]; linarith
    have h3 : (R / r) ^ 3 < (1 / 3 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h2 (div_nonneg hRpos.le hrpos.le) (by decide)
    norm_num at h3
    linarith
  constructor
  · let E : Set ℝ := {r : ℝ | 0 ≤ r ∧ τ ≤ g r}
    have hbdd : BddAbove E := ⟨3 * R, fun r hr => hrad_bdd r hr.1 hr.2⟩
    let r0 : ℝ := if E.Nonempty then sSup E else 0
    have hr0_0 : 0 ≤ r0 := by
      dsimp [r0]; split_ifs with hne
      · obtain ⟨r', hr'⟩ := hne; exact le_trans hr'.1 (le_csSup hbdd hr')
      · exact le_rfl
    have hr0_le : r0 ≤ 3 * R := by
      dsimp [r0]; split_ifs with hne
      · exact csSup_le hne fun r hr => hrad_bdd r hr.1 hr.2
      · linarith
    have hin : ∀ᵐ x ∂volume, ‖x‖ < r0 → τ ≤ f x := by
      filter_upwards [hfg] with x hfx hx
      rw [hfx]
      have hne : E.Nonempty := by
        by_contra hem; have : r0 = 0 := by dsimp [r0]; exact ite_eq_right hem
        linarith [norm_nonneg x]
      have heq : r0 = sSup E := by dsimp [r0]; exact ite_eq_left hne
      rw [heq] at hx
      obtain ⟨r, hrE, hxr⟩ := exists_lt_of_lt_csSup hne hx
      exact le_trans hrE.2 (hg (norm_nonneg x) hrE.1 hxr.le)
    have hout : ∀ᵐ x ∂volume, r0 < ‖x‖ → f x < τ := by
      filter_upwards [hfg] with x hfx hx
      rw [hfx]
      by_contra hge; push Not at hge
      have hxE : ‖x‖ ∈ E := ⟨norm_nonneg x, hge⟩
      have heq : r0 = sSup E := by dsimp [r0]; exact ite_eq_left ⟨‖x‖, hxE⟩
      linarith [heq ▸ le_csSup hbdd hxE]
    have hsphere : ∀ᵐ x : X ∂volume, ‖x‖ ≠ r0 := by
      have : {x : X | ¬‖x‖ ≠ r0} = sphere (0 : X) r0 := by ext x; simp
      rw [ae_iff, this, Measure.addHaar_sphere]
    have hset : ({x : X | τ ≤ f x} : Set X) =ᵐ[volume] ball (0 : X) r0 := by
      filter_upwards [hin, hout, hsphere] with x h1 h2 hne
      change (τ ≤ f x) ↔ (x ∈ ball (0 : X) r0)
      rw [mem_ball_zero_iff]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨fun _ => hlt, fun _ => h1 hlt⟩
      · exact ⟨fun h => absurd h (not_le.mpr (h2 hgt)), fun h => absurd h (not_lt.mpr hgt.le)⟩
    refine ⟨r0, hr0_0, hr0_le, hin, hout, ?_⟩
    unfold Measure.real; rw [measure_congr hset]
  · let E : Set ℝ := {r : ℝ | 0 ≤ r ∧ τ < g r}
    have hbdd : BddAbove E := ⟨3 * R, fun r hr => hrad_bdd r hr.1 hr.2.le⟩
    let r0 : ℝ := if E.Nonempty then sSup E else 0
    have hr0_0 : 0 ≤ r0 := by
      dsimp [r0]; split_ifs with hne
      · obtain ⟨r', hr'⟩ := hne; exact le_trans hr'.1 (le_csSup hbdd hr')
      · exact le_rfl
    have hr0_le : r0 ≤ 3 * R := by
      dsimp [r0]; split_ifs with hne
      · exact csSup_le hne fun r hr => hrad_bdd r hr.1 hr.2.le
      · linarith
    have hin : ∀ᵐ x ∂volume, ‖x‖ < r0 → τ < f x := by
      filter_upwards [hfg] with x hfx hx
      rw [hfx]
      have hne : E.Nonempty := by
        by_contra hem; have : r0 = 0 := by dsimp [r0]; exact ite_eq_right hem
        linarith [norm_nonneg x]
      have heq : r0 = sSup E := by dsimp [r0]; exact ite_eq_left hne
      rw [heq] at hx
      obtain ⟨r, hrE, hxr⟩ := exists_lt_of_lt_csSup hne hx
      exact lt_of_lt_of_le hrE.2 (hg (norm_nonneg x) hrE.1 hxr.le)
    have hout : ∀ᵐ x ∂volume, r0 < ‖x‖ → f x ≤ τ := by
      filter_upwards [hfg] with x hfx hx
      rw [hfx]
      by_contra hgt; push Not at hgt
      have hxE : ‖x‖ ∈ E := ⟨norm_nonneg x, hgt⟩
      have heq : r0 = sSup E := by dsimp [r0]; exact ite_eq_left ⟨‖x‖, hxE⟩
      linarith [heq ▸ le_csSup hbdd hxE]
    have hsphere : ∀ᵐ x : X ∂volume, ‖x‖ ≠ r0 := by
      have : {x : X | ¬‖x‖ ≠ r0} = sphere (0 : X) r0 := by ext x; simp
      rw [ae_iff, this, Measure.addHaar_sphere]
    have hset : ({x : X | τ < f x} : Set X) =ᵐ[volume] ball (0 : X) r0 := by
      filter_upwards [hin, hout, hsphere] with x h1 h2 hne
      change (τ < f x) ↔ (x ∈ ball (0 : X) r0)
      rw [mem_ball_zero_iff]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨fun _ => hlt, fun _ => h1 hlt⟩
      · exact ⟨fun h => absurd h (not_lt.mpr (h2 hgt)), fun h => absurd h (not_lt.mpr hgt.le)⟩
    refine ⟨r0, hr0_0, hr0_le, hin, hout, ?_⟩
    unfold Measure.real; rw [measure_congr hset]

lemma radius_ball_eq (r : ℝ) (hr : 0 ≤ r) :
    (volume.real (ball (0 : X) r) / volume.real (ball (0 : X) 1)) ^ ((1 : ℝ) / 3) = r := by
  have hvol1 : 0 < volume.real (ball (0 : X) 1) := by
    unfold Measure.real
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have h1 := Tf095.volume_real_ball_eq r hr
  have h2 := Tf095.volume_real_ball_eq 1 zero_le_one
  have hdiv : volume.real (ball (0 : X) r) / volume.real (ball (0 : X) 1) = r ^ 3 := by
    rw [h1, h2]
    have hR : R ≠ 0 := Tf093.R_pos.ne'
    field_simp [hR]
  rw [hdiv, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  norm_num

set_option maxHeartbeats 1200000 in
lemma second_variation_width_bound {s C_Jf C_J r_b r_a : ℝ} {f : X → ℝ}
    (hs : 0 < s) (hfG : G s f) (hJf : J f ≤ C_Jf)
    (hrb : R / 2 ≤ r_b) (hrba : r_b < r_a) (hra : r_a ≤ 2 * R)
    (hw_small : r_a - r_b < min (1 / 2) (R / 16))
    (hin_a : ∀ᵐ x ∂volume, ‖x‖ < r_a → aVal ≤ f x)
    (hout_b : ∀ᵐ x ∂volume, r_b < ‖x‖ → f x ≤ bVal)
    (hnegJ : ∀ coeff : Fin 3 → ℝ,
      (coeff 0) ^ 2 + (coeff 1) ^ 2 + (coeff 2) ^ 2 = 1 →
      -J (tentComb r_b (r_a - r_b) coeff) ≤
        area (tentComb r_b (r_a - r_b) coeff) * (Real.log (1 / (r_a - r_b)) + C_J)) :
    s / 8 ≤ Real.log (1 / (r_a - r_b)) + C_J + C_Jf + 3 := by
  set w : ℝ := r_a - r_b
  have hw_pos : 0 < w := sub_pos.mpr hrba
  have hfA : A f := hfG.1
  have hEf : TF086transfer.Espace f := ((TF086transfer.adm_iff f).mpr hfA).1
  let v₁ : Fin 3 → ℝ := fun i => ∫ x : X, f x * tentBump r_b w i x
  let v₂ : Fin 3 → ℝ := fun i => ∫ x : X, (2 * f x * Real.log (f x) + f x) * tentBump r_b w i x
  obtain ⟨coeff, hunit, horth1, horth2⟩ := exists_unit_orth_two v₁ v₂
  let h : X → ℝ := tentComb r_b w coeff
  have hEh : TF086transfer.Espace h := tentComb_espace (by linarith [Tf093.R_pos]) hw_pos hunit
  have harea_pos : 0 < area h := lt_of_lt_of_le (by positivity [Tf093.R_pos])
    (tentComb_area_ge hrb hw_pos hunit)
  let S : Set X := {x : X | r_b < ‖x‖ ∧ ‖x‖ < r_a}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hS_fin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun y hy => mem_ball_zero_iff.mpr hy.2)
  have hsupp : ∀ x : X, x ∉ S → h x = 0 := fun x hx => by
    apply tentComb_eq_zero_of_not_shell hw_pos coeff
    simpa [S, w, add_sub_cancel] using hx
  have hbi_mem : ∀ i : Fin 3, MemLp (tentBump r_b w i) 2 volume := by
    intro i
    have hcont : Continuous (tentBump r_b w i) := by
      unfold tentBump; fun_prop
    have hcs : HasCompactSupport (tentBump r_b w i) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) r_a) ?_
      intro x hx
      rw [mem_closedBall_zero_iff]
      by_contra hgt; push Not at hgt
      apply hx
      apply tentBump_eq_zero_of_not_mem hw_pos i
      intro hm
      have hi3 : ((i : ℕ) : ℝ) + 1 ≤ 3 := by
        have : (i : ℕ) < 3 := i.isLt
        exact_mod_cast this
      nlinarith [hm.2]
    exact hcont.memLp_of_hasCompactSupport hcs
  have hfl_mem : MemLp (fun x : X => f x * Real.log (f x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hfA.1.mul hfA.1.log).aestronglyMeasurable).mpr hfA.2.2.2.2.2.2
  have hent'_mem : MemLp (fun x : X => 2 * f x * Real.log (f x) + f x) 2 volume := by
    have h1 : MemLp (fun x : X => 2 * f x * Real.log (f x)) 2 volume :=
      (hfl_mem.const_mul 2).ae_eq (.of_forall fun x => by ring)
    exact h1.add hEf.1
  have hfh_zero : (∫ x : X, f x * h x) = 0 := by
    have hi : ∀ i : Fin 3, Integrable (fun x : X => coeff i * (f x * tentBump r_b w i x)) volume :=
      fun i => (hEf.1.integrable_mul (hbi_mem i)).const_mul (coeff i)
    have hi01 : Integrable (fun x : X => coeff 0 * (f x * tentBump r_b w 0 x) +
        coeff 1 * (f x * tentBump r_b w 1 x)) volume := (hi 0).add (hi 1)
    have heq : (fun x : X => f x * h x) = fun x : X =>
        coeff 0 * (f x * tentBump r_b w 0 x) +
        coeff 1 * (f x * tentBump r_b w 1 x) +
        coeff 2 * (f x * tentBump r_b w 2 x) := by funext x; dsimp [h, tentComb]; ring
    rw [heq, integral_add hi01 (hi 2), integral_add (hi 0) (hi 1),
      integral_const_mul, integral_const_mul, integral_const_mul]
    exact horth1
  have hent'_zero : (∫ x : X, (2 * f x * Real.log (f x) + f x) * h x) = 0 := by
    have hi : ∀ i : Fin 3, Integrable (fun x : X =>
        coeff i * ((2 * f x * Real.log (f x) + f x) * tentBump r_b w i x)) volume :=
      fun i => (hent'_mem.integrable_mul (hbi_mem i)).const_mul (coeff i)
    have hi01 : Integrable (fun x : X =>
        coeff 0 * ((2 * f x * Real.log (f x) + f x) * tentBump r_b w 0 x) +
        coeff 1 * ((2 * f x * Real.log (f x) + f x) * tentBump r_b w 1 x)) volume := (hi 0).add (hi 1)
    have heq : (fun x : X => (2 * f x * Real.log (f x) + f x) * h x) = fun x : X =>
        coeff 0 * ((2 * f x * Real.log (f x) + f x) * tentBump r_b w 0 x) +
        coeff 1 * ((2 * f x * Real.log (f x) + f x) * tentBump r_b w 1 x) +
        coeff 2 * ((2 * f x * Real.log (f x) + f x) * tentBump r_b w 2 x) := by
      funext x; dsimp [h, tentComb]; ring
    rw [heq, integral_add hi01 (hi 2), integral_add (hi 0) (hi 1),
      integral_const_mul, integral_const_mul, integral_const_mul]
    exact horth2
  obtain ⟨j_lin, hvarJ⟩ := TF086transfer.variation_J hEf hEh κ
  have hstep_ineq : ∀ r : ℝ, 0 < r → r < aVal / 2 →
      let Ar := 1 + r ^ 2 * area h
      (2 * J h - 2 * area h * J f) / Ar - (2 / 3) * area h - (16 / 3) * area h / Ar +
        (s / (2 * Ar)) * ((1 / 2) - 50 * r) * area h ≤ 0 := by
    intro r hr0 hr_lt
    dsimp only
    set Ar : ℝ := 1 + r ^ 2 * area h
    have hAr_pos : 0 < Ar := by positivity
    have hstep_props : ∀ sg : ℝ, |sg| = r →
        let fs := TF086transfer.step f h sg
        (∀ᵐ x ∂volume, 0 ≤ fs x) ∧
        Integrable (fun x : X => TF082.mom (fs x)) volume ∧
        TF082.A fs = Ar ∧
        |TF082.Ent fs| ≤ 4 * r ^ 2 * area h := by
      intro sg hsg
      dsimp only
      have hnn : ∀ᵐ x ∂volume, 0 ≤ TF086transfer.step f h sg x := by
        filter_upwards [hfA.2.1, hin_a] with x hfx0 hxa
        unfold TF086transfer.step
        by_cases hxS : x ∈ S
        · have hfa : aVal ≤ f x := hxa hxS.2
          have hbh : |sg * h x| ≤ aVal / 2 := by
            rw [abs_mul, hsg]
            exact le_trans (mul_le_of_le_one_right hr0.le (tentComb_abs_le_one hw_pos hunit x)) hr_lt.le
          linarith [(abs_le.mp hbh).1]
        · rw [hsupp x hxS, mul_zero, add_zero]; exact hfx0
      have hmom_int : Integrable (fun x : X => TF082.mom (TF086transfer.step f h sg x)) volume := by
        have hdom : Integrable (fun x : X => TF082.mom (f x) +
            S.indicator (fun _ => (4 : ℝ)) x) volume :=
          hfA.2.2.2.2.2.2.add ((integrableOn_const hS_fin).integrable_indicator hS_meas)
        have hfs_meas : AEMeasurable (TF086transfer.step f h sg) volume :=
          hfA.1.add (hEh.1.aemeasurable.const_mul sg)
        refine hdom.mono' ((hfs_meas.mul hfs_meas.log).pow_const 2).aestronglyMeasurable ?_
        filter_upwards [hin_a, hout_b] with x hxa hxb
        unfold TF082.mom TF086transfer.step
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        by_cases hxS : x ∈ S
        · rw [Set.indicator_of_mem hxS]
          have hfa : aVal ≤ f x := hxa hxS.2
          have hfb : f x ≤ bVal := hxb hxS.1
          have hbh : |sg * h x| ≤ aVal / 2 := by
            rw [abs_mul, hsg]
            exact le_trans (mul_le_of_le_one_right hr0.le (tentComb_abs_le_one hw_pos hunit x)) hr_lt.le
          have hs_lo : (1 / 5 : ℝ) < f x + sg * h x := by
            linarith [(abs_le.mp hbh).1, aVal_gt_two_fifths]
          have hs_hi : f x + sg * h x < 1 := by
            linarith [(abs_le.mp hbh).2, bVal_add_half_aVal_lt_one]
          have hlog_lo : -2 < Real.log (f x + sg * h x) := log_ge_neg_two_of_gt_fifth hs_lo
          have hlog_hi : Real.log (f x + sg * h x) ≤ 0 := Real.log_nonpos (by linarith) hs_hi.le
          have hprod_abs : |(f x + sg * h x) * Real.log (f x + sg * h x)| ≤ 2 := by
            rw [abs_mul, abs_of_pos (by linarith : 0 < f x + sg * h x),
              abs_of_nonpos hlog_hi]
            nlinarith
          have hsq4 : ((f x + sg * h x) * Real.log (f x + sg * h x)) ^ 2 ≤ 4 := by
            rw [← sq_abs]; nlinarith [abs_nonneg ((f x + sg * h x) * Real.log (f x + sg * h x))]
          linarith [sq_nonneg (f x * Real.log (f x))]
        · rw [hsupp x hxS, mul_zero, add_zero, Set.indicator_of_notMem hxS, add_zero]
      have hA_eq : TF082.A (TF086transfer.step f h sg) = Ar := by
        rw [TF086transfer.expand_area hEf hEh sg, hfh_zero]
        have hAf1 : TF082.A f = 1 := hfA.2.2.2.2.1
        have hAh : TF082.A h = area h := rfl
        have hsq : sg ^ 2 = r ^ 2 := by rw [← sq_abs, hsg]
        rw [hAf1, hAh, hsq]; dsimp [Ar]; ring
      have hEnt_le : |TF082.Ent (TF086transfer.step f h sg)| ≤ 4 * r ^ 2 * area h := by
        have hEnt_int_s : Integrable (fun x : X => TF082.ent (TF086transfer.step f h sg x)) volume := by
          have hfs_mem := (TF086transfer.step_space hEf hEh sg).1
          have hfls : MemLp (fun x => TF086transfer.step f h sg x * Real.log (TF086transfer.step f h sg x))
              2 volume :=
            (memLp_two_iff_integrable_sq
              (hfs_mem.aemeasurable.mul hfs_mem.aemeasurable.log).aestronglyMeasurable).mpr hmom_int
          exact (hfs_mem.integrable_mul hfls).congr (.of_forall fun x => by
            unfold TF082.ent; simp only [Pi.mul_apply]; ring)
        have hEnt_f0 : TF082.Ent f = 0 := hfA.2.2.2.2.2.1
        have hsub_eq : TF082.Ent (TF086transfer.step f h sg) =
            ∫ x : X, (TF082.ent (TF086transfer.step f h sg x) - TF082.ent (f x) -
              sg * ((2 * f x * Real.log (f x) + f x) * h x)) := by
          have hint1 : Integrable (fun x : X => TF082.ent (f x)) volume :=
            Tf095.A_ent_integrable hfA
          have hint12 : Integrable (fun x : X => TF082.ent (TF086transfer.step f h sg x) -
              TF082.ent (f x)) volume := hEnt_int_s.sub hint1
          have hint2 : Integrable (fun x : X => sg * ((2 * f x * Real.log (f x) + f x) * h x)) volume :=
            (hent'_mem.integrable_mul hEh.1).const_mul sg
          rw [integral_sub hint12 hint2, integral_sub hEnt_int_s hint1,
            integral_const_mul, hent'_zero, mul_zero, sub_zero]
          change TF082.Ent (TF086transfer.step f h sg) = TF082.Ent (TF086transfer.step f h sg) - TF082.Ent f
          rw [hEnt_f0, sub_zero]
        rw [hsub_eq]
        have hpt_e : ∀ᵐ x ∂volume,
            |TF082.ent (TF086transfer.step f h sg x) - TF082.ent (f x) -
              sg * ((2 * f x * Real.log (f x) + f x) * h x)| ≤ 4 * r ^ 2 * (h x) ^ 2 := by
          filter_upwards [hin_a, hout_b] with x hxa hxb
          unfold TF082.ent TF086transfer.step
          by_cases hxS : x ∈ S
          · have hbh : |sg * h x| ≤ aVal / 2 := by
              rw [abs_mul, hsg]
              exact le_trans (mul_le_of_le_one_right hr0.le (tentComb_abs_le_one hw_pos hunit x)) hr_lt.le
            have htay := ent_taylor (hxa hxS.2) (hxb hxS.1) hbh
            have h1 : sg * ((2 * f x * Real.log (f x) + f x) * h x) =
                (2 * f x * Real.log (f x) + f x) * (sg * h x) := by ring
            have h2 : 4 * (sg * h x) ^ 2 = 4 * r ^ 2 * (h x) ^ 2 := by
              have hsq_sg : sg ^ 2 = r ^ 2 := by rw [← sq_abs sg, hsg]
              rw [mul_pow, hsq_sg]; ring
            rw [h1, ← h2]
            exact htay
          · rw [hsupp x hxS]; simp
        have hint_diff : Integrable (fun x : X =>
            TF082.ent (TF086transfer.step f h sg x) - TF082.ent (f x) -
              sg * ((2 * f x * Real.log (f x) + f x) * h x)) volume :=
          (hEnt_int_s.sub (Tf095.A_ent_integrable hfA)).sub ((hent'_mem.integrable_mul hEh.1).const_mul sg)
        calc
          |∫ x : X, (TF082.ent (TF086transfer.step f h sg x) - TF082.ent (f x) -
              sg * ((2 * f x * Real.log (f x) + f x) * h x))|
            ≤ ∫ x : X, |TF082.ent (TF086transfer.step f h sg x) - TF082.ent (f x) -
              sg * ((2 * f x * Real.log (f x) + f x) * h x)| := abs_integral_le_integral_abs
          _ ≤ ∫ x : X, 4 * r ^ 2 * (h x) ^ 2 :=
              integral_mono_ae hint_diff.abs (hEh.1.integrable_sq.const_mul _) hpt_e
          _ = 4 * r ^ 2 * area h := integral_const_mul _ _
      exact ⟨hnn, hmom_int, hA_eq, hEnt_le⟩
    obtain ⟨hnn_p, hmom_p, hA_p, hEnt_p⟩ := hstep_props r (abs_of_pos hr0)
    obtain ⟨hnn_m, hmom_m, hA_m, hEnt_m⟩ := hstep_props (-r) (by rw [abs_neg, abs_of_pos hr0])
    obtain ⟨gp, hgp_v, hgp_F⟩ := TF082.normalize_value κ s (TF086transfer.step_space hEf hEh r)
      hnn_p hmom_p (hA_p.symm ▸ hAr_pos)
    obtain ⟨gm, hgm_v, hgm_F⟩ := TF082.normalize_value κ s (TF086transfer.step_space hEf hEh (-r))
      hnn_m hmom_m (hA_m.symm ▸ hAr_pos)
    have hmax_p : TF082.J κ gp - s * TF082.M gp / 2 ≤ TF082.J κ f - s * TF082.M f / 2 :=
      hfG.2.2 gp hgp_v
    have hmax_m : TF082.J κ gm - s * TF082.M gm / 2 ≤ TF082.J κ f - s * TF082.M f / 2 :=
      hfG.2.2 gm hgm_v
    rw [hgp_F, hA_p] at hmax_p
    rw [hgm_F, hA_m] at hmax_m
    -- M(f + r h) + M(f - r h) - 2 M(f) ≤ (-1/2 * r^2 + 50 * r^3) * area h
    have hM_diff : TF082.M (TF086transfer.step f h r) + TF082.M (TF086transfer.step f h (-r)) -
        2 * TF082.M f ≤ (-(1 / 2) * r ^ 2 + 50 * r ^ 3) * area h := by
      have hmom_pm : Integrable (fun x : X => TF082.mom (TF086transfer.step f h r x) +
          TF082.mom (TF086transfer.step f h (-r) x)) volume := hmom_p.add hmom_m
      have hmom_f2 : Integrable (fun x : X => 2 * TF082.mom (f x)) volume :=
        hfA.2.2.2.2.2.2.const_mul 2
      have hLHS : TF082.M (TF086transfer.step f h r) + TF082.M (TF086transfer.step f h (-r)) -
          2 * TF082.M f = ∫ x : X, (TF082.mom (TF086transfer.step f h r x) +
            TF082.mom (TF086transfer.step f h (-r) x) - 2 * TF082.mom (f x)) := by
        unfold TF082.M
        rw [integral_sub hmom_pm hmom_f2, integral_add hmom_p hmom_m, integral_const_mul]; rfl
      rw [hLHS]
      have hpt_m : ∀ᵐ x ∂volume,
          TF082.mom (TF086transfer.step f h r x) + TF082.mom (TF086transfer.step f h (-r) x) -
            2 * TF082.mom (f x) ≤ (-(1 / 2) * r ^ 2 + 50 * r ^ 3) * (h x) ^ 2 := by
        filter_upwards [hin_a, hout_b] with x hxa hxb
        unfold TF082.mom TF086transfer.step
        by_cases hxS : x ∈ S
        · have hab_h : |h x| ≤ 1 := tentComb_abs_le_one hw_pos hunit x
          have hbh : |r * h x| ≤ aVal / 2 := by
            rw [abs_mul, abs_of_pos hr0]
            exact le_trans (mul_le_of_le_one_right hr0.le hab_h) hr_lt.le
          have hm := mom_second_diff (hxa hxS.2) (hxb hxS.1) hbh
          have hneg : f x + (-r) * h x = f x - r * h x := by ring
          rw [hneg]
          have hcube : |r * h x| ^ 3 ≤ r ^ 3 * (h x) ^ 2 := by
            rw [abs_mul, abs_of_pos hr0, mul_pow]
            have h3 : |h x| ^ 3 = (h x) ^ 2 * |h x| := by rw [pow_succ, sq_abs]
            rw [h3]
            have h1 := mul_le_mul_of_nonneg_left hab_h (sq_nonneg (h x))
            have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0.le 3)
            linarith
          have hsq : (r * h x) ^ 2 = r ^ 2 * (h x) ^ 2 := mul_pow r (h x) 2
          linarith
        · rw [hsupp x hxS]; simp; ring_nf; exact le_rfl
      calc
        _ ≤ ∫ x : X, (-(1 / 2) * r ^ 2 + 50 * r ^ 3) * (h x) ^ 2 :=
          integral_mono_ae ((hmom_p.add hmom_m).sub (hfA.2.2.2.2.2.2.const_mul 2))
            (hEh.1.integrable_sq.const_mul _) hpt_m
        _ = (-(1 / 2) * r ^ 2 + 50 * r ^ 3) * area h := integral_const_mul _ _
    have hsum_max : (TF082.J κ (TF086transfer.step f h r) + TF082.J κ (TF086transfer.step f h (-r))) / Ar -
        2 * TF082.J κ f - (2 / 3) * Real.log Ar +
        (2 / (3 * Ar)) * (TF082.Ent (TF086transfer.step f h r) + TF082.Ent (TF086transfer.step f h (-r))) -
        (s / 2) * ((TF082.M (TF086transfer.step f h r) + TF082.M (TF086transfer.step f h (-r))) / Ar -
          2 * TF082.M f - (TF082.Ent (TF086transfer.step f h r) / Ar) ^ 2 -
          (TF082.Ent (TF086transfer.step f h (-r)) / Ar) ^ 2) ≤ 0 := by
      have hadd := add_le_add hmax_p hmax_m
      linarith [show (TF082.J κ (TF086transfer.step f h r) / Ar -
          (Real.log Ar - 2 * TF082.Ent (TF086transfer.step f h r) / Ar) / 3 -
          s / 2 * (TF082.M (TF086transfer.step f h r) / Ar - (TF082.Ent (TF086transfer.step f h r) / Ar) ^ 2)) +
        (TF082.J κ (TF086transfer.step f h (-r)) / Ar -
          (Real.log Ar - 2 * TF082.Ent (TF086transfer.step f h (-r)) / Ar) / 3 -
          s / 2 * (TF082.M (TF086transfer.step f h (-r)) / Ar - (TF082.Ent (TF086transfer.step f h (-r)) / Ar) ^ 2)) -
        ((TF082.J κ f - s * TF082.M f / 2) + (TF082.J κ f - s * TF082.M f / 2)) =
        (TF082.J κ (TF086transfer.step f h r) + TF082.J κ (TF086transfer.step f h (-r))) / Ar -
        2 * TF082.J κ f - (2 / 3) * Real.log Ar +
        (2 / (3 * Ar)) * (TF082.Ent (TF086transfer.step f h r) + TF082.Ent (TF086transfer.step f h (-r))) -
        (s / 2) * ((TF082.M (TF086transfer.step f h r) + TF082.M (TF086transfer.step f h (-r))) / Ar -
          2 * TF082.M f - (TF082.Ent (TF086transfer.step f h r) / Ar) ^ 2 -
          (TF082.Ent (TF086transfer.step f h (-r)) / Ar) ^ 2) by field_simp [hAr_pos.ne']; ring]
    have hJ_sum : (TF082.J κ (TF086transfer.step f h r) + TF082.J κ (TF086transfer.step f h (-r))) / Ar -
        2 * TF082.J κ f = r ^ 2 * ((2 * J h - 2 * area h * J f) / Ar) := by
      rw [hvarJ r, hvarJ (-r)]
      change (J f + r * j_lin + r ^ 2 * J h + (J f + (-r) * j_lin + (-r) ^ 2 * J h)) / Ar - 2 * J f = _
      have hAr_eq : Ar = 1 + r ^ 2 * area h := rfl
      field_simp [hAr_pos.ne']
      rw [hAr_eq]; ring
    have hlog_le : Real.log Ar ≤ r ^ 2 * area h := by
      have := Real.log_le_sub_one_of_pos hAr_pos
      dsimp [Ar] at this ⊢; linarith
    have hEnt_sum : -(8 * r ^ 2 * area h) ≤
        TF082.Ent (TF086transfer.step f h r) + TF082.Ent (TF086transfer.step f h (-r)) := by
      linarith [(abs_le.mp hEnt_p).1, (abs_le.mp hEnt_m).1]
    have hM_nn : 0 ≤ TF082.M f := integral_nonneg fun _ => sq_nonneg _
    have hM_term : (TF082.M (TF086transfer.step f h r) + TF082.M (TF086transfer.step f h (-r))) / Ar -
        2 * TF082.M f ≤ (-(1 / 2) * r ^ 2 + 50 * r ^ 3) * area h / Ar := by
      have h1 : (TF082.M (TF086transfer.step f h r) + TF082.M (TF086transfer.step f h (-r))) -
          2 * TF082.M f * Ar ≤ (-(1 / 2) * r ^ 2 + 50 * r ^ 3) * area h := by
        have hAr_eq : Ar = 1 + r ^ 2 * area h := rfl
        have hdrop : 0 ≤ 2 * TF082.M f * (r ^ 2 * area h) := by positivity
        linarith [hM_diff, show 2 * TF082.M f * Ar = 2 * TF082.M f + 2 * TF082.M f * (r ^ 2 * area h) by
          rw [hAr_eq]; ring]
      have h2 := div_le_div_of_nonneg_right h1 hAr_pos.le
      have h3 : ((TF082.M (TF086transfer.step f h r) + TF082.M (TF086transfer.step f h (-r))) -
          2 * TF082.M f * Ar) / Ar =
          (TF082.M (TF086transfer.step f h r) + TF082.M (TF086transfer.step f h (-r))) / Ar -
          2 * TF082.M f := by field_simp [hAr_pos.ne']
      linarith
    have hEnt_sq_nn : 0 ≤ (TF082.Ent (TF086transfer.step f h r) / Ar) ^ 2 +
        (TF082.Ent (TF086transfer.step f h (-r)) / Ar) ^ 2 := by positivity
    have hM_final : r ^ 2 * ((s / (2 * Ar)) * ((1 / 2) - 50 * r) * area h) ≤
        -(s / 2) * ((TF082.M (TF086transfer.step f h r) + TF082.M (TF086transfer.step f h (-r))) / Ar -
          2 * TF082.M f - (TF082.Ent (TF086transfer.step f h r) / Ar) ^ 2 -
          (TF082.Ent (TF086transfer.step f h (-r)) / Ar) ^ 2) := by
      have h1 : (TF082.M (TF086transfer.step f h r) + TF082.M (TF086transfer.step f h (-r))) / Ar -
          2 * TF082.M f - (TF082.Ent (TF086transfer.step f h r) / Ar) ^ 2 -
          (TF082.Ent (TF086transfer.step f h (-r)) / Ar) ^ 2 ≤
          (-(1 / 2) * r ^ 2 + 50 * r ^ 3) * area h / Ar := by linarith
      have h2 := mul_le_mul_of_nonpos_left h1 (by linarith : -(s / 2) ≤ 0)
      have h3 : -(s / 2) * ((-(1 / 2) * r ^ 2 + 50 * r ^ 3) * area h / Ar) =
          r ^ 2 * ((s / (2 * Ar)) * ((1 / 2) - 50 * r) * area h) := by
        field_simp [hAr_pos.ne']; ring
      linarith
    have hEnt_final : -(r ^ 2 * ((16 / 3) * area h / Ar)) ≤
        (2 / (3 * Ar)) * (TF082.Ent (TF086transfer.step f h r) + TF082.Ent (TF086transfer.step f h (-r))) := by
      have h1 := mul_le_mul_of_nonneg_left hEnt_sum (by positivity : 0 ≤ 2 / (3 * Ar))
      have h2 : (2 / (3 * Ar)) * -(8 * r ^ 2 * area h) = -(r ^ 2 * ((16 / 3) * area h / Ar)) := by
        field_simp [hAr_pos.ne']; ring
      linarith
    have hcomb : r ^ 2 * ((2 * J h - 2 * area h * J f) / Ar - (2 / 3) * area h -
        (16 / 3) * area h / Ar + (s / (2 * Ar)) * ((1 / 2) - 50 * r) * area h) ≤ 0 := by
      rw [hJ_sum] at hsum_max
      have hlog_neg : -(r ^ 2 * ((2 / 3) * area h)) ≤ -(2 / 3) * Real.log Ar := by linarith
      nlinarith
    have hr2 : 0 < r ^ 2 := pow_pos hr0 2
    exact nonpos_of_mul_nonpos_right hcomb hr2
  -- Take r_n = (aVal / 4) / (n + 1) → 0+
  let rn : ℕ → ℝ := fun n => (aVal / 4) / ((n : ℝ) + 1)
  have hrn_tend : Tendsto rn atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rn, div_eq_mul_inv] using h1.const_mul (aVal / 4)
  have hAr_tend : Tendsto (fun n : ℕ => 1 + (rn n) ^ 2 * area h) atTop (nhds 1) := by
    have hsq : Tendsto (fun n : ℕ => (rn n) ^ 2) atTop (nhds 0) := by
      simpa [Function.comp_def] using ((continuous_pow 2).tendsto 0).comp hrn_tend
    simpa using tendsto_const_nhds.add (hsq.mul_const (area h))
  have hExpr_tend : Tendsto (fun n : ℕ =>
      let Ar := 1 + (rn n) ^ 2 * area h
      (2 * J h - 2 * area h * J f) / Ar - (2 / 3) * area h - (16 / 3) * area h / Ar +
        (s / (2 * Ar)) * ((1 / 2) - 50 * rn n) * area h) atTop
      (nhds ((2 * J h - 2 * area h * J f) - 6 * area h + (s / 4) * area h)) := by
    have ht1 : Tendsto (fun n => (2 * J h - 2 * area h * J f) / (1 + (rn n) ^ 2 * area h))
        atTop (nhds ((2 * J h - 2 * area h * J f) / 1)) :=
      tendsto_const_nhds.div hAr_tend one_ne_zero
    have ht2 : Tendsto (fun n => (16 / 3) * area h / (1 + (rn n) ^ 2 * area h))
        atTop (nhds ((16 / 3) * area h / 1)) :=
      tendsto_const_nhds.div hAr_tend one_ne_zero
    have ht3 : Tendsto (fun n => s / (2 * (1 + (rn n) ^ 2 * area h)))
        atTop (nhds (s / (2 * 1))) :=
      tendsto_const_nhds.div (hAr_tend.const_mul 2) (by norm_num)
    have ht4 : Tendsto (fun n => (1 / 2 : ℝ) - 50 * rn n) atTop (nhds (1 / 2 - 50 * 0)) :=
      tendsto_const_nhds.sub (hrn_tend.const_mul 50)
    have htot := ((ht1.sub (tendsto_const_nhds (x := (2 / 3 : ℝ) * area h))).sub ht2).add ((ht3.mul ht4).mul_const (area h))
    convert htot using 2
    ring
  have hlim_le : (2 * J h - 2 * area h * J f) - 6 * area h + (s / 4) * area h ≤ 0 := by
    refine le_of_tendsto hExpr_tend (.of_forall fun n => ?_)
    have hrn_pos : 0 < rn n := div_pos (by linarith [aVal_pos]) (by positivity)
    have hrn_lt : rn n < aVal / 2 := by
      dsimp [rn]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      nlinarith [aVal_pos, Nat.cast_nonneg (α := ℝ) n]
    exact hstep_ineq (rn n) hrn_pos hrn_lt
  have hneg := hnegJ coeff hunit
  have hmul_le : area h * (s / 8) ≤ area h * (Real.log (1 / w) + C_J + C_Jf + 3) := by
    nlinarith [hlim_le, hneg, hJf, harea_pos]
  exact le_of_mul_le_mul_left hmul_le harea_pos

/-! ### Part 6: Main Theorem Assembly for Tf098 -/

set_option maxHeartbeats 1200000 in
theorem main_result :
    let a := Real.exp (-3 / 4)
    let b := Real.exp (-1 / 2)
    let level := fun (f : X → ℝ) => {x : X | (1 / 2 : ℝ) < f x}
    let band := fun (f : X → ℝ) => {x : X | a ≤ f x ∧ f x ≤ b}
    let radius := fun (E : Set X) =>
      ((volume E).toReal / (volume (ball (0 : X) 1)).toReal) ^ ((1 : ℝ) / 3)
    let width := fun (f : X → ℝ) => radius {x | a ≤ f x} - radius {x | b < f x}
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ f g, G s f → G s g →
      width f ≤ C * Real.exp (-s / 8) ∧ (volume (band f)).toReal ≤ C * Real.exp (-s / 8) ∧
      (volume ((level f \ level g) ∪ (level g \ level f))).toReal ≤
        C * area (fun x => f x - g x) + C * Real.exp (-s / 8) := by
  dsimp only
  have hRpos : 0 < R := Tf093.R_pos
  obtain ⟨B₀, s₁, hB₀, hs₁, hM_unif⟩ := Tf095.uniform_s_sqrt_M_bound
  obtain ⟨s₂, hs₂⟩ := (Metric.tendsto_atTop.mp Tf095.tendsto_s_S_sub_JB) 1 zero_lt_one
  obtain ⟨C_J, hCJ_pos, hnegJ⟩ := tentComb_neg_J_le
  let C_Jf : ℝ := J B + 2 * c + 1 + B₀ ^ 2 / 2
  let C_w : ℝ := Real.exp (C_J + C_Jf + 3)
  let δ_gap : ℝ := min (1 / 2) (R / 16)
  have hδ_pos : 0 < δ_gap := lt_min (by norm_num) (by positivity)
  let s₃ : ℝ := Real.sqrt (98 * B₀ ^ 2) + 1
  let s₄ : ℝ := Real.sqrt (40 * R * B₀ ^ 2 / δ_gap) + 1
  let s₀ : ℝ := max (max (max s₁ s₂) 1) (max s₃ s₄)
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le zero_lt_one
    (le_trans (le_max_right _ _) (le_max_left _ _))
  let C : ℝ := max (max C_w (2 * (12 / R) * C_w)) (((bVal - aVal) ^ 2)⁻¹)
  have hba_pos : 0 < bVal - aVal := sub_pos.mpr aVal_lt_bVal
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos _)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  -- Single-function width and band bounds
  have hsingle : ∀ s : ℝ, s₀ ≤ s → ∀ f : X → ℝ, G s f →
      ((volume {x : X | aVal ≤ f x}).toReal / (volume (ball (0 : X) 1)).toReal) ^ ((1 : ℝ) / 3) -
      ((volume {x : X | bVal < f x}).toReal / (volume (ball (0 : X) 1)).toReal) ^ ((1 : ℝ) / 3) ≤
        C_w * Real.exp (-s / 8) ∧
      volume {x : X | aVal ≤ f x ∧ f x ≤ bVal} ≠ ⊤ ∧
      (volume {x : X | aVal ≤ f x ∧ f x ≤ bVal}).toReal ≤ (12 / R) * C_w * Real.exp (-s / 8) := by
    intro s hs f hfG
    have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs
    have hs_ge1 : 1 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
    have hs_ges1 : s₁ ≤ s :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hs
    have hs_ges2 : s₂ ≤ s :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hs
    have hs_ges3 : s₃ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
    have hs_ges4 : s₄ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
    have hM_nn : 0 ≤ M f := integral_nonneg fun _ => sq_nonneg _
    have hM_le : M f ≤ B₀ ^ 2 / s ^ 2 := by
      have h1 := hM_unif s hs_ges1 f hfG
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt hM_nn] at h2
      rw [le_div_iff₀ (pow_pos hs_pos 2), mul_comm]; exact h2
    have hJf : J f ≤ C_Jf := by
      have hFS : F s f = S s := Tf095.F_eq_S_of_G hfG
      have hS1 := hs₂ s hs_ges2
      rw [Real.dist_eq, abs_lt] at hS1
      have hS_le : S s ≤ J B + 2 * c + 1 := by
        have hc0 : 0 ≤ 2 * c + 1 := by linarith [Tf093.c_pos]
        have h1 : S s - J B ≤ (2 * c + 1) / s := by
          rw [le_div_iff₀ hs_pos]; linarith
        have h2 : (2 * c + 1) / s ≤ 2 * c + 1 := div_le_self hc0 hs_ge1
        linarith
      have hSM : s * M f ≤ B₀ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hM_le hs_pos.le
        have h2 : s * (B₀ ^ 2 / s ^ 2) = B₀ ^ 2 / s := by field_simp [hs_pos.ne']
        have h3 : B₀ ^ 2 / s ≤ B₀ ^ 2 := div_le_self (sq_nonneg _) hs_ge1
        linarith
      unfold F Tf095.F Tf093.F at hFS
      dsimp [C_Jf]; linarith
    obtain ⟨⟨r_a, hra0, _, hin_a, hout_a, hvol_a⟩, _⟩ :=
      centered_level_radius hfG.1 hfG.2.1 (τ := aVal) (by linarith [aVal_gt_two_fifths])
    obtain ⟨_, ⟨r_b, hrb0, _, hin_b, hout_b, hvol_b⟩⟩ :=
      centered_level_radius hfG.1 hfG.2.1 (τ := bVal) (by linarith [half_lt_bVal])
    obtain ⟨r₁, hr₁0, _, hin_1, hout_1, hvol_1⟩ :=
      Tf095.centered_crossing_radius hfG.1 hfG.2.1
    have hrb_le_ra : r_b ≤ r_a := by
      by_contra hgt; push Not at hgt
      have hsub : {x : X | bVal < f x} ⊆ {x : X | aVal ≤ f x} := fun x hx =>
        le_trans aVal_lt_bVal.le hx.le
      have hvol_le : volume.real (ball (0 : X) r_b) ≤ volume.real (ball (0 : X) r_a) := by
        rw [← hvol_b, ← hvol_a]
        have hfin_a : volume {x : X | aVal ≤ f x} ≠ ⊤ := by
          have hsph : ∀ᵐ x : X ∂volume, ‖x‖ ≠ r_a := by
            have : {x : X | ¬‖x‖ ≠ r_a} = sphere (0 : X) r_a := by ext x; simp
            rw [ae_iff, this, Measure.addHaar_sphere]
          have hset : ({x : X | aVal ≤ f x} : Set X) =ᵐ[volume] ball (0 : X) r_a := by
            filter_upwards [hin_a, hout_a, hsph] with x h1 h2 hne
            change (aVal ≤ f x) ↔ (x ∈ ball (0 : X) r_a)
            rw [mem_ball_zero_iff]
            rcases lt_or_gt_of_ne hne with hlt | hgt'
            · exact ⟨fun _ => hlt, fun _ => h1 hlt⟩
            · exact ⟨fun h => absurd h (not_le.mpr (h2 hgt')), fun h => absurd h (not_lt.mpr hgt'.le)⟩
          rw [measure_congr hset]; exact measure_ball_lt_top.ne
        exact ENNReal.toReal_mono hfin_a (measure_mono hsub)
      rw [Tf095.volume_real_ball_eq r_b hrb0, Tf095.volume_real_ball_eq r_a hra0] at hvol_le
      have hlt : (r_a / R) ^ 3 < (r_b / R) ^ 3 :=
        pow_lt_pow_left₀ (div_lt_div_of_pos_right hgt hRpos) (div_nonneg hra0 hRpos.le) (by decide)
      linarith
    have hrb_le_r1 : r_b ≤ r₁ := by
      by_contra hgt; push Not at hgt
      have hpos : 0 < volume (ball (0 : X) r_b \ closedBall (0 : X) r₁) := by
        let p : X := EuclideanSpace.single (0 : Fin 3) ((r_b + r₁) / 2)
        have hp : ‖p‖ = (r_b + r₁) / 2 := by
          dsimp [p]; rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
        have hsub : ball p ((r_b - r₁) / 4) ⊆ ball (0 : X) r_b \ closedBall (0 : X) r₁ := by
          intro x hx
          rw [mem_ball, dist_eq_norm] at hx
          have hrev : ‖p - x‖ = ‖x - p‖ := norm_sub_rev p x
          have htri1 : ‖x‖ ≤ ‖p‖ + ‖x - p‖ := by
            have := norm_add_le p (x - p); rwa [add_sub_cancel] at this
          have htri2 : ‖p‖ - ‖x‖ ≤ ‖p - x‖ := norm_sub_norm_le p x
          refine ⟨mem_ball_zero_iff.mpr (by linarith), ?_⟩
          simp [mem_closedBall_zero_iff]; linarith
        exact lt_of_lt_of_le (measure_ball_pos volume p (by linarith)) (measure_mono hsub)
      have hzero : volume (ball (0 : X) r_b \ closedBall (0 : X) r₁) = 0 := by
        have hbad : ∀ᵐ x : X ∂volume, x ∉ ball (0 : X) r_b \ closedBall (0 : X) r₁ := by
          filter_upwards [hin_b, hout_1] with x h1 h2 hx
          have hlt : ‖x‖ < r_b := mem_ball_zero_iff.mp hx.1
          have hgt' : r₁ < ‖x‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hx.2)
          linarith [h1 hlt, h2 hgt', half_lt_bVal]
        have h1 := ae_iff.mp hbad
        simpa only [not_not, setOf_mem_eq] using h1
      exact hpos.ne' hzero
    have hr1_le_ra : r₁ ≤ r_a := by
      by_contra hgt; push Not at hgt
      have hpos : 0 < volume (ball (0 : X) r₁ \ closedBall (0 : X) r_a) := by
        let p : X := EuclideanSpace.single (0 : Fin 3) ((r₁ + r_a) / 2)
        have hp : ‖p‖ = (r₁ + r_a) / 2 := by
          dsimp [p]; rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
        have hsub : ball p ((r₁ - r_a) / 4) ⊆ ball (0 : X) r₁ \ closedBall (0 : X) r_a := by
          intro x hx
          rw [mem_ball, dist_eq_norm] at hx
          have hrev : ‖p - x‖ = ‖x - p‖ := norm_sub_rev p x
          have htri1 : ‖x‖ ≤ ‖p‖ + ‖x - p‖ := by
            have := norm_add_le p (x - p); rwa [add_sub_cancel] at this
          have htri2 : ‖p‖ - ‖x‖ ≤ ‖p - x‖ := norm_sub_norm_le p x
          refine ⟨mem_ball_zero_iff.mpr (by linarith), ?_⟩
          simp [mem_closedBall_zero_iff]; linarith
        exact lt_of_lt_of_le (measure_ball_pos volume p (by linarith)) (measure_mono hsub)
      have hzero : volume (ball (0 : X) r₁ \ closedBall (0 : X) r_a) = 0 := by
        have hbad : ∀ᵐ x : X ∂volume, x ∉ ball (0 : X) r₁ \ closedBall (0 : X) r_a := by
          filter_upwards [hin_1, hout_a] with x h1 h2 hx
          have hlt : ‖x‖ < r₁ := mem_ball_zero_iff.mp hx.1
          have hgt' : r_a < ‖x‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hx.2)
          linarith [h1 hlt, h2 hgt', aVal_lt_half]
        have h1 := ae_iff.mp hbad
        simpa only [not_not, setOf_mem_eq] using h1
      exact hpos.ne' hzero
    -- Band set equals ball 0 r_a \ ball 0 r_b a.e.
    have hband_ae : ({x : X | aVal ≤ f x ∧ f x ≤ bVal} : Set X) =ᵐ[volume]
        ball (0 : X) r_a \ ball (0 : X) r_b := by
      have hsph_a : ∀ᵐ x : X ∂volume, ‖x‖ ≠ r_a := by
        have : {x : X | ¬‖x‖ ≠ r_a} = sphere (0 : X) r_a := by ext x; simp
        rw [ae_iff, this, Measure.addHaar_sphere]
      have hsph_b : ∀ᵐ x : X ∂volume, ‖x‖ ≠ r_b := by
        have : {x : X | ¬‖x‖ ≠ r_b} = sphere (0 : X) r_b := by ext x; simp
        rw [ae_iff, this, Measure.addHaar_sphere]
      filter_upwards [hin_a, hout_a, hin_b, hout_b, hsph_a, hsph_b] with x h1 h2 h3 h4 hna hnb
      change (aVal ≤ f x ∧ f x ≤ bVal) ↔ (x ∈ ball (0 : X) r_a \ ball (0 : X) r_b)
      simp only [mem_diff, mem_ball_zero_iff, not_lt]
      constructor
      · rintro ⟨hfa, hfb⟩
        refine ⟨?_, ?_⟩
        · rcases lt_or_gt_of_ne hna with hlt | hgt
          · exact hlt
          · linarith [h2 hgt]
        · rcases lt_or_gt_of_ne hnb with hlt | hgt
          · linarith [h3 hlt]
          · exact hgt.le
      · rintro ⟨hlt, hge⟩
        have hgt : r_b < ‖x‖ := lt_of_le_of_ne hge (Ne.symm hnb)
        exact ⟨h1 hlt, h4 hgt⟩
    have hband_fin : volume {x : X | aVal ≤ f x ∧ f x ≤ bVal} ≠ ⊤ := by
      rw [measure_congr hband_ae]
      exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono diff_subset)
    have hband_vol_eq : (volume {x : X | aVal ≤ f x ∧ f x ≤ bVal}).toReal =
        volume.real (ball (0 : X) r_a) - volume.real (ball (0 : X) r_b) := by
      rw [measure_congr hband_ae]
      unfold Measure.real
      rw [measure_diff (Metric.ball_subset_ball hrb_le_ra) measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le
        (measure_mono (Metric.ball_subset_ball hrb_le_ra)) measure_ball_lt_top.ne]
    -- Volume of band ≤ 25 * M f
    have hband_M : volume.real (ball (0 : X) r_a) - volume.real (ball (0 : X) r_b) ≤ 25 * M f := by
      have hdiff_vol : volume.real (ball (0 : X) r_a \ ball (0 : X) r_b) =
          volume.real (ball (0 : X) r_a) - volume.real (ball (0 : X) r_b) := by
        unfold Measure.real
        rw [measure_diff (Metric.ball_subset_ball hrb_le_ra) measurableSet_ball.nullMeasurableSet
          measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le
          (measure_mono (Metric.ball_subset_ball hrb_le_ra)) measure_ball_lt_top.ne]
      rw [← hdiff_vol]
      have hfin_diff : volume (ball (0 : X) r_a \ ball (0 : X) r_b) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono diff_subset)
      have h1 : (1 / 25 : ℝ) * volume.real (ball (0 : X) r_a \ ball (0 : X) r_b) ≤ M f := by
        calc
          (1 / 25 : ℝ) * volume.real (ball (0 : X) r_a \ ball (0 : X) r_b)
            = ∫ _ in ball (0 : X) r_a \ ball (0 : X) r_b, (1 / 25 : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in ball (0 : X) r_a \ ball (0 : X) r_b, (f x * Real.log (f x)) ^ 2 := by
              have hsph_b : ∀ᵐ x : X ∂volume, ‖x‖ ≠ r_b := by
                have : {x : X | ¬‖x‖ ≠ r_b} = sphere (0 : X) r_b := by ext x; simp
                rw [ae_iff, this, Measure.addHaar_sphere]
              refine setIntegral_mono_ae_restrict (integrableOn_const hfin_diff)
                hfG.1.2.2.2.2.2.2.integrableOn ?_
              filter_upwards [ae_restrict_of_ae hin_a, ae_restrict_of_ae hout_b,
                ae_restrict_of_ae hsph_b,
                ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with x h1 h2 hnb hx
              have hlt : ‖x‖ < r_a := mem_ball_zero_iff.mp hx.1
              have hge : r_b ≤ ‖x‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hx.2)
              have hfa : aVal ≤ f x := h1 hlt
              have hfb : f x ≤ bVal := h2 (lt_of_le_of_ne hge (Ne.symm hnb))
              have hlog_le : Real.log (f x) ≤ -1 / 2 := by
                have h := Real.log_le_log (lt_of_lt_of_le aVal_pos hfa) hfb
                unfold bVal at h; rwa [Real.log_exp] at h
              have hprod : f x * Real.log (f x) ≤ -(1 / 5 : ℝ) := by
                nlinarith [aVal_gt_two_fifths]
              nlinarith
          _ ≤ M f := setIntegral_le_integral hfG.1.2.2.2.2.2.2 (.of_forall fun _ => sq_nonneg _)
      linarith
    -- Deduce R / 2 ≤ r_b ≤ r_a ≤ 2 * R and r_a - r_b < δ_gap
    have h49M : 49 * M f ≤ 1 / 2 := by
      have hs3_sq : 98 * B₀ ^ 2 ≤ s ^ 2 := by
        have h1 : Real.sqrt (98 * B₀ ^ 2) ≤ s := by dsimp [s₃] at hs_ges3; linarith
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      have h1 := mul_le_mul_of_nonneg_left hM_le (by norm_num : (0 : ℝ) ≤ 49)
      have h2 : 49 * (B₀ ^ 2 / s ^ 2) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (pow_pos hs_pos 2)]; linarith
      linarith
    have hvol_rb_ge : 1 / 2 ≤ volume.real (ball (0 : X) r_b) := by
      have h1 : volume.real (ball (0 : X) r₁) ≤ volume.real (ball (0 : X) r_a) :=
        ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (Metric.ball_subset_ball hr1_le_ra))
      linarith [(abs_le.mp hvol_1).1]
    have hvol_ra_le : volume.real (ball (0 : X) r_a) ≤ 3 / 2 := by
      have h1 : volume.real (ball (0 : X) r_b) ≤ volume.real (ball (0 : X) r₁) :=
        ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (Metric.ball_subset_ball hrb_le_r1))
      linarith [(abs_le.mp hvol_1).2]
    have hrb_ge : R / 2 ≤ r_b := by
      rw [Tf095.volume_real_ball_eq r_b hrb0] at hvol_rb_ge
      by_contra hlt; push Not at hlt
      have h1 : r_b / R < 1 / 2 := (div_lt_iff₀ hRpos).mpr (by linarith)
      have h2 : (r_b / R) ^ 3 < (1 / 2 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ h1 (div_nonneg hrb0 hRpos.le) (by decide)
      norm_num at h2; linarith
    have hra_le : r_a ≤ 2 * R := by
      rw [Tf095.volume_real_ball_eq r_a hra0] at hvol_ra_le
      by_contra hgt; push Not at hgt
      have h1 : (2 : ℝ) < r_a / R := (lt_div_iff₀ hRpos).mpr (by linarith)
      have h2 : (2 : ℝ) ^ 3 < (r_a / R) ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by decide)
      norm_num at h2; linarith
    have hdiff_small : r_a - r_b < δ_gap := by
      rw [Tf095.volume_real_ball_eq r_a hra0, Tf095.volume_real_ball_eq r_b hrb0] at hband_M
      have hfac : (r_a / R) ^ 3 - (r_b / R) ^ 3 =
          ((r_a / R) ^ 2 + (r_a / R) * (r_b / R) + (r_b / R) ^ 2) * ((r_a - r_b) / R) := by ring
      rw [hfac] at hband_M
      have h1 : (1 / 2 : ℝ) ≤ r_b / R := (le_div_iff₀ hRpos).mpr (by linarith)
      have h2 : (1 / 2 : ℝ) ≤ r_a / R := (le_div_iff₀ hRpos).mpr (by linarith)
      have hsum : (3 / 4 : ℝ) ≤ (r_a / R) ^ 2 + (r_a / R) * (r_b / R) + (r_b / R) ^ 2 := by nlinarith
      have h3 : (3 / 4 : ℝ) * ((r_a - r_b) / R) ≤ 25 * M f :=
        le_trans (mul_le_mul_of_nonneg_right hsum (div_nonneg (sub_nonneg.mpr hrb_le_ra) hRpos.le))
          hband_M
      have hs4_sq : 40 * R * B₀ ^ 2 / δ_gap < s ^ 2 := by
        have hlt : Real.sqrt (40 * R * B₀ ^ 2 / δ_gap) < s := by dsimp [s₄] at hs_ges4; linarith
        have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have h4 : 25 * (B₀ ^ 2 / s ^ 2) < (3 / (4 * R)) * δ_gap := by
        have h5 : 40 * R * B₀ ^ 2 < s ^ 2 * δ_gap := by
          have := (div_lt_iff₀ hδ_pos).mp hs4_sq; linarith
        rw [mul_div_assoc', div_lt_iff₀ (pow_pos hs_pos 2)]
        have h6 : 25 * B₀ ^ 2 * (4 * R) = 100 * R * B₀ ^ 2 := by ring
        have h7 : 3 * (40 * R * B₀ ^ 2) < 3 * (s ^ 2 * δ_gap) := by linarith
        rw [show (3 / (4 * R)) * δ_gap * s ^ 2 = (3 * (s ^ 2 * δ_gap)) / (4 * R) by ring]
        rw [lt_div_iff₀ (by positivity)]
        nlinarith [hRpos, sq_nonneg B₀]
      have h5 : (3 / 4 : ℝ) * ((r_a - r_b) / R) < (3 / (4 * R)) * δ_gap :=
        lt_of_le_of_lt (h3.trans (mul_le_mul_of_nonneg_left hM_le (by norm_num))) h4
      have h6 : (3 / 4 : ℝ) * ((r_a - r_b) / R) = (3 / (4 * R)) * (r_a - r_b) := by ring
      rw [h6] at h5
      exact lt_of_mul_lt_mul_left h5 (by positivity)
    -- Width bound via second_variation_width_bound
    have hwidth_eq :
        ((volume {x : X | aVal ≤ f x}).toReal / (volume (ball (0 : X) 1)).toReal) ^ ((1 : ℝ) / 3) -
        ((volume {x : X | bVal < f x}).toReal / (volume (ball (0 : X) 1)).toReal) ^ ((1 : ℝ) / 3) =
        r_a - r_b := by
      rw [hvol_a, hvol_b]
      change (volume.real (ball (0 : X) r_a) / volume.real (ball (0 : X) 1)) ^ ((1 : ℝ) / 3) -
        (volume.real (ball (0 : X) r_b) / volume.real (ball (0 : X) 1)) ^ ((1 : ℝ) / 3) = r_a - r_b
      rw [radius_ball_eq r_a hra0, radius_ball_eq r_b hrb0]
    have hwidth_le : r_a - r_b ≤ C_w * Real.exp (-s / 8) := by
      rcases eq_or_lt_of_le hrb_le_ra with heq | hrba
      · rw [heq, sub_self]; positivity
      · have hsv := second_variation_width_bound hs_pos hfG hJf hrb_ge hrba hra_le hdiff_small
          hin_a hout_b (fun coeff hunit => hnegJ hrb_ge hrba hra_le hdiff_small hunit)
        have hw_pos : 0 < r_a - r_b := sub_pos.mpr hrba
        have hlog_ge : s / 8 - (C_J + C_Jf + 3) ≤ Real.log (1 / (r_a - r_b)) := by linarith
        have hexp := Real.exp_le_exp.mpr hlog_ge
        rw [Real.exp_log (by positivity)] at hexp
        have h1 : r_a - r_b ≤ (Real.exp (s / 8 - (C_J + C_Jf + 3)))⁻¹ := by
          rw [one_div] at hexp
          exact (le_inv_comm₀ (Real.exp_pos _) hw_pos).mp hexp
        have h2 : (Real.exp (s / 8 - (C_J + C_Jf + 3)))⁻¹ = C_w * Real.exp (-s / 8) := by
          dsimp [C_w]
          rw [← Real.exp_neg, ← Real.exp_add]
          congr 1; ring
        linarith
    have hband_le : (volume {x : X | aVal ≤ f x ∧ f x ≤ bVal}).toReal ≤
        (12 / R) * C_w * Real.exp (-s / 8) := by
      rw [hband_vol_eq, Tf095.volume_real_ball_eq r_a hra0, Tf095.volume_real_ball_eq r_b hrb0]
      have hfac : (r_a / R) ^ 3 - (r_b / R) ^ 3 =
          ((r_a / R) ^ 2 + (r_a / R) * (r_b / R) + (r_b / R) ^ 2) * ((r_a - r_b) / R) := by ring
      rw [hfac]
      have hraR : r_a / R ≤ 2 := (div_le_iff₀ hRpos).mpr (by linarith)
      have hrbR : r_b / R ≤ 2 := (div_le_iff₀ hRpos).mpr (by linarith)
      have hsum : (r_a / R) ^ 2 + (r_a / R) * (r_b / R) + (r_b / R) ^ 2 ≤ 12 := by
        nlinarith [div_nonneg hra0 hRpos.le, div_nonneg hrb0 hRpos.le]
      have h1 : ((r_a / R) ^ 2 + (r_a / R) * (r_b / R) + (r_b / R) ^ 2) * ((r_a - r_b) / R) ≤
          (12 / R) * (r_a - r_b) := by
        have hm := mul_le_mul_of_nonneg_right hsum (div_nonneg (sub_nonneg.mpr hrb_le_ra) hRpos.le)
        linarith [show 12 * ((r_a - r_b) / R) = (12 / R) * (r_a - r_b) by ring]
      have h2 := mul_le_mul_of_nonneg_left hwidth_le (by positivity : 0 ≤ 12 / R)
      linarith
    rw [hwidth_eq]
    exact ⟨hwidth_le, hband_fin, hband_le⟩
  refine ⟨C, s₀, hC_pos, hs₀_pos, fun s hs f g hfG hgG => ?_⟩
  obtain ⟨hw_f, hbf_fin, hb_f⟩ := hsingle s hs f hfG
  obtain ⟨_, hbg_fin, hb_g⟩ := hsingle s hs g hgG
  have hCw_le : C_w ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have h12Cw_le : (12 / R) * C_w ≤ C := by
    have h2 : (12 / R) * C_w ≤ 2 * (12 / R) * C_w := by
      have : 0 ≤ (12 / R) * C_w := by positivity
      linarith
    exact h2.trans (le_trans (le_max_right _ _) (le_max_left _ _))
  have h24Cw_le : 2 * (12 / R) * C_w ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hinv_le : ((bVal - aVal) ^ 2)⁻¹ ≤ C := le_max_right _ _
  refine ⟨hw_f.trans (mul_le_mul_of_nonneg_right hCw_le (Real.exp_pos _).le),
    hb_f.trans (mul_le_mul_of_nonneg_right h12Cw_le (Real.exp_pos _).le), ?_⟩
  -- Symmetric difference of level sets
  let Dset : Set X := {x : X | (bVal - aVal) ^ 2 ≤ (f x - g x) ^ 2}
  have hsub_union :
      ({x : X | (1 / 2 : ℝ) < f x} \ {x : X | (1 / 2 : ℝ) < g x}) ∪
      ({x : X | (1 / 2 : ℝ) < g x} \ {x : X | (1 / 2 : ℝ) < f x}) ⊆
      ({x : X | aVal ≤ f x ∧ f x ≤ bVal} ∪ {x : X | aVal ≤ g x ∧ g x ≤ bVal}) ∪ Dset := by
    intro x hx
    by_cases hbf : aVal ≤ f x ∧ f x ≤ bVal
    · exact Or.inl (Or.inl hbf)
    · by_cases hbg : aVal ≤ g x ∧ g x ≤ bVal
      · exact Or.inl (Or.inr hbg)
      · right
        change (bVal - aVal) ^ 2 ≤ (f x - g x) ^ 2
        rcases hx with ⟨hfx, hgx⟩ | ⟨hgx, hfx⟩
        · have hgx' : g x ≤ 1 / 2 := not_lt.mp hgx
          have hfb : bVal < f x := by
            by_contra hle; push Not at hle
            exact hbf ⟨le_trans aVal_lt_half.le hfx.le, hle⟩
          have hga : g x < aVal := by
            by_contra hge; push Not at hge
            exact hbg ⟨hge, le_trans hgx' half_lt_bVal.le⟩
          have hdiff : bVal - aVal ≤ f x - g x := by linarith
          exact pow_le_pow_left₀ hba_pos.le hdiff 2
        · have hfx' : f x ≤ 1 / 2 := not_lt.mp hfx
          have hgb : bVal < g x := by
            by_contra hle; push Not at hle
            exact hbg ⟨le_trans aVal_lt_half.le hgx.le, hle⟩
          have hfa : f x < aVal := by
            by_contra hge; push Not at hge
            exact hbf ⟨hge, le_trans hfx' half_lt_bVal.le⟩
          have hdiff : bVal - aVal ≤ g x - f x := by linarith
          have hsq : (g x - f x) ^ 2 = (f x - g x) ^ 2 := by ring
          rw [← hsq]
          exact pow_le_pow_left₀ hba_pos.le hdiff 2
  have hfg_int : Integrable (fun x : X => (f x - g x) ^ 2) volume :=
    ((Tf095.espace_of_A hfG.1).1.sub (Tf095.espace_of_A hgG.1).1).integrable_sq
  have hD_meas_le : volume Dset ≤ ENNReal.ofReal (((bVal - aVal) ^ 2)⁻¹ * area (fun x => f x - g x)) := by
    have hmark := mul_meas_ge_le_lintegral₀ (f := fun x : X => ENNReal.ofReal ((f x - g x) ^ 2))
      (hfg_int.aemeasurable.ennreal_ofReal) (ENNReal.ofReal ((bVal - aVal) ^ 2))
    have hset_eq : Dset ⊆ {x : X | ENNReal.ofReal ((bVal - aVal) ^ 2) ≤ ENNReal.ofReal ((f x - g x) ^ 2)} :=
      fun x hx => ENNReal.ofReal_le_ofReal hx
    have hlint : (∫⁻ x : X, ENNReal.ofReal ((f x - g x) ^ 2)) =
        ENNReal.ofReal (area (fun x => f x - g x)) :=
      (ofReal_integral_eq_lintegral_ofReal hfg_int (.of_forall fun _ => sq_nonneg _)).symm
    have hA_nn0 : 0 ≤ area (fun x => f x - g x) := integral_nonneg fun _ => sq_nonneg _
    have hmul : ENNReal.ofReal ((bVal - aVal) ^ 2) * volume Dset ≤
        ENNReal.ofReal (area (fun x => f x - g x)) := by
      calc
        ENNReal.ofReal ((bVal - aVal) ^ 2) * volume Dset
          ≤ ENNReal.ofReal ((bVal - aVal) ^ 2) *
              volume {x : X | ENNReal.ofReal ((bVal - aVal) ^ 2) ≤ ENNReal.ofReal ((f x - g x) ^ 2)} := by
            gcongr
        _ ≤ ENNReal.ofReal (area (fun x => f x - g x)) := hlint ▸ hmark
    have hpos_e : ENNReal.ofReal ((bVal - aVal) ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos hba_pos 2)).ne'
    have h1 : volume Dset ≤ ENNReal.ofReal (area (fun x => f x - g x)) /
        ENNReal.ofReal ((bVal - aVal) ^ 2) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hpos_e) (Or.inl ENNReal.ofReal_ne_top)).mpr
        (by rwa [mul_comm])
    have hdiv_eq : ENNReal.ofReal (area (fun x => f x - g x)) / ENNReal.ofReal ((bVal - aVal) ^ 2) =
        ENNReal.ofReal (((bVal - aVal) ^ 2)⁻¹ * area (fun x => f x - g x)) := by
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (pow_pos hba_pos 2),
        ← ENNReal.ofReal_mul hA_nn0, mul_comm]
    rwa [hdiv_eq] at h1
  have hD_fin : volume Dset ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD_meas_le
  have hD_real : (volume Dset).toReal ≤ ((bVal - aVal) ^ 2)⁻¹ * area (fun x => f x - g x) := by
    have hA_nn0 : 0 ≤ area (fun x => f x - g x) := integral_nonneg fun _ => sq_nonneg _
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD_meas_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hA_nn0)] at h
  have htot_le : volume (({x : X | (1 / 2 : ℝ) < f x} \ {x : X | (1 / 2 : ℝ) < g x}) ∪
      ({x : X | (1 / 2 : ℝ) < g x} \ {x : X | (1 / 2 : ℝ) < f x})) ≤
      volume {x : X | aVal ≤ f x ∧ f x ≤ bVal} + volume {x : X | aVal ≤ g x ∧ g x ≤ bVal} +
        volume Dset := by
    calc
      _ ≤ volume (({x : X | aVal ≤ f x ∧ f x ≤ bVal} ∪ {x : X | aVal ≤ g x ∧ g x ≤ bVal}) ∪ Dset) :=
        measure_mono hsub_union
      _ ≤ volume ({x : X | aVal ≤ f x ∧ f x ≤ bVal} ∪ {x : X | aVal ≤ g x ∧ g x ≤ bVal}) +
          volume Dset := measure_union_le _ _
      _ ≤ volume {x : X | aVal ≤ f x ∧ f x ≤ bVal} + volume {x : X | aVal ≤ g x ∧ g x ≤ bVal} +
          volume Dset := by gcongr; exact measure_union_le _ _
  have hsum_ne : volume {x : X | aVal ≤ f x ∧ f x ≤ bVal} +
      volume {x : X | aVal ≤ g x ∧ g x ≤ bVal} + volume Dset ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hbf_fin, hbg_fin⟩, hD_fin⟩
  have hreal_le := ENNReal.toReal_mono hsum_ne htot_le
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hbf_fin, hbg_fin⟩) hD_fin,
    ENNReal.toReal_add hbf_fin hbg_fin] at hreal_le
  have hA_nn : 0 ≤ area (fun x => f x - g x) := integral_nonneg fun _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hinv_le hA_nn
  have h2 := mul_le_mul_of_nonneg_right h24Cw_le (Real.exp_pos (-s / 8)).le
  linarith

end Tf098

end
