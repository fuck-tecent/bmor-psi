import Conjectures.Tfc.Tf079Part02.Setup

noncomputable section

open MeasureTheory Filter Topology Set Metric
open TfcTf000 Spectral079.Chart

namespace Tf079Part02

section UpstreamExtract

variable {a : Parameters}

theorem ground_equiv_iff (ha : a.IsAdmissible) (u : Profile a.N) :
    let K : Space a.N → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((a.N : ℝ) - a.alpha) / 2) /
        (Real.pi ^ ((a.N : ℝ) / 2) * (2 : ℝ) ^ a.alpha * Real.Gamma (a.alpha / 2)) *
          ‖z‖ ^ (a.alpha - (a.N : ℝ))
    let pot : (Space a.N → ℝ) → Space a.N → ℝ := fun v x => ∫ y : Space a.N, K (x - y) * |v y| ^ a.p
    let D : (Space a.N → ℝ) → ℝ := fun v => ∫ x : Space a.N, pot v x * |v x| ^ a.p
    let C : (Space a.N → ℝ) → ℝ := fun v =>
      (∫ x : Space a.N, |v x| ^ (2 : ℕ)) / 2 + (∫ x : Space a.N, |v x| ^ a.q) / a.q
    let E_fn : (Space a.N → ℝ) → ℝ := fun v => C v - D v / (2 * a.p)
    let P_fn : (Space a.N → ℝ) → ℝ := fun v => (a.N : ℝ) * C v - ((a.N : ℝ) + a.alpha) * D v / (2 * a.p)
    let adm : (Space a.N → ℝ) → Prop := fun v =>
      MemLp v 2 volume ∧ MemLp v (ENNReal.ofReal a.q) volume ∧ ¬ (v =ᵐ[volume] (fun _ => 0)) ∧ P_fn v = 0
    let grd : (Space a.N → ℝ) → Prop := fun v =>
      adm v ∧ (∀ᵐ x ∂volume, 0 ≤ v x) ∧
      (∀ᵐ x ∂volume, v x + (v x) ^ (a.q - 1) = pot v x * (v x) ^ (a.p - 1)) ∧
      (∀ w, adm w → E_fn v ≤ E_fn w)
    let dec0 : (Space a.N → ℝ) → Prop := fun v =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, v x = g ‖x - 0‖
    (grd u ∧ dec0 u) ↔ Spectral079.Compact.Ground a u := by
  intro K pot D C E_fn P_fn adm grd dec0
  have he (w : Space a.N → ℝ) : pohozaev a w = P_fn w := pohozaev_eq_localEnergy a w
  constructor
  · rintro ⟨⟨⟨h2, hq, hn, hpoh⟩, hpos, heq, hmin⟩, hc⟩
    exact ⟨⟨ha, ⟨⟨h2, hq⟩, hpos, hn, heq⟩, ⟨⟨h2, hq⟩, hn, (he u).trans hpoh⟩,
      fun w hw => hmin w ⟨hw.1.1, hw.1.2, hw.2.1, (he w).symm.trans hw.2.2⟩⟩, hc⟩
  · rintro ⟨hg, hc⟩
    have hs := hg.isSolution
    exact ⟨⟨⟨hs.1.1, hs.1.2, hs.2.2.1, (he u).symm.trans hg.isPohozaevCompetitor.2.2⟩,
      hs.2.1, hs.2.2.2, fun w hw => hg.minimizes w
        ⟨⟨hw.1, hw.2.1⟩, hw.2.2.1, (he w).trans hw.2.2.2⟩⟩, hc⟩

theorem tf079Part01_extract (ha : a.IsAdmissible) (hα2 : a.alpha < 2)
    (hp : 2 < a.p) (hq : a.q ≤ 2 * a.p - 2) :
    (∃ F : Finset (Profile a.N), (∀ v ∈ F, Spectral079.Compact.Ground a v) ∧
      ∀ v, Spectral079.Compact.Ground a v → ∃ w ∈ F, v =ᵐ[volume] w) ∧
    (∀ v, Spectral079.Compact.Ground a v →
      ∃ R : ℝ, 0 < R ∧ (∀ᵐ x ∂volume, 0 < v x ↔ ‖x‖ < R) ∧ Core a v R) := by
  have hpart := Conjectures.Tfc.Tf079Part01 a.N a.alpha a.p a.q ha.1 ha.alpha_pos
    (lt_min hα2 ha.alpha_lt_N) hp ha.2.2.2.2 hq
  rcases hpart with ⟨⟨F, hF1, hF2⟩, hcore⟩
  constructor
  · refine ⟨F, fun v hv => (ground_equiv_iff ha v).mp (hF1 v hv), fun v hv => ?_⟩
    have hv' := (ground_equiv_iff ha v).mpr hv
    exact hF2 v hv'.1 hv'.2
  · intro v hv
    have hv' := (ground_equiv_iff ha v).mpr hv
    obtain ⟨R, hR, hocc, H, hH, L, hL, hneg, hrank⟩ := hcore v hv'.1 hv'.2
    exact ⟨R, hR, hocc, H, hH, L, hL, hneg, hrank⟩

theorem core_congr_ae {u v : Profile a.N} {R : ℝ}
    (hc : Core a u R) (huv : u =ᵐ[volume] v) : Core a v R := by
  obtain ⟨H, hH, L, hL, hneg, hrank⟩ := hc
  refine ⟨H, hH, L, fun f => ?_, hneg, hrank⟩
  filter_upwards [hL f, ae_restrict_of_ae huv] with x hx hxv
  rw [hx]
  dsimp only [Spectral079.coeff]
  rw [hxv]

theorem tf001_sphere_potential (hp : 2 < a.p) {u : Profile a.N}
    (hu : Spectral079.Compact.Ground a u) {R : ℝ} (hR : 0 < R)
    (hocc : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) :
    ∀ x : Space a.N, ‖x‖ = R → potential a u x = bval a := by
  have ha := hu.1.isAdmissible
  have hs := hu.1.isSolution
  obtain ⟨g, hg, heq⟩ := hu.2
  simp only [sub_zero] at heq
  have hweak : ∃ f : ℝ → ℝ, AntitoneOn f (Ioi 0) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ f r) ∧ u =ᵐ[volume] (fun x => f ‖x‖) := by
    refine ⟨fun r => max (g r) 0, ?_, fun _ _ => le_max_right _ _, ?_⟩
    · intro r hr s hs' hrs
      exact max_le_max (hg (mem_Ici.mpr (mem_Ioi.mp hr).le)
        (mem_Ici.mpr (mem_Ioi.mp hs').le) hrs) le_rfl
    · filter_upwards [heq, hs.2.1] with x hx hxp
      exact hx.trans (max_eq_left (hx ▸ hxp)).symm
  have htf := (Conjectures.Tfc.Tf001 a.N a.alpha a.p a.q).1 u hweak
    ⟨ha, ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩,
      ⟨hs.1, hs.2.2.1, hu.1.isPohozaevCompetitor.2.2⟩,
      fun w hw => hu.1.minimizes w ⟨hw.1, hw.2.1, hw.2.2⟩⟩ hp
  obtain ⟨R', L', hR', hL', hout, htr, -, -, hsphere, -, hLjump, -, -, -⟩ := htf
  have hb := Spectral079.jump_trace_bound ha.1 hg heq htr
  have hocc' : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R' := by
    filter_upwards [heq, hout] with x hx hzero
    constructor
    · intro hux
      by_contra h
      exact hux.ne' (hzero (mt mem_ball_zero_iff.mp h))
    · intro hxr
      exact hL'.trans_le ((hb _ ⟨norm_nonneg _, hxr⟩).trans hx.ge)
  have hRR' : R' = R := radius_unique ha.1 hR' hR (by
    filter_upwards [hocc', hocc] with x hx1 hx2
    exact hx1.symm.trans hx2)
  intro x hx
  rw [← hRR'] at hx
  have hpot := hsphere x hx
  have hLval : L' = Lb a := hLjump
  rw [hLval] at hpot
  exact hpot

end UpstreamExtract

section Representation

variable {a : Parameters}

theorem regular_of_core (hp : 2 < a.p)
    {e : Space a.N} (he : ‖e‖ = 1) {Top : E →L[ℝ] E} (hTop : Samples a e Top)
    {z : Z} (hz : z ∈ lifted a) (hs : Core a (wave a.N z) (Real.exp z.1)) :
    Regular a Top z := by
  have hu : IsGroundState a (wave a.N z) := hz
  have ha := hu.isAdmissible
  have hp' := ha.p_pos
  have hL := Endpoint.jumpValue_pos hp ha.q_gt_p
  have hbal := Endpoint.jumpValue_power hp ha.q_gt_p
  let R := Real.exp z.1
  have hr : 0 < R := Real.exp_pos _
  constructor
  · intro r
    rw [slope_identity ha]
    have hd := Spectral079.diag_pos hp ha.q_gt_p hL hbal (wave_floor hp hz r)
    rw [expo_apply]
    exact (mul_pos hd (mul_pos hp' (Real.exp_pos _))).ne'
  · intro f hf
    let g := linearized a z.2 f
    let fn : Profile a.N := fun x => g (index R x)
    let μ := Spectral079.coreMeasure a.N R
    have : IsFiniteMeasure μ := ⟨by
      simpa only [μ, Spectral079.coreMeasure, Measure.restrict_apply_univ] using
        (measure_ball_lt_top (μ := volume) (x := (0 : Space a.N)) (r := R))⟩
    have fm : MemLp fn 2 μ :=
      MemLp.of_bound (g.continuous.comp (index_cont R)).aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun x => g.norm_coe_le_norm (index R x))
    have fr : ∃ F : ℝ → ℝ, ∀ᵐ x ∂μ, fn x = F ‖x‖ := by
      refine ⟨fun t => g (index R (t • e)), Eventually.of_forall ?_⟩
      intro x
      dsimp only [fn]
      apply congrArg g
      apply Subtype.ext
      change min ‖R⁻¹ • x‖ 1 = min ‖R⁻¹ • (‖x‖ • e)‖ 1
      rw [norm_smul, norm_smul, norm_smul, he, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
    have hker : ∀ᵐ x ∂μ, Spectral079.diag a.p a.q (wave a.N z x) * fn x =
        ∫ y, rieszKernel a.N a.alpha (x - y) * fn y ∂μ := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx'
      have hx : x ∈ ball (0 : Space a.N) (Real.exp z.1) := hx'
      have heq := DFunLike.congr_fun hf (index R x)
      change slope a z.2 (index R x) * f (index R x) =
        Real.exp (a.alpha * z.1) * Top g (index R x) at heq
      rw [slope_identity ha] at heq
      dsimp only [fn, μ]
      rw [wave_in z hx, conv_eval ha he hTop hr g hx', exp_rpow]
      change Spectral079.diag a.p a.q (Real.exp (z.2 (index R x))) *
        (a.p * expo a.p z.2 (index R x) * f (index R x)) = _
      rw [← mul_assoc]
      exact heq
    have hfn0 := core_injective hs fn fm fr hker
    have hg0 : ∀ r, g r = 0 :=
      forall_of_ae ha.1 hr (P := fun r => g r = 0)
        (isClosed_eq g.continuous continuous_const) hfn0
    ext r
    have hzero : a.p * expo a.p z.2 r * f r = 0 := hg0 r
    rw [expo_apply] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (mul_pos hp' (Real.exp_pos _)).ne'

theorem ground_lifted_contact (ha : a.IsAdmissible) (hα2 : a.alpha < 2)
    (hp : 2 < a.p) (hq : a.q ≤ 2 * a.p - 2) {u : Profile a.N}
    (hu : Spectral079.Compact.Ground a u)
    {e : Space a.N} (he : ‖e‖ = 1) {Top : E →L[ℝ] E} (hTop : Samples a e Top) :
    ∃ z₀ ∈ lifted a,
      u =ᵐ[volume] wave a.N z₀ ∧
      (∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < Real.exp z₀.1) ∧
      Core a (wave a.N z₀) (Real.exp z₀.1) ∧
      system a Top z₀ = (z₀.1, 0) ∧
      z₀.2 ⟨1, zero_le_one, le_rfl⟩ = Real.log (Lb a) ∧
      Regular a Top z₀ := by
  obtain ⟨z₀, hz₀, hueq⟩ := represented hp hu he
  obtain ⟨R, hR, hocc, hcore_u⟩ := (tf079Part01_extract ha hα2 hp hq).2 u hu
  have hocc_z : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < Real.exp z₀.1 := by
    filter_upwards [hueq] with x hx
    rw [hx]
    exact wave_occ z₀ x
  have hReq : R = Real.exp z₀.1 := radius_unique ha.1 hR (Real.exp_pos z₀.1) (by
    filter_upwards [hocc, hocc_z] with x h1 h2
    exact h1.symm.trans h2)
  rw [hReq] at hcore_u
  have hcore_z : Core a (wave a.N z₀) (Real.exp z₀.1) := core_congr_ae hcore_u hueq
  have hsys : system a Top z₀ = (z₀.1, 0) :=
    (wave_law ha he hTop z₀).mp hz₀.isSolution.2.2.2
  have hreg : Regular a Top z₀ := regular_of_core hp he hTop hz₀ hcore_z
  have hpot_eq : ∀ x : Space a.N, potential a (wave a.N z₀) x = potential a u x := by
    intro x
    unfold potential
    apply integral_congr_ae
    filter_upwards [hueq] with y hy
    rw [absPow, absPow, hy]
  let r1 : Segment := ⟨1, zero_le_one, le_rfl⟩
  have hnorm1 : ‖Real.exp z₀.1 • ray e r1‖ = Real.exp z₀.1 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ray_norm he]
    exact mul_one _
  have hpot1 : potential a (wave a.N z₀) (Real.exp z₀.1 • ray e r1) = bval a := by
    rw [hpot_eq]
    exact tf001_sphere_potential hp hu (Real.exp_pos z₀.1) hocc_z _ hnorm1
  have hpot_val : potential a (wave a.N z₀) (Real.exp z₀.1 • ray e r1) =
      Real.exp (a.alpha * z₀.1) * Top (expo a.p z₀.2) r1 := by
    rw [Spectral079.Compact.pot_eq ha (wave_env z₀).supp]
    have hcongr : (∫ y, rieszKernel a.N a.alpha (Real.exp z₀.1 • ray e r1 - y) *
          absPow a.p (wave a.N z₀) y ∂Spectral079.coreMeasure a.N (Real.exp z₀.1)) =
        ∫ y, rieszKernel a.N a.alpha (Real.exp z₀.1 • ray e r1 - y) *
          expo a.p z₀.2 (index (Real.exp z₀.1) y) ∂Spectral079.coreMeasure a.N (Real.exp z₀.1) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [absPow, abs_of_nonneg (wave_nonneg z₀ y), wave_pow z₀ a.p hy]
    rw [hcongr, conv_scale (Real.exp_pos z₀.1) (expo a.p z₀.2),
      inv_smul_smul₀ (Real.exp_pos z₀.1).ne', ← hTop (expo a.p z₀.2) r1, exp_rpow]
  have hsc1 : scalar a z₀.2 r1 = bval a := by
    have h0 := DFunLike.congr_fun (sub_eq_zero.mp (congrArg Prod.snd hsys)) r1
    change scalar a z₀.2 r1 = Real.exp (a.alpha * z₀.1) * Top (expo a.p z₀.2) r1 at h0
    rw [h0, ← hpot_val, hpot1]
  have hbn : BoundaryScalar.boundaryNonlinearity a.p a.q (Real.exp (z₀.2 r1)) =
      BoundaryScalar.boundaryNonlinearity a.p a.q (Lb a) := by
    rw [← bval_eq_boundaryNonlinearity, ← hsc1]
    change (Real.exp (z₀.2 r1)) ^ (2 - a.p) + (Real.exp (z₀.2 r1)) ^ (a.q - a.p) =
      expo (2 - a.p) z₀.2 r1 + expo (a.q - a.p) z₀.2 r1
    rw [expo_apply, expo_apply, exp_rpow, exp_rpow]
  have hfloor : Lb a ≤ Real.exp (z₀.2 r1) := wave_floor hp hz₀ r1
  have hmono := Endpoint.boundary_strictMonoOn_jump_branch hp ha.q_gt_p
  have hexp_eq : Real.exp (z₀.2 r1) = Lb a :=
    hmono.injOn (mem_Ici.mpr hfloor) self_mem_Ici hbn
  have hw1 : z₀.2 r1 = Real.log (Lb a) := by
    rw [← Real.log_exp (z₀.2 r1), hexp_eq]
  exact ⟨z₀, hz₀, hueq, hocc_z, hcore_z, hsys, hw1, hreg⟩

def profileOfLog (a : Parameters) (w : E) : ContBall a.N :=
  (liftRad ((1 / sb a) • expo a.p w)).val

theorem profileOfLog_apply (a : Parameters) (w : E) (x : UnitBall a.N) :
    profileOfLog a w x = Real.exp (a.p * w (coord x.val)) / sb a := by
  change (1 / sb a) * expo a.p w (coord x.val) = _
  rw [expo_apply, one_div_mul_eq_div]

theorem profileOfLog_radial (a : Parameters) (w : E) :
    isRadial (profileOfLog a w) :=
  (liftRad ((1 / sb a) • expo a.p w)).property

theorem contact_of_lifted (ha : a.IsAdmissible) (hp : 2 < a.p)
    {e : Space a.N} (he : ‖e‖ = 1) {Top : E →L[ℝ] E} (hTop : Samples a e Top)
    {z : Z} (hsys : system a Top z = (z.1, 0))
    (hfloor : ∀ r : Segment, turn a < Real.exp (a.p * z.2 r) / sb a)
    (hw1 : z.2 ⟨1, zero_le_one, le_rfl⟩ = Real.log (Lb a)) :
    let R := Real.exp z.1
    let Λ := R ^ a.alpha * sb a / bval a
    isContact a Λ (profileOfLog a z.2) := by
  intro R Λ
  have hsb := sb_pos ha hp
  have hb := bval_pos ha hp
  have hR : 0 < R := Real.exp_pos _
  refine ⟨profileOfLog_radial a z.2, by positivity, ?_, ?_⟩
  · intro x
    refine ⟨by rw [profileOfLog_apply]; exact hfloor (coord x.val), ?_⟩
    rw [profileOfLog_apply]
    have hexp_pos : 0 < Real.exp (z.2 (coord x.val)) := Real.exp_pos _
    rw [← exp_rpow, Ffun_of_pow ha hp hexp_pos]
    have hop : opfun a (profileOfLog a z.2) x =
        Top ((1 / sb a) • expo a.p z.2) (coord x.val) :=
      opfun_eq_T ha he hTop ((1 / sb a) • expo a.p z.2) (profileOfLog a z.2)
        (fun y => rfl) x
    rw [hop, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    have h0 := DFunLike.congr_fun (sub_eq_zero.mp (congrArg Prod.snd hsys)) (coord x.val)
    change scalar a z.2 (coord x.val) = Real.exp (a.alpha * z.1) * Top (expo a.p z.2) (coord x.val) at h0
    have hbn : BoundaryScalar.boundaryNonlinearity a.p a.q (Real.exp (z.2 (coord x.val))) =
        scalar a z.2 (coord x.val) := by
      change (Real.exp (z.2 (coord x.val))) ^ (2 - a.p) + (Real.exp (z.2 (coord x.val))) ^ (a.q - a.p) =
        expo (2 - a.p) z.2 (coord x.val) + expo (a.q - a.p) z.2 (coord x.val)
      rw [expo_apply, expo_apply, exp_rpow, exp_rpow]
    rw [hbn, h0]
    dsimp only [Λ, R]
    rw [exp_rpow]
    have hsb0 : sb a ≠ 0 := hsb.ne'
    field_simp
  · intro x hx
    rw [profileOfLog_apply]
    have hc1 : coord x.val = ⟨1, zero_le_one, le_rfl⟩ := by
      apply Subtype.ext
      change min ‖x.val‖ 1 = 1
      rw [hx, min_self]
    rw [hc1, hw1, ← exp_rpow, Real.exp_log (Lb_pos ha hp)]
    exact div_self hsb.ne'

theorem ae_scaling_profile (ha : a.IsAdmissible) (hp : 2 < a.p)
    {u : Profile a.N} {z : Z}
    (hueq : u =ᵐ[volume] wave a.N z) :
    ∀ᵐ x ∂ballMeas a.N,
      (u (Real.exp z.1 • x.val)) ^ a.p = sb a * profileOfLog a z.2 x := by
  have hR : 0 < Real.exp z.1 := Real.exp_pos _
  have hsb := sb_pos ha hp
  have hsmul : ∀ᵐ y : Space a.N ∂volume, u (Real.exp z.1 • y) = wave a.N z (Real.exp z.1 • y) := by
    have hq : QuasiMeasurePreserving (fun y : Space a.N => Real.exp z.1 • y) volume volume := by
      refine ⟨(measurable_const_smul (Real.exp z.1)).aemeasurable, ?_⟩
      rw [Measure.map_addHaar_smul _ hR.ne']
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact hq.ae_eq_comp hueq
  have h1 : ∀ᵐ y ∂Spectral079.coreMeasure a.N 1,
      u (Real.exp z.1 • y) = wave a.N z (Real.exp z.1 • y) :=
    ae_restrict_of_ae hsmul
  have h2 : ∀ᵐ y ∂Spectral079.coreMeasure a.N 1, y ∈ ball (0 : Space a.N) 1 :=
    ae_restrict_mem measurableSet_ball
  have hball : ∀ᵐ y ∂Spectral079.coreMeasure a.N 1,
      (u (Real.exp z.1 • y)) ^ a.p = sb a * (Real.exp (a.p * z.2 (coord y)) / sb a) :=
    (h1.and h2).mono fun y ⟨hy, hyb⟩ => by
      have hyR : Real.exp z.1 • y ∈ ball (0 : Space a.N) (Real.exp z.1) := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
        exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hyb)
      rw [hy, wave_in z hyR, index, inv_smul_smul₀ hR.ne', exp_rpow, mul_div_cancel₀ _ hsb.ne']
  exact (ae_ballMeas_of_ae_ball ha.1 hball).mono fun x hx => by
    rw [profileOfLog_apply]
    exact hx

theorem continuous_core_equiv (ha : a.IsAdmissible) (hp : 2 < a.p)
    {e : Space a.N} (he : ‖e‖ = 1) {Top : E →L[ℝ] E} (hTop : Samples a e Top)
    {z₀ : Z} (hz₀ : z₀ ∈ lifted a) (hcore : Core a (wave a.N z₀) (Real.exp z₀.1)) :
    let R := Real.exp z₀.1
    let Λ := R ^ a.alpha * sb a / bval a
    let h := profileOfLog a z₀.2
    ∃ T : radSubmodule a.N ≃L[ℝ] radSubmodule a.N,
      ∀ (z : radSubmodule a.N) (x : UnitBall a.N),
        (T z).val x = (sb a / bval a) * ellfun a (sb a * h x) * z.val x - Λ * opfun a z.val x := by
  intro R Λ h
  have hR : 0 < R := Real.exp_pos _
  have hsb := sb_pos ha hp
  have hb := bval_pos ha hp
  have hL := Endpoint.jumpValue_pos hp ha.q_gt_p
  have hbal := Endpoint.jumpValue_power hp ha.q_gt_p
  have hdiag_cont : Continuous (fun r : Segment => (sb a / bval a) * ellfun a (Real.exp (a.p * z₀.2 r))) := by
    have hexp : Continuous (fun r : Segment => Real.exp (a.p * z₀.2 r)) :=
      Real.continuous_exp.comp (continuous_const.mul z₀.2.continuous)
    have hpos : ∀ r : Segment, Real.exp (a.p * z₀.2 r) ≠ 0 := fun _ => (Real.exp_pos _).ne'
    have hell : Continuous (fun r : Segment => ellfun a (Real.exp (a.p * z₀.2 r))) :=
      (continuous_const.mul (hexp.rpow_const fun r => Or.inl (hpos r))).add
        (continuous_const.mul (hexp.rpow_const fun r => Or.inl (hpos r)))
    exact continuous_const.mul hell
  let D : E := ⟨fun r => (sb a / bval a) * ellfun a (Real.exp (a.p * z₀.2 r)), hdiag_cont⟩
  have hD_pos : ∀ r : Segment, 0 < D r := by
    intro r
    change 0 < (sb a / bval a) * ellfun a (Real.exp (a.p * z₀.2 r))
    rw [← exp_rpow, ellfun_eq_diag]
    exact mul_pos (div_pos hsb hb) (Spectral079.diag_pos hp ha.q_gt_p hL hbal (wave_floor hp hz₀ r))
  let L_E : E →L[ℝ] E := ContinuousLinearMap.mul ℝ E D - Λ • Top
  have hcomp : IsCompactOperator (Λ • Top) := (compact_T ha he hTop).smul Λ
  have hinj : ∀ f : E, D * f = (Λ • Top) f → f = 0 := by
    intro f hf
    let fn : Profile a.N := fun x => f (index R x)
    let μ := Spectral079.coreMeasure a.N R
    have : IsFiniteMeasure μ := ⟨by
      simpa only [μ, Spectral079.coreMeasure, Measure.restrict_apply_univ] using
        (measure_ball_lt_top (μ := volume) (x := (0 : Space a.N)) (r := R))⟩
    have fm : MemLp fn 2 μ :=
      MemLp.of_bound (f.continuous.comp (index_cont R)).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun x => f.norm_coe_le_norm (index R x))
    have fr : ∃ F : ℝ → ℝ, ∀ᵐ x ∂μ, fn x = F ‖x‖ := by
      refine ⟨fun t => f (index R (t • e)), Eventually.of_forall ?_⟩
      intro x
      dsimp only [fn]
      apply congrArg f
      apply Subtype.ext
      change min ‖R⁻¹ • x‖ 1 = min ‖R⁻¹ • (‖x‖ • e)‖ 1
      rw [norm_smul, norm_smul, norm_smul, he, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
    have hker : ∀ᵐ x ∂μ, Spectral079.diag a.p a.q (wave a.N z₀ x) * fn x =
        ∫ y, rieszKernel a.N a.alpha (x - y) * fn y ∂μ := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx'
      have hx : x ∈ ball (0 : Space a.N) (Real.exp z₀.1) := hx'
      have heq := DFunLike.congr_fun hf (index R x)
      change (sb a / bval a) * ellfun a (Real.exp (a.p * z₀.2 (index R x))) * f (index R x) =
        Λ * Top f (index R x) at heq
      rw [← exp_rpow, ellfun_eq_diag] at heq
      dsimp only [fn, μ]
      rw [wave_in z₀ hx, conv_eval ha he hTop hR f hx']
      have hfac : 0 < sb a / bval a := div_pos hsb hb
      have hΛ : Λ = (sb a / bval a) * R ^ a.alpha := by dsimp [Λ]; ring
      rw [hΛ, mul_assoc, mul_assoc] at heq
      exact mul_left_cancel₀ hfac.ne' heq
    have hfn0 := core_injective hcore fn fm fr hker
    have hf0 : ∀ r, f r = 0 :=
      forall_of_ae ha.1 hR (P := fun r => f r = 0)
        (isClosed_eq f.continuous continuous_const) hfn0
    ext r
    exact hf0 r
  have hbij : Function.Bijective L_E :=
    fredholm D (fun r => (hD_pos r).ne') (Λ • Top) hcomp hinj
  let e_E : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L_E
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨(radEquiv he).symm.trans (e_E.trans (radEquiv he)), fun z x => ?_⟩
  change (L_E ((radEquiv he).symm z)) (coord x.val) = _
  change (sb a / bval a) * ellfun a (Real.exp (a.p * z₀.2 (coord x.val))) *
      ((radEquiv he).symm z (coord x.val)) - Λ * Top ((radEquiv he).symm z) (coord x.val) = _
  have hzx : (radEquiv he).symm z (coord x.val) = z.val x := by
    have h1 := congrArg (fun w : radSubmodule a.N => w.val x) ((radEquiv he).apply_symm_apply z)
    exact h1
  have hsbh : sb a * h x = Real.exp (a.p * z₀.2 (coord x.val)) := by
    dsimp only [h]
    rw [profileOfLog_apply, mul_div_cancel₀ _ hsb.ne']
  have hop : opfun a z.val x = Top ((radEquiv he).symm z) (coord x.val) :=
    opfun_eq_T ha he hTop ((radEquiv he).symm z) z.val (fun y => by
      have h1 := congrArg (fun w : radSubmodule a.N => w.val y) ((radEquiv he).apply_symm_apply z)
      exact h1.symm) x
  rw [hzx, hsbh, hop]

end Representation

end Tf079Part02
