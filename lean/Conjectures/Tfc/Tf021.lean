import Mathlib
import Conjectures.Tfc.Tf021.HeightLayers

/- TF-021. Compare normalized radial densities by a power mean of their
   height slopes. Slicing a ball gives the weighted concavity of the kernel.
   Flattening the initial interval realizes the linear part of the relaxed cost.
   The comparison works for all dimensions and q ≥ p (2 - α/N).
   References: project notes TF-019 and TF-021 (pressure at the jump),
   and the verified TFC height and ball layers library. -/

section
noncomputable section

namespace TF21Ground
open TF21Layer
open TfcTf000 TfcTf000.P2Mass TfcTf000.RadialBoundary
open TfcTf000.OriginalPositiveInverse MeasureTheory Set
open scoped ENNReal Topology

theorem primitive_eq_height {P : Parameters} {σ : Profile P.N} (hsigma : GoodDensity P σ)
    {s : ℝ} (hs : s ∈ Icc 0 1) : curvePrimitive (unitSlope σ) s = height σ s := by
  calc
    _ = ∫ a in Ioo (0 : ℝ) s, heightSlope σ a := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      exact indicator_of_mem (show a ∈ Ioo (0 : ℝ) 1 from ⟨ha.1,ha.2.trans_le hs.2⟩) _
    _ = ∫ a in (0 : ℝ)..s, heightSlope σ a := by
      rw [intervalIntegral.integral_of_le hs.1,integral_Ioc_eq_integral_Ioo]
    _ = height σ s := TF21Layer.Jump.heightSlope_primitive hsigma.dom hsigma.cont hsigma.meas
      (hsigma.nn 0) hsigma.top hsigma.levels hs

theorem primitive_lt_peak {P : Parameters} {σ : Profile P.N} (hsigma : GoodDensity P σ)
    {s : ℝ} (hs : s ∈ Ioo 0 1) : curvePrimitive (unitSlope σ) s < σ 0 := by
  rw [primitive_eq_height hsigma ⟨hs.1.le,hs.2.le⟩]
  exact (TF21Layer.Jump.height_mem_open hsigma.dom hsigma.cont (hsigma.nn 0) hsigma.top hs).2

private theorem potential_by_norm {P : Parameters} {u : Profile P.N}
    (hu : IsGroundState P u) (w : WeakRadialWitness u) {x y : Space P.N}
    (h : ‖x‖ < ‖y‖) : potential P u y < potential P u x := by
  let i : Fin P.N := ⟨0,hu.isAdmissible.N_pos⟩
  let θ := ReflectionCenter.axis i
  have hθ : ‖θ‖ = 1 := ReflectionCenter.axis_norm i
  have hn (z : Space P.N) : ‖‖z‖ • θ‖ = ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),hθ,mul_one]
  rw [original_potential_same_norm hu.isSolution hu.isAdmissible w (hn y).symm,
    original_potential_same_norm hu.isSolution hu.isAdmissible w (hn x).symm]
  exact ground_potential_strictAntiOn_general hu w hθ (norm_nonneg _) (norm_nonneg _) h

private theorem levels_of_inside_order {N : ℕ} {σ : Profile N} {R : ℝ}
    (hout : ∀ x, R ≤ ‖x‖ → σ x = 0)
    (horder : ∀ x y, ‖x‖ < ‖y‖ → ‖y‖ < R → σ y < σ x) :
    NullPositiveLevels σ := by
  let : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  intro h hh
  by_cases hn : {x | σ x = h}.Nonempty
  · obtain ⟨x,hx⟩ := hn
    change σ x = h at hx
    have hin {z} (hz : σ z = h) : ‖z‖ < R := by
      by_contra! houtside
      exact hh.1.ne' (hz.symm.trans (hout z houtside))
    have hxne : ‖x‖ ≠ 0 := by
      intro hzero
      exact hh.2.ne (hx.symm.trans (congrArg σ (norm_eq_zero.mp hzero)))
    apply measure_mono_null (t := Metric.sphere 0 ‖x‖) _
      (Measure.addHaar_sphere_of_ne_zero (lebesgue N) 0 hxne)
    intro z hz
    change σ z = h at hz
    simp only [Metric.mem_sphere,dist_zero_right]
    rcases lt_trichotomy ‖z‖ ‖x‖ with hl|he|hl
    · have bad := horder z x hl (hin hx)
      exact (lt_irrefl h (by simpa only [hx,hz] using bad)).elim
    · exact he
    · have bad := horder x z hl (hin hz)
      exact (lt_irrefl h (by simpa only [hx,hz] using bad)).elim
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty]

private theorem lp_of_ball_bound {N : ℕ} {σ : Profile N} {R : ℝ}
    (hmeas : Measurable σ) (hnn : ∀ x, 0 ≤ σ x) (hpeak : ∀ x, σ x ≤ σ 0)
    (hout : ∀ x, R ≤ ‖x‖ → σ x = 0) (j : ℝ≥0∞) : MemLp σ j (lebesgue N) := by
  have hfinite : lebesgue N (Metric.ball (0 : Space N) R) ≠ ∞ := by
    unfold lebesgue
    exact measure_ball_lt_top.ne
  apply (memLp_indicator_const j measurableSet_ball.nullMeasurableSet (σ 0) (.inr hfinite)).mono'
    hmeas.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (hnn x)]
  by_cases hx : x ∈ Metric.ball (0 : Space N) R
  · simpa only [indicator_of_mem hx] using hpeak x
  · rw [indicator_of_notMem hx,hout x (by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hx)]

private theorem original_mass_pos {P : Parameters} {u : Profile P.N}
    (hu : IsGroundState P u) (hp : 2 < P.p) : 0 < localLq P.p u := by
  refine lt_of_le_of_ne (localLq_nonneg _ _) ?_
  intro hz
  have hnn : (0 : Profile P.N) ≤ᵐ[lebesgue P.N] absPow P.p u :=
    Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg (u x)) _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn
    (density_integrable hu.isAdmissible hu.isSolution.1 hp)).mp hz.symm
  apply hu.isSolution.2.2.1
  filter_upwards [hae] with x hx
  exact abs_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg (u x))).mp hx).1

theorem groundDensity {P : Parameters} {u : Profile P.N} (hu : IsGroundState P u)
    (hp : 2 < P.p) (w : WeakRadialWitness u) :
    ∃ t : ℝ, 0 < t ∧ ∃ σ : Profile P.N, GoodDensity P σ ∧
      (∀ᵐ x ∂lebesgue P.N, σ x = |dilate t u x| ^ P.p) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, curvePrimitive (unitSlope σ) s ≤ σ 0) ∧
      σ 0 = (LargeQ.innerProfile (params := P) w 0 * w.innerTrace w.supportRadius) ^ P.p := by
  classical
  let M := localLq P.p u
  have hM : 0 < M := original_mass_pos hu hp
  let t := M⁻¹ ^ ((P.N : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr hM) _
  have htp : t ^ P.N = M⁻¹ := Real.rpow_inv_natCast_pow (inv_nonneg.mpr hM.le)
    hu.isAdmissible.N_pos.ne'
  let C : Space P.N → Space P.N := fun x => t⁻¹ • x
  let v := jumpGroundRepresentative (params := P) w
  let σ : Profile P.N := fun x => v (C x) ^ P.p
  let R := t * w.supportRadius
  have hR : 0 < R := mul_pos ht (w.supportRadius_pos hu.isAdmissible hu.isSolution hp)
  have hn (x) : ‖C x‖ = ‖x‖ / t := by
    rw [show C x = t⁻¹ • x by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
      div_eq_mul_inv,mul_comm]
  have scaled (x) : ‖C x‖ < w.supportRadius ↔ ‖x‖ < R := by
    rw [hn,div_lt_iff₀ ht,mul_comm w.supportRadius t]
  have hcanonical := ground_canonical_p_gt_two w hu hp
  have hmin (x) (hx : ‖x‖ < w.supportRadius) : BoundaryScalar.jumpValue P.p P.q ≤ v x :=
    hcanonical.2.2.1 x hx
  have heq (x) (hx : ‖x‖ < w.supportRadius) : BoundaryScalar.boundaryNonlinearity P.p P.q (v x) =
      potential P u x := hcanonical.2.2.2 x hx
  have hvout (x) (hx : w.supportRadius ≤ ‖x‖) : v x = 0 := by
    unfold v jumpGroundRepresentative
    exact indicator_of_notMem (by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hx) _
  have hvnn (x) : 0 ≤ v x := by
    by_cases hin : ‖x‖ < w.supportRadius
    · exact (Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p).le.trans (hmin x hin)
    · rw [hvout x (le_of_not_gt hin)]
  have hnn (x) : 0 ≤ σ x := Real.rpow_nonneg (hvnn _) _
  have hout (x) (hx : R ≤ ‖x‖) : σ x = 0 := by
    change (v (C x)) ^ P.p = 0
    rw [hvout _ (le_of_not_gt (fun h => hx.not_gt ((scaled x).mp h))),
      Real.zero_rpow hu.isAdmissible.p_pos.ne']
  have hm := Endpoint.boundary_strictMonoOn_jump_branch hp hu.isAdmissible.q_gt_p
  have hstrict (x y) (hxy : ‖x‖ < ‖y‖) (hy : ‖y‖ < R) : σ y < σ x := by
    have xinside := (scaled x).mpr (hxy.trans hy)
    have yinside := (scaled y).mpr hy
    have ls : ‖C x‖ < ‖C y‖ := by rw [hn,hn]; exact div_lt_div_of_pos_right hxy ht
    apply Real.rpow_lt_rpow (hvnn _) _ hu.isAdmissible.p_pos
    apply (hm.lt_iff_lt (hmin _ yinside) (hmin _ xinside)).mp
    rw [heq _ yinside,heq _ xinside]
    exact potential_by_norm hu w ls
  have hanti (x y) (hxy : ‖x‖ ≤ ‖y‖) : σ y ≤ σ x := by
    by_cases hy : ‖y‖ < R
    · rcases lt_or_eq_of_le hxy with hlt|hs
      · exact (hstrict x y hlt hy).le
      · have xinside := (scaled x).mpr (hs.trans_lt hy)
        have yinside := (scaled y).mpr hy
        have qeq : ‖C y‖ = ‖C x‖ := by rw [hn,hn,hs]
        have hv : v (C y) = v (C x) := by
          apply hm.injOn (hmin _ yinside) (hmin _ xinside)
          rw [heq _ yinside,heq _ xinside]
          exact original_potential_same_norm hu.isSolution hu.isAdmissible w qeq
        change v (C y)^P.p ≤ v (C x)^P.p
        rw [hv]
    · rw [hout y (le_of_not_gt hy)]
      exact hnn x
  have hpeak (x) : σ x ≤ σ 0 := hanti 0 x (by simp)
  have hcontC : Continuous C := by dsimp only [C]; fun_prop
  have hmap : MapsTo C (Metric.ball 0 R) (Metric.ball 0 w.supportRadius) := by
    intro x hx
    simpa only [Metric.mem_ball,dist_zero_right] using (scaled x).mpr
      (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
  have hcont : ContinuousOn σ (Metric.ball 0 R) :=
    (Real.continuous_rpow_const hu.isAdmissible.p_pos.le).comp_continuousOn
      (hcanonical.2.1.comp hcontC.continuousOn hmap)
  have hmeas : Measurable σ := by
    let B := Metric.ball (0 : Space P.N) R
    have hpw : Measurable (B.piecewise σ (fun _ => 0)) :=
      hcont.measurable_piecewise continuousOn_const measurableSet_ball
    have hpweq : B.piecewise σ (fun _ => 0) = σ := by
      funext x
      by_cases hx : x ∈ B
      · simp [piecewise,hx]
      · have hr : R ≤ ‖x‖ := by simpa only [B,Metric.mem_ball,dist_zero_right,not_lt] using hx
        simp [piecewise,hx,hout x hr]
    rwa [hpweq] at hpw
  have hae : ∀ᵐ x ∂lebesgue P.N, σ x = |dilate t u x| ^ P.p := by
    have hh := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space P.N))
      (inv_ne_zero ht.ne')).ae hcanonical.1
    filter_upwards [hh] with x hx
    change u (C x) = v (C x) at hx
    change v (C x) ^ P.p = |u (C x)| ^ P.p
    rw [hx,abs_of_nonneg (hvnn _)]
  have hmass : ∫ x, σ x ∂lebesgue P.N = 1 := by
    calc
      _ = localLq P.p (dilate t u) := integral_congr_ae hae
      _ = t ^ P.N * M := localLq_dilate P.p u ht
      _ = 1 := by rw [htp,inv_mul_cancel₀ hM.ne']
  have hlp := lp_of_ball_bound hmeas hnn hpeak hout
  have hgood : GoodDensity P σ := ⟨⟨Filter.Eventually.of_forall hnn,memLp_one_iff_integrable.mp (hlp 1),
      hmass,hlp _⟩,hmeas,hcont.continuousAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hR)),levels_of_inside_order hout hstrict,hnn,hpeak,hanti,
      R,hR,hout,hcont⟩
  refine ⟨t,ht,σ,hgood,hae,fun s hs => (primitive_lt_peak hgood hs).le,?_⟩
  apply congrArg (fun a : ℝ => a ^ P.p)
  have hz : (0 : Space P.N) ∈ Metric.ball 0 w.supportRadius :=
    Metric.mem_ball_self (w.supportRadius_pos hu.isAdmissible hu.isSolution hp)
  rw [(w.jump_law_of_groundState hu hp).2.1]
  simp only [C,smul_zero,v,jumpGroundRepresentative,indicator_of_mem hz,LargeQ.innerProfile,smul_zero]
  exact (div_mul_cancel₀ _ (Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p).ne').symm

end TF21Ground
end
end

section
noncomputable section
open MeasureTheory Set TfcTf000 TfcTf000.P2Mass
namespace TF21

def pm (b x y : ℝ) := ((x^b + y^b)/2 : ℝ)^(b⁻¹)

def mix (b : ℝ) (k l : ℝ → ℝ) := fun s => pm b (k s) (l s)

def V (N : ℕ) (α : ℝ) (x : Space N) : ℝ :=
  ∫ y in Metric.ball (0 : Space N) 1, rieszKernel N α (x-y) ∂lebesgue N

def ballD (N : ℕ) (α a b : ℝ) : ℝ :=
  ∫ x, ballLayer N (fun _ => a) 0 x *
    (∫ y, rieszKernel N α (x-y) * ballLayer N (fun _ => b) 0 y ∂lebesgue N) ∂lebesgue N

def cut (t c : ℝ) (k : ℝ → ℝ) : ℝ → ℝ := fun s => if s < t then c else k s

def pressure (p q T x : ℝ) := ((max T x)^(2/p-1) + (max T x)^(q/p-1))/p

def cost (p q : ℝ) (x : ℝ) := x^(2/p)/2+x^(q/p)/q

end TF21
end
end

section
open MeasureTheory Set TfcTf000 TfcTf000.P2Mass TF21Layer
namespace TF21

variable {β x y a b : ℝ}

theorem pm_pow (hb : 0 < β) (hx : 0 < x) (hy : 0 < y) :
    (pm β x y)^β = (x^β+y^β)/2 :=
  Real.rpow_inv_rpow (by positivity) hb.ne'

theorem pm_pos (β : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < pm β x y :=
  Real.rpow_pos_of_pos (by positivity) _

theorem pm_mono (hb : 0 < β) (hx : 0 < x) (hy : 0 < y) (hxa : x ≤ a) (hyb : y ≤ b) :
    pm β x y ≤ pm β a b := by
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
    (add_le_add (Real.rpow_le_rpow hx.le hxa hb.le) (Real.rpow_le_rpow hy.le hyb hb.le))
      two_pos.le) (inv_pos.mpr hb).le

theorem pm_same (hb : 0 < β) (hx : 0 < x) : pm β x x = x := by
  rw [pm,add_self_div_two,Real.rpow_rpow_inv hx.le hb.ne']

theorem pm_le (hb : 0 < β) (hb' : β ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    pm β x y ≤ (x+y)/2 := by
  have h := (convexOn_rpow ((one_le_inv₀ hb).mpr hb')).2
    (show x^β ∈ Ici (0:ℝ) by exact (Real.rpow_pos_of_pos hx _).le)
    (show y^β ∈ Ici (0:ℝ) by exact (Real.rpow_pos_of_pos hy _).le)
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,Real.rpow_rpow_inv hx.le hb.ne',Real.rpow_rpow_inv hy.le hb.ne'] at h
  convert h using 1
  · unfold pm; congr 1; ring
  · ring

theorem pm_bound (hb : 0 < β) (hb' : β ≤ 1) (ha : 0 < a) (hd : 0 < b)
    (hx : 0 < x) (hy : 0 < y) :
    pm β x y ≤ (pm β a b * (a^β/(a^β+b^β))/a)*x +
                (pm β a b * (b^β/(a^β+b^β))/b)*y := by
  have hD : 0 < a^β+b^β := by positivity
  have hA := Real.rpow_pos_of_pos ha β
  have hB := Real.rpow_pos_of_pos hd β
  have h := (convexOn_rpow ((one_le_inv₀ hb).mpr hb')).2
    (show (x/a)^β ∈ Ici (0:ℝ) from (Real.rpow_pos_of_pos (by positivity) _).le)
    (show (y/b)^β ∈ Ici (0:ℝ) from (Real.rpow_pos_of_pos (by positivity) _).le)
    (div_pos hA hD).le (div_pos hB hD).le (by rw [←add_div,div_self hD.ne'])
  simp only [smul_eq_mul,Real.rpow_rpow_inv (div_pos hx ha).le hb.ne',
    Real.rpow_rpow_inv (div_pos hy hd).le hb.ne'] at h
  rw [Real.div_rpow hx.le ha.le,Real.div_rpow hy.le hd.le] at h
  have ht := mul_le_mul_of_nonneg_left h (pm_pos β ha hd).le
  convert ht using 1
  · conv_rhs => unfold pm; rw [← Real.mul_rpow (by positivity) (by positivity)]
    unfold pm
    congr 1
    field_simp
  · ring

variable {k l : ℝ → ℝ}

theorem slope_pos (hk : GoodSlope k) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < k s := by
  obtain ⟨_,hp,h⟩ := hk.lower
  exact hp.trans_le (h s hs)

theorem mix_good (hb : 0 < β) (hb' : β ≤ 1) (hk : GoodSlope k) (hl : GoodSlope l) :
    GoodSlope (mix β k l) := by
  obtain ⟨x,hx,hkx⟩ := hk.lower
  obtain ⟨y,hy,hly⟩ := hl.lower
  have hmeas : Measurable (mix β k l) :=
    (((hk.meas.pow_const β).add (hl.meas.pow_const β)).div_const _).pow_const _
  refine ⟨hmeas, ?_, fun _ hu _ hv h => pm_mono hb (slope_pos hk hu) (slope_pos hl hu)
    (hk.mono hu hv h) (hl.mono hu hv h), ?_, _,pm_pos β hx hy,
    fun s hs => pm_mono hb hx hy (hkx s hs) (hly s hs)⟩
  · apply ((hk.int.add hl.int).div_const 2).mono' hmeas.aestronglyMeasurable
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    have h := slope_pos hk hs
    have h' := slope_pos hl hs
    rw [Real.norm_eq_abs, mix, abs_of_pos (pm_pos β h h')]
    exact pm_le hb hb' h h'
  · exact (((hk.cont.rpow_const (fun _ _ => Or.inr hb.le)).add
      (hl.cont.rpow_const (fun _ _ => Or.inr hb.le))).div_const 2).rpow_const
        (fun _ _ => Or.inr (inv_pos.mpr hb).le)

theorem prim_mix (hb : 0 < β) (hb' : β ≤ 1) (hk : GoodSlope k) (hl : GoodSlope l)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    (ha : 0 < curvePrimitive k s) (hd : 0 < curvePrimitive l s) :
    curvePrimitive (mix β k l) s ≤ pm β (curvePrimitive k s) (curvePrimitive l s) := by
  have hsub : Ioo 0 s ⊆ Ioo (0:ℝ) 1 := fun _ h => ⟨h.1,h.2.trans_le hs.2⟩
  let a := curvePrimitive k s
  let b := curvePrimitive l s
  let A := pm β a b * (a^β/(a^β+b^β))/a
  let B := pm β a b * (b^β/(a^β+b^β))/b
  have ik := (hk.int.mono_set hsub).const_mul A
  have il := (hl.int.mono_set hsub).const_mul B
  refine (setIntegral_mono_on ((mix_good hb hb' hk hl).int.mono_set hsub)
    (ik.add il) measurableSet_Ioo (fun z hz => pm_bound hb hb' ha hd
      (slope_pos hk (hsub hz)) (slope_pos hl (hsub hz)))).trans_eq ?_
  simp only [Pi.add_apply,integral_add ik il, integral_const_mul]
  change A*a+B*b = pm β a b
  have hD : 0 < a^β+b^β := add_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hd _)
  change 0 < a at ha
  change 0 < b at hd
  dsimp [A,B]
  field_simp

end TF21
end

section
noncomputable section
namespace TF21
open TF21Layer TfcTf000.P2Mass MeasureTheory Set Filter
open scoped Topology

private theorem prim_deriv {k : ℝ → ℝ} (hk : GoodSlope k) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (curvePrimitive k) (k s) s :=
  curvePrimitive_hasDerivAt hk.meas hk.int hs ((hk.cont s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2))

theorem prim_strict {k : ℝ → ℝ} (hk : GoodSlope k) :
    StrictMonoOn (curvePrimitive k) (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (curvePrimitive_continuousOn hk.int)
  intro s hs
  rw [interior_Icc] at hs
  rw [(prim_deriv hk hs).deriv]
  exact slope_pos hk hs

-- Keep the positive threshold explicit in the common crossing interface.
theorem some_high_difference {k l : ℝ → ℝ} (hk : GoodSlope k) (hl : GoodSlope l)
    {T t r : ℝ} (_hT : 0 < T) (ht : t ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1)
    (ekt : curvePrimitive k t = T) (elr : curvePrimitive l r = T)
    (hk0 : ∀ s ∈ Ioo (0:ℝ) t, k s = T/t) (hl0 : ∀ s ∈ Ioo (0:ℝ) r, l s = T/r)
    (hne : ¬ EqOn k l (Ioo (0:ℝ) 1)) :
    ∃ s ∈ Ioo (0:ℝ) 1, curvePrimitive k s ≠ curvePrimitive l s ∧
      T < max (curvePrimitive k s) (curvePrimitive l s) := by
  by_contra hmiss
  have heq {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
      (hm : T < max (curvePrimitive k s) (curvePrimitive l s)) :
      curvePrimitive k s = curvePrimitive l s := by
    by_contra hne'
    exact hmiss ⟨s,hs,hne',hm⟩
  have hkc {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hh : t < s) : T < curvePrimitive k s := by
    rw [←ekt]
    exact prim_strict hk (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs) hh
  have htc : t = r := by
    rcases lt_trichotomy t r with hh | hh | hh
    · have hi := hkc hr hh
      exact (hi.ne' ((heq hr (hi.trans_le (le_max_left _ _))).trans elr)).elim
    · exact hh
    · have hi : T < curvePrimitive l t := elr ▸
        prim_strict hl (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self ht) hh
      exact (hi.ne (ekt.symm.trans (heq ht (hi.trans_le (le_max_right _ _))))).elim
  subst r
  have hpr {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : curvePrimitive k s = curvePrimitive l s := by
    rcases le_or_gt s t with hb | hb
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      have hua : a ∈ Ioo (0:ℝ) t := ⟨ha.1,ha.2.trans_le hb⟩
      exact (hk0 a hua).trans (hl0 a hua).symm
    · exact heq hs ((hkc hs hb).trans_le (le_max_left _ _))
  apply hne
  intro s hs
  have hh : curvePrimitive l =ᶠ[𝓝 s] curvePrimitive k := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    exact (hpr hy).symm
  exact ((prim_deriv hk hs).congr_of_eventuallyEq hh).unique (prim_deriv hl hs)
end TF21
end
end

section
open TfcTf000 TfcTf000.BoundaryScalar Set
namespace TF21

variable {p q T x y β : ℝ}

theorem jump_data (hp : 2 < p) (hq : p < q) :
    let T := (jumpValue p q)^p
    0 < T ∧ cost p q T = T * pressure p q T T ∧
    p-2 ≤ (q-p)*T^((q-2)/p) := by
  have hj := Endpoint.jumpValue_pos hp hq
  have h := Endpoint.jumpValue_power hp hq
  have hu : 0 < p := by linarith
  have hv : 0 < q := by linarith
  have hd : 0 < q-p := sub_pos.mpr hq
  intro T
  have ht : 0 < T := Real.rpow_pos_of_pos hj _
  have he : T^((q-2)/p) = q*(p-2)/(2*(q-p)) := by
    dsimp [T]
    rw [← Real.rpow_mul hj.le,mul_div_cancel₀ _ hu.ne']
    exact h
  refine ⟨ht, ?_, ?_⟩
  · rw [cost,pressure,max_self,Real.rpow_sub_one ht.ne',Real.rpow_sub_one ht.ne',
      show q/p = 2/p+(q-2)/p by ring,Real.rpow_add ht,he]
    field_simp
    ring
  · rw [he]
    have h' := mul_le_mul_of_nonneg_right (show 2 ≤ q by linarith) (sub_nonneg.mpr hp.le)
    field_simp
    linarith

theorem pressure_mono (hp : 2 < p) (hq : p < q) (ht : 0 < T)
    (hj : p-2 ≤ (q-p)*T^((q-2)/p)) : Monotone (pressure p q T) := by
  have hu : 0 < p := by linarith
  let F := fun x : ℝ => x^(2/p-1)+x^(q/p-1)
  have hF : MonotoneOn F (Ici T) := by
    have hc : ContinuousOn F (Ici T) :=
      (continuousOn_id.rpow_const (fun _ hx => Or.inl (ht.trans_le hx).ne')).add
        (continuousOn_id.rpow_const (fun _ hx => Or.inl (ht.trans_le hx).ne'))
    have hd (z : ℝ) (hz : z ∈ interior (Ici T)) :
        HasDerivAt F ((2/p-1)*z^(2/p-1-1)+(q/p-1)*z^(q/p-1-1)) z := by
      have hv : 0 < z := ht.trans_le (interior_subset hz)
      exact (Real.hasDerivAt_rpow_const (Or.inl hv.ne')).add
        (Real.hasDerivAt_rpow_const (Or.inl hv.ne'))
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) hc (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hv : T ≤ z := interior_subset hz
    have hz0 := ht.trans_le hv
    rw [(hd z hz).deriv,show q/p-1-1=2/p-1-1+(q-2)/p by ring,Real.rpow_add hz0]
    have h := hj.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.le hv (div_nonneg (by linarith) hu.le)) (sub_nonneg.mpr hq.le))
    have h' : 0 ≤ (2/p-1)+(q/p-1)*z^((q-2)/p) := by field_simp; linarith
    convert mul_nonneg h' (Real.rpow_pos_of_pos hz0 (2/p-1-1)).le using 1
    ring
  exact fun _ _ he => div_le_div_of_nonneg_right (hF (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _))
    (max_le_max_left _ he)) hu.le

private lemma neg_strict {r : ℝ} (hr : r < 0) :
    StrictConvexOn ℝ (Ioi 0) (fun x : ℝ => x^r) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
  · exact continuousOn_id.rpow_const (fun _ hx => Or.inl (ne_of_gt hx))
  intro x hx
  change 0 < deriv (deriv (fun x : ℝ => x^r)) x
  rw [Real.deriv_rpow_const', deriv_const_mul_field, Real.deriv_rpow_const]
  exact mul_pos_of_neg_of_neg hr (mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hx _))

theorem press_pair (hp : 2 < p) (hq : p < q) (hb : 0 < β) (hm : 1+β ≤ q/p)
    (ht : 0 < T) (hj : p-2 ≤ (q-p)*T^((q-2)/p))
    (hx : 0 < x) (hy : 0 < y) {z : ℝ} (hz : z ≤ pm β x y) :
    pressure p q T z ≤ (pressure p q T x+pressure p q T y)/2 ∧
    (x ≠ y → T < max x y → pressure p q T z < (pressure p q T x+pressure p q T y)/2) := by
  have hu : 0 < p := by linarith
  let X := max T x
  let Y := max T y
  have hX : 0 < X := ht.trans_le (le_max_left _ _)
  have hY : 0 < Y := ht.trans_le (le_max_left _ _)
  have hv := pressure_mono hp hq ht hj
    (hz.trans (pm_mono hb hx hy (le_max_right T x) (le_max_right T y)))
  have ht' : T ≤ pm β X Y := (pm_same hb ht).symm.le.trans
    (pm_mono hb ht ht (le_max_left _ _) (le_max_left _ _))
  by_cases he : X=Y
  · change pressure p q T z ≤ pressure p q T (pm β X Y) at hv
    rw [he,pm_same hb hY] at hv
    constructor
    · unfold pressure at *
      rw [max_eq_right (show T≤Y from le_max_left _ _)] at hv
      change _ ≤ ((X^_+X^_)/p+(Y^_+Y^_)/p)/2
      rwa [he,add_self_div_two]
    · intro hne hmax
      unfold X Y at he
      rcases lt_max_iff.mp hmax with h|h <;> grind
  have ha : β⁻¹*(2/p-1)<0 := mul_neg_of_pos_of_neg (inv_pos.mpr hb)
    (sub_neg.mpr ((div_lt_one hu).mpr hp))
  have hd : 1 ≤ β⁻¹*(q/p-1) := (le_inv_mul_iff₀ hb).mpr (by linarith)
  have h1 := (neg_strict ha).2 (show X^β ∈ Ioi (0:ℝ) from Real.rpow_pos_of_pos hX _)
    (show Y^β ∈ Ioi (0:ℝ) from Real.rpow_pos_of_pos hY _)
    (fun h => he (by rw [← Real.rpow_rpow_inv hX.le hb.ne', h, Real.rpow_rpow_inv hY.le hb.ne'])) (show (0:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  have h2 := (convexOn_rpow hd).2 (show X^β ∈ Ici (0:ℝ) from (Real.rpow_pos_of_pos hX _).le)
    (show Y^β ∈ Ici (0:ℝ) from (Real.rpow_pos_of_pos hY _).le)
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  have heq : 1/2 * X^β+1/2 * Y^β = (X^β+Y^β)/2 := by ring
  have hnn : 0 ≤ (X^β+Y^β)/2 := by positivity
  simp only [smul_eq_mul,heq,Real.rpow_mul hnn,Real.rpow_mul (Real.rpow_pos_of_pos hX β).le,
    Real.rpow_mul (Real.rpow_pos_of_pos hY β).le,Real.rpow_rpow_inv hX.le hb.ne',
    Real.rpow_rpow_inv hY.le hb.ne'] at h1 h2
  suffices hlt : pressure p q T z < (pressure p q T x+pressure p q T y)/2 from
    ⟨hlt.le,fun _ _ => hlt⟩
  refine lt_of_le_of_lt hv ?_
  unfold pressure
  rw [max_eq_right ht',←add_div,div_right_comm]
  apply div_lt_div_of_pos_right _ hu
  change (pm β X Y)^(2/p-1)+(pm β X Y)^(q/p-1) <
    ((X^(2/p-1)+X^(q/p-1))+(Y^(2/p-1)+Y^(q/p-1)))/2
  unfold pm
  linarith only [h1,h2]

end TF21
end

section
open Set MeasureTheory TfcTf000 TfcTf000.P2Mass TF21Layer
namespace TF21

theorem cost_lt {p q β : ℝ} (hp : 2 < p) (hq : p < q) (hb : 0 < β)
    (hb' : β ≤ 1) (hm : 1+β ≤ q/p)
    {k l : ℝ → ℝ} (hk : GoodSlope k) (hl : GoodSlope l)
    {T t r : ℝ} (hT : 0 < T) (hj : p-2 ≤ (q-p)*T^((q-2)/p))
    (ht : t ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1)
    (ekt : curvePrimitive k t = T) (elr : curvePrimitive l r = T)
    (hk0 : ∀ s ∈ Ioo (0:ℝ) t, k s = T/t) (hl0 : ∀ s ∈ Ioo (0:ℝ) r, l s = T/r)
    (hne : ¬ EqOn k l (Ioo (0:ℝ) 1)) :
    (∫ s in Ioo (0:ℝ) 1, pressure p q T (curvePrimitive (mix β k l) s)) <
      ((∫ s in Ioo (0:ℝ) 1, pressure p q T (curvePrimitive k s))+
       (∫ s in Ioo (0:ℝ) 1, pressure p q T (curvePrimitive l s)))/2 := by
  let j := mix β k l
  have h := mix_good hb hb' hk hl
  let F (u : ℝ → ℝ) (s : ℝ) := pressure p q T (curvePrimitive u s)
  let G (s : ℝ) := (F k s + F l s)/2
  have fc {u : ℝ → ℝ} (hu : GoodSlope u) : ContinuousOn (F u) (Icc (0:ℝ) 1) := by
    have hc := (continuousOn_const (c:=T)).sup (curvePrimitive_continuousOn hu.int)
    have hv (s : ℝ) : max T (curvePrimitive u s) ≠ 0 := (hT.trans_le (le_max_left _ _)).ne'
    exact ((hc.rpow_const (fun s _ => Or.inl (hv s))).add
      (hc.rpow_const (fun s _ => Or.inl (hv s)))).div_const p
  have fi {u : ℝ → ℝ} (hu : GoodSlope u) : IntegrableOn (F u) (Ioo (0:ℝ) 1) :=
    (fc hu).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have gi : IntegrableOn G (Ioo (0:ℝ) 1) := ((fi hk).add (fi hl)).div_const 2
  have pos {u : ℝ → ℝ} (hu : GoodSlope u) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
      0 < curvePrimitive u s := by
    simpa only [curvePrimitive_zero] using prim_strict hu (left_mem_Icc.mpr zero_le_one)
      (Ioo_subset_Icc_self hs) hs.1
  have pair (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :=
    press_pair hp hq hb hm hT hj (pos hk hs) (pos hl hs)
      (prim_mix hb hb' hk hl ⟨hs.1,hs.2.le⟩ (pos hk hs) (pos hl hs))
  have he : F j ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] G := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    exact (pair s hs).1
  have hlt : (∫ s in Ioo (0:ℝ) 1, F j s) < ∫ s in Ioo (0:ℝ) 1, G s := by
    refine (integral_mono_ae (fi h) gi he).lt_of_ne ?_
    intro heq
    have eqfg := Measure.eqOn_open_of_ae_eq (μ:=volume)
      ((integral_eq_iff_of_ae_le (fi h) gi he).1 heq) isOpen_Ioo
      ((fc h).mono Ioo_subset_Icc_self)
      ((((fc hk).add (fc hl)).div_const 2).mono Ioo_subset_Icc_self)
    obtain ⟨s,hs,hn,hh⟩ := some_high_difference hk hl hT ht hr ekt elr hk0 hl0 hne
    exact ((pair s hs).2 hn hh).ne (eqfg hs)
  unfold G at hlt
  rw [integral_div,integral_add (fi hk) (fi hl)] at hlt
  exact hlt

theorem mix_cross {β T t r : ℝ} (hb : 0 < β) (hb' : β ≤ 1)
    {k l : ℝ → ℝ} (hk : GoodSlope k) (hl : GoodSlope l) (hT : 0 < T)
    (ht : t ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1)
    (hk0 : ∀ s ∈ Ioo (0:ℝ) t, k s = T/t) (hl0 : ∀ s ∈ Ioo (0:ℝ) r, l s = T/r) :
    ∃ u ∈ Ioo (0:ℝ) 1, curvePrimitive (mix β k l) u = T := by
  have low {f : ℝ → ℝ} (hf : GoodSlope f) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
      (hf0 : ∀ s ∈ Ioo (0:ℝ) a, f s = T/a) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
      T/a ≤ f s := by
    obtain ⟨v,hv,hvs⟩ := exists_between (lt_min hs.1 ha.1)
    rw [← hf0 v ⟨hv,(lt_min_iff.mp hvs).2⟩]
    exact hf.mono ⟨hv, hvs.trans_le ((min_le_left _ _).trans hs.2.le)⟩ hs (lt_min_iff.mp hvs).1.le
  let D := min (T/t) (T/r)
  have hD : T < D := lt_min ((lt_div_iff₀ ht.1).mpr (mul_lt_of_lt_one_right hT ht.2))
    ((lt_div_iff₀ hr.1).mpr (mul_lt_of_lt_one_right hT hr.2))
  have h := mix_good hb hb' hk hl
  have H : T < curvePrimitive (mix β k l) 1 := by
    apply hD.trans_le
    have H := setIntegral_mono_on (integrableOn_const (C:=D) (by simp [Real.volume_Ioo]))
      h.int measurableSet_Ioo (fun s hs => (pm_same hb (hT.trans hD)).symm.le.trans
        (pm_mono hb (hT.trans hD) (hT.trans hD) ((min_le_left _ _).trans (low hk ht hk0 hs))
          ((min_le_right _ _).trans (low hl hr hl0 hs))))
    simpa [setIntegral_const,Real.volume_real_Ioo_of_le,curvePrimitive] using H
  exact intermediate_value_Ioo zero_le_one (curvePrimitive_continuousOn h.int)
    (show T ∈ Ioo _ _ from ⟨by rw [curvePrimitive_zero]; exact hT,H⟩)

end TF21
end

section
noncomputable section
namespace TF21
open TF21Layer TfcTf000 TfcTf000.P2Mass TfcTf000.RadialBoundary
open TfcTf000.BoundaryScalar TfcTf000.LargeQ TfcTf000.OriginalPositiveInverse
open MeasureTheory Set Filter

private theorem jump_lt_peak {P : Parameters} {u : Profile P.N} (hu : IsGroundState P u)
    (hp : 2 < P.p) (w : WeakRadialWitness u) : jumpValue P.p P.q <
      innerProfile (params:=P) w 0 * w.innerTrace w.supportRadius := by
  let e := ReflectionCenter.axis (⟨0,hu.isAdmissible.N_pos⟩ : Fin P.N)
  have he : ‖e‖ = 1 := ReflectionCenter.axis_norm _
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hj := (w.jump_law_of_groundState hu hp).2.1
  have hjp := Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have h0 : (0 : Space P.N) ∈ closedUnitBall P.N := by simp [closedUnitBall]
  have he' : e ∈ closedUnitBall P.N := by simp [closedUnitBall,he]
  obtain ⟨hfloor,hc⟩ := innerProfile_floor_and_equation w hu hp h0
  have hb := (innerProfile_floor_and_equation w hu hp he').2
  rw [innerProfile_eq_one_on_sphere w hu hp he, mul_one] at hb
  rw [smul_zero] at hc
  have hv := ground_potential_strictAntiOn_general hu w he (show (0:ℝ) ≤ 0 from le_rfl)
    hR.le hR
  dsimp only at hv
  rw [zero_smul, ← hc, ← hb] at hv
  have hscale : jumpValue P.p P.q ≤ jumpValue P.p P.q * innerProfile (params:=P) w 0 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfloor hjp.le
  rw [hj,mul_comm]
  apply (Endpoint.boundary_strictMonoOn_jump_branch hp hu.isAdmissible.q_gt_p).lt_iff_lt
    (Set.mem_Ici.mpr (le_refl (jumpValue P.p P.q))) (Set.mem_Ici.mpr hscale) |>.mp
  exact hv

private theorem value_gap {P : Parameters} {u : Profile P.N} (hu : IsGroundState P u)
    (hp : 2 < P.p) (w : WeakRadialWitness u) {l : ℝ} (hl : 0 < l)
    {σ : Profile P.N} (hσ : ∀ᵐ x ∂lebesgue P.N, σ x = |dilate l u x|^P.p) :
    ∀ᵐ x ∂lebesgue P.N, σ x = 0 ∨ (jumpValue P.p P.q)^P.p ≤ σ x := by
  have hc := ground_canonical_p_gt_two w hu hp
  have hcanon := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space P.N))
    (inv_ne_zero hl.ne')).ae hc.1
  have hj := Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  filter_upwards [hσ,hcanon] with x hx hy
  let y := l⁻¹ • x
  change u y = jumpGroundRepresentative (params:=P) w y at hy
  change σ x = |u y|^P.p at hx
  by_cases hin : ‖y‖ < w.supportRadius
  · right
    have hmin := hc.2.2.1 y hin
    rw [hx,hy,abs_of_nonneg (hj.le.trans hmin)]
    exact Real.rpow_le_rpow hj.le hmin hu.isAdmissible.p_pos.le
  · left
    have hout : y ∉ Metric.ball 0 w.supportRadius := by simpa using hin
    rw [hx,hy,jumpGroundRepresentative,indicator_of_notMem hout,abs_zero,
      Real.zero_rpow hu.isAdmissible.p_pos.ne']

private theorem flat_crossing {P : Parameters} {σ : Profile P.N} (hσ : GoodDensity P σ)
    {T : ℝ} (hT : 0 < T) (hpeak : T < σ 0)
    (hgap : ∀ᵐ x ∂lebesgue P.N, σ x = 0 ∨ T ≤ σ x) :
    ∃ t ∈ Ioo (0:ℝ) 1, curvePrimitive (unitSlope σ) t = T ∧
      ∀ s ∈ Ioo (0:ℝ) t, unitSlope σ s = T/t := by
  let t := heightMass σ T
  have hmono := TF21Layer.Jump.heightMass_strictMonoOn hσ.dom.2.1 hσ.cont
  have hTmem : T ∈ Icc 0 (σ 0) := ⟨hT.le,hpeak.le⟩
  have ht0 : 0 < t := by
    have hh := hmono (show (0:ℝ) ∈ Icc 0 (σ 0) from ⟨le_rfl,hσ.nn 0⟩) hTmem hT
    rwa [heightMass_zero hσ.dom] at hh
  have ht1 : t < 1 := by
    have hh := hmono hTmem (show σ 0 ∈ Icc 0 (σ 0) from ⟨hσ.nn 0,le_rfl⟩) hpeak
    rwa [heightMass_at_upper_bound hσ.dom (Eventually.of_forall hσ.top)] at hh
  have he : height σ t = T := TF21Layer.Jump.height_heightMass hσ.dom hσ.cont hTmem
  have hpr : curvePrimitive (unitSlope σ) t = T :=
    (TF21Ground.primitive_eq_height hσ ⟨ht0.le,ht1.le⟩).trans he
  let c := ((lebesgue P.N).real {x | 0 < σ x})⁻¹
  have hf (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) : unitSlope σ s = c := by
    have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans ht1⟩
    have hy := (TF21Layer.Jump.height_mem_open hσ.dom hσ.cont (hσ.nn 0) hσ.top hs').1
    have hx := TF21Layer.Jump.height_strictMonoOn hσ.dom hσ.cont (hσ.nn 0) hσ.top
      ⟨hs.1.le,hs'.2.le⟩ ⟨ht0.le,ht1.le⟩ hs.2
    rw [he] at hx
    have hsets : {x | height σ s < σ x} =ᵐ[lebesgue P.N] {x | 0 < σ x} := by
      filter_upwards [hgap] with x hgapx
      constructor
      · exact hy.trans
      · intro hz
        rcases hgapx with hzero | hgood
        · exact (hz.ne' hzero).elim
        · exact hx.trans_le hgood
    unfold unitSlope
    rw [indicator_of_mem hs']
    unfold heightSlope c
    simp only [measureReal_def,measure_congr hsets]
  have hprod : t*c = T := by
    calc
      t*c = ∫ _ in Ioo (0:ℝ) t, c := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le ht0.le, sub_zero, smul_eq_mul]
      _ = curvePrimitive (unitSlope σ) t :=
        setIntegral_congr_fun measurableSet_Ioo (fun a ha => (hf a ha).symm)
      _ = T := hpr
  refine ⟨t,⟨ht0,ht1⟩,hpr,fun s hs => (hf s hs).trans ?_⟩
  exact (eq_div_iff ht0.ne').mpr ((mul_comm c t).trans hprod)

theorem ground_layers {P : Parameters} {u : Profile P.N} (hu : IsGroundState P u)
    (hp : 2 < P.p) (w : WeakRadialWitness u) :
    ∃ l : ℝ, 0 < l ∧ ∃ k : ℝ → ℝ, GoodSlope k ∧
      (∀ᵐ x ∂lebesgue P.N, layerCurve P.N k x = |dilate l u x|^P.p) ∧
      (∀ s ∈ Ioo (0:ℝ) 1, curvePrimitive k s ≤
        (innerProfile (params:=P) w 0 * w.innerTrace w.supportRadius)^P.p) ∧
      ∃ t ∈ Ioo (0:ℝ) 1, curvePrimitive k t = (jumpValue P.p P.q)^P.p ∧
        ∀ s ∈ Ioo (0:ℝ) t, k s = (jumpValue P.p P.q)^P.p/t := by
  obtain ⟨l,hl,σ,hσ,hσu,hmax,hpeak⟩ := TF21Ground.groundDensity hu hp w
  obtain ⟨hk,he⟩ := TF21Layer.layer_rep hu.isAdmissible.1 hσ
  have hj := Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  refine ⟨l,hl,unitSlope σ,hk,he.trans hσu,
    fun s hs => (hmax s hs).trans_eq hpeak, flat_crossing hσ (Real.rpow_pos_of_pos hj _) ?_
    (value_gap hu hp w hl hσu)⟩
  rw [hpeak]
  exact Real.rpow_lt_rpow hj.le (jump_lt_peak hu hp w) hu.isAdmissible.p_pos
end TF21
end
end

section
noncomputable section
namespace TF21
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set Filter
open scoped ENNReal

theorem lift_any {P : Parameters} (hP : P.IsAdmissible) (hp : 2 < P.p)
    {k : ℝ → ℝ} (hk : Measurable k) (hi : IntegrableOn k (Ioo (0:ℝ) 1))
    {L : ℝ} (hL : 0 < L) (hlower : ∀ s ∈ Ioo (0:ℝ) 1, L ≤ k s) : ∃ w : Profile P.N,
      AdmissibleFunction P w ∧ NonzeroAE w ∧
        (∀ᵐ x ∂lebesgue P.N, layerCurve P.N k x = |w x| ^ P.p) := by
  classical
  let _ : IsFiniteMeasureOnCompacts (lebesgue P.N) := by unfold lebesgue; infer_instance
  let σ := layerCurve P.N k
  let H := ∫ s in Ioo (0:ℝ) 1, k s
  let w : Profile P.N := fun x => σ x ^ P.p⁻¹
  let B := Metric.ball (0 : Space P.N) (ballRadius P.N L)
  have hpp : 0 < P.p := by linarith
  have hb := layerCurve_bounds_and_support (N := P.N) hk hi hL hlower
  have dom := layerCurve_densityDomain (params := P) hP.1 hk hi hL hlower
  have hw_nn (x : Space P.N) : 0 ≤ w x := Real.rpow_nonneg (hb x).1 _
  have hw_meas : AEStronglyMeasurable w (lebesgue P.N) :=
    (dom.2.1.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
  have hw_mem (p : ℝ≥0∞) : MemLp w p (lebesgue P.N) := by
    have hc := memLp_indicator_const (μ := lebesgue P.N) p (s := B)
      measurableSet_ball.nullMeasurableSet (H ^ P.p⁻¹) (Or.inr measure_ball_lt_top.ne)
    apply hc.mono' hw_meas
    apply Eventually.of_forall
    intro x
    change ‖w x‖ ≤ B.indicator (fun _ => H ^ P.p⁻¹) x
    rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn x)]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact Real.rpow_le_rpow (hb x).1 (hb x).2.1 (inv_nonneg.mpr hpp.le)
    · rw [indicator_of_notMem hx]
      change (layerCurve P.N k x) ^ P.p⁻¹ ≤ 0
      rw [(hb x).2.2 hx,Real.zero_rpow (inv_ne_zero hpp.ne')]
  have hpow (x : Space P.N) : σ x = |w x| ^ P.p := by
    rw [abs_of_nonneg (hw_nn x)]
    change σ x = (σ x ^ P.p⁻¹) ^ P.p
    rw [← Real.rpow_mul (hb x).1,inv_mul_cancel₀ hpp.ne',Real.rpow_one]
  refine ⟨w, ⟨hw_mem _,hw_mem _⟩, ?_, Eventually.of_forall hpow⟩
  intro he
  have hzero : ∀ᵐ x ∂lebesgue P.N, σ x = 0 := by
    filter_upwards [he] with x hx
    change w x = 0 at hx
    rw [hpow,hx,abs_zero,Real.zero_rpow hpp.ne']
  have hz := integral_eq_zero_of_ae hzero
  have hmass : (∫ x, σ x ∂lebesgue P.N) = 1 := dom.2.2.1
  linarith

theorem layer_power_integrable (N : ℕ) {k : ℝ → ℝ} (hk : Measurable k)
    (hi : IntegrableOn k (Ioo (0:ℝ) 1)) {L : ℝ} (hL : 0 < L)
    (hl : ∀ s ∈ Ioo (0:ℝ) 1, L ≤ k s) {m : ℝ} (hm : 0 < m) :
    Integrable (fun x => layerCurve N k x ^ m) (lebesgue N) := by
  let : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  let : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  let S := Metric.ball (0 : Space N) (ballRadius N L)
  let H := ∫ s in Ioo (0:ℝ) 1, k s
  have hc : Integrable (S.indicator (fun _ => H ^ m)) (lebesgue N) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hs : Integrable (layerCurve N k) (lebesgue N) :=
    (ballLayer_integrable_prod (N:=N) hk hi hL hl).integral_prod_right
  apply hc.mono' ((hs.aemeasurable.pow_const m).aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  have hx := layerCurve_bounds_and_support (N:=N) hk hi hL hl x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1 m)]
  by_cases hS : x ∈ S
  · rw [indicator_of_mem hS]
    exact Real.rpow_le_rpow hx.1 hx.2.1 hm.le
  · rw [indicator_of_notMem hS, hx.2.2 hS, Real.zero_rpow hm.ne']

theorem local_cost_of_density {P : Parameters} (hP : P.IsAdmissible) (hp : 2 < P.p)
    {k : ℝ → ℝ} (hk : Measurable k) (hi : IntegrableOn k (Ioo (0:ℝ) 1)) {L : ℝ}
    (hL : 0 < L) (hlo : ∀ s ∈ Ioo (0:ℝ) 1, L ≤ k s) {u : Profile P.N}
    (hρ : ∀ᵐ x ∂lebesgue P.N, layerCurve P.N k x = |u x|^P.p) :
    localEnergy P u = (∫ x, cost P.p P.q (layerCurve P.N k x) ∂lebesgue P.N) ∧
    interaction P u = densityInteraction P (layerCurve P.N k) := by
  have hp' : 0 < P.p := by linarith
  obtain ⟨he,hD⟩ := TF21Layer.energy_interaction_of_density hp'.ne' hρ
  refine ⟨?_,hD⟩
  have hc {m : ℝ} (hm : 0 < m) := layer_power_integrable P.N hk hi hL hlo hm
  rw [he]
  unfold cost
  rw [integral_add ((hc (div_pos two_pos hp')).div_const 2)
    ((hc (div_pos hP.q_pos hp')).div_const P.q),integral_div,integral_div]

end TF21
end
end

section
noncomputable section
namespace TF21
open MeasureTheory Set TfcTf000 TfcTf000.P2Mass

-- The row integrability and interval split below are adapted from
-- Conjectures.Tfc.Tf005.P2MassCurveHeight, original TFC Apache-2.0 reference.
private theorem ballLayer_row_integrable {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) (x : Space N) :
    IntegrableOn (fun a => ballLayer N k a x) (Ioo (0 : ℝ) 1) := by
  have hm : AEStronglyMeasurable (fun a => ballLayer N k a x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((ballLayer_measurable hk).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  apply hi.mono' hm
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
  unfold ballLayer
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (hpos a ha)]
  · simpa only [norm_zero] using (hpos a ha).le

private theorem split_row {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (x : Space N) :
    layerCurve N k x = (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) +
      ∫ a in Ioo s 1, ballLayer N k a x := by
  have hrow := ballLayer_row_integrable hk hi hpos x
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (0 : ℝ) ≤ 1)).mpr hrow
  have hleft := hint.mono_set (by
    rw [uIcc_of_le hs.1.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun a ha => ⟨ha.1, ha.2.trans hs.2.le⟩)
  have hright := hint.mono_set (by
    rw [uIcc_of_le hs.2.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun a ha => ⟨hs.1.le.trans ha.1, ha.2⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleft hright
  simpa only [intervalIntegral.integral_of_le hs.1.le,
    intervalIntegral.integral_of_le hs.2.le,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, layerCurve] using hsplit.symm

private theorem excess_is_tail {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) (hm : MonotoneOn k (Ioo (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Ioo 0 1) (x : Space N) :
    layerCurve N k x - min (layerCurve N k x) (curvePrimitive k s) =
      ∫ a in Ioo s 1, ballLayer N k a x := by
  rw [layerCurve_min_curvePrimitive hk hi hpos hm hs x]
  linarith only [split_row hk hi hpos hs x]

private theorem unchanged_excess {N : ℕ} {k j : ℝ → ℝ}
    (hk : Measurable k) (hj : Measurable j)
    (hi : IntegrableOn k (Ioo (0 : ℝ) 1)) (hji : IntegrableOn j (Ioo (0 : ℝ) 1))
    (hp : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) (hjp : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < j a)
    (hm : MonotoneOn k (Ioo (0 : ℝ) 1)) (hjm : MonotoneOn j (Ioo (0 : ℝ) 1))
    {s T : ℝ} (hs : s ∈ Ioo 0 1) (hks : curvePrimitive k s = T) (hjs : curvePrimitive j s = T)
    (he : EqOn k j (Ioo s 1)) (x : Space N) :
    layerCurve N k x - min (layerCurve N k x) T = layerCurve N j x - min (layerCurve N j x) T := by
  calc
    _ = ∫ a in Ioo s 1, ballLayer N k a x := by rw [← hks,excess_is_tail hk hi hp hm hs]
    _ = ∫ a in Ioo s 1, ballLayer N j a x := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      simp only [ballLayer,he ha]
    _ = _ := by rw [← hjs,excess_is_tail hj hji hjp hjm hs]

private theorem prefix_two_values {N : ℕ} {j : ℝ → ℝ} (hj : Measurable j)
    (hi : IntegrableOn j (Ioo (0 : ℝ) 1)) (hp : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < j a)
    (hm : MonotoneOn j (Ioo (0 : ℝ) 1)) {s T c : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hjs : curvePrimitive j s = T) (hconst : ∀ a ∈ Ioo 0 s, j a = c) (x : Space N) :
    min (layerCurve N j x) T = 0 ∨ min (layerCurve N j x) T = T := by
  rw [←hjs,layerCurve_min_curvePrimitive hj hi hp hm hs]
  by_cases hx : ‖x‖ < ballRadius N c
  · right
    apply setIntegral_congr_fun measurableSet_Ioo
    intro a ha
    simp [ballLayer,hconst a ha,hx]
  · left
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro a ha
    simp [ballLayer,hconst a ha,hx]


open Filter
open scoped Topology

private theorem transform_layer {N : ℕ} (hN : 1 ≤ N) {k F d : ℝ → ℝ}
    (hk : TF21Layer.GoodSlope k) (hF : ∀ z, HasDerivAt F (d z) z)
    (hzero : F 0 = 0) (hd : ∀ z, 0 < d z) :
    Integrable (fun x => F (layerCurve N k x)) (lebesgue N) ∧
      (∫ x, F (layerCurve N k x) ∂lebesgue N) = ∫ s in Ioo (0:ℝ) 1, d (curvePrimitive k s) := by
  let : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  obtain ⟨L,hL,hl⟩ := hk.lower
  have hpos (s) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < k s := hL.trans_le (hl s hs)
  have hmono := strictMono_of_hasDerivAt_pos hF hd
  have hcon : Continuous F := continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt
  have hbase := layerCurve_bounds_and_support (N:=N) hk.meas hk.int hL hl
  have hnn (x : Space N) : 0 ≤ F (layerCurve N k x) := hzero ▸ hmono.monotone (hbase x).1
  have hb (x : Space N) : F (layerCurve N k x) ≤ F (curvePrimitive k 1) := hmono.monotone (hbase x).2.1
  let S := Metric.ball (0 : Space N) (ballRadius N L)
  have hiρ : Integrable (layerCurve N k) (lebesgue N) :=
    (layerCurve_densityDomain (params:=⟨N,1,2,4⟩) hN hk.meas hk.int hL hl).2.1
  have hint : Integrable (fun x => F (layerCurve N k x)) (lebesgue N) := by
    have hmajor : Integrable (S.indicator (fun _ => F (curvePrimitive k 1))) (lebesgue N) :=
      (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    apply hmajor.mono' (hcon.comp_aestronglyMeasurable hiρ.aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (hnn x)]
    by_cases hx : x ∈ S
    · simpa only [indicator_of_mem hx] using hb x
    · rw [indicator_of_notMem hx,(hbase x).2.2 hx,hzero]
  refine ⟨hint,?_⟩
  have dH (s) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun a => F (curvePrimitive k a))
      (d (curvePrimitive k s) * k s) s :=
    (hF _).comp s (curvePrimitive_hasDerivAt hk.meas hk.int hs
      ((hk.cont s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2)))
  have Hc := hcon.comp_continuousOn (curvePrimitive_continuousOn hk.int)
  have change := integral_Icc_deriv_smul_of_deriv_nonneg
    (g := fun z : ℝ => (lebesgue N).real {x | z < F (layerCurve N k x)}) Hc dH
    (fun s hs => mul_nonneg (hd _).le (hpos s hs).le) (by norm_num : (0:ℝ) ≤ 1)
  simp only [Function.comp_apply] at change
  rw [curvePrimitive_zero,hzero,integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo] at change
  rw [bounded_strict_layercake hint (Eventually.of_forall hnn) (Eventually.of_forall hb),←change]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have he : {x | F (curvePrimitive k s) < F (layerCurve N k x)} =
      {x | curvePrimitive k s < layerCurve N k x} := by ext x; exact hmono.lt_iff_lt
  dsimp only
  rw [he, layerCurve_superlevel_volume hN hk.meas hk.int hpos hk.mono hs
    ((hk.cont s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2)), smul_eq_mul, mul_assoc,
    mul_inv_cancel₀ (hpos s hs).ne',mul_one]

private def convexCost (p q T z : ℝ) := ∫ a in (0:ℝ)..z, pressure p q T a

private theorem continuous_pressure (p q : ℝ) {T : ℝ} (hT : 0 < T) : Continuous (pressure p q T) := by
  have hc : Continuous (fun x : ℝ => max T x) := continuous_const.max continuous_id
  exact ((hc.rpow_const (fun x => Or.inl (hT.trans_le (le_max_left T x)).ne')).add
    (hc.rpow_const (fun x => Or.inl (hT.trans_le (le_max_left T x)).ne'))).div_const p

private theorem deriv_convexCost (p q : ℝ) {T : ℝ} (hT : 0 < T) (z : ℝ) :
    HasDerivAt (convexCost p q T) (pressure p q T z) z := by
  have hc := continuous_pressure p q hT
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem convexCost_low (p q : ℝ) {T z : ℝ} (hz : 0 ≤ z) (hzt : z ≤ T) :
    convexCost p q T z = pressure p q T T * z := by
  change (∫ a in (0:ℝ)..z, pressure p q T a) = _
  calc
    _ = ∫ _ in (0:ℝ)..z, pressure p q T T := by
      apply intervalIntegral.integral_congr_Ioo_of_le hz
      intro a ha
      simp [pressure,max_eq_left (ha.2.le.trans hzt)]
    _ = _ := by simp [mul_comm]

private theorem convexCost_high {p q T z : ℝ} (hp : 2 < p) (hpq : p < q) (hT : 0 < T)
    (hTz : T ≤ z) (jump : cost p q T = T * pressure p q T T) :
    convexCost p q T z = cost p q z := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := p0.trans hpq
  have hc := continuous_pressure p q hT
  have dcost (a) (ha : T ≤ a) : HasDerivAt (cost p q) (pressure p q T a) a := by
    have hap := hT.trans_le ha
    convert ((Real.hasDerivAt_rpow_const (p:=2/p) (Or.inl hap.ne')).div_const 2).add
      ((Real.hasDerivAt_rpow_const (p:=q/p) (Or.inl hap.ne')).div_const q) using 1
    · rfl
    unfold pressure
    rw [max_eq_right ha]
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTz
    (by intro a ha; exact (dcost a ha.1).continuousAt.continuousWithinAt)
    (fun a ha => dcost a ha.1.le) (hc.intervalIntegrable T z)
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ)) (hc.intervalIntegrable 0 T)
    (hc.intervalIntegrable T z)
  calc
    convexCost p q T z = convexCost p q T T + (∫ a in T..z, pressure p q T a) := hadj.symm
    _ = cost p q z := by rw [convexCost_low _ _ hT.le le_rfl,hi]; linarith only [jump]

private theorem pressure_pos {p q T : ℝ} (hp : 0 < p) (hT : 0 < T) (x : ℝ) :
    0 < pressure p q T x := by
  have hm : 0 < max T x := hT.trans_le (le_max_left _ _)
  exact div_pos (add_pos (Real.rpow_pos_of_pos hm _) (Real.rpow_pos_of_pos hm _)) hp

private theorem cut_scalar {p q T r y : ℝ} (hp : 2 < p) (hpq : p < q) (hT : 0 < T)
    (jump : cost p q T = T * pressure p q T T) (hr : 0 ≤ r)
    (he : r-min r T = y-min y T) (hc : min y T = 0 ∨ min y T = T) :
    cost p q y = convexCost p q T r + pressure p q T T * (y-r) := by
  have pp : 0 < p := by linarith
  have qq : 0 < q := pp.trans hpq
  have hz : cost p q 0 = 0 := by
    simp [cost,Real.zero_rpow (div_pos (by norm_num : (0:ℝ)<2) pp).ne',
      Real.zero_rpow (div_pos qq pp).ne']
  rcases lt_or_ge T r with h|h
  · have yy : T ≤ y := by
      by_contra! hy
      rw [min_eq_right h.le,min_eq_left hy.le] at he
      linarith
    rw [min_eq_right h.le,min_eq_right yy] at he
    have ry : y = r := by linarith
    rw [ry,sub_self,mul_zero,add_zero,convexCost_high hp hpq hT h.le jump]
  · have yy : y ≤ T := by
      by_contra! hy
      rw [min_eq_left h,min_eq_right hy.le] at he
      linarith
    rw [min_eq_left yy] at hc
    rw [convexCost_low _ _ hr h]
    rcases hc with hY|hY
    · rw [hY,hz]; ring
    · rw [hY,jump]; ring

private theorem cost_of_cut {p q T : ℝ} {N : ℕ} (hN : 1 ≤ N) {k j : ℝ → ℝ}
    (hk : TF21Layer.GoodSlope k) (hj : Measurable j) (hji : IntegrableOn j (Ioo (0:ℝ) 1))
    {L : ℝ} (hL : 0 < L) (hjl : ∀ a ∈ Ioo (0:ℝ) 1, L ≤ j a)
    (hp : 2 < p) (hpq : p < q) (hT : 0 < T) (jump : cost p q T = T * pressure p q T T)
    (he : ∀ x, let r := layerCurve N k x; let y := layerCurve N j x;
      r-min r T = y-min y T ∧ (min y T = 0 ∨ min y T = T)) :
    (∫ x, cost p q (layerCurve N j x) ∂lebesgue N) = ∫ s in Ioo (0:ℝ) 1,
      pressure p q T (curvePrimitive k s) := by
  obtain ⟨L0,hL0,hkl⟩ := hk.lower
  let r := layerCurve N k
  let y := layerCurve N j
  let F := convexCost p q T
  have pp : 0 < p := by linarith
  have hf0 : F 0 = 0 := by simp [F,convexCost]
  have hd := deriv_convexCost p q hT
  have hpositive := pressure_pos (q:=q) pp hT
  have htransform := transform_layer hN hk hd hf0 hpositive
  have hn (x) := (layerCurve_bounds_and_support (N:=N) hk.meas hk.int hL0 hkl x).1
  have hur : DensityDomain (⟨N,1,2,4⟩ : Parameters) r := layerCurve_densityDomain hN hk.meas hk.int hL0 hkl
  have huy : DensityDomain (⟨N,1,2,4⟩ : Parameters) y := layerCurve_densityDomain hN hj hji hL hjl
  have hpoint (x) : cost p q (y x) = F (r x) + pressure p q T T * (y x-r x) :=
    cut_scalar hp hpq hT jump (hn x) (he x).1 (he x).2
  have hdif : Integrable (fun x => y x-r x) (lebesgue N) := huy.2.1.sub hur.2.1
  have hint : Integrable (fun x => F (r x)) (lebesgue N) := htransform.1
  calc
    _ = ∫ x, F (r x) + pressure p q T T * (y x-r x) ∂lebesgue N := integral_congr_ae (Eventually.of_forall hpoint)
    _ = ∫ x, F (r x) ∂lebesgue N := by
      rw [integral_add hint (hdif.const_mul (pressure p q T T)),integral_const_mul,
        integral_sub huy.2.1 hur.2.1,hur.2.2.1,huy.2.2.1,sub_self,mul_zero,add_zero]
    _ = _ := htransform.2


theorem flat_cost {p q T t : ℝ} {N : ℕ} (hN : 1 ≤ N) {k : ℝ → ℝ} (hk : TF21Layer.GoodSlope k)
    (ht : t ∈ Ioo 0 1) (hT : curvePrimitive k t = T) (hp : 2 < p) (hpq : p < q)
    (jump : cost p q T = T * pressure p q T T) :
    (∫ x, cost p q (layerCurve N (cut t (T/t) k) x) ∂lebesgue N) =
      ∫ s in Ioo (0:ℝ) 1, pressure p q T (curvePrimitive k s) := by
  classical
  let j := cut t (T/t) k
  obtain ⟨L,hL,hkl⟩ := hk.lower
  have hsub : Ioo (0:ℝ) t ⊆ Ioo 0 1 := fun _ ha => ⟨ha.1,ha.2.trans ht.2⟩
  have intconst (b : ℝ) : (∫ _ in Ioo (0:ℝ) t, b) = b*t := by
    rw [setIntegral_const,Real.volume_real_Ioo_of_le ht.1.le,sub_zero,smul_eq_mul,mul_comm]
  have hcl : L ≤ T/t := by
    apply (le_div_iff₀ ht.1).mpr
    rw [← hT,← intconst L]
    exact setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo]))
      (hk.int.mono_set hsub) measurableSet_Ioo (fun a ha => hkl a (hsub ha))
  have hcu : T/t ≤ k t := by
    apply (div_le_iff₀ ht.1).mpr
    rw [←hT,←intconst (k t)]
    exact setIntegral_mono_on (hk.int.mono_set hsub) (integrableOn_const (by simp [Real.volume_Ioo]))
      measurableSet_Ioo (fun a ha => hk.mono (hsub ha) ht ha.2.le)
  have hjm : Measurable j := measurable_const.piecewise measurableSet_Iio hk.meas
  have hjc : IntegrableOn (fun _ : ℝ => T/t) (Ioo (0:ℝ) 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hji : IntegrableOn j (Ioo (0:ℝ) 1) :=
    Integrable.piecewise measurableSet_Iio.nullMeasurableSet hjc.integrableOn hk.int.integrableOn
  have hjl (s) (hs : s ∈ Ioo (0:ℝ) 1) : L ≤ j s := by
    by_cases hst : s < t
    · simpa [j,cut,hst] using hcl
    · simpa [j,cut,hst] using hkl s hs
  have hjMono : MonotoneOn j (Ioo (0:ℝ) 1) := by
    intro a ha b hb hab
    by_cases hbt : b < t
    · simp [j,cut,hbt,hab.trans_lt hbt]
    · by_cases hat : a < t
      · simpa [j,cut,hat,hbt] using hcu.trans (hk.mono ht hb (le_of_not_gt hbt))
      · simpa [j,cut,hat,hbt] using hk.mono ha hb hab
  have hconst (a) (ha : a ∈ Ioo (0:ℝ) t) : j a = T/t := by simp [j,cut,ha.2]
  have hjs : curvePrimitive j t = T := by
    calc
      _ = ∫ _ in Ioo (0:ℝ) t, T/t := setIntegral_congr_fun measurableSet_Ioo hconst
      _ = _ := by rw [intconst,div_mul_cancel₀ _ ht.1.ne']
  have hTpos : 0 < T := by simpa only [zero_mul] using (lt_div_iff₀ ht.1).mp (hL.trans_le hcl)
  have hpj (s) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < j s := hL.trans_le (hjl s hs)
  apply cost_of_cut hN hk hjm hji hL hjl hp hpq hTpos jump
  intro x
  refine ⟨unchanged_excess hk.meas hjm hk.int hji (fun a ha => hL.trans_le (hkl a ha)) hpj hk.mono
      hjMono ht hT hjs ?_ x, prefix_two_values hjm hji hpj hjMono ht hjs hconst x⟩
  intro a ha
  simp [j,cut,not_lt_of_gt ha.1]

theorem original_cost {p q T t : ℝ} {N : ℕ} (hN : 1 ≤ N) {k : ℝ → ℝ} (hk : TF21Layer.GoodSlope k)
    (ht : t ∈ Ioo 0 1) (hT : curvePrimitive k t = T) (hp : 2 < p) (hpq : p < q)
    (jump : cost p q T = T * pressure p q T T) (hflat : ∀ a ∈ Ioo 0 t, k a = T/t) :
    (∫ x, cost p q (layerCurve N k x) ∂lebesgue N) =
      ∫ s in Ioo (0:ℝ) 1, pressure p q T (curvePrimitive k s) := by
  have he (x : Space N) : layerCurve N k x = layerCurve N (cut t (T/t) k) x := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro a ha
    have same : k a = cut t (T/t) k a := by
      by_cases ht' : a < t
      · simpa [cut,ht'] using hflat a ⟨ha.1,ht'⟩
      · simp [cut,ht']
    simp only [ballLayer,←same]
  calc
    _ = ∫ x, cost p q (layerCurve N (cut t (T/t) k) x) ∂lebesgue N :=
      integral_congr_ae (Eventually.of_forall fun x => congrArg (cost p q) (he x))
    _ = _ := flat_cost hN hk ht hT hp hpq jump

end TF21
end
end

section
namespace TF21.MassSliceAux

def distSq (r c : ℝ) : ℝ := 1+r^2-2*r*c

theorem dist_pos {r c : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hc : c ≤ 1) :
    0 < distSq r c := by
  unfold distSq
  nlinarith [mul_le_mul_of_nonneg_left hc hr, sq_pos_of_pos (sub_pos.mpr hr1)]

private noncomputable def coeff (ν r d : ℝ) : ℝ :=
  (1+ν)*d^(-ν)+ν*(1-r^2)*d^(-ν-1)

private theorem coeff_id {ν r c : ℝ} (hd : 0 < distSq r c) :
    (1+2*ν)*(distSq r c)^(-ν)
       + r*((-ν)*(distSq r c)^(-ν-1)*(2*r-2*c)) = coeff ν r (distSq r c) := by
  have h : (distSq r c)^(-ν) = (distSq r c)^(-ν-1)*distSq r c := by
    simpa only [sub_add_cancel] using Real.rpow_add_one hd.ne' (-ν-1)
  unfold coeff
  rw [h]
  unfold distSq
  ring

theorem weighted_pair_nonpos {ν r c : ℝ} (hν : 0 < ν) (hr : 0 ≤ r) (hr1 : r < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (1+2*ν)*((distSq r (-c))^(-ν)-(distSq r c)^(-ν)) +
      r*((-ν)*(distSq r (-c))^(-ν-1)*(2*r+2*c) -
         (-ν)*(distSq r c)^(-ν-1)*(2*r-2*c)) ≤ 0 := by
  have h₁ := dist_pos hr hr1 hc1
  have h₂ := dist_pos (c:=-c) hr hr1 (by linarith)
  have ord : distSq r c ≤ distSq r (-c) := by
    unfold distSq
    nlinarith only [mul_nonneg hr hc]
  have mono : coeff ν r (distSq r (-c)) ≤ coeff ν r (distSq r c) := by
    unfold coeff
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos h₁ ord (by linarith)
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hν.le (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1.le)]))
      exact Real.rpow_le_rpow_of_nonpos h₁ ord (by linarith)
  linarith only [mono, coeff_id (ν:=ν) h₁, coeff_id (ν:=ν) h₂]

end TF21.MassSliceAux

namespace TF21.MassSliceAux

open Set MeasureTheory

private noncomputable def sliceKernel (L u x : ℝ) : ℝ := (x^2+u^2)^(-L/2)
private noncomputable def sliceValue (L c u r : ℝ) : ℝ :=
  ∫ s in (-c-r)..(c-r), sliceKernel L u s
private noncomputable def slope (L c r : ℝ) : ℝ :=
  (distSq r (-c))^(-(L/2)) - (distSq r c)^(-(L/2))
private noncomputable def curvature (L c r : ℝ) : ℝ :=
  (-(L/2))*(distSq r (-c))^(-(L/2)-1)*(2*r+2*c) -
  (-(L/2))*(distSq r c)^(-(L/2)-1)*(2*r-2*c)

private theorem slice_hasDeriv {L c u : ℝ} (hc : 0≤c) (hcu : c^2+u^2=1)
    (hint : IntervalIntegrable (sliceKernel L u) volume (-2) 2)
    {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    HasDerivAt (sliceValue L c u) (slope L c r) r := by
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg u]
  have d₁ : 0 < distSq r c := dist_pos hr hr1 hc1
  have d₂ : 0 < distSq r (-c) := dist_pos hr hr1 (by linarith)
  have e₁ : (c-r)^2+u^2=distSq r c := by unfold distSq; nlinarith only [hcu]
  have e₂ : (-c-r)^2+u^2=distSq r (-c) := by unfold distSq; nlinarith only [hcu]
  have bound : IntervalIntegrable (sliceKernel L u) volume (-c-r) (c-r) := by
    apply hint.mono_set
    rw [uIcc_of_le (show -c-r≤c-r by linarith), uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have meas : Measurable (sliceKernel L u) := by unfold sliceKernel; fun_prop
  have cont {x : ℝ} (hx : 0<x^2+u^2) : ContinuousAt (sliceKernel L u) x :=
    ((continuousAt_id.pow 2).add continuousAt_const).rpow_const (Or.inl hx.ne')
  have H := intervalIntegral.integral_hasFDerivAt bound
    meas.stronglyMeasurable.stronglyMeasurableAtFilter meas.stronglyMeasurable.stronglyMeasurableAtFilter
    (cont (e₂ ▸ d₂)) (cont (e₁ ▸ d₁))
  have ends : HasDerivAt (fun y : ℝ => (-c-y,c-y)) (-1,-1) r :=
    ((hasDerivAt_id r).const_sub (-c)).prodMk ((hasDerivAt_id r).const_sub c)
  have H' := H.comp_hasDerivAt r ends
  convert H' using 1
  · rfl
  · simp [slope, sliceKernel, e₁, e₂, neg_div]
    ring

private theorem slope_hasDeriv {L c : ℝ} (hc : 0≤c) (hc1 : c≤1)
    {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    HasDerivAt (slope L c) (curvature L c r) r := by
  have D (c : ℝ) : HasDerivAt (fun r => distSq r c) (2*r-2*c) r := by
    convert (((hasDerivAt_pow 2 r).const_add 1).sub
      (((hasDerivAt_id r).const_mul 2).mul_const c)) using 1
    · rfl
    · simp
  have DS (c : ℝ) (h : c≤1) := (D c).rpow_const (p := -(L/2))
    (Or.inl (dist_pos hr hr1 h).ne')
  have H := (DS (-c) (by linarith)).sub (DS c hc1)
  convert H using 1
  · rfl
  · unfold curvature
    ring

end TF21.MassSliceAux
namespace TF21.MassSliceAux
open Set

theorem concave_pull {L z : ℝ} (hL : 0<L) (hz : 0≤z) (hz1 : z<1) (W B G : ℝ → ℝ)
    (hW : ∀ r, 0≤r → r<1 → HasDerivAt W (B r) r)
    (hB : ∀ r, 0≤r → r<1 → HasDerivAt B (G r) r)
    (neg : ∀ r, 0≤r → r<1 → (1+L)*B r+r*G r≤0) :
    ConcaveOn ℝ (Ioc 0 1) (fun t : ℝ => t * W (z*t^(L⁻¹))) := by
  let R := fun t : ℝ => z*t^(L⁻¹)
  let D := fun t : ℝ => z*(L⁻¹*t^(L⁻¹-1))
  have dR {t : ℝ} (ht : 0<t) : HasDerivAt R (D t) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul z
  have hRD {t : ℝ} (ht : 0<t) : t*D t = R t/L := by
    have pow : t^(L⁻¹)=t^(L⁻¹-1)*t := by
      simpa only [sub_add_cancel] using Real.rpow_add_one ht.ne' (L⁻¹-1)
    dsimp [R,D]
    rw [pow]
    ring
  have good {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) : 0≤R t ∧ R t<1 := by
    have hpow := Real.rpow_le_rpow ht.1.le ht.2 (inv_nonneg.mpr hL.le)
    rw [Real.one_rpow] at hpow
    exact ⟨mul_nonneg hz (Real.rpow_nonneg ht.1.le _),
      lt_of_le_of_lt (show z*t^(L⁻¹)≤z by nlinarith only [mul_le_mul_of_nonneg_left hpow hz]) hz1⟩
  let F' := fun t => W (R t) + (R t/L)*B (R t)
  let F'' := fun t => (D t/L)*((1+L)*B (R t)+R t*G (R t))
  have deriv₁ {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
      HasDerivAt (fun s => s*W (R s)) (F' t) t := by
    have H := (hasDerivAt_id t).mul ((hW _ (good ht).1 (good ht).2).comp t (dR ht.1))
    convert H using 1
    · rfl
    · unfold F'
      dsimp
      rw [← hRD ht.1]
      ring
  have deriv₂ {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) : HasDerivAt F' (F'' t) t := by
    have H := ((hW _ (good ht).1 (good ht).2).comp t (dR ht.1)).add
      (((dR ht.1).div_const L).mul ((hB _ (good ht).1 (good ht).2).comp t (dR ht.1)))
    convert H using 1
    · rfl
    · unfold F''
      dsimp
      field_simp
      ring
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioc (0:ℝ) 1)
    (fun t ht => (deriv₁ ht).continuousAt.continuousWithinAt)
    (fun t ht => (deriv₁ (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (deriv₂ (interior_subset ht)).hasDerivWithinAt)
  intro t ht
  have hm := good (interior_subset ht)
  have pos : 0≤D t := mul_nonneg hz (mul_nonneg (inv_nonneg.mpr hL.le)
    (Real.rpow_nonneg (interior_subset ht).1.le _))
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg pos hL.le) (neg _ hm.1 hm.2)

end TF21.MassSliceAux

namespace TF21
open Set MeasureTheory MassSliceAux

/-- Concavity after integrating the Riesz kernel across a single horizontal
slice of a unit ball. Only the integral through the interior requires an
integrability hypothesis; both moving endpoints stay away from the singularity. -/
theorem slice_concave {L c u : ℝ} (hl : 0<L) (hc : 0≤c) (hcu : c^2+u^2=1) (hu : 0≤u)
    (hint : IntervalIntegrable (fun s : ℝ => (s^2+u^2)^(-L/2)) volume (-2) 2)
    (z : ℝ) (hz : 0≤z) (hz' : z<1) : ConcaveOn ℝ (Ioc 0 1)
      (fun t : ℝ => t * ∫ s in (-c-z*t^(L⁻¹))..(c-z*t^(L⁻¹)), (s^2+u^2)^(-L/2)) := by
  have hsquare : 0 ≤ u^2 := by simpa only [pow_two] using mul_nonneg hu hu
  have hc1 : c≤1 := by
    by_contra! bad
    linarith only [one_lt_pow₀ bad (by decide : (2:ℕ)≠0), hsquare, hcu]
  apply concave_pull hl hz hz' (sliceValue L c u) (slope L c) (curvature L c)
    (fun _ hr hlt => slice_hasDeriv hc hcu hint hr hlt)
    (fun _ hr hlt => slope_hasDeriv hc hc1 hr hlt)
  intro r hr hlt
  have H := weighted_pair_nonpos (show 0 < L/2 by positivity) hr hlt hc hc1
  simpa only [MassSliceAux.slope, MassSliceAux.curvature,
    show (2:ℝ)*(L/2)=L by ring] using H

end TF21
end

section
noncomputable section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass TfcTf000.HalfspacePolarization
open scoped InnerProductSpace
namespace TF21

local instance (N : ℕ) : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
local instance (N : ℕ) : (lebesgue N).IsNegInvariant := by unfold lebesgue; infer_instance
local instance (N : ℕ) : (lebesgue N).IsAddLeftInvariant := by unfold lebesgue; infer_instance

private def cutRow {N : ℕ} (α R : ℝ) (x : Space N) : Profile N :=
  (Metric.ball (0 : Space N) R).indicator (fun y => rieszKernel N α (x-y))

private lemma cutRow_int {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (ha : 0 < α) (hα : α < N)
    (R : ℝ) (x : Space N) : Integrable (cutRow α R x) (lebesgue N) := by
  let S := Metric.ball (0 : Space N) (‖x‖+R)
  have hS := ((rieszKernel_integrableOn_ball hN ha hα (‖x‖+R)).integrable_indicator
    measurableSet_ball).comp_sub_left x
  apply (hS.indicator (s := Metric.ball 0 R) measurableSet_ball).congr
  filter_upwards with y
  by_cases hy : y ∈ Metric.ball (0 : Space N) R
  · have hn : ‖y‖ < R := by simpa using hy
    have hs : x-y ∈ Metric.ball (0 : Space N) (‖x‖+R) := by
      simpa using (norm_sub_le x y).trans_lt (add_lt_add_right hn ‖x‖)
    simp [cutRow,hy,hs]
  · simp [cutRow,hy]

private lemma V_rad {N : ℕ} (α : ℝ) {x y : Space N} (hn : ‖x‖ = ‖y‖) :
    V N α x = V N α y := by
  classical
  by_cases h : x = y
  · rw [h]
  obtain ⟨n,hn',hs⟩ := BallRadial.exists_reflection_of_same_center_norm (a := (0:Space N)) h
    (by simpa using hn)
  simp only [inner_zero_right] at hs
  have hzero : reflection n 0 (0 : Space N) = 0 := by simp [reflection_apply hn']
  have hnorm (z : Space N) : ‖reflection n 0 z‖ = ‖z‖ := by
    simpa [hzero] using reflection_sub_norm n 0 z (0:Space N)
  unfold V
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  change (∫ z, cutRow α 1 x z ∂_) = ∫ z, cutRow α 1 y z ∂_
  rw [← (reflection_measurePreserving n 0).integral_comp (reflection_measurableEmbedding n 0)
    (cutRow α 1 x)]
  apply integral_congr_ae
  filter_upwards with z
  have he : reflection n 0 z ∈ Metric.ball (0:Space N) 1 ↔ z ∈ Metric.ball 0 1 := by
    simp [hnorm]
  by_cases hz : z ∈ Metric.ball (0:Space N) 1
  · simp only [cutRow,indicator_of_mem hz,indicator_of_mem (he.mpr hz)]
    rw [← PolarizationOrbit.kernel_reflection_left,hs]
  · simp only [cutRow,indicator_of_notMem hz,indicator_of_notMem (mt he.mp hz)]

private def flat {N : ℕ} (α d R : ℝ) (w : ℝ × Space N) :=
  cutRow α R (coordinateInsert N d 0) ((coordinateSplit N).symm w)

private lemma flat_int {N : ℕ} {α : ℝ} (ha : 0 < α) (hα : α < N+1)
    (d R : ℝ) : Integrable (flat (N:=N) α d R) (volume.prod (lebesgue N)) := by
  apply ((coordinateSplit_measurePreserving N).symm.integrable_comp_emb
    (coordinateSplit N).symm.measurableEmbedding).mpr
  exact cutRow_int (by omega) ha (by simpa using hα) R _

private def lineRow {N : ℕ} (α d : ℝ) (y : Space N) :=
  ∫ s : ℝ, flat α d 1 (s,y)

private lemma lineRow_int {N : ℕ} {α : ℝ} (ha : 0 < α) (hα : α < N+1) (d : ℝ) :
    Integrable (lineRow (N:=N) α d) (lebesgue N) :=
  (flat_int ha hα d 1).integral_prod_right

private lemma V_eq_lineRow {N : ℕ} {α : ℝ} (ha : 0 < α) (hα : α < N+1) (d : ℝ) :
    V (N+1) α (coordinateInsert N d 0) = ∫ y, lineRow α d y ∂lebesgue N := by
  unfold V
  rw [← integral_indicator measurableSet_ball]
  calc
    _ = ∫ w : ℝ × Space N, flat α d 1 w ∂volume.prod (lebesgue N) :=
      ((coordinateSplit_measurePreserving N).symm.integral_comp' _).symm
    _ = _ := integral_prod_symm _ (flat_int ha hα _ _)

private def shape {N : ℕ} (α : ℝ) (u s : ℝ) :=
  (s^2+u^2)^(-(((N:ℝ)+1)-α)/2)

private lemma axis_kernel {N : ℕ} {α : ℝ} (hα : α < N+1) (d s : ℝ) (y : Space N) :
    rieszKernel (N+1) α (coordinateInsert N d 0 - coordinateInsert N s y) =
      rieszConstant (N+1) α * shape (N:=N) α ‖y‖ (s-d) := by
  rw [rieszKernel_eq_norm_rpow (by exact_mod_cast hα : α < ((N+1:ℕ):ℝ))]
  dsimp only
  rw [norm_sub_rev,coordinateInsert_sub_axis]
  congr 1
  unfold shape
  rw [← coordinateInsert_norm_sq, ← Real.rpow_natCast_mul (norm_nonneg _) 2]
  push_cast
  ring_nf

private def width {N : ℕ} (y : Space N) := Real.sqrt (1-‖y‖^2)

private lemma axis_ball {N : ℕ} (s : ℝ) (y : Space N) :
    coordinateInsert N s y ∈ Metric.ball 0 1 ↔ s ∈ Ioo (-width y) (width y) := by
  have h : ‖coordinateInsert N s y‖ < 1 ↔ s^2 < 1-‖y‖^2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (zero_le_one), coordinateInsert_norm_sq]
    constructor <;> intro h <;> linarith
  simp only [Metric.mem_ball,dist_zero_right,h,mem_Ioo,width,← abs_lt]
  rw [Real.lt_sqrt (abs_nonneg _),sq_abs]

private lemma lineRow_formula {N : ℕ} {α : ℝ} (hα : α < N+1) (d : ℝ) (y : Space N) :
    lineRow α d y = rieszConstant (N+1) α *
      ∫ s in (-width y-d)..(width y-d), shape (N:=N) α ‖y‖ s := by
  classical
  have hfun : (fun s : ℝ => flat α d 1 (s,y)) =
      (Ioo (-width y) (width y)).indicator
        (fun s => rieszConstant (N+1) α * shape (N:=N) α ‖y‖ (s-d)) := by
    funext s
    simp only [flat,cutRow,coordinateSplit_symm_apply]
    by_cases hs : s ∈ Ioo (-width y) (width y)
    · simp only [indicator_of_mem hs,indicator_of_mem ((axis_ball s y).mpr hs),axis_kernel hα]
    · simp only [indicator_of_notMem hs,indicator_of_notMem (mt (axis_ball s y).mp hs)]
  unfold lineRow
  rw [hfun,integral_indicator measurableSet_Ioo,integral_const_mul,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self (show 0 ≤ width y from Real.sqrt_nonneg _)),
    intervalIntegral.integral_comp_sub_right]

private lemma slice_integrable_ae {N : ℕ} {α : ℝ} (ha : 0 < α) (hα : α < N+1) :
    ∀ᵐ y ∂lebesgue N, ‖y‖ < 1 →
      IntervalIntegrable (shape (N:=N) α ‖y‖) volume (-2) 2 := by
  have hC := rieszConstant_pos ha (by exact_mod_cast hα : α < ((N+1:ℕ):ℝ))
  filter_upwards [(flat_int ha hα 0 4).prod_left_ae] with y hy hy1
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-2:ℝ) ≤ 2)).mpr
  apply (hy.integrableOn.const_mul (rieszConstant (N+1) α)⁻¹).congr
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro s hs
  have hmem : coordinateInsert N s y ∈ Metric.ball 0 4 := by
    rw [Metric.mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (4:ℝ)),
      coordinateInsert_norm_sq]
    nlinarith [hs.1,hs.2,mul_nonneg (by linarith [hs.1] : 0 ≤ s+2)
      (by linarith [hs.2] : 0 ≤ 2-s), norm_nonneg y, sq_nonneg (1-‖y‖),
      mul_nonneg (norm_nonneg y) (sub_nonneg.mpr hy1.le)]
  simp only [flat,coordinateSplit_symm_apply,cutRow,indicator_of_mem hmem,
    axis_kernel hα,sub_zero]
  field_simp [hC.ne']

private lemma line_concave {N : ℕ} {α z : ℝ} (ha : 0 < α) (hα : α < N+1)
    (hz : 0 ≤ z) (hz' : z < 1) : ∀ᵐ y ∂lebesgue N, ConcaveOn ℝ (Ioc 0 1)
      (fun t : ℝ => t * lineRow α (z*t^(((N:ℝ)+1-α)⁻¹)) y) := by
  filter_upwards [slice_integrable_ae ha hα] with y hy
  by_cases hu : ‖y‖ < 1
  · have hc : 0 ≤ width y := Real.sqrt_nonneg _
    have hw : width y ^ 2 + ‖y‖ ^ 2 = 1 := by
      rw [width,Real.sq_sqrt (by nlinarith [sq_le_sq₀ (norm_nonneg y) zero_le_one |>.mpr hu.le])]
      ring
    have hs := slice_concave (sub_pos.mpr hα) hc hw (norm_nonneg y) (hy hu) z hz hz'
    have hc' := rieszConstant_pos ha (by exact_mod_cast hα : α < ((N+1:ℕ):ℝ))
    apply (hs.smul hc'.le).congr
    intro t ht
    simp only [smul_eq_mul,lineRow_formula hα,shape]
    ring
  · have hw : width y = 0 := by
      apply Real.sqrt_eq_zero_of_nonpos
      have hy' := le_of_not_gt hu
      nlinarith [sq_le_sq₀ zero_le_one (norm_nonneg y) |>.mpr hy']
    apply (concaveOn_const (c := (0:ℝ)) (convex_Ioc (0:ℝ) 1)).congr
    intro t ht
    simp [lineRow_formula hα,hw]

private lemma axis_concave {N : ℕ} {α z : ℝ} (ha : 0 < α) (hα : α < N+1)
    (hz : 0 ≤ z) (hz' : z < 1) :
    ConcaveOn ℝ (Ioc 0 1) (fun t : ℝ =>
      t * V (N+1) α (coordinateInsert N (z*t^(((N:ℝ)+1-α)⁻¹)) 0)) := by
  let D := fun t : ℝ => z*t^(((N:ℝ)+1-α)⁻¹)
  let F := fun t (y : Space N) => t * lineRow α (D t) y
  have hF (t : ℝ) : Integrable (F t) (lebesgue N) := (lineRow_int ha hα (D t)).const_mul _
  have he (t : ℝ) : t * V (N+1) α (coordinateInsert N (D t) 0) =
      ∫ y, F t y ∂lebesgue N := by rw [V_eq_lineRow ha hα,← integral_const_mul]
  refine ⟨convex_Ioc _ _, ?_⟩
  intro x hx y hy a b ha' hb hab
  change a*(x*V (N+1) α (coordinateInsert N (D x) 0)) +
      b*(y*V (N+1) α (coordinateInsert N (D y) 0)) ≤
      (a*x+b*y)*V (N+1) α (coordinateInsert N (D (a*x+b*y)) 0)
  rw [he,he,he,← integral_const_mul,← integral_const_mul,
    ← integral_add ((hF x).const_mul _) ((hF y).const_mul _)]
  apply integral_mono_ae (((hF x).const_mul _).add ((hF y).const_mul _)) (hF _)
  filter_upwards [line_concave ha hα hz hz'] with v hv
  exact hv.2 hx hy ha' hb hab

theorem V_concave {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (ha : 0 < α) (haN : α < N)
    {x : Space N} (hx : ‖x‖ < 1) :
    ConcaveOn ℝ (Ioc 0 1) (fun t : ℝ => t * V N α (t^(((N:ℝ)-α)⁻¹) • x)) := by
  cases N with
  | zero => omega
  | succ N =>
    push_cast at haN ⊢
    apply (axis_concave ha haN (norm_nonneg x) hx).congr
    intro t ht
    apply congrArg (t * ·)
    apply V_rad
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    have h := coordinateInsert_norm_sq N (‖x‖*t^(((N:ℝ)+1-α)⁻¹)) 0
    simp only [norm_zero, zero_pow (by decide : (2:ℕ)≠0),add_zero] at h
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg x))).mp
    rw [h,mul_comm ‖x‖]

end TF21
end
end

section
noncomputable section
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set
open scoped Pointwise
namespace TF21

theorem V_continuous {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (ha : 0 < α) (haN : α < N) :
    Continuous (V N α) := by
  let v : Profile N := fun _ => 1
  have h := (LargeQ.profileKernel_row_and_continuous hN ha haN (p := 1) zero_le_one
    (v := v) continuousOn_const).2
  convert h using 1
  funext x
  unfold V LargeQ.profileKernel SmallSetInteraction.densityPotential
  rw [← integral_indicator measurableSet_ball]
  congr 1
  funext y
  by_cases hy : y ∈ Metric.ball (0 : Space N) 1
  · simp [LargeQ.profileDensity, Endpoint.unitBall, absPow, v, hy]
  · simp [LargeQ.profileDensity, Endpoint.unitBall, hy]

theorem V_integrableOn_smul {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (ha : 0 < α)
    (haN : α < N) (t : ℝ) :
    IntegrableOn (fun x => V N α (t • x)) (Metric.ball (0 : Space N) 1) (lebesgue N) := by
  let _ : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  exact (((V_continuous hN ha haN).comp (continuous_const_smul t)).continuousOn.integrableOn_compact
    (μ := lebesgue N) (isCompact_closedBall (0 : Space N) 1)).mono_set Metric.ball_subset_closedBall

private theorem scale_ball {N : ℕ} {r : ℝ} (hr : 0 < r) (f : Space N → ℝ) :
    (∫ x in Metric.ball 0 r, f x ∂lebesgue N) =
    r^N * (∫ x in Metric.ball 0 1, f (r • x) ∂lebesgue N) := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Space N)) f
    (Metric.ball 0 1) hr
  rw [smul_ball hr.ne',smul_zero,Real.norm_eq_abs,abs_of_pos hr,mul_one,
    finrank_euclideanSpace_fin,smul_eq_mul] at h
  unfold lebesgue
  rw [h,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]

private theorem layerInt {N : ℕ} (a : ℝ) (f : Space N → ℝ) :
    (∫ x, ballLayer N (fun _ => a) 0 x * f x ∂lebesgue N) =
    a * ∫ x in Metric.ball 0 (ballRadius N a), f x ∂lebesgue N := by
  rw [← integral_const_mul,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : ‖x‖ < ballRadius N a
  · simp [ballLayer, indicator, Metric.mem_ball, dist_zero_right,hx]
  · simp [ballLayer, indicator, Metric.mem_ball, dist_zero_right,hx]

private theorem layerCoeff {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    a * (ballRadius N a)^N = (unitBallMass N)⁻¹ := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [ballRadius,← Real.rpow_natCast,← Real.rpow_mul (mul_pos (unitBallMass_pos _) ha).le,
    show -(N:ℝ)⁻¹ * N = -1 by field_simp,Real.rpow_neg_one]
  field_simp [ha.ne',(unitBallMass_pos N).ne']

theorem ballD_scale {N : ℕ} {α a b : ℝ} (hN : 1 ≤ N) (ha : 0 < α)
    (haN : α < N) (ha' : 0 < a) (hb' : 0 < b) :
    let β := 1-α/(N:ℝ)
    let L := (N:ℝ)-α
    ballD N α a b = (unitBallMass N)^β/(unitBallMass N)^2*b^β*
      (∫ x in Metric.ball (0 : Space N) 1, V N α ((b^β/a^β)^(L⁻¹) • x) ∂lebesgue N) := by
  dsimp only
  let β := 1-α/(N:ℝ)
  let L := (N:ℝ)-α
  let r := ballRadius N a
  let s := ballRadius N b
  have hr : 0 < r := ballRadius_pos ha'
  have hs : 0 < s := ballRadius_pos hb'
  have hU := unitBallMass_pos N
  have hn : (N:ℝ) ≠ 0 := (ha.trans haN).ne'
  have hL : 0 < L := sub_pos.mpr haN
  have hβ : -(N:ℝ)⁻¹ * (α-N) = β := by dsimp only [β]; field_simp; ring
  have he : β*L⁻¹ = (N:ℝ)⁻¹ := by
    change (1-α/N)*((N:ℝ)-α)⁻¹ = _
    field_simp [sub_ne_zero.mpr haN.ne']
  have hratio : (b^β/a^β)^(L⁻¹) = r/s := by
    rw [← Real.div_rpow hb'.le ha'.le,← Real.rpow_mul (div_pos hb' ha').le,he,
      Real.div_rpow hb'.le ha'.le]
    dsimp only [r,s,ballRadius]
    rw [Real.mul_rpow hU.le ha'.le,Real.mul_rpow hU.le hb'.le,
      Real.rpow_neg hU.le,Real.rpow_neg ha'.le,Real.rpow_neg hb'.le]
    field_simp [(Real.rpow_pos_of_pos hU (N:ℝ)⁻¹).ne',
      (Real.rpow_pos_of_pos ha' (N:ℝ)⁻¹).ne',(Real.rpow_pos_of_pos hb' (N:ℝ)⁻¹).ne']
  have hsK : s^(α-(N:ℝ)) = (unitBallMass N)^β*b^β := by
    dsimp only [s,ballRadius]
    rw [← Real.rpow_mul (mul_pos hU hb').le,hβ,Real.mul_rpow hU.le hb'.le]
  have row (x : Space N) :
      (∫ y, rieszKernel N α (r • x-y) * ballLayer N (fun _ => b) 0 y ∂lebesgue N) =
      (b*s^N*s^(α-(N:ℝ))) * V N α ((r/s) • x) := by
    simp_rw [mul_comm (rieszKernel N α _)]
    rw [layerInt,scale_ball hs]
    have hk (y : Space N) : rieszKernel N α (r • x - s • y) =
        s^(α-(N:ℝ)) * rieszKernel N α ((r/s) • x-y) := by
      rw [← rieszKernel_smul α hs, smul_sub,smul_smul,show s*(r/s)=r by field_simp]
    simp_rw [hk]
    rw [integral_const_mul,V]
    ring
  unfold ballD
  rw [layerInt,scale_ball hr]
  simp_rw [row]
  rw [integral_const_mul]
  change a*(r^N*((b*s^N*s^(α-(N:ℝ)))*_)) = (unitBallMass N)^β/(unitBallMass N)^2*b^β*_
  rw [hratio]
  have hrc : a*r^N = (unitBallMass N)⁻¹ := layerCoeff hN ha'
  have hsc : b*s^N = (unitBallMass N)⁻¹ := layerCoeff hN hb'
  rw [←mul_assoc a, hrc, hsc, hsK]
  ring

end TF21
end
end

section
noncomputable section
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set
namespace TF21

def massG (N : ℕ) (α x y : ℝ) :=
  ballD N α (x^((1-α/N)⁻¹)) (y^((1-α/N)⁻¹))

private theorem wedge_perspective {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioc 0 1) f) :
    ConcaveOn ℝ {z : ℝ × ℝ | 0 < z.2 ∧ z.2 ≤ z.1} (fun z => z.1 * f (z.2/z.1)) := by
  have conv : Convex ℝ {z : ℝ × ℝ | 0 < z.2 ∧ z.2 ≤ z.1} := by
    intro x hx y hy a b ha hb hab
    change 0 < a*x.2 + b*y.2 ∧ a*x.2+b*y.2 ≤ a*x.1+b*y.1
    refine ⟨?_,add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)⟩
    rcases eq_or_lt_of_le ha with e|p
    · subst a
      simp only [zero_add] at hab
      simpa only [hab,zero_mul,one_mul,zero_add] using hy.1
    · exact add_pos_of_pos_of_nonneg (mul_pos p hx.1) (mul_nonneg hb hy.1.le)
  refine ⟨conv,?_⟩
  intro x hx y hy a b ha hb hab
  have h1x := hx.1.trans_le hx.2
  have h1y := hy.1.trans_le hy.2
  have hmix := conv hx hy ha hb hab
  let Z := a*x.1 + b*y.1
  have hZ : 0 < Z := hmix.1.trans_le hmix.2
  have h := hf.2 (show x.2/x.1 ∈ Ioc 0 1 from ⟨div_pos hx.1 h1x,(div_le_one h1x).mpr hx.2⟩)
    (show y.2/y.1 ∈ Ioc 0 1 from ⟨div_pos hy.1 h1y,(div_le_one h1y).mpr hy.2⟩)
    (div_nonneg (mul_nonneg ha h1x.le) hZ.le) (div_nonneg (mul_nonneg hb h1y.le) hZ.le)
    (show a*x.1/Z + b*y.1/Z = 1 by rw [←add_div,div_self hZ.ne'])
  simp only [smul_eq_mul] at h
  rw [show a*x.1/Z*(x.2/x.1) + b*y.1/Z*(y.2/y.1) = (a*x.2+b*y.2)/Z by
    field_simp [h1x.ne',h1y.ne',hZ.ne']] at h
  change a*(x.1*f (x.2/x.1))+b*(y.1*f (y.2/y.1)) ≤ Z*f ((a*x.2+b*y.2)/Z)
  have h' := mul_le_mul_of_nonneg_left h hZ.le
  convert h' using 1
  field_simp [hZ.ne']

private def avgWis (N : ℕ) (α t : ℝ) :=
  ∫ x in Metric.ball (0 : Space N) 1, t * V N α (t^(((N:ℝ)-α)⁻¹) • x) ∂lebesgue N

private theorem massG_formula {N : ℕ} {α x y : ℝ} (hN : 1 ≤ N) (ha : 0 < α)
    (haN : α < N) (hx : 0 < x) (hy : 0 < y) :
    massG N α x y = ((unitBallMass N)^(1-α/N)/(unitBallMass N)^2) *
      (x*avgWis N α (y/x)) := by
  let β := 1-α/(N:ℝ)
  have hn := ha.trans haN
  have hβ : 0 < β := sub_pos.mpr ((div_lt_one hn).mpr haN)
  have h := ballD_scale hN ha haN (Real.rpow_pos_of_pos hx β⁻¹) (Real.rpow_pos_of_pos hy β⁻¹)
  change massG N α x y = (unitBallMass N)^β/(unitBallMass N)^2*
    (y^β⁻¹)^β*(∫ x' in Metric.ball (0 : Space N) 1,
      V N α ((((y^β⁻¹)^β/(x^β⁻¹)^β)^(((N:ℝ)-α)⁻¹)) • x') ∂lebesgue N) at h
  simp only [Real.rpow_inv_rpow hx.le hβ.ne', Real.rpow_inv_rpow hy.le hβ.ne'] at h
  rw [h,avgWis,integral_const_mul]
  dsimp only [β]
  field_simp [hx.ne']

theorem massG_diag {N : ℕ} {α x : ℝ} (hN : 1 ≤ N) (ha : 0 < α)
    (haN : α < N) (hx : 0 < x) : massG N α x x = x*ballD N α 1 1 := by
  have h1 : massG N α 1 1 = ballD N α 1 1 := by simp [massG]
  rw [←h1,massG_formula hN ha haN hx hx,massG_formula hN ha haN zero_lt_one zero_lt_one]
  rw [div_self hx.ne',div_one,one_mul]
  ring

theorem massG_concave_of_V {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (ha : 0 < α) (haN : α < N)
    (hv : ∀ x ∈ Metric.ball (0 : Space N) 1, ConcaveOn ℝ (Ioc 0 1)
      (fun t : ℝ => t * V N α (t^(((N:ℝ)-α)⁻¹) • x))) :
    ConcaveOn ℝ {z : ℝ × ℝ | 0<z.2 ∧ z.2 ≤ z.1} (fun z => massG N α z.1 z.2) := by
  have hint (t : ℝ) : IntegrableOn (fun x => t * V N α (t^(((N:ℝ)-α)⁻¹) • x))
      (Metric.ball 0 1) (lebesgue N) := (V_integrableOn_smul hN ha haN _).const_mul t
  have hav : ConcaveOn ℝ (Ioc 0 1) (avgWis N α) := by
    refine ⟨convex_Ioc ..,?_⟩
    intro t ht u hu a b ha hb hab
    simp only [smul_eq_mul,avgWis]
    rw [←integral_const_mul,←integral_const_mul,←integral_add ((hint t).const_mul a) ((hint u).const_mul b)]
    apply setIntegral_mono_on (((hint t).const_mul a).add ((hint u).const_mul b))
      (hint (a*t+b*u)) measurableSet_ball
    intro x hx
    exact (hv x hx).2 ht hu ha hb hab
  let C := (unitBallMass N)^(1-α/N)/(unitBallMass N)^2
  have hc : 0 ≤ C := div_nonneg (Real.rpow_nonneg (unitBallMass_pos N).le _) (sq_nonneg _)
  have h := (wedge_perspective hav).smul hc
  apply h.congr
  intro z hz
  exact (massG_formula hN ha haN (hz.1.trans_le hz.2) hz.1).symm

theorem massG_concave {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (ha : 0 < α) (haN : α < N) :
    ConcaveOn ℝ {z : ℝ × ℝ | 0 < z.2 ∧ z.2 ≤ z.1} (fun z => massG N α z.1 z.2) :=
  massG_concave_of_V hN ha haN fun _ hx =>
    V_concave hN ha haN (by simpa only [Metric.mem_ball,dist_zero_right] using hx)

end TF21
end
end

section
noncomputable section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass

namespace TF21.Ordinary

private abbrev ρ (N : ℕ) (a : ℝ) := ballLayer N (fun _ => a) 0
private abbrev μ (N : ℕ) := (lebesgue N).prod (lebesgue N)
private abbrev τ : Measure ℝ := volume.restrict (Ioi 0)
local instance (N : ℕ) : SFinite (lebesgue N) := by unfold lebesgue; infer_instance

private theorem spatial {P : Parameters} (hP : P.IsAdmissible) (a b : ℝ) :
    Integrable (coulombPairIntegrand P (ρ P.N a) (ρ P.N b)) (μ P.N) := by
  let R := ballRadius P.N a
  let S := ballRadius P.N b
  have hw : AdmissibleFunction P (ballIndicator P.N S) :=
    ⟨ballIndicator_memLp _ _ _, ballIndicator_memLp _ _ _⟩
  have eq : absPow P.p (ballIndicator P.N S) = ballIndicator P.N S := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Space P.N) S <;>
      simp [absPow, ballIndicator, hx, Real.zero_rpow hP.p_pos.ne']
  have h := hw.ball_riesz_product_integrable hP R
  rw [eq] at h
  apply (h.const_mul (a*b)).congr
  exact Eventually.of_forall fun z => by
    simp only [coulombPairIntegrand,ρ,ballLayer,ballIndicator,indicator,Metric.mem_ball,
      dist_zero_right,R,S]
    split_ifs <;> ring

private def krow (P : Parameters) (a b : ℝ) (p : (Space P.N × Space P.N) × ℝ) : ℝ :=
  (ρ P.N a p.1.1 * ρ P.N b p.1.2) * rieszDistanceRow P.N P.alpha ‖p.1.1-p.1.2‖ p.2

private theorem row_integrable {P : Parameters} (hP : P.IsAdmissible)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Integrable (krow P a b) ((μ P.N).prod τ) := by
  have hρ (v : ℝ) : Measurable (ρ P.N v) := by
    change Measurable (fun x : Space P.N => if ‖x‖ < ballRadius P.N v then v else 0)
    exact Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
      measurable_const measurable_const
  have meas : Measurable (krow P a b) :=
    (((hρ a).comp measurable_fst.fst).mul ((hρ b).comp measurable_fst.snd)).mul
      (rieszDistanceRows_measurable P.N P.alpha)
  have nz : ∀ᵐ z : Space P.N × Space P.N ∂μ P.N, z.1-z.2 ≠ 0 := by
    let : Nonempty (Fin P.N) := ⟨⟨0,by have H:=hP.1; omega⟩⟩
    apply (Measure.ae_prod_iff_ae_ae
      (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet.compl).mpr
    exact Eventually.of_forall fun x => by
      have h : ∀ᵐ y ∂lebesgue P.N, y ≠ x := by
        simpa only [lebesgue] using (volume : Measure (Space P.N)).ae_ne x
      exact h.mono fun y hy e => hy (sub_eq_zero.mp e).symm
  have nonneg (v : ℝ) (hv : 0 < v) (x : Space P.N) : 0 ≤ ρ P.N v x := by
    unfold ρ ballLayer
    split <;> positivity
  apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [nz] with z hz
    exact (rieszDistanceRow_integrable hP.alpha_lt_N (norm_pos_iff.mpr hz)).const_mul (ρ P.N a z.1 * ρ P.N b z.2)
  · apply (spatial hP a b).congr
    filter_upwards [rieszKernel_eq_distance_row_integral_ae hP.1 hP.alpha_lt_N] with z eq
    calc
      _ = (ρ P.N a z.1 * ρ P.N b z.2) *
          ∫ s, rieszDistanceRow P.N P.alpha ‖z.1-z.2‖ s ∂τ := by
            rw [← eq]; unfold coulombPairIntegrand; ring
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with s hs
        apply (Real.norm_of_nonneg _).symm
        apply mul_nonneg (mul_nonneg (nonneg a ha _) (nonneg b hb _))
        unfold rieszDistanceRow
        split
        · exact (rieszDistanceWeight_pos hP.alpha_pos hP.alpha_lt_N hs).le
        · exact le_rfl

private def density (P : Parameters) (a b d : ℝ) : ℝ :=
  rieszDistanceWeight P.N P.alpha d *
    (1-ballPairInteraction P.N (ballRadius P.N a / d) (ballRadius P.N b / d))

private theorem row_value {P : Parameters} (hP : P.IsAdmissible) {a b : ℝ}
    (ha : 0<a) (hb : 0<b) {d : ℝ} (hd : 0<d) :
    (∫ z, krow P a b (z,d) ∂μ P.N) = density P a b d := by
  unfold density
  rw [← ballLayer_pair_near_eq_one_sub_scaled_interaction hP.1 (fun _ : ℝ => a)
    (fun _ : ℝ => b) (s:=0) (t:=0) ha hb hd, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [krow, ρ, rieszDistanceRow]
    split_ifs <;> ring

private theorem representation {P : Parameters} (hP : P.IsAdmissible) {a b : ℝ}
    (ha : 0<a) (hb : 0<b) :
    Integrable (density P a b) τ ∧ ballD P.N P.alpha a b = ∫ d, density P a b d ∂τ := by
  have H := row_integrable hP ha hb
  have eq : (fun d => ∫ z, krow P a b (z,d) ∂μ P.N) =ᵐ[τ] density P a b :=
    (ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi).mono
      fun _ hd => row_value hP ha hb hd
  refine ⟨H.integral_prod_right.congr eq, ?_⟩
  rw [← integral_congr_ae eq, ← integral_prod_symm _ H, integral_prod _ H]
  calc
    _ = ∫ z, coulombPairIntegrand P (ρ P.N a) (ρ P.N b) z ∂μ P.N := by
      rw [integral_prod _ (spatial hP a b)]
      unfold ballD
      exact integral_congr_ae (Eventually.of_forall fun x => (integral_const_mul _ _).symm)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [rieszKernel_eq_distance_row_integral_ae hP.1 hP.alpha_lt_N] with z hz
      unfold coulombPairIntegrand krow
      dsimp only
      rw [hz, integral_const_mul]; ring

end TF21.Ordinary

namespace TF21
open Ordinary

/-- At fixed first ball slope, the Riesz bilinear interaction is concave in
the ordinary (unnormalized) second slope. -/
theorem ballD_concave_right {P : Parameters} (hP : P.IsAdmissible) {a : ℝ} (ha : 0<a) :
    ConcaveOn ℝ (Ioi 0) (ballD P.N P.alpha a) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy s t hs ht sum
  change 0<x at hx
  change 0<y at hy
  have eqs : 1-t=s := by linarith
  have te : t∈Icc (0:ℝ) 1 := ⟨ht,by linarith⟩
  have mid : 0<s*x+t*y := by simpa only [eqs] using positive_affine_input hx hy te
  obtain ⟨hX,eX⟩ := representation hP ha hx
  obtain ⟨hY,eY⟩ := representation hP ha hy
  obtain ⟨hM,eM⟩ := representation hP ha mid
  change s*ballD P.N P.alpha a x+t*ballD P.N P.alpha a y ≤ ballD P.N P.alpha a (s*x+t*y)
  rw [eX,eY,eM,← integral_const_mul,← integral_const_mul,←integral_add (hX.const_mul s) (hY.const_mul t)]
  apply integral_mono_ae ((hX.const_mul s).add (hY.const_mul t)) hM
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with d hd
  have cv := scaled_ball_pair_time_convex hP.1 ha ha hx hy te hd
  rw [eqs,show s*a+t*a=a by rw [← add_mul,sum,one_mul]] at cv
  have ws := (rieszDistanceWeight_pos hP.alpha_pos hP.alpha_lt_N hd).le
  change s * density P a x d + t * density P a y d ≤ density P a (s*x+t*y) d
  unfold density
  nlinarith only [mul_le_mul_of_nonneg_left cv ws,
    congrArg (fun c => c * rieszDistanceWeight P.N P.alpha d) sum]

end TF21
end
end

section
noncomputable section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass

namespace TF21

private abbrev τ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
private abbrev spacePair (N : ℕ) := (lebesgue N).prod (lebesgue N)
private abbrev ρ (N : ℕ) (a : ℝ) := ballLayer N (fun _ => a) 0

local instance (N : ℕ) : SFinite (lebesgue N) := by unfold lebesgue; infer_instance

private theorem spatial_integrable {P : Parameters} (hP : P.IsAdmissible) (R S : ℝ) :
    Integrable (coulombPairIntegrand P (ballIndicator P.N R) (ballIndicator P.N S))
      (spacePair P.N) := by
  have hw : AdmissibleFunction P (ballIndicator P.N S) :=
    ⟨ballIndicator_memLp _ _ _, ballIndicator_memLp _ _ _⟩
  have he : absPow P.p (ballIndicator P.N S) = ballIndicator P.N S := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Space P.N) S <;>
      simp [absPow, ballIndicator, hx, Real.zero_rpow hP.p_pos.ne']
  unfold coulombPairIntegrand
  simpa only [he] using hw.ball_riesz_product_integrable hP R

private theorem rho_eq (N : ℕ) (a : ℝ) (x : Space N) :
    ρ N a x = a * ballIndicator N (ballRadius N a) x := by
  simp only [ρ, ballLayer, ballIndicator, Set.indicator, Metric.mem_ball, dist_zero_right]
  split_ifs <;> simp

private theorem rho_integrable {P : Parameters} (hP : P.IsAdmissible) (a b : ℝ) :
    Integrable (coulombPairIntegrand P (ρ P.N a) (ρ P.N b)) (spacePair P.N) := by
  apply ((spatial_integrable hP (ballRadius P.N a) (ballRadius P.N b)).const_mul (a*b)).congr
  exact Eventually.of_forall fun z => by simp only [coulombPairIntegrand, rho_eq]; ring

private theorem ballD_coulomb {P : Parameters} (hP : P.IsAdmissible) (a b : ℝ) :
    ballD P.N P.alpha a b = coulombPair P (ρ P.N a) (ρ P.N b) := by
  rw [coulombPair, integral_prod _ (rho_integrable hP a b)]
  unfold ballD
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (integral_const_mul _ _).symm

theorem ballD_symm {P : Parameters} (hP : P.IsAdmissible) {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) :
    ballD P.N P.alpha a b = ballD P.N P.alpha b a := by
  exact (ballD_coulomb hP a b).trans ((coulombPair_symm _ _ _).trans (ballD_coulomb hP b a).symm)

private def quad (P : Parameters) (k l : ℝ → ℝ)
    (w : (ℝ × ℝ) × (Space P.N × Space P.N)) :=
  ballLayer P.N k w.1.1 w.2.1 * (rieszKernel P.N P.alpha (w.2.1-w.2.2) *
    ballLayer P.N l w.1.2 w.2.2)

private theorem prod_kernel_meas {X : Type} [MeasurableSpace X]
    (f g : ℝ × X → ℝ) (h : X × X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) :
    Measurable (fun az : (ℝ × ℝ) × (X × X) =>
      f (az.1.1,az.2.1) * (h az.2 * g (az.1.2,az.2.2))) := by
  have hp : Measurable (fun az : (ℝ × ℝ) × (X × X) => (az.1.1,az.2.1)) :=
    measurable_fst.fst.prodMk measurable_snd.fst
  have hq : Measurable (fun az : (ℝ × ℝ) × (X × X) => (az.1.2,az.2.2)) :=
    measurable_fst.snd.prodMk measurable_snd.snd
  have hr : Measurable (fun az : (ℝ × ℝ) × (X × X) => az.2) := measurable_snd
  exact (hf.comp hp).mul ((hh.comp hr).mul (hg.comp hq))

set_option maxHeartbeats 400000 in
private theorem quad_meas {P : Parameters} {k l : ℝ → ℝ}
    (hk : Measurable k) (hl : Measurable l) : Measurable (quad P k l) := by
  have hm : Measurable (fun z : Space P.N × Space P.N => rieszKernel P.N P.alpha (z.1-z.2)) :=
    (rieszKernel_measurable P.N P.alpha).comp (measurable_fst.sub measurable_snd)
  have hf : Measurable (fun x : ℝ × Space P.N => ballLayer P.N k x.1 x.2) := ballLayer_measurable hk
  have hg : Measurable (fun x : ℝ × Space P.N => ballLayer P.N l x.1 x.2) := ballLayer_measurable hl
  unfold quad
  exact prod_kernel_meas (X:=Space P.N) (fun x => ballLayer P.N k x.1 x.2)
    (fun x => ballLayer P.N l x.1 x.2) (fun z => rieszKernel P.N P.alpha (z.1-z.2)) hf hg hm

private theorem rho_bound {N : ℕ} {L a : ℝ} (hp : 0 < L) (ha : L ≤ a) (x : Space N) :
    0 ≤ ρ N a x ∧ ρ N a x ≤ a * ballIndicator N (ballRadius N L) x := by
  have hpa := hp.trans_le ha
  change 0 ≤ (if ‖x‖ < ballRadius N a then a else 0) ∧ _
  by_cases hx : ‖x‖ < ballRadius N a
  · have h := hx.trans_le (ballRadius_antitone hp ha)
    simp [ρ, ballLayer, hx, ballIndicator, Metric.mem_ball, dist_zero_right, h, hpa.le]
  · simp only [ρ, ballLayer, hx, ite_false, le_refl, true_and]
    exact mul_nonneg hpa.le (indicator_nonneg (fun _ _ => zero_le_one) x)

private theorem quad_integrable {P : Parameters} (hP : P.IsAdmissible)
    {k l : ℝ → ℝ} (hk : Measurable k) (hl : Measurable l)
    (ik : IntegrableOn k (Ioo 0 1)) (il : IntegrableOn l (Ioo 0 1))
    {L M : ℝ} (hL : 0 < L) (lo : ∀ s ∈ Ioo (0:ℝ) 1, L ≤ k s)
    (hM : 0 < M) (mo : ∀ s ∈ Ioo (0:ℝ) 1, M ≤ l s) :
    Integrable (quad P k l) ((τ.prod τ).prod (spacePair P.N)) := by
  have hmajor := (ik.mul_prod il).mul_prod (spatial_integrable hP (ballRadius P.N L) (ballRadius P.N M))
  apply hmajor.mono' (quad_meas hk hl).aestronglyMeasurable
  have hm : ∀ᵐ s ∂τ, s ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hf := (Measure.quasiMeasurePreserving_fst (μ:=τ) (ν:=τ)).ae hm
  have hs := (Measure.quasiMeasurePreserving_snd (μ:=τ) (ν:=τ)).ae hm
  have hz := (Measure.quasiMeasurePreserving_fst (μ:=τ.prod τ) (ν:=spacePair P.N)).ae (hf.and hs)
  filter_upwards [hz] with w hw
  have hx := rho_bound hL (lo _ hw.1) w.2.1
  have hy := rho_bound hM (mo _ hw.2) w.2.2
  have hK := rieszKernel_nonneg hP.alpha_pos hP.alpha_lt_N (w.2.1-w.2.2)
  have hh := mul_le_mul hx.2 (mul_le_mul_of_nonneg_left hy.2 hK)
    (mul_nonneg hK hy.1) (hx.1.trans hx.2)
  change ‖ρ P.N (k w.1.1) w.2.1 * (_ * ρ P.N (l w.1.2) w.2.2)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg hx.1 (mul_nonneg hK hy.1))]
  unfold coulombPairIntegrand
  linarith only [hh]

private theorem quad_fiber {P : Parameters} (hP : P.IsAdmissible)
    (k l : ℝ → ℝ) (a : ℝ × ℝ) :
    (∫ z, quad P k l (a,z) ∂(spacePair P.N)) = ballD P.N P.alpha (k a.1) (l a.2) := by
  rw [ballD_coulomb hP]
  unfold quad coulombPair coulombPairIntegrand ρ ballLayer
  rfl

theorem ballD_prod_integrable {P : Parameters} (hP : P.IsAdmissible)
    {k l : ℝ → ℝ} (hk : Measurable k) (hl : Measurable l)
    (ik : IntegrableOn k (Ioo 0 1)) (il : IntegrableOn l (Ioo 0 1))
    {L M : ℝ} (hL : 0 < L) (lo : ∀ s ∈ Ioo (0:ℝ) 1, L ≤ k s)
    (hM : 0 < M) (mo : ∀ s ∈ Ioo (0:ℝ) 1, M ≤ l s) :
    Integrable (fun z : ℝ × ℝ => ballD P.N P.alpha (k z.1) (l z.2)) (τ.prod τ) := by
  have hq := quad_integrable hP hk hl ik il hL lo hM mo
  have hj := Integrable.integral_prod_left (μ:=τ.prod τ) (ν:=spacePair P.N) (f:=quad P k l) hq
  exact hj.congr (Eventually.of_forall (quad_fiber hP k l))

theorem ballD_integrableOn_right {P : Parameters} (hP : P.IsAdmissible) {a : ℝ} (ha : 0 < a)
    {k : ℝ → ℝ} (hk : Measurable k) (hi : IntegrableOn k (Ioo 0 1))
    {L : ℝ} (hL : 0 < L) (lo : ∀ s ∈ Ioo (0:ℝ) 1, L ≤ k s) :
    IntegrableOn (fun s => ballD P.N P.alpha a (k s)) (Ioo (0:ℝ) 1) := by
  have hc : IntegrableOn (fun _ : ℝ => a) (Ioo (0:ℝ) 1) := integrableOn_const (by simp)
  have hh := ballD_prod_integrable hP measurable_const hk hc hi ha (fun _ _ => le_rfl) hL lo
  have h := (integrable_prod_iff hh.aestronglyMeasurable).mp hh
  have hne : τ ≠ 0 := by simp [τ, Measure.restrict_eq_zero]
  let : NeZero τ := ⟨hne⟩
  exact h.1.exists.choose_spec

private theorem quad_row (P : Parameters) (k : ℝ → ℝ) (z : Space P.N × Space P.N) :
    (∫ a : ℝ × ℝ, quad P k k (a,z) ∂(τ.prod τ)) =
      coulombPairIntegrand P (layerCurve P.N k) (layerCurve P.N k) z := by
  unfold quad coulombPairIntegrand
  calc
    _ = ∫ a : ℝ × ℝ, rieszKernel P.N P.alpha (z.1-z.2) *
        (ballLayer P.N k a.1 z.1 * ballLayer P.N k a.2 z.2) ∂(τ.prod τ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun a => by
        change ballLayer P.N k a.1 z.1 * (_ * ballLayer P.N k a.2 z.2) = _
        ring
    _ = _ := by
      rw [integral_const_mul, integral_prod_mul (fun a => ballLayer P.N k a z.1)
        (fun a => ballLayer P.N k a z.2)]
      unfold layerCurve
      ring

theorem densityInteraction_eq_ballD {P : Parameters} (hP : P.IsAdmissible)
    {k : ℝ → ℝ} (hk : Measurable k) (hi : IntegrableOn k (Ioo 0 1))
    {L : ℝ} (hL : 0 < L) (lo : ∀ s ∈ Ioo (0:ℝ) 1, L ≤ k s) :
    densityInteraction P (layerCurve P.N k) = ∫ s in Ioo (0:ℝ) 1,
      ∫ t in Ioo (0:ℝ) 1, ballD P.N P.alpha (k s) (k t) := by
  have hq := quad_integrable hP hk hk hi hi hL lo hL lo
  have hc : Integrable (coulombPairIntegrand P (layerCurve P.N k) (layerCurve P.N k))
      (spacePair P.N) :=
    hq.integral_prod_right.congr (Eventually.of_forall (quad_row P k))
  have hh := ballD_prod_integrable hP hk hk hi hi hL lo hL lo
  calc
    _ = ∫ z, coulombPairIntegrand P (layerCurve P.N k) (layerCurve P.N k) z ∂(spacePair P.N) := by
      rw [integral_prod _ hc]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (integral_const_mul _ _).symm
    _ = ∫ z, ∫ a, quad P k k (a,z) ∂(τ.prod τ) ∂(spacePair P.N) :=
      integral_congr_ae (Eventually.of_forall fun z => (quad_row P k z).symm)
    _ = ∫ a, ∫ z, quad P k k (a,z) ∂(spacePair P.N) ∂(τ.prod τ) :=
      (integral_prod_symm _ hq).symm.trans (integral_prod _ hq)
    _ = ∫ a : ℝ × ℝ, ballD P.N P.alpha (k a.1) (k a.2) ∂(τ.prod τ) :=
      integral_congr_ae (Eventually.of_forall (quad_fiber hP k k))
    _ = _ := integral_prod _ hh

end TF21
end
end

section
noncomputable section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
namespace TF21

theorem cut_measurable (t c : ℝ) {k : ℝ → ℝ} (hm : Measurable k) :
    Measurable (cut t c k) := measurable_const.piecewise measurableSet_Iio hm

theorem cut_integrableOn (t c : ℝ) {k : ℝ → ℝ} (hi : IntegrableOn k (Ioo (0:ℝ) 1)) :
    IntegrableOn (cut t c k) (Ioo (0:ℝ) 1) := by
  have hh : IntegrableOn (fun _ : ℝ => c) (Ioo (0:ℝ) 1) := integrableOn_const (by simp)
  exact Integrable.piecewise measurableSet_Iio.nullMeasurableSet hh.integrableOn hi.integrableOn

theorem cut_lower {k : ℝ → ℝ} {t L : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hi : IntegrableOn k (Ioo (0:ℝ) 1)) (lo : ∀ s ∈ Ioo (0:ℝ) 1, L ≤ k s) :
    ∀ s ∈ Ioo (0:ℝ) 1, L ≤ cut t (curvePrimitive k t / t) k s := by
  have hsub : Ioo (0:ℝ) t ⊆ Ioo 0 1 := fun _ hs => ⟨hs.1,hs.2.trans ht.2⟩
  have hconst : (∫ _ in Ioo (0:ℝ) t, L) = L*t := by
    rw [setIntegral_const,Real.volume_real_Ioo_of_le ht.1.le,sub_zero,smul_eq_mul,mul_comm]
  have hav : L ≤ curvePrimitive k t / t := by
    apply (le_div_iff₀ ht.1).mpr
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo]))
      (hi.mono_set hsub) measurableSet_Ioo (fun x hx => lo x (hsub hx))
  intro s hs
  unfold cut
  split_ifs
  · exact hav
  · exact lo s hs

private theorem cut_row {k g : ℝ → ℝ} {t L : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hL : 0 < L) (lo : ∀ s ∈ Ioo (0:ℝ) 1, L ≤ k s)
    (hi : IntegrableOn k (Ioo (0:ℝ) 1)) (hc : ConcaveOn ℝ (Ioi 0) g)
    (ig : IntegrableOn (fun s => g (k s)) (Ioo (0:ℝ) 1))
    (ij : IntegrableOn (fun s => g (cut t (curvePrimitive k t/t) k s)) (Ioo (0:ℝ) 1)) :
    (∫ s in Ioo (0:ℝ) 1, g (k s)) ≤ ∫ s in Ioo (0:ℝ) 1, g (cut t (curvePrimitive k t/t) k s) := by
  let c := curvePrimitive k t/t
  have hsub : Ioo (0:ℝ) t ⊆ Ioo 0 1 := fun _ hs => ⟨hs.1,hs.2.trans ht.2⟩
  have hLI : Ici L ⊆ Ioi 0 := fun _ hy => hL.trans_le hy
  have haj : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) t), k s ∈ Ici L := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=t))] with s hs
    exact lo s (hsub hs)
  have hj := (hc.subset hLI (convex_Ici L)).le_map_set_average
    ((hc.continuousOn isOpen_Ioi).mono hLI) isClosed_Ici
    (by simp [Real.volume_Ioo,ht.1]) (by simp [Real.volume_Ioo]) haj
    (hi.mono_set hsub) (ig.mono_set hsub)
  rw [setAverage_eq, setAverage_eq, Real.volume_real_Ioo_of_le ht.1.le, sub_zero,
    smul_eq_mul, smul_eq_mul] at hj
  have hav : (∫ s in Ioo (0:ℝ) t, g (k s)) ≤ g c*t := by
    apply (div_le_iff₀ ht.1).mp
    simpa only [c,curvePrimitive,div_eq_inv_mul] using hj
  have hin : (∫ s in Ioo (0:ℝ) t, g (cut t c k s)) = g c*t := by
    calc _ = ∫ _ in Ioo (0:ℝ) t, g c := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro s hs
          simp [cut,hs.2]
         _ = _ := by
           rw [setIntegral_const,Real.volume_real_Ioo_of_le ht.1.le,sub_zero,smul_eq_mul,mul_comm]
  have hout : (∫ s in Ioo (0:ℝ) 1 \ Ioo 0 t, g (k s)) =
      (∫ s in Ioo (0:ℝ) 1 \ Ioo 0 t, g (cut t c k s)) := by
    apply setIntegral_congr_fun (measurableSet_Ioo.diff measurableSet_Ioo)
    intro s hs
    have hn : ¬ s < t := fun hh => hs.2 ⟨hs.1.1,hh⟩
    simp [cut,hn]
  rw [setIntegral_sdiff measurableSet_Ioo ig hsub,
      setIntegral_sdiff measurableSet_Ioo ij hsub] at hout
  linarith only [hav,hin,hout]

theorem cut_improves {P : Parameters} (hP : P.IsAdmissible)
    {k : ℝ → ℝ} (hk : TF21Layer.GoodSlope k) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hc : ∀ a : ℝ, 0 < a → ConcaveOn ℝ (Ioi 0) (ballD P.N P.alpha a)) :
    densityInteraction P (layerCurve P.N k) ≤
      densityInteraction P (layerCurve P.N (cut t (curvePrimitive k t/t) k)) := by
  let c := curvePrimitive k t/t
  let j := cut t c k
  let τ := volume.restrict (Ioo (0:ℝ) 1)
  let F := ballD P.N P.alpha
  obtain ⟨L,hL,lo⟩ := hk.lower
  have hmj : Measurable j := cut_measurable t c hk.meas
  have hij : IntegrableOn j (Ioo (0:ℝ) 1) := cut_integrableOn t c hk.int
  have loj : ∀ a ∈ Ioo (0:ℝ) 1, L ≤ j a := cut_lower ht hk.int lo
  have row (a : ℝ) (ha : 0 < a) : (∫ b, F a (k b) ∂τ) ≤ ∫ b, F a (j b) ∂τ :=
    cut_row ht hL lo hk.int (hc a ha) (ballD_integrableOn_right hP ha hk.meas hk.int hL lo)
      (ballD_integrableOn_right hP ha hmj hij hL loj)
  have lift (g : ℝ → ℝ) (hm : Measurable g) (hi : IntegrableOn g (Ioo (0:ℝ) 1))
      (hg : ∀ s ∈ Ioo (0:ℝ) 1, L ≤ g s) :
      (∫ a, ∫ b, F (g a) (k b) ∂τ ∂τ) ≤ ∫ a, ∫ b, F (g a) (j b) ∂τ ∂τ := by
    apply integral_mono_ae
      ((ballD_prod_integrable hP hm hk.meas hi hk.int hL hg hL lo).integral_prod_left)
      ((ballD_prod_integrable hP hm hmj hi hij hL hg hL loj).integral_prod_left)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with a ha
    exact row _ (hL.trans_le (hg a ha))
  have hkj := ballD_prod_integrable hP hk.meas hmj hk.int hij hL lo hL loj
  rw [densityInteraction_eq_ballD hP hk.meas hk.int hL lo,
      densityInteraction_eq_ballD hP hmj hij hL loj]
  calc
    _ ≤ ∫ a, ∫ b, F (k a) (j b) ∂τ ∂τ := lift k hk.meas hk.int lo
    _ = ∫ b, ∫ a, F (k a) (j b) ∂τ ∂τ :=
      (integral_prod _ hkj).symm.trans (integral_prod_symm _ hkj)
    _ = ∫ b, ∫ a, F (j b) (k a) ∂τ ∂τ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro b hb
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      exact ballD_symm hP (hL.trans_le (lo a ha)) (hL.trans_le (loj b hb))
    _ ≤ _ := lift j hmj hij loj

end TF21
end
end

section
noncomputable section
open TfcTf000 TfcTf000.P2Mass TF21Layer MeasureTheory Set Filter
namespace TF21

private lemma ordered_pair_gain {P : Parameters} (hP : P.IsAdmissible) {a b c d : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hab : b ≤ a) (hcd : d ≤ c) :
    (ballD P.N P.alpha a b + ballD P.N P.alpha c d)/2 ≤
      ballD P.N P.alpha (pm (1-P.alpha/P.N) a c) (pm (1-P.alpha/P.N) b d) := by
  let β := 1-P.alpha/(P.N:ℝ)
  have hβ : 0 < β := sub_pos.mpr ((div_lt_one hP.N_pos_real).mpr hP.alpha_lt_N)
  have h := massG_concave hP.1 hP.alpha_pos hP.alpha_lt_N
  let W := {z : ℝ × ℝ | 0 < z.2 ∧ z.2 ≤ z.1}
  have h1 : (a^β,b^β) ∈ W := ⟨Real.rpow_pos_of_pos hb _,Real.rpow_le_rpow hb.le hab hβ.le⟩
  have h2 : (c^β,d^β) ∈ W := ⟨Real.rpow_pos_of_pos hd _,Real.rpow_le_rpow hd.le hcd hβ.le⟩
  have hv := h.2 h1 h2 (show 0 ≤ (1/2:ℝ) by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  change 1/2*ballD P.N P.alpha ((a^β)^β⁻¹) ((b^β)^β⁻¹) +
    1/2*ballD P.N P.alpha ((c^β)^β⁻¹) ((d^β)^β⁻¹) ≤
    ballD P.N P.alpha ((1/2*a^β+1/2*c^β)^β⁻¹) ((1/2*b^β+1/2*d^β)^β⁻¹) at hv
  simp only [Real.rpow_rpow_inv (hb.le.trans hab) hβ.ne',Real.rpow_rpow_inv hb.le hβ.ne',
    Real.rpow_rpow_inv (hd.le.trans hcd) hβ.ne',Real.rpow_rpow_inv hd.le hβ.ne'] at hv
  change _ ≤ ballD P.N P.alpha (((a^β+c^β)/2)^β⁻¹) (((b^β+d^β)/2)^β⁻¹)
  convert hv using 1 <;> ring_nf

theorem mix_improves {P : Parameters} (hP : P.IsAdmissible) {k l : ℝ → ℝ}
    (hk : GoodSlope k) (hl : GoodSlope l) :
    (densityInteraction P (layerCurve P.N k) + densityInteraction P (layerCurve P.N l))/2 ≤
      densityInteraction P (layerCurve P.N (mix (1-P.alpha/(P.N:ℝ)) k l)) := by
  let β := 1-P.alpha/(P.N:ℝ)
  let m := mix β k l
  have hb : 0 < β := sub_pos.mpr ((div_lt_one hP.N_pos_real).mpr hP.alpha_lt_N)
  have hm : GoodSlope m := mix_good hb (sub_le_self _ (div_nonneg hP.alpha_pos.le hP.N_pos_real.le)) hk hl
  let μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  let pair := fun (v : ℝ → ℝ) (q : ℝ × ℝ) => ballD P.N P.alpha (v q.1) (v q.2)
  have rep (v : ℝ → ℝ) (hv : GoodSlope v) :
      Integrable (pair v) (μ.prod μ) ∧
      densityInteraction P (layerCurve P.N v) = ∫ q, pair v q ∂μ.prod μ := by
    obtain ⟨L,hL,hlo⟩ := hv.lower
    have hi := ballD_prod_integrable hP hv.meas hv.meas hv.int hv.int hL hlo hL hlo
    exact ⟨hi,(densityInteraction_eq_ballD hP hv.meas hv.int hL hlo).trans (integral_prod _ hi).symm⟩
  obtain ⟨ik,hk'⟩ := rep k hk
  obtain ⟨il,hl'⟩ := rep l hl
  obtain ⟨im,hm'⟩ := rep m hm
  change _ ≤ densityInteraction P (layerCurve P.N m)
  rw [hk',hl',hm',← integral_add ik il,← integral_div]
  apply integral_mono_ae ((ik.add il).div_const 2) im
  have hs : ∀ᵐ s ∂μ, s ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae hs,
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae hs] with q hs ht
  change (ballD P.N P.alpha (k q.1) (k q.2) + ballD P.N P.alpha (l q.1) (l q.2))/2 ≤
    ballD P.N P.alpha (m q.1) (m q.2)
  rcases le_total q.2 q.1 with h | h
  · exact ordered_pair_gain hP (slope_pos hk ht) (slope_pos hl ht) (hk.mono ht hs h) (hl.mono ht hs h)
  · rw [ballD_symm hP (slope_pos hk hs) (slope_pos hk ht),
      ballD_symm hP (slope_pos hl hs) (slope_pos hl ht),
      ballD_symm hP (slope_pos hm hs) (slope_pos hm ht)]
    exact ordered_pair_gain hP (slope_pos hk hs) (slope_pos hl hs) (hk.mono hs ht h) (hl.mono hs ht h)

end TF21
end
end

section
namespace TF21
open TF21Layer TfcTf000 TfcTf000.RadialBoundary TfcTf000.OriginalSymmetry
open TfcTf000.P2Mass TfcTf000.BoundaryScalar MeasureTheory Set

set_option maxHeartbeats 1400000 in
theorem unique {P : Parameters} {u v : Profile P.N} (hu : IsGroundState P u)
    (hv : IsGroundState P v) (hp : 2 < P.p)
    (hm : P.p*(2-P.alpha/(P.N:ℝ)) ≤ P.q) : TranslationEquivalent u v := by
  obtain ⟨u',hu',eu,⟨wu⟩⟩ := original_ground_has_translated_weakRadialWitness hu
  obtain ⟨v',hv',ev,⟨wv⟩⟩ := original_ground_has_translated_weakRadialWitness hv
  obtain ⟨a,ha,k,hk,hku,_,t,ht,ekt,hk0⟩ := TF21.ground_layers hu' hp wu
  obtain ⟨b,hb,l,hl,hlv,_,r,hr,elr,hl0⟩ := TF21.ground_layers hv' hp wv
  by_cases hkl : EqOn k l (Ioo (0:ℝ) 1)
  · refine eu.trans (TranslationEquivalent.trans ?_ ev.symm)
    refine ⟨0, ?_⟩
    rw [translate_zero]
    apply eq_of_scaled_density hu' hv' ha hb
    filter_upwards [hku,hlv] with x hx hy
    refine hx.symm.trans (Eq.trans ?_ hy)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    simp only [ballLayer,hkl hz]
  exfalso
  have hP := hu.isAdmissible
  have hq := hP.q_gt_p
  have hpos : 0 < P.p := by linarith
  let β := 1-P.alpha/(P.N:ℝ)
  have hβ : 0 < β := sub_pos.mpr ((div_lt_one hP.N_pos_real).mpr hP.alpha_lt_N)
  have hβ' : β ≤ 1 := sub_le_self _ (div_pos hP.alpha_pos hP.N_pos_real).le
  have hmq : 1+β ≤ P.q/P.p := by
    apply (le_div_iff₀ hpos).mpr
    convert hm using 1
    dsimp [β]
    ring
  let T := (jumpValue P.p P.q)^P.p
  obtain ⟨hT,hj,hjt⟩ := jump_data hp hq
  obtain ⟨s,hs,es⟩ := mix_cross hβ hβ' hk hl hT ht hr hk0 hl0
  have hmix := mix_good hβ hβ' hk hl
  have hc := cut_measurable s (T/s) hmix.meas
  have hi := cut_integrableOn s (T/s) hmix.int
  obtain ⟨L,hL,hlo⟩ := hmix.lower
  have hcl := cut_lower hs hmix.int hlo
  rw [es] at hcl
  obtain ⟨w, hw, hw0, hmw⟩ := lift_any hP hp hc hi hL hcl
  obtain ⟨_,hK,hKo⟩ := hk.lower
  obtain ⟨_,hR,hRo⟩ := hl.lower
  obtain ⟨hCu,hDu⟩ := local_cost_of_density hP hp hk.meas hk.int hK hKo hku
  obtain ⟨hCv,hDv⟩ := local_cost_of_density hP hp hl.meas hl.int hR hRo hlv
  obtain ⟨hCw,hDw⟩ := local_cost_of_density hP hp hc hi hL hcl hmw
  refine energy_barrier hu' hv' ha hb hw hw0 ?_ ?_
  · rw [hCu,hCv,hCw,original_cost hP.1 hk ht ekt hp hq hj hk0,
      original_cost hP.1 hl hr elr hp hq hj hl0, flat_cost hP.1 hmix hs es hp hq hj]
    exact cost_lt hp hq hβ hβ' hmq hk hl hT hjt ht hr ekt elr hk0 hl0 hkl
  · rw [hDu,hDv,hDw]
    have hc' := cut_improves hP hmix hs (fun _ h => ballD_concave_right hP h)
    rw [es] at hc'
    exact (mix_improves hP hk hl).trans hc'

end TF21
end

set_option maxHeartbeats 1800000 in
theorem Conjectures.Tfc.Tf021 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    ∀ (N : ℕ) (α p q : ℝ), (N=1 ∨ N=2) → 0 < α → α < (N : ℝ) → 2 < p → p*(2-α/(N : ℝ)) ≤ q → q ≤ 2*p → target N α p q) := by
  classical
  intro target N α p q hn hα ha hp hm _hq
  unfold target
  intro X K potential D C E P admissible ground u v hu hv
  let par : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hN : 1 ≤ N := by omega
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hpar : par.IsAdmissible := by
    refine ⟨hN,hα,ha,?_,?_⟩
    · change ((N : ℝ)+α)/(N : ℝ) < p
      exact lt_trans ((div_lt_iff₀ hn').mpr (show (N : ℝ)+α < 2*N by linarith)) hp
    · change 2*(N : ℝ)*p/((N : ℝ)+α) < q
      apply lt_of_lt_of_le _ hm
      apply (div_lt_iff₀ (add_pos hn' hα)).mpr
      have h : 0 < α*((N:ℝ)-α) := mul_pos hα (sub_pos.mpr ha)
      field_simp
      linarith only [h]
  have hP (j : X → ℝ) : TfcTf000.pohozaev par j = P j := by
    rw [TfcTf000.pohozaev_eq_localEnergy]
    rfl
  have hcomp (j : X → ℝ) : TfcTf000.IsPohozaevCompetitor par j ↔ admissible j := by
    unfold TfcTf000.IsPohozaevCompetitor
    rw [hP]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨a,b,c,d⟩, fun ⟨a,b,c,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩
  have hgs (j : X → ℝ) (hj : ground j) : TfcTf000.IsGroundState par j := by
    have hj' := (hcomp j).mpr hj.1
    exact ⟨hpar, ⟨hj'.1, hj.2.1, hj'.2.1, hj.2.2.1⟩, hj',
      fun w hw => hj.2.2.2 w ((hcomp w).mp hw)⟩
  exact TF21.unique (hgs u hu) (hgs v hv) hp hm
