import Conjectures.Tfc.Tf074.Tf024Group2
import Conjectures.Tfc.Tf074.Tf072Jacobi
import Conjectures.Tfc.Tf074.Tf072KernelGeometry
import Conjectures.Tfc.Tf074.Tf072NearRows
import Conjectures.Tfc.Tf074.Tf072Pressure
import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf072 by kamyururi (b85dd8cba), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf072.CompactLimit
section
/- Compactness at the hard limit and reduction of all three conclusions to the row estimate. -/

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000 HardCap HalfspacePolarization
open scoped Topology ENNReal
noncomputable section

def cfg (q : ℝ) : Parameters := ⟨3,1,3/2,q⟩
def power (q : ℝ) := 2*q-3

structure FProfile (q : ℝ) (v : X → ℝ) : Prop where
  ground : IsGroundState (cfg q) v
  cont : Continuous v
  pos : ∀ x, 0 < v x
  center : centered v

lemma FProfile.witness {q : ℝ} {v : X → ℝ} (h : FProfile q v) :
    Nonempty (RadialBoundary.WeakRadialWitness v) :=
  centered_witness h.ground.isSolution.2.1 h.center

lemma FProfile.power_ge {q : ℝ} {v : X → ℝ} (h : FProfile q v) : 1 ≤ power q := by
  have hb := h.ground.isAdmissible.2.2.2.2
  norm_num [cfg] at hb
  unfold power
  linarith

lemma FProfile.law {q : ℝ} {v : X → ℝ} (h : FProfile q v) (x : X) :
    pot v x = res (power q) (Real.sqrt (v x)) := by
  have he := continuous_ground_law h.ground (by norm_num [cfg]) h.cont h.pos x
  change pot v x = v x^((2:ℝ)-3/2) + v x^(q-3/2) at he
  rw [he,res,Real.sqrt_eq_rpow,← Real.rpow_mul (h.pos x).le,
    show (2:ℝ)-3/2=1/2 by norm_num,show 1/2*power q=q-3/2 by unfold power; ring]

lemma FProfile.pot_cont {q : ℝ} {v : X → ℝ} (h : FProfile q v) : Continuous (pot v) :=
  h.ground.isSolution.potential_continuous h.ground.isAdmissible

lemma FProfile.pot_int {q : ℝ} {v : X → ℝ} (h : FProfile q v) (x : X) :
    Integrable (fun y => k (x-y) * |v y|^((3:ℝ)/2)) volume :=
  h.ground.isSolution.potential_row_integrable h.ground.isAdmissible x

lemma centered_radial {v : X → ℝ} (hc : centered v) (hv : Continuous v)
    (x y : X) (hxy : ‖x‖=‖y‖) : v x = v y := by
  by_cases h : x=y
  · rw [h]
  obtain ⟨n,_,he⟩ := BallRadial.exists_reflection_of_same_center_norm (a := 0) h (by simpa using hxy)
  rw [inner_zero_right] at he
  obtain ⟨f,_,hf⟩ := hc
  have hs : v =ᵐ[volume] v ∘ reflection n 0 := by
    filter_upwards [hf,(reflection_measurePreserving n 0).quasiMeasurePreserving.ae hf] with z hz hr
    have hn : ‖reflection n 0 z‖ = ‖z‖ := by
      simpa only [reflection,zero_smul,sub_zero,map_zero,add_zero] using reflection_sub_norm n 0 z 0
    simp only [Function.comp_apply,hz,hr,hn]
  have hsym := (Continuous.ae_eq_iff_eq volume hv (hv.comp (reflection_continuous n 0))).mp hs
  simpa only [Function.comp_apply,he] using congrFun hsym x

lemma FProfile.pot_radial {q : ℝ} {v : X → ℝ} (h : FProfile q v)
    (x y : X) (hxy : ‖x‖=‖y‖) : pot v x = pot v y := by
  rw [h.law x,h.law y,centered_radial h.center h.cont x y hxy]

lemma FProfile.pot_bounded {q : ℝ} {v : X → ℝ} (h : FProfile q v) (x : X) :
    |pot v x| ≤ pot v 0 := by
  rw [abs_of_nonneg (pot_nonneg _ _)]
  by_cases hz : x=0
  · rw [hz]
  obtain ⟨w⟩ := h.witness
  have hs := P2Mass.ground_potential_strictAntiOn_general h.ground w pole_norm
  have hp := norm_pos_iff.mpr hz
  have he : ‖‖x‖ • pole‖=‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg hp.le,pole_norm,mul_one]
  have hlt : pot v (‖x‖ • pole) < pot v ((0:ℝ) • pole) :=
    hs (mem_Ici.mpr le_rfl) (mem_Ici.mpr hp.le) hp
  rw [zero_smul,h.pot_radial _ _ he] at hlt
  exact hlt.le

lemma FProfile.eq_of_pot_eq {q : ℝ} {v w : X → ℝ} (hv : FProfile q v) (hw : FProfile q w)
    (he : ∀ x, pot v x = pot w x) : v = w := by
  funext x
  have hs := response_injective hv.power_ge (Real.sqrt_pos.mpr (hv.pos x))
    (Real.sqrt_pos.mpr (hw.pos x)) ((hv.law x).symm.trans ((he x).trans (hw.law x)))
  rw [← Real.sq_sqrt (hv.pos x).le,← Real.sq_sqrt (hw.pos x).le,hs]

structure FLimit (q : ℕ → ℝ) (v : ℕ → X → ℝ) (u : X → ℝ) : Prop where
  profile : ∀ n, FProfile (q n) (v n)
  cap_u : cap u
  cont_u : Continuous u
  law : ∀ x, u x = min ((pot u x)^2) 1
  val : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x))
  valpot : ∀ x, Tendsto (fun n => pot (v n) x) atTop (𝓝 (pot u x))

lemma FLimit.comp {q : ℕ → ℝ} {v : ℕ → X → ℝ} {u : X → ℝ}
    (h : FLimit q v u) {i : ℕ → ℕ} (hi : StrictMono i) : FLimit (q ∘ i) (v ∘ i) u :=
  ⟨fun n => h.profile (i n),h.cap_u,h.cont_u,h.law,
    fun x => (h.val x).comp hi.tendsto_atTop,fun x => (h.valpot x).comp hi.tendsto_atTop⟩

lemma FLimit.root {q : ℕ → ℝ} {v : ℕ → X → ℝ} {u : X → ℝ}
    (h : FLimit q v u) (x : X) :
    Tendsto (fun n => Real.sqrt (v n x)) atTop (𝓝 (min (pot u x) 1)) := by
  have hlimit := (h.val x).sqrt
  rw [h.law x] at hlimit
  have hn := pot_nonneg u x
  rcases le_total (pot u x) 1 with he|he
  · rw [min_eq_left (by nlinarith : pot u x^2 ≤ 1),Real.sqrt_sq hn] at hlimit
    rwa [min_eq_left he]
  · rw [min_eq_right (by nlinarith : 1 ≤ pot u x^2),Real.sqrt_one] at hlimit
    rwa [min_eq_right he]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000 HardCap
open scoped Topology ENNReal
noncomputable section

set_option maxHeartbeats 800000 in
theorem frozen_extract {q : ℕ → ℝ} {g : ℕ → X → ℝ}
    (hq : Tendsto q atTop atTop) (hg : ∀ j, 9/4 < q j ∧ Ground072 3 1 (3/2) (q j) (g j)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ (z : ℕ → X) (v : ℕ → X → ℝ) (u : X → ℝ),
      (∀ j, ∀ᵐ x ∂volume, v j x = g (i j) (x+z j)) ∧ FLimit (q ∘ i) v u := by
  have hN : 2 ≤ (3:ℕ) := by norm_num
  have ha : (0:ℝ)<1 := zero_lt_one
  have han : (1:ℝ) < min 2 ((3:ℕ):ℝ) := by norm_num
  have hp : (1:ℝ)+1/((3:ℕ):ℝ)<3/2 := by norm_num
  have hp2 : (3:ℝ)/2<2 := by norm_num
  have hn : 1 ≤ (3:ℕ) := by norm_num
  have haN := han.trans_le (min_le_right _ _)
  have hg0 (j : ℕ) : 2*((3:ℕ):ℝ)*(3/2)/(((3:ℕ):ℝ)+1) < q j ∧
      frozenGround 3 1 (3/2) (q j) (g j) :=
    ⟨by convert (hg j).1 using 1; norm_num, (hg j).2⟩
  obtain ⟨z,v,s,t,hr,hpeak,hs,hg',hpos,ht,_,_,hf⟩ :=
    frozen_compact hN ha han hp hp2 hq (g:=g) hg0
  let vs := v ∘ s
  let qs := q ∘ s
  have hqs := hq.comp hs.tendsto_atTop
  have hgs (j : ℕ) : IsGroundState ⟨3,1,3/2,qs j⟩ (vs j) := hg' (s j)
  have hcs (j : ℕ) : Continuous (vs j) := (hr (s j)).2.1
  have hrs (j : ℕ) : centerData (vs j) := (hr (s j)).2.2
  have hps (j : ℕ) (x : X) : 0<vs j x := hpos _ _
  obtain ⟨u,V,_,hV,hu,hu0,hl,hul,_,hfl⟩ :=
    identify_profile hn ha haN hp hp2 (q:=qs) (v:=vs) hqs hgs hcs hps ht
      (hpeak.comp hs.tendsto_atTop) hf
  obtain ⟨hcent,_,_,_,hnnu,hcap,hVp⟩ :=
    limit_geometry hn ha haN hp hp2 hqs hgs hcs hps hrs hu hu0 hl hul hfl
  have hw j := centered_witness (hgs j).isSolution.2.1 (hrs j)
  have hnnV x := (hVp x).le
  have hca x : |u x|≤1 := by rw [abs_of_nonneg (hnnu x)]; exact hcap x
  obtain ⟨_,_,_,_,_,hL2,hnz,hbal,hmin⟩ :=
    limit_energy hn ha haN hp hp2 hqs hgs hw hcs hu hV hu0 hul hfl hnnV hl
  have hVE : V = pot u := funext fun x => (hl x).2
  have heq (x : X) : u x = min ((pot u x)^2) 1 := by
    rw [← hVE,(hl x).1,show 1/((2:ℝ)-3/2) = 2 by norm_num,Real.rpow_two]
  have hcapu : cap u := by
    refine ⟨⟨⟨hL2,ae_of_all _ hca,hnz,hbal⟩,?_⟩,ae_of_all _ hnnu,hcent,ae_of_all _ heq⟩
    intro w hw'
    exact hmin w hw'.1 hw'.2.1 hw'.2.2.1 hw'.2.2.2
  refine ⟨s,hs,z ∘ s,vs,u,fun j => (hr (s j)).1,fun n =>
    ⟨hgs n,hcs n,hps n,hrs n⟩,hcapu,hu,heq,hul.tendsto_at,?_⟩
  intro x
  have hh := hfl.tendsto_at x
  rw [hVE] at hh
  exact hh

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000 HardCap
open scoped Topology ENNReal
noncomputable section

lemma recenter_eq {g h v w : X → ℝ} {z y : X}
    (hv : ∀ᵐ x ∂volume, v x = g (x+z)) (hw : ∀ᵐ x ∂volume, w x = h (x+y))
    (he : v = w) : ∃ a : X, ∀ᵐ x ∂volume, g x = h (x-a) := by
  have hm : MeasurePreserving (fun x : X => x+(-z)) volume volume :=
    measurePreserving_add_right volume (-z)
  refine ⟨z-y,?_⟩
  filter_upwards [hm.quasiMeasurePreserving.ae hv,hm.quasiMeasurePreserving.ae hw]
    with x hx hy
  change v (x+-z) = g (x+-z+z) at hx
  change w (x+-z) = h (x+-z+y) at hy
  rw [he,neg_add_cancel_right] at hx
  rw [show x+-z+y=x-(z-y) by abel] at hy
  exact hx.symm.trans hy

theorem counter_limits (hb : RowGoal) (hf : ¬ FiniteQ) :
    ∃ (q : ℕ → ℝ) (v w : ℕ → X → ℝ) (u : X → ℝ), Tendsto q atTop atTop ∧
      FLimit q v u ∧ FLimit q w u ∧ ∀ j, v j ≠ w j := by
  classical
  unfold FiniteQ at hf
  push Not at hf
  choose q hq hn g h hg hh hne using fun n : ℕ => hf (n:ℝ)
  have ht : Tendsto q atTop atTop :=
    tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  obtain ⟨i,hi,z,v,u,hv,hf⟩ := frozen_extract ht (g:=g) (fun j => ⟨hq j,hg j⟩)
  obtain ⟨s,hs,y,w,r,hw,hh'⟩ := frozen_extract (ht.comp hi.tendsto_atTop)
    (g:=h ∘ i) (fun j => ⟨hq (i j),hh (i j)⟩)
  have hur : u = r := (Continuous.ae_eq_iff_eq volume hf.cont_u hh'.cont_u).mp
    (pair_from_row hb hf.cap_u hh'.cap_u)
  subst r
  refine ⟨q ∘ i ∘ s,v ∘ s,w,u,ht.comp (hi.comp hs).tendsto_atTop,hf.comp hs,hh',?_⟩
  intro j he
  obtain ⟨a,ha⟩ := recenter_eq (hv (s j)) (hw j) he
  exact hne (i (s j)) a (ha.mono fun _ hx hne' => hne' hx)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000 HardCap
open scoped Topology ENNReal
noncomputable section

def fbound (B : ℝ) (x : X) :=
  (Metric.ball (0:X) 1).indicator (fun _ => (2:ℝ)) x + B*outerWeight (7/2) x

lemma fbound_inner (B : ℝ) (x : X) (hx : ‖x‖ < 1) : fbound B x = 2 := by
  have h : x ∈ Metric.ball (0:X) 1 := by simpa using hx
  unfold fbound outerWeight
  rw [indicator_of_mem h,indicator_of_notMem (show ‖x‖ ∉ Ici (1:ℝ) from not_le.mpr hx)]
  simp

lemma fbound_outer (B : ℝ) (x : X) (hx : 1 ≤ ‖x‖) :
    fbound B x = B*‖x‖^(-(7:ℝ)/2) := by
  have h : x ∉ Metric.ball (0:X) 1 := by simpa using hx
  unfold fbound outerWeight
  rw [indicator_of_notMem h,indicator_of_mem (show ‖x‖ ∈ Ici (1:ℝ) from hx),zero_add,neg_div]

lemma fbound_guard {B : ℝ} (hB : 0 ≤ B) : Guard (fbound B) := by
  have ho := outer_weight_integrable (N:=3) (by decide) (show ((3:ℕ):ℝ)<7/2 by norm_num)
  have hi : Integrable ((Metric.ball (0:X) 1).indicator (fun _ => (2:ℝ))) volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  refine ⟨hi.add (ho.const_mul B),?_,⟨max 2 B,le_trans hB (le_max_right _ _),?_⟩,?_⟩
  · intro x
    rcases lt_or_ge ‖x‖ 1 with h|h
    · rw [fbound_inner B x h]; norm_num
    · rw [fbound_outer B x h]; positivity
  · intro x
    rcases lt_or_ge ‖x‖ 1 with h|h
    · rw [fbound_inner B x h]; exact le_max_left _ _
    · rw [fbound_outer B x h]
      exact le_trans (mul_le_of_le_one_right hB
        (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num))) (le_max_right _ _)
  · have ht : Tendsto (fun x : X => ‖x‖) (cocompact X) atTop := tendsto_norm_cocompact_atTop
    have hs := ((tendsto_rpow_neg_atTop (show 0<(7:ℝ)/2 by norm_num)).comp ht).const_mul B
    rw [mul_zero] at hs
    refine hs.congr' ?_
    filter_upwards [ht.eventually_ge_atTop 1] with x hx
    rw [fbound_outer B x hx,neg_div]
    rfl

lemma Guard.paired {m n : X → ℝ} (hm : Guard m) (hn : Guard n) :
    Guard (fun x => 2*(m x+n x)) := by
  obtain ⟨C,hC,hc⟩ := hm.bd
  obtain ⟨D,hD,hd⟩ := hn.bd
  refine ⟨(hm.integ.add hn.integ).const_mul 2,
    fun x => mul_nonneg zero_le_two (add_nonneg (hm.nn x) (hn.nn x)),
    ⟨2*(C+D),by positivity,fun x =>
      mul_le_mul_of_nonneg_left (add_le_add (hc x) (hd x)) zero_le_two⟩,?_⟩
  simpa only [add_zero,mul_zero] using (hm.decay.add hn.decay).const_mul 2

set_option maxHeartbeats 600000 in
lemma finite_guard {q : ℕ → ℝ} {v : ℕ → X → ℝ} (hq : Tendsto q atTop atTop)
    (hv : ∀ n, FProfile (q n) (v n)) :
    ∃ m : X → ℝ, Guard m ∧ ∀ᶠ n in atTop, ∀ᵐ x ∂volume, v n x ≤ m x := by
  have hn : 1 ≤ (3:ℕ) := by decide
  have ha : (0:ℝ)<1 := zero_lt_one
  have han : (1:ℝ) < ((3:ℕ):ℝ) := by norm_num
  have hp : (1:ℝ)+1/((3:ℕ):ℝ)<3/2 := by norm_num
  have hp2 : (3:ℝ)/2<2 := by norm_num
  have hgs (j : ℕ) : IsGroundState ⟨3,1,3/2,q j⟩ (v j) := (hv j).ground
  obtain ⟨b,hpb,C,hC,hbnd⟩ :=
    ground_power_envelope hn ha han hp hp2 hq hgs (fun j => (hv j).witness)
  let L := max ((2:ℝ)^((3:ℝ)/2)) (C^((3:ℝ)/2))
  let B := max 1 (rieszConstant 3 1*L*massMajorant 3 (((3:ℕ):ℝ)-1) (11/4))
  have hL : 0 ≤ L := (Real.rpow_nonneg zero_le_two ((3:ℝ)/2)).trans (le_max_left _ _)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hpb' : 11/4 ≤ 3/2*b := by push_cast at hpb; linarith
  have hnz : ∀ᵐ x ∂volume, x≠(0:X) := volume.ae_ne _
  refine ⟨fbound (B^(1/((2:ℝ)-3/2))),fbound_guard (Real.rpow_nonneg hB _),?_⟩
  filter_upwards [hbnd,eventual_cap hn ha han hp hp2 hq hgs 1 zero_lt_one] with j hbndj hj
  have hden : ∀ᵐ y ∂lebesgue 3, absPow (3/2) (v j) y ≤ L*‖y‖^(-(11/4:ℝ)) := by
    filter_upwards [hbndj,hj,hnz] with y hbndy hcap hy
    exact density_power_bound (hv j |>.pos y).le (by linarith : v j y ≤ 2) hC
      (norm_pos_iff.mpr hy) (by norm_num) (by norm_num) hpb' (hbndy hy)
  have hh := pointwise_decay_gain (a:=⟨3,1,3/2,q j⟩) (u:=v j) (d:=11/4)
    (hgs j) hp2 (by norm_num) (by norm_num) hL hden
  filter_upwards [hj,hh] with x hx hx'
  rcases lt_or_ge ‖x‖ 1 with h|h
  · rw [fbound_inner _ x h]
    linarith
  · rw [fbound_outer _ x h,show -(7:ℝ)/2=(1-11/4)/(2-3/2) by norm_num]
    exact hx' (norm_pos_iff.mp (zero_lt_one.trans_le h))

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000 HardCap
open scoped Topology ENNReal
noncomputable section

def densityDiff (v w : X → ℝ) (d : ℝ) (y : X) :=
  ((Real.sqrt (v y))^3-(Real.sqrt (w y))^3)/d

lemma densityDiff_meas {v w : X → ℝ} (hv : Continuous v) (hw : Continuous w) (d : ℝ) :
    AEStronglyMeasurable (densityDiff v w d) volume := by
  have hc : Continuous (densityDiff v w d) := by unfold densityDiff; fun_prop
  exact hc.aestronglyMeasurable

lemma densityDiff_field {q : ℝ} {v w : X → ℝ} (hv : FProfile q v) (hw : FProfile q w)
    (d : ℝ) (x : X) : field (densityDiff v w d) x = (pot v x - pot w x)/d := by
  have he (a : ℝ) (ha : 0<a) : (Real.sqrt a)^3 = |a|^((3:ℝ)/2) := by
    rw [abs_of_pos ha,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast ha.le]
    norm_num
  unfold field pot
  rw [← integral_sub (hv.pot_int x) (hw.pot_int x),← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [densityDiff]
  rw [he _ (hv.pos y),he _ (hw.pos y),← mul_div_assoc,mul_sub]

lemma densityDiff_radial {q : ℝ} {v w : X → ℝ} (hv : FProfile q v) (hw : FProfile q w)
    (d : ℝ) (x y : X) (hxy : ‖x‖=‖y‖) :
    field (densityDiff v w d) x = field (densityDiff v w d) y := by
  rw [densityDiff_field hv hw, densityDiff_field hv hw, hv.pot_radial x y hxy,
    hw.pot_radial x y hxy]

structure Normalized (v w : X → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  bound : ∀ x, |field (densityDiff v w d) x| ≤ 1
  peak : ∃ x, 1/2 < |field (densityDiff v w d) x|

lemma exists_normalized {q : ℝ} {v w : X → ℝ} (hv : FProfile q v) (hw : FProfile q w)
    (hne : v ≠ w) : ∃ d, Normalized v w d := by
  let f := fun x => |pot v x-pot w x|
  let d := sSup (range f)
  have hb : BddAbove (range f) := by
    refine ⟨pot v 0 + pot w 0,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hv.pot_bounded x) (hw.pot_bounded x))
  have hle (x : X) : f x ≤ d := le_csSup hb (mem_range_self x)
  have hd : 0 < d := by
    by_contra! h
    apply hne
    apply hv.eq_of_pot_eq hw
    intro x
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hle x).trans h))
  refine ⟨d,hd,?_,?_⟩
  · intro x
    rw [densityDiff_field hv hw,abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul]
    exact hle x
  · obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (range_nonempty f) (half_lt_self hd)
    refine ⟨x,?_⟩
    rw [densityDiff_field hv hw,abs_div,abs_of_pos hd,lt_div_iff₀ hd,one_div,
      inv_mul_eq_div]
    exact hx

lemma Normalized.under {q d : ℝ} {v w m n : X → ℝ} (h : Normalized v w d)
    (hv : FProfile q v) (hw : FProfile q w)
    (hm : ∀ᵐ y ∂volume, v y ≤ m y) (hn : ∀ᵐ y ∂volume, w y ≤ n y) :
    Scout072.under (fun y => 2*(m y+n y)) (densityDiff v w d) := by
  refine ⟨densityDiff_meas hv.cont hw.cont d,?_⟩
  filter_upwards [hm,hn] with y hy hz
  have hb := h.bound y
  rw [densityDiff_field hv hw,hv.law,hw.law] at hb
  have hsc := secant_bound hv.power_ge (Real.sqrt_pos.mpr (hv.pos y))
    (Real.sqrt_pos.mpr (hw.pos y)) hb
  rw [Real.sq_sqrt (hv.pos y).le,Real.sq_sqrt (hw.pos y).le] at hsc
  exact hsc.trans (mul_le_mul_of_nonneg_left (add_le_add hy hz) zero_le_two)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000 HardCap
open scoped Topology ENNReal
noncomputable section

lemma power_tendsto {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => power (q n)) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [hq.eventually_ge_atTop ((a+3)/2)] with n hn
  unfold power
  linarith

lemma pot_ne_one_ae {u : X → ℝ} (hu : cap u) : ∀ᵐ y ∂volume, pot u y ≠ 1 := by
  obtain ⟨R,hR⟩ := cap_contact hu
  apply ae_iff.mpr
  refine measure_mono_null ?_ (Measure.addHaar_sphere volume (0:X) R)
  intro y hy
  have he : pot u y = 1 := not_not.mp hy
  simpa only [Metric.mem_sphere,dist_zero_right] using (hR.2 y).1.mpr he

lemma FLimit.res_limit {q : ℕ → ℝ} {v : ℕ → X → ℝ} {u : X → ℝ}
    (hv : FLimit q v u) (y : X) :
    Tendsto (fun n => res (power (q n)) (Real.sqrt (v n y))) atTop (𝓝 (pot u y)) :=
  (hv.valpot y).congr' (Eventually.of_forall fun n => (hv.profile n).law y)

lemma diff_limit {q d : ℕ → ℝ} {v w : ℕ → X → ℝ} {u W : X → ℝ}
    (hq : Tendsto q atTop atTop) (hv : FLimit q v u) (hw : FLimit q w u)
    (hl : ∀ y, Tendsto (fun n => field (densityDiff (v n) (w n) (d n)) y) atTop (𝓝 (W y))) :
    ∀ᵐ y ∂volume, Tendsto (fun n => densityDiff (v n) (w n) (d n) y) atTop
      (𝓝 (jdens u y * W y)) := by
  filter_upwards [pot_ne_one_ae hv.cap_u] with y hy
  refine density_linear_limit (d:=d) (power_tendsto hq)
    (fun n => (hv.profile n).power_ge)
    (fun n => Real.sqrt_pos.mpr ((hv.profile n).pos y))
    (fun n => Real.sqrt_pos.mpr ((hw.profile n).pos y))
    (pot_pos hv.cap_u y) hy (hv.root y) (hw.root y) (hv.res_limit y) (hw.res_limit y) ?_
  refine (hl y).congr' (Eventually.of_forall fun n => ?_)
  rw [densityDiff_field (hv.profile n) (hw.profile n),(hv.profile n).law,(hw.profile n).law]

lemma Guard.limit_eq {m : X → ℝ} {g : ℕ → X → ℝ} {u W : X → ℝ}
    (hm : Guard m) (hg : ∀ n, under m (g n))
    (hl : ∀ x, Tendsto (fun n => field (g n) x) atTop (𝓝 (W x)))
    (hd : ∀ᵐ y ∂volume, Tendsto (fun n => g n y) atTop (𝓝 (jdens u y * W y))) (x : X) :
    W x = ∫ y, k (x-y)*jdens u y*W y := by
  apply tendsto_nhds_unique (hl x)
  apply tendsto_integral_of_dominated_convergence (F:=fun n y => k (x-y)*g n y)
    (f:=fun y => k (x-y)*jdens u y*W y) (fun y => k (x-y)*m y)
    (fun n => (hm.row_under (hg n) x).aestronglyMeasurable) (hm.row x)
  · intro n
    filter_upwards [(hg n).2] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (k_nonneg _)]
    exact mul_le_mul_of_nonneg_left hy (k_nonneg _)
  · filter_upwards [hd] with y hy
    rw [mul_assoc]
    exact hy.const_mul _

theorem diff_jacobi {q d : ℕ → ℝ} {v w : ℕ → X → ℝ} {u m : X → ℝ}
    (hq : Tendsto q atTop atTop) (hv : FLimit q v u) (hw : FLimit q w u)
    (hn : ∀ n, Normalized (v n) (w n) (d n)) (hm : Guard m)
    (hg : ∀ n, under m (densityDiff (v n) (w n) (d n))) :
    ¬ JacobiGoal := by
  intro hj
  let g := fun n => densityDiff (v n) (w n) (d n)
  obtain ⟨i,hi,W,hc,hb,hl⟩ := point_subseq (F:=fun n => field (g n))
    (fun n => (hn n).bound) (hm.equi hg)
  have hgi (n : ℕ) : under m ((g ∘ i) n) := hg (i n)
  have hne := point_nonzero (F:=fun n => field (g (i n))) (hm.equi hgi) hm.small
    (fun n => hm.field_bound (hgi n)) (fun n => (hn (i n)).peak) hl
  have hrad (x y : X) (hxy : ‖x‖=‖y‖) : W x = W y := by
    apply tendsto_nhds_unique (hl x)
    refine (hl y).congr' (Eventually.of_forall fun n => ?_)
    exact densityDiff_radial (hv.profile (i n)) (hw.profile (i n)) (d (i n)) y x hxy.symm
  have hd := diff_limit (d:=d ∘ i) (W:=W) (hq.comp hi.tendsto_atTop)
    (hv.comp hi) (hw.comp hi) hl
  exact hne (hj u hv.cap_u W hrad hc ⟨1,hb⟩ (hm.limit_eq hgi hl hd))

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000 HardCap
open scoped Topology ENNReal
noncomputable section

theorem row_finite (hb : RowGoal) : FiniteQ := by
  classical
  by_contra hf
  obtain ⟨q,v,w,u,hq,hv,hw,hne⟩ := counter_limits hb hf
  obtain ⟨m,hm,hmg⟩ := finite_guard hq hv.profile
  obtain ⟨r,hr,hrg⟩ := finite_guard hq hw.profile
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hmg.and hrg)
  let i := fun n : ℕ => n+N
  have hi : StrictMono i := fun _ _ h => Nat.add_lt_add_right h N
  choose d hd using fun j => exists_normalized (hv.profile j) (hw.profile j) (hne j)
  refine diff_jacobi (d:=d ∘ i) (hq.comp hi.tendsto_atTop) (hv.comp hi) (hw.comp hi)
    (fun n => hd (i n)) (hm.paired hr) ?_ (row_jacobi hb)
  intro n
  have ha := hN (i n) (Nat.le_add_left _ _)
  exact (hd (i n)).under (hv.profile (i n)) (hw.profile (i n)) ha.1 ha.2

theorem raw_iff_row : RawTF072 ↔ RowGoal :=
  raw_iff_row_finite.trans ⟨And.left,fun hb => ⟨hb,row_finite hb⟩⟩

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

def wholeCertificate (R S : ℝ) (h g : ℝ → ℝ) : Prop :=
  ∃ A B : ℝ, nearCertificate R S h g A ∧ middleCertificate S h g A B ∧
    farCertificate R S h g B

theorem cap_certified_row {u v : X → ℝ} (hu : cap u) (hv : cap v) {R S : ℝ}
    (hc : contact u R) (hd : contact v S) {e : X} (he : ‖e‖=1)
    (hp : wholeCertificate R S (ray u R e) (ray v S e)) :
    rowBound S (ray u R e) (ray v S e) := by
  obtain ⟨A,B,h₁,h₂,h₃⟩ := hp
  intro t ht
  rcases le_total t A with h|h
  · exact cap_near_bound hu hv hc hd he h₁ ht h
  rcases le_total B t with h'|h'
  · exact cap_far_bound hu hv hc hd he h₃ h'
  have hh := ray_shape hu hc he
  exact certified_at_bound hd.1 hh (ray_shape hv hd he)
    (ray_regular hc hd he (pot_cont hu) (pot_cont hv)) ht
    (h₂.point hd.1 hh ⟨h,h'⟩)

theorem ray_to_pole {u : X → ℝ} (hu : cap u) (R : ℝ) {e : X} (he : ‖e‖=1) :
    ray u R e = ray u R pole := by
  funext t
  apply pot_radial hu
  rw [norm_smul,norm_smul,he,pole_norm]

def WholeRowChecks : Prop :=
  ∀ u v, cap u → cap v → ∀ (R S : ℝ), contact u R → contact v S →
    wholeCertificate R S (ray u R pole) (ray v S pole)

theorem checked_rows (hc : WholeRowChecks) : RowGoal := by
  intro u v hu hv R S e hr hs he
  rw [ray_to_pole hu R he,ray_to_pole hv S he]
  exact cap_certified_row hu hv hr hs pole_norm (hc u v hu hv R S hr hs)

theorem checked_raw (hc : WholeRowChecks) : RawTF072 := raw_iff_row.mpr (checked_rows hc)

end
end Scout072
end
end

end TF075Prior
