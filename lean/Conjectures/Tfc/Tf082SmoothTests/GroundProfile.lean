import Conjectures.Tfc.Tf082SmoothTests.Maximizer
import Conjectures.Tfc.Tf027.AlphaZeroFixedTrialFirstOrder
import Conjectures.Tfc.Tf027.AlphaZeroQuotient
import Conjectures.Tfc.Tf000.Representatives
import Conjectures.Tfc.Tf027.AlphaZeroMoments
import Conjectures.Tfc.Tf027.AlphaZeroInteractionBounds

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Density


def powers (e d : ℝ) (f : X → ℝ) :=
  Integrable (fun x => (f x) ^ (2-e)) volume ∧
  Integrable (fun x => (f x) ^ (2+d)) volume

theorem sq_le {x e d : ℝ} (he : 0 < e) (hd : 0 < d) (hx : 0 ≤ x) :
    x^2 ≤ x^(2-e) + x^(2+d) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [← Real.rpow_two]
  rcases le_total x 1 with h'|h'
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge h h' (by linarith))
      (Real.rpow_nonneg hx _)
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hx _)
      (Real.rpow_le_rpow_of_exponent_le h' (by linarith))

theorem log_estimate {x b : ℝ} (hx : 0 < x) (hb : b ≠ 0) (h : 0 ≤ b * Real.log x) :
    mom x ≤ (b^2)⁻¹ * x^(2 + 2*b) := by
  have hh := Real.log_le_self (Real.rpow_nonneg hx.le b)
  rw [Real.log_rpow hx] at hh
  have ht := pow_le_pow_left₀ h hh 2
  rw [← Real.rpow_mul_natCast hx.le b 2] at ht
  norm_num only [Nat.cast_ofNat] at ht
  rw [Real.rpow_add hx,Real.rpow_two,mul_comm 2 b]
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity : 0 < b^2)]
  calc
    _ = x^2 * (b * Real.log x)^2 := by unfold mom; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (sq_nonneg _)

theorem mom_le {x e d : ℝ} (he : 0 < e) (hd : 0 < d) (hx : 0 ≤ x) :
    mom x ≤ ((-e/2)^2)⁻¹ * x^(2-e) + ((d/2)^2)⁻¹ * x^(2+d) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,show mom 0 = 0 by simp [mom]]
    positivity
  rcases le_total (Real.log x) 0 with h'|h'
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hh := log_estimate h (show -e/2 ≠ 0 by linarith)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) h')
    rwa [show 2 + 2*(-e/2) = 2-e by ring] at hh
  · apply le_add_of_nonneg_of_le (by positivity)
    have hh := log_estimate h (show d/2 ≠ 0 by positivity)
      (mul_nonneg (by positivity) h')
    rwa [show 2 + 2*(d/2) = 2+d by ring] at hh

theorem powers.regular {e d : ℝ} {f : X → ℝ} (hp : powers e d f)
    (he : 0 < e) (hd : 0 < d) (hf : AEMeasurable f volume) (hn : ∀ x, 0 ≤ f x) :
    MemLp f 2 volume ∧ Integrable (fun x => mom (f x)) volume := by
  constructor
  · rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
    apply (hp.1.add hp.2).mono' (hf.pow_const (2:ℕ)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le he hd (hn x)
  · apply ((hp.1.const_mul (((-e/2)^2)⁻¹)).add (hp.2.const_mul (((d/2)^2)⁻¹))).mono'
      ((hf.mul hf.log).pow_const (2:ℕ)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact mom_le he hd (hn x)

theorem powers.dil {e d : ℝ} {f : X → ℝ} (hp : powers e d f) (hn : ∀ x, 0 ≤ f x)
    {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    powers e d (dilation a L f) := by
  have h (r : ℝ) (hi : Integrable (fun x => f x ^ r) volume) :
      Integrable (fun x => dilation a L f x ^ r) volume := by
    apply ((hi.comp_smul hL.ne').const_mul (a^r)).congr
    exact .of_forall fun x => (Real.mul_rpow ha.le (hn (L • x))).symm
  exact ⟨h _ hp.1,h _ hp.2⟩

def raw (p : ℝ) (u : X → ℝ) (y z : X) := |u (y+z)| ^ p

theorem raw_bounds {e d p : ℝ} (he : 0 < e) (he' : e < 1) (hd : 0 < d)
    (hp : p = 2/(2-e)) {u : X → ℝ} (h2 : MemLp u 2 volume)
    (hq : MemLp u (ENNReal.ofReal (p*(2+d))) volume)
    (hz : ¬ (u =ᵐ[volume] (fun _ => 0))) (y : X) :
    AEMeasurable (raw p u y) volume ∧ (∀ x, 0 ≤ raw p u y x) ∧
    powers e d (raw p u y) ∧ 0 < A (raw p u y) := by
  have h₂ : 0 < 2-e := by linarith
  have hp' : 0 < p := by rw [hp]; positivity
  have hq' : 0 < p*(2+d) := by positivity
  have hm : AEMeasurable (raw p u y) volume :=
    (h2.aemeasurable.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume y).quasiMeasurePreserving).abs.pow_const p
  have hn (x : X) : 0 ≤ raw p u y x := Real.rpow_nonneg (abs_nonneg _) _
  have hw : powers e d (raw p u y) := by
    constructor
    · apply (h2.integrable_sq.comp_add_left y).congr
      filter_upwards with x
      rw [raw,← Real.rpow_mul (abs_nonneg _),hp,div_mul_cancel₀ _ h₂.ne',Real.rpow_two,sq_abs]
    · have hi := hq.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq') ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hq'.le] at hi
      apply (hi.comp_add_left y).congr
      filter_upwards with x
      rw [raw,Real.norm_eq_abs,Real.rpow_mul (abs_nonneg _)]
  refine ⟨hm,hn,hw,?_⟩
  have hi := (hw.regular he hd hm hn).1.integrable_sq
  apply lt_of_le_of_ne (integral_nonneg (fun x => sq_nonneg _))
  intro h
  have h0 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).mp h.symm
  apply hz
  filter_upwards [(measurePreserving_add_left volume (-y)).quasiMeasurePreserving.ae h0] with x hx
  change (|u (y + (-y + x))|^p)^2 = 0 at hx
  rw [add_neg_cancel_left,sq_eq_zero_iff,Real.rpow_eq_zero (abs_nonneg _) hp'.ne',abs_eq_zero] at hx
  exact hx

end TF082.Density
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Density

def unit (f : X → ℝ) (x : X) := f x / Real.sqrt (A f)
def scale (f : X → ℝ) := Real.exp (-2 * Ent f/3)
def normed (f : X → ℝ) := dilation ((scale f)^((3:ℝ)/2)) (scale f) f
def density (p : ℝ) (u : X → ℝ) (y : X) := normed (unit (raw p u y))

theorem unit_eq (f : X → ℝ) : unit f = dilation (Real.sqrt (A f))⁻¹ 1 f := by
  ext x
  rw [unit,dilation,one_smul,div_eq_inv_mul]

theorem unit_area {f : X → ℝ} (hb : 0 < A f) : A (unit f) = 1 := by
  rw [unit_eq,A_dil zero_lt_one,one_pow,div_one,inv_pow,Real.sq_sqrt hb.le,inv_mul_cancel₀ hb.ne']

theorem centered_dil {f : X → ℝ} (hf : centered f) {a L : ℝ}
    (ha : 0 < a) (hL : 0 < L) : centered (dilation a L f) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨fun r => a * u (L*r),?_,?_⟩
  · intro x hx y hy h
    exact mul_le_mul_of_nonneg_left
      (hu (mul_nonneg hL.le hx) (mul_nonneg hL.le hy) (mul_le_mul_of_nonneg_left h hL.le)) ha.le
  · filter_upwards [(volume : Measure X).quasiMeasurePreserving_smul hL.ne' |>.ae he] with x hx
    change f (L • x) = u ‖L • x‖ at hx
    rw [dilation,hx,norm_smul,Real.norm_of_nonneg hL.le]

theorem raw_centered {p : ℝ} (hp : 0 < p) {u : X → ℝ}
    (hn : ∀ᵐ x ∂volume, 0 ≤ u x) {y : X} (hr : centered (fun x => u (y+x))) :
    centered (raw p u y) := by
  obtain ⟨v,hv,he⟩ := hr
  refine ⟨fun r => (max 0 (v r))^p,?_,?_⟩
  · intro x hx z hz h
    exact Real.rpow_le_rpow (le_max_left _ _) (max_le_max le_rfl (hv hx hz h)) hp.le
  · filter_upwards [he,(measurePreserving_add_left volume y).quasiMeasurePreserving.ae hn] with x hx hh
    rw [raw,abs_of_nonneg hh,← hx,max_eq_right hh]

theorem dil_meas {f : X → ℝ} (hm : AEMeasurable f volume) {L : ℝ} (hL : 0 < L) (a : ℝ) :
    AEMeasurable (dilation a L f) volume :=
  (hm.comp_quasiMeasurePreserving ((volume : Measure X).quasiMeasurePreserving_smul hL.ne')).const_mul a

theorem dil_nn {f : X → ℝ} (hn : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 < a) (L : ℝ) :
    ∀ x, 0 ≤ dilation a L f x := fun _ => mul_nonneg ha.le (hn _)

theorem normed_moments {f : X → ℝ} (hf : MemLp f 2 volume)
    (hm : Integrable (fun x => mom (f x)) volume) (hb : A f = 1) :
    A (normed f) = 1 ∧ Ent (normed f) = 0 ∧
    M (normed f) = M f - (Ent f)^2 := by
  have hL : 0 < scale f := Real.exp_pos _
  have ha : 0 < (scale f)^((3:ℝ)/2) := Real.rpow_pos_of_pos hL _
  have hs : ((scale f)^((3:ℝ)/2))^2 / scale f^3 = 1 := by
    rw [← Real.rpow_mul_natCast hL.le,show (3:ℝ)/2 * (↑(2:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,div_self (by positivity)]
  have he : Real.log ((scale f)^((3:ℝ)/2)) = -Ent f := by
    rw [Real.log_rpow hL,scale,Real.log_exp]
    ring
  obtain ⟨hE,_,hM⟩ := moment_formulas hf hm hL ha
  unfold normed
  rw [A_dil hL,hE,hM,he,hs,hb]
  refine ⟨by ring,by ring,by ring⟩

theorem density_regular {e d p : ℝ} (he : 0 < e) (he' : e < 1) (hd : 0 < d)
    (hp : p = 2/(2-e)) {u : X → ℝ} (h2 : MemLp u 2 volume)
    (hq : MemLp u (ENNReal.ofReal (p*(2+d))) volume)
    (hz : ¬ (u =ᵐ[volume] (fun _ => 0))) (y : X) :
    MemLp (density p u y) 2 volume ∧ (∀ x, 0 ≤ density p u y x) ∧
    powers e d (density p u y) ∧ A (density p u y) = 1 ∧ Ent (density p u y) = 0 ∧
    Integrable (fun x => mom (density p u y x)) volume ∧
    M (density p u y) = M (unit (raw p u y)) - (Ent (unit (raw p u y)))^2 := by
  obtain ⟨hm,hn,hw,hb⟩ := raw_bounds he he' hd hp h2 hq hz y
  let f := raw p u y
  let g := unit f
  have ha : 0 < (Real.sqrt (A f))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have gm : AEMeasurable g volume := by
    unfold g; rw [unit_eq]; exact dil_meas hm zero_lt_one _
  have gn : ∀ x, 0 ≤ g x := by
    unfold g; rw [unit_eq]; exact dil_nn hn ha _
  have gw : powers e d g := by
    unfold g; rw [unit_eq]; exact hw.dil hn zero_lt_one ha
  obtain ⟨g2,gi⟩ := gw.regular he hd gm gn
  obtain ⟨hA,hE,hM⟩ := normed_moments g2 gi (unit_area hb)
  have hL : 0 < scale g := Real.exp_pos _
  have hL' := Real.rpow_pos_of_pos hL ((3:ℝ)/2)
  have dn := dil_nn gn hL' (scale g)
  have dw := gw.dil gn hL hL'
  obtain ⟨h₂,hi⟩ := dw.regular he hd (dil_meas gm hL _) dn
  exact ⟨h₂,dn,dw,hA,hE,hi,hM⟩

theorem density_centered {p : ℝ} (hp : 0 < p) {u : X → ℝ}
    (hn : ∀ᵐ x ∂volume, 0 ≤ u x) {y : X} (hr : centered (fun x => u (y+x)))
    (hb : 0 < A (raw p u y)) :
    centered (density p u y) := by
  have hr' := raw_centered hp hn hr
  have ha := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have h : centered (unit (raw p u y)) := by
    rw [unit_eq]; exact centered_dil hr' ha zero_lt_one
  have hL : 0 < scale (unit (raw p u y)) := Real.exp_pos _
  exact centered_dil h (Real.rpow_pos_of_pos hL _) hL

end TF082.Density
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Density


/-- The mass inside a small ball pays for the failure of the shifted correlation
to dominate the outwardly dilated mass. No modulus of continuity is needed. -/
theorem corr_lower {f : X → ℝ} {g : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hn : ∀ x, 0 ≤ f x) (hg : AntitoneOn g (Ici 0))
    (he : ∀ᵐ x ∂volume, f x = g ‖x‖) (z : X)
    {r : ℝ} (hr : 0 < r) (hr' : ‖z‖ = r^2) :
    ((1+r)^3)⁻¹ * A f ≤ corr f z + r^3*U*|g 0|^2 := by
  have hL : 0 < 1+r := by positivity
  let S := closedBall (0:X) r
  let B := S.indicator (fun _ => |g 0|^2)
  have hb : Integrable B volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hz : MemLp (fun x => f (x+z)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume z)
  have hc : Integrable (fun x => f x*f (x+z)) volume := hf.integrable_mul hz
  have hs : Integrable (fun x => f ((1+r) • x)^2) volume := hf.integrable_sq.comp_smul hL.ne'
  have hi : ∀ᵐ x ∂volume, f ((1+r) • x)^2 ≤ f x*f (x+z) + B x := by
    filter_upwards [he,(measurePreserving_add_right volume z).quasiMeasurePreserving.ae he,
      (volume : Measure X).quasiMeasurePreserving_smul hL.ne' |>.ae he] with x hx hy hw
    change f (x+z) = g ‖x+z‖ at hy
    change f ((1+r) • x) = g ‖(1+r) • x‖ at hw
    by_cases h : x ∈ S
    · rw [show B x = |g 0|^2 from indicator_of_mem h _]
      refine le_add_of_nonneg_of_le (mul_nonneg (hn _) (hn _)) (pow_le_pow_left₀ (hn _) ?_ _)
      rw [hw]
      exact (hg (show (0:ℝ) ≤ 0 from le_rfl) (norm_nonneg _) (norm_nonneg _)).trans (le_abs_self _)
    · rw [show B x = 0 from indicator_of_notMem h _,add_zero,sq]
      have hrx := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr h)
      have hx' : ‖x‖ ≤ ‖(1+r) • x‖ := by
        rw [norm_smul,Real.norm_of_nonneg hL.le]
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
      have hy' : ‖x+z‖ ≤ ‖(1+r) • x‖ := by
        rw [norm_smul,Real.norm_of_nonneg hL.le]
        apply (norm_add_le _ _).trans
        rw [hr']
        nlinarith only [mul_le_mul_of_nonneg_left hrx.le hr.le]
      apply mul_le_mul _ _ (hn _) (hn _)
      · rw [hw,hx]
        exact hg (norm_nonneg _) (norm_nonneg _) hx'
      · rw [hw,hy]
        exact hg (norm_nonneg _) (norm_nonneg _) hy'
  have h := integral_mono_ae hs (hc.add hb) hi
  simp only [Pi.add_apply] at h
  rw [swap_scale hL (fun x => f x^2), integral_add hc hb, show B =
      (closedBall (0:X) r).indicator (fun _ => |g 0|^2) from rfl,
    integral_indicator measurableSet_closedBall,setIntegral_const,
    Measure.addHaar_real_closedBall _ _ hr.le,smul_eq_mul] at h
  simpa [X,U,A,corr] using h

theorem inv_gap {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : 1-((1+r)^3)⁻¹ ≤ 7*r := by
  have hb : 1 ≤ (1+r)^3 := one_le_pow₀ (by linarith)
  have hh : 0 ≤ 1 - ((1+r)^3)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hb)
  have hi : 1 - ((1+r)^3)⁻¹ ≤ (1+r)^3 - 1 := by
    calc
      _ ≤ (1+r)^3 * (1 - ((1+r)^3)⁻¹) := le_mul_of_one_le_left hh hb
      _ = _ := by rw [mul_sub,mul_one,mul_inv_cancel₀ (by positivity)]
  have h2 : r^2 ≤ r := by nlinarith
  have h3 : r^3 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_left h2 hr,h2]
  exact hi.trans (by nlinarith only [h2,h3])

theorem inc_half {f : X → ℝ} (hf : MemLp f 2 volume) (hn : ∀ x, 0 ≤ f x)
    (ha : A f = 1) (hc : centered f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : X, 0 < ‖z‖ → ‖z‖ < 1 → inc f z ≤ C * Real.sqrt ‖z‖ := by
  obtain ⟨g,hg,he⟩ := hc
  have hu : 0 ≤ U := by unfold U; positivity
  refine ⟨14 + 2*U*|g 0|^2,by positivity,?_⟩
  intro z hz hz'
  let r := Real.sqrt ‖z‖
  have hr : 0 < r := Real.sqrt_pos.mpr hz
  have heq : ‖z‖ = r^2 := (Real.sq_sqrt hz.le).symm
  have hr' : r ≤ 1 := by nlinarith only [heq,hz']
  have hp : r^3 ≤ r := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show r^2 ≤ 1 by nlinarith) hr.le
  have hb := corr_lower hf hn hg he z hr heq
  rw [ha,mul_one] at hb
  rw [inc_eq hf,ha]
  change _ ≤ _ * r
  nlinarith only [hb,inv_gap hr.le hr',mul_le_mul_of_nonneg_right hp
    (show 0 ≤ U*|g 0|^2 by positivity)]

theorem centered_finite_H {f : X → ℝ} (hf : MemLp f 2 volume) (hn : ∀ x, 0 ≤ f x)
    (ha : A f = 1) (hc : centered f) : H f ≠ ⊤ := by
  obtain ⟨C,hC,h⟩ := inc_half hf hn ha hc
  have hi : Integrable ((ball (0:X) 1).indicator (fun z => ‖z‖ ^ (-(5:ℝ)/2))) volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := (5:ℝ)/2)
      (by norm_num [X]) (by norm_num [X]) (ae_of_all _ fun z => ?_) ?_
    · rw [Real.norm_of_nonneg (by positivity),one_mul,neg_div]
    · exact (show Measurable (fun z : X => ‖z‖ ^ (-(5:ℝ)/2)) by fun_prop).aestronglyMeasurable
  apply (H_val (f := f) _).1
  refine (hi.const_mul C).mono' (nr_meas hf.aestronglyMeasurable 1) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (nr_nn _ _ _),nr]
  split
  · next hz =>
    rw [indicator_of_mem (mem_ball_zero_iff.mpr hz.2)]
    refine (mul_le_mul_of_nonneg_left (h z hz.1 hz.2) (kpos z)).trans_eq ?_
    rw [kernel,Real.sqrt_eq_rpow,mul_left_comm,← Real.rpow_add hz.1]
    norm_num
  · exact mul_nonneg hC (indicator_nonneg (fun z _ => by positivity) _)

end TF082.Density
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Density


theorem valid_of_centered {f : X → ℝ} (hm : MemLp f 2 volume) (hn : ∀ x, 0 ≤ f x)
    (hc : centered f) (ha : A f = 1) (he : Ent f = 0)
    (hi : Integrable (fun x => mom (f x)) volume) : valid f := by
  have hd : decreasing f := by
    obtain ⟨g,hg,hg'⟩ := hc
    exact ⟨g,hg.mono Ioi_subset_Ici_self,hg'⟩
  have hlog : MemLp (fun x => f x * Real.log (f x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hm.aemeasurable.mul hm.aemeasurable.log).aestronglyMeasurable).mpr hi
  have he' : Integrable (fun x => ent (f x)) volume := by
    apply (hm.integrable_mul hlog).congr
    exact .of_forall fun x => by simp only [ent,Pi.mul_apply]; ring
  exact ⟨hm.aemeasurable,.of_forall hn,centered_finite_H hm hn ha hc,
    weight_bound hd hm (.of_forall hn) ha he',ha,he,hi⟩

theorem density_valid {e d p : ℝ} (he : 0 < e) (he' : e < 1) (hd : 0 < d)
    (hp : p = 2/(2-e)) {u : X → ℝ} (h2 : MemLp u 2 volume)
    (hq : MemLp u (ENNReal.ofReal (p*(2+d))) volume)
    (hz : ¬ (u =ᵐ[volume] (fun _ => 0))) (hn : ∀ᵐ x ∂volume, 0 ≤ u x)
    {y : X} (hr : centered (fun x => u (y+x))) :
    valid (density p u y) ∧ centered (density p u y) ∧ (∀ x, 0 ≤ density p u y x) ∧
    powers e d (density p u y) := by
  obtain ⟨hm,hN,hw,ha,hE,hi,_⟩ := density_regular he he' hd hp h2 hq hz y
  have hp' : 0 < p := by rw [hp]; exact div_pos (by norm_num) (by linarith)
  have hc := density_centered hp' hn hr (raw_bounds he he' hd hp h2 hq hz y).2.2.2
  exact ⟨valid_of_centered hm hN hc ha hE hi,hc,hN,hw⟩

end TF082.Density
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)


def hiNear (α : ℝ) (f : X → ℝ) (z : X × X) := ‖z.1-z.2‖^α * near f f z
def hiFar (α : ℝ) (f : X → ℝ) (z : X × X) := ‖z.1-z.2‖^α * far f f z

end TF082.Seq
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
noncomputable section
namespace TF082Q
abbrev X := EuclideanSpace ℝ (Fin 3)

def σ := 4 * Real.pi
def ψ (x : ℝ) := deriv Real.Gamma x / Real.Gamma x
def κ := -(ψ (3/2)+ψ 1)/2-Real.log 2
def H (f : X → ℝ) := ∫⁻ z : X, if 0<‖z‖ ∧ ‖z‖<1 then
    ENNReal.ofReal (‖z‖^(-(3:ℝ))*(∫ x : X, (f (x+z)-f x)^2)) else 0
def area (f : X → ℝ) := ∫ x : X, (f x)^2
def Ent (f : X → ℝ) := ∫ x : X, (f x)^2*Real.log (f x)
def M (f : X → ℝ) := ∫ x : X, (f x*Real.log (f x))^2
def J (f : X → ℝ) := κ*area f-(H f).toReal/(2*σ) +
    (∫ z : X, if 1 < ‖z‖ then ‖z‖^(-(3:ℝ))*(∫ x : X, f x*f (x+z)) else 0)/σ
def F (s : ℝ) (f : X → ℝ) := J f-s*M f/2
def interact (α : ℝ) (f : X → ℝ) :=
    let c := Real.Gamma ((3-α)/2)/(Real.pi^((3:ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2))
    ∫ x : X, (∫ y : X, (if x=y then 0 else c*‖x-y‖^(α-3))*f y)*f x
def ea (e t : ℝ) := t/(1+t)+2*e/(3*(1+t))+t*e^2/(3*(1+t))
def eb (e t : ℝ) := 1/(1+t)-2*e/(3*(1+t))+e^2/(3*(1+t))
def quotient (e t : ℝ) (f : X → ℝ) :=
    interact (e^2) f / ((∫ x : X, |f x|^(2-e))^(ea e t)*(∫ x : X, |f x|^(2+t*e))^(eb e t))

theorem sphere_eq : sphereCoefficient 3 = σ := by
  have hg : Gamma (3/2) = (1/2) * √π := by
    rw [show (3:ℝ)/2 = 1/2+1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
  have hp : π ^ ((3:ℝ)/2) = √π * π := by
    rw [show (3:ℝ)/2 = 1/2+1 by norm_num, Real.rpow_add pi_pos,Real.rpow_one,sqrt_eq_rpow]
  unfold sphereCoefficient σ
  norm_num only [Nat.cast_ofNat]
  rw [hg,hp]
  field_simp
  norm_num

private theorem coefficient_generic (g : ℝ → ℝ) (ho : g 1 = 1) (hp : 0 < g (3/2))
    (hg : ∀ x : ℝ, 0 < x → HasDerivAt g (deriv g x) x) :
    deriv (fun a : ℝ => g ((3-a)/2) / (g (3/2) * (2 : ℝ)^a * g (1+a/2))) 0 =
    -(deriv g (3/2)/g (3/2)+deriv g 1/g 1)/2-Real.log 2 := by
  have ht : HasDerivAt (fun a : ℝ => (3-a)/2) (-1/2) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_sub 3).div_const 2
  have hb : HasDerivAt (fun a : ℝ => 1+a/2) (1/2) 0 :=
    ((hasDerivAt_id' (0:ℝ)).div_const 2).const_add 1
  have h1 := HasDerivAt.comp (h := fun a : ℝ => (3-a)/2) (0:ℝ) (hg ((3-0)/2) (by norm_num)) ht
  have h2 := HasDerivAt.comp (h := fun a : ℝ => 1+a/2) (0:ℝ) (hg (1+0/2) (by norm_num)) hb
  have h3 := (Real.hasStrictDerivAt_const_rpow two_pos (0:ℝ)).hasDerivAt
  have hd := (h3.const_mul (g (3/2))).mul h2
  have h := h1.div hd (by simp [hp.ne',ho])
  refine h.deriv.trans ?_
  simp only [Pi.mul_apply,Function.comp_apply,sub_zero,Real.rpow_zero,mul_one,zero_div,add_zero,ho]
  field_simp
  ring

theorem first_eq : firstCoefficient 3 = κ := by
  have hg : ∀ x : ℝ, 0 < x → HasDerivAt Gamma (deriv Gamma x) x :=
    fun x hx => (Real.differentiableAt_Gamma (fun n => by
      have hn : 0 ≤ (n:ℝ) := n.cast_nonneg
      linarith)).hasDerivAt
  unfold firstCoefficient kernelMassFactor κ ψ
  norm_num only [Nat.cast_ofNat]
  exact coefficient_generic Gamma Real.Gamma_one
    (Real.Gamma_pos_of_pos (by norm_num)) hg

theorem translation_linear {f : X → ℝ} (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ z, translationError f z ≤ C * ‖z‖ := by
  obtain ⟨C,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd one_ne_zero
  have h : Integrable f volume := hd.continuous.integrable_of_hasCompactSupport hc
  refine ⟨(C:ℝ) * (2 * ∫ x, |f x|),?_⟩
  intro z
  have h2 := h.abs.comp_sub_right z
  calc
    _ ≤ ∫ x : X, ((C:ℝ) * ‖z‖) * (|f x| + |f (x-z)|) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        ((h.abs.add h2).const_mul _)
      filter_upwards with x
      change |f x - f (x-z)| ^ 2 ≤ _ * (|f x| + |f (x-z)|)
      have hh := hl.dist_le_mul x (x-z)
      rw [Real.dist_eq,dist_eq_norm,sub_sub_cancel] at hh
      rw [sq]
      exact mul_le_mul hh (abs_sub _ _) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [integral_const_mul,integral_add h.abs h2,integral_sub_right_eq_self (fun x => |f x|)]
      ring

theorem mass_eq (f : X → ℝ) : massL2 f = area f := by
  simp only [massL2,area,lebesgue,sq_abs]

local instance : IsFiniteMeasureOnCompacts (lebesgue 3) := by unfold lebesgue; infer_instance
local instance : SFinite (lebesgue 3) := by unfold lebesgue; infer_instance

theorem near_eq {f : X → ℝ} (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    nearTranslationIntegral 0 f = (H f).toReal := by
  obtain ⟨C,hC⟩ := translation_linear hd hc
  have hi := fixedTrial_zero_near_integrable (N := 3) (by decide) hd.continuous.measurable
    (hd.continuous.memLp_of_hasCompactSupport hc) hC
  unfold nearTranslationIntegral H
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (criticalNearIntegrand_nonneg 0 f))
    hi.aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [(volume : Measure X).ae_ne (0:X)] with z hz
  have htrans : translationError f z = ∫ x, (f (x+z)-f x)^2 := by
    unfold translationError
    rw [mass_eq,area,← integral_add_right_eq_self _ z]
    simp only [Pi.sub_apply,TfcTf000.translate,add_sub_cancel_right]
  simp only [htrans,criticalNearKernel,Set.indicator,mem_ball_zero_iff,norm_pos_iff.mpr hz,
    true_and,zero_sub,Nat.cast_ofNat]
  split <;> simp

theorem far_eq (f : X → ℝ) :
    farCorrelationIntegral 0 f =
      ∫ z : X, if 1 < ‖z‖ then ‖z‖^(-(3:ℝ))*(∫ x : X, f x*f (x+z)) else 0 := by
  unfold farCorrelationIntegral
  apply integral_congr_ae
  have hn : ∀ᵐ z : X ∂volume, z ∉ sphere (0:X) 1 := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using volume.addHaar_sphere (0:X) 1
  filter_upwards [hn] with z hz
  have hcorr : correlation f z = ∫ x, f x * f (x+z) := by
    unfold correlation lebesgue
    rw [← integral_add_right_eq_self _ z]
    simp only [add_sub_cancel_right,mul_comm]
  have hnz : ‖z‖ ≠ 1 := by simpa only [mem_sphere,dist_zero_right] using hz
  rw [hcorr]
  simp only [criticalFarKernel,Set.indicator,mem_compl_iff,mem_ball_zero_iff,
    not_lt,zero_sub,Nat.cast_ofNat,le_iff_lt_or_eq,Ne.symm hnz,or_false]
  split <;> simp

theorem critical_eq {f : X → ℝ} (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    criticalForm f = J f := by
  rw [criticalForm,first_eq,sphere_eq,mass_eq,near_eq hd hc,far_eq,J]

theorem pair_eq {f : X → ℝ} (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {a : ℝ} (ha : 0 < a) (ha' : a < 3) :
    pairEnergy (rieszKernel 3 a) f f = interact a f := by
  have hi := fixedTrial_pair_integrable (N := 3) (by decide) ha (by simpa using ha')
    (hd.continuous.memLp_of_hasCompactSupport hc)
    (hd.continuous.integrable_of_hasCompactSupport hc)
  unfold pairEnergy interact
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  simp only [pairIntegrand,rieszKernel,rieszKernelWithOrigin,rieszConstant,sub_eq_zero,Nat.cast_ofNat]
  ring

theorem interaction_limit {f : X → ℝ} (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hA : area f = 1) :
    Tendsto (fun a => (interact a f - 1) / a) (𝓝[>] 0) (𝓝 (J f)) := by
  obtain ⟨C,hC⟩ := translation_linear hd hc
  have h := fixedTrial_pairEnergy_first_order_tendsto (N := 3) (by decide) hd.continuous.measurable
    (hd.continuous.memLp_of_hasCompactSupport hc)
    (hd.continuous.integrable_of_hasCompactSupport hc) hC
  rw [critical_eq hd hc] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ) < 3 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with a ha ha'
  rw [mass_eq,hA,pair_eq hd hc ha ha']

end TF082Q
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
noncomputable section
namespace TF082Q


def weight (k : ℕ) (a y : ℝ) := |y| ^ a * (Real.log y)^k

private theorem weight_zero (k : ℕ) {a : ℝ} (ha : 0 < a) : weight k a 0 = 0 := by
  simp [weight, Real.zero_rpow ha.ne']

theorem weight_continuous (k : ℕ) {a : ℝ} (ha : 0 < a) : Continuous (weight k a) := by
  induction k generalizing a with
  | zero =>
    unfold weight
    simpa only [pow_zero, mul_one, id_eq] using
      (continuous_id.abs.rpow_const (p := a) fun _ => .inr ha.le : Continuous fun x : ℝ => |x| ^ a)
  | succ k ih =>
    let b := a/2
    have hb : 0 < b := half_pos ha
    have h : Continuous (fun y : ℝ => |y| ^ b) :=
      continuous_id.abs.rpow_const fun _ => .inr hb.le
    have hi := (ih hb).mul ((Real.continuous_mul_log.comp h).div_const b)
    apply hi.congr
    intro y
    by_cases hy : y = 0
    · simp [hy,weight_zero _ hb,weight_zero _ ha]
    simp only [Pi.mul_apply,weight,Function.comp_apply,Real.log_rpow (abs_pos.mpr hy),Real.log_abs,pow_succ]
    rw [show a = b+b by unfold b; ring, Real.rpow_add (abs_pos.mpr hy)]
    field_simp

theorem weight_integrable {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (k : ℕ) {a : ℝ} (ha : 0 < a) : Integrable (fun x => weight k a (f x)) volume := by
  apply ((weight_continuous k ha).comp hf).integrable_of_hasCompactSupport
  apply hc.mono
  intro x hx
  change weight k a (f x) ≠ 0 at hx
  exact fun h => hx (by rw [h,weight_zero k ha])

private theorem weight_bound (k : ℕ) (y r : ℝ) (hr : r ∈ Ioo (-1:ℝ) 1) :
    ‖weight k (2+r) y‖ ≤ ‖weight k 1 y‖ + ‖weight k 3 y‖ := by
  by_cases hy : y = 0
  · rw [hy,weight_zero _ (by linarith [hr.1]),norm_zero]
    positivity
  simp only [weight,norm_mul,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
  rcases le_total |y| 1 with h | h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hy) h (by linarith [hr.1])) (abs_nonneg _))
      (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h (by linarith [hr.2])) (abs_nonneg _))

private theorem weight_deriv (k : ℕ) (y r : ℝ) (hr : r ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun s : ℝ => weight k (2+s) y) (weight (k+1) (2+r) y) r := by
  by_cases hy : y = 0
  · rw [hy,weight_zero _ (by linarith [hr.1])]
    apply (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact weight_zero _ (by linarith [hs.1])
  have hd := (((hasDerivAt_id' r).const_add 2).const_rpow (abs_pos.mpr hy)).mul_const
      ((Real.log y) ^ k)
  unfold weight
  convert hd using 1
  rw [Real.log_abs,pow_succ]
  ring

def moment (k : ℕ) (f : X → ℝ) (r : ℝ) := ∫ x, weight k (2+r) (f x)

theorem moment_deriv {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (k : ℕ) {r : ℝ} (hr : r ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (moment k f) (moment (k+1) f r) r := by
  let V := fun (j : ℕ) (u : ℝ) (x : X) => weight j (2+u) (f x)
  have hi (j : ℕ) (s : ℝ) (hs : s ∈ Ioo (-1:ℝ) 1) : Integrable (V j s) volume :=
    weight_integrable hf hc j (by linarith [hs.1])
  have hfi : ∀ᶠ s in 𝓝 r, AEStronglyMeasurable (V k s) volume := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using (hi k s hs).aestronglyMeasurable
  have hbound := (weight_integrable hf hc (k+1) (show (0:ℝ) < 1 by norm_num)).norm.add
    (weight_integrable hf hc (k+1) (show (0:ℝ) < 3 by norm_num)).norm
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := V k) (F' := V (k+1))
    (isOpen_Ioo.mem_nhds hr) hfi (hi k r hr) (hi (k+1) r hr).aestronglyMeasurable
    (ae_of_all _ fun x s hs => weight_bound (k+1) (f x) s hs)
    hbound (ae_of_all _ fun x s hs => weight_deriv k (f x) s hs)).2

end TF082Q
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
noncomputable section
namespace TF082Q

theorem log_scaled {β : Type*} {l : Filter β} {g q : β → ℝ} {a : ℝ}
    (h : Tendsto (fun x => (g x - 1) / q x) l (𝓝 a))
    (hq : Tendsto q l (𝓝 0)) (hne : ∀ᶠ x in l, q x ≠ 0) :
    Tendsto g l (𝓝 1) ∧ Tendsto (fun x => Real.log (g x) / q x) l (𝓝 a) := by
  have hlim : Tendsto g l (𝓝 1) := by
    have hu := (h.mul hq).add_const 1
    rw [mul_zero,zero_add] at hu
    apply hu.congr'
    filter_upwards [hne] with x hx
    rw [div_mul_cancel₀ _ hx,sub_add_cancel]
  refine ⟨hlim,?_⟩
  have hd := Real.hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0)
  have hd' := ((continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp hlim)
  rw [dslope_same,hd.deriv,inv_one] at hd'
  have hprod := h.mul hd'
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards with x
  change (g x - 1) / q x * dslope Real.log 1 (g x) = _
  rw [div_mul_eq_mul_div,← smul_eq_mul,sub_smul_dslope_of_zero Real.log_one]

theorem interaction_log_limit {f : X → ℝ} (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hA : area f = 1) :
    Tendsto (fun a => interact a f) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun a => Real.log (interact a f) / a) (𝓝[>] 0) (𝓝 (J f)) := by
  exact log_scaled (q := id) (interaction_limit hd hc hA)
    (tendsto_id.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ ha => (show (0:ℝ) < _ from ha).ne')

theorem moment_zero (f : X → ℝ) : moment 0 f 0 = area f := by
  simp [moment,weight,area]

theorem moment_one (f : X → ℝ) : moment 1 f 0 = Ent f := by
  simp [moment,weight,Ent]

theorem moment_two (f : X → ℝ) : moment 2 f 0 = M f := by
  simp [moment,weight,M,mul_pow]

theorem moment_eq (f : X → ℝ) (r : ℝ) :
    moment 0 f r = ∫ x, |f x|^(2+r) := by
  simp [moment,weight]

theorem moment_quadratic {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hA : area f = 1) (hE : Ent f = 0) :
    Tendsto (fun r : ℝ => (moment 0 f r - 1) / r^2) (𝓝[≠] 0) (𝓝 (M f/2)) := by
  have hz : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have h0 := (moment_deriv hf hc 0 hz).continuousAt.tendsto
  rw [moment_zero,hA] at h0
  have h1 : Tendsto (fun r : ℝ => moment 1 f r / r) (𝓝[≠] 0) (𝓝 (M f)) := by
    have hh := (moment_deriv hf hc 1 hz).tendsto_slope_zero
    change Tendsto _ _ (𝓝 (moment 2 f 0)) at hh
    simpa only [zero_add,moment_one,hE,sub_zero,moment_two,smul_eq_mul,
      div_eq_mul_inv,mul_comm] using hh
  have hr : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := moment 1 f) (g' := fun r : ℝ => 2*r)
    ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [(mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hz))] with r hr'
    exact (moment_deriv hf hc 0 hr').sub_const 1
  · filter_upwards with r
    simpa using! (hasDerivAt_id' r).pow 2
  · filter_upwards [self_mem_nhdsWithin] with r hr'
    exact mul_ne_zero two_ne_zero (show r ≠ 0 from hr')
  · simpa only [sub_self] using (h0.mono_left nhdsWithin_le_nhds).sub_const 1
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using hr.pow 2
  · apply (h1.div_const 2).congr'
    filter_upwards with r
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem moment_log_limit {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hA : area f = 1) (hE : Ent f = 0) :
    Tendsto (moment 0 f) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun r : ℝ => Real.log (moment 0 f r) / r^2) (𝓝[≠] 0) (𝓝 (M f/2)) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply log_scaled (q := fun r : ℝ => r^2) (moment_quadratic hf hc hA hE)
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using hr.pow 2
  · filter_upwards [self_mem_nhdsWithin] with r hr'
    exact pow_ne_zero _ (show r ≠ 0 from hr')

end TF082Q
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
noncomputable section
namespace TF082Q

private theorem log_identity {i a b e u v s : ℝ}
    (hi : 0 < i) (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hs : 0 < s) :
    Real.log (i / (a^u * b^v)) / e^2 =
      Real.log i / e^2 -
        (u * (Real.log a / (-e)^2) + v * (Real.log b / (s*e)^2 * s^2)) := by
  rw [Real.log_div hi.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow ha,Real.log_rpow hb]
  field_simp

private theorem limits_exponents {e s : ℕ → ℝ} {t : ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun j => ea (e j) (s j)) atTop (𝓝 (t/(1+t))) ∧
    Tendsto (fun j => eb (e j) (s j)) atTop (𝓝 (1/(1+t))) := by
  have h := hs.const_add 1
  have hp := h.const_mul 3
  have hd : 1+t ≠ 0 := by positivity
  have hd' : 3*(1+t) ≠ 0 := by positivity
  have hu := (he.const_mul 2).div hp hd'
  constructor
  · simpa [ea] using ((hs.div h hd).add hu).add ((hs.mul (he.pow 2)).div hp hd')
  · simpa [eb] using (((tendsto_const_nhds (x := (1:ℝ))).div h hd).sub hu).add
      ((he.pow 2).div hp hd')

theorem test_quotient {e s : ℕ → ℝ} {t : ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t)) (ht : 0 < t)
    (hep : ∀ j, 0 < e j) {f : X → ℝ} (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hA : area f = 1) (hE : Ent f = 0) :
    (∀ᶠ j in atTop, 0 < quotient (e j) (s j) f) ∧
    Tendsto (fun j => Real.log (quotient (e j) (s j) f) / (e j)^2) atTop (𝓝 (F t f)) := by
  have hp := hs.eventually_const_lt ht
  have hn : Tendsto (fun j => -(e j)) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [neg_zero] using he.neg
    · exact .of_forall fun j => neg_ne_zero.mpr (hep j).ne'
  have hq : Tendsto (fun j => s j * e j) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [mul_zero] using hs.mul he
    · filter_upwards [hp] with j hj using (mul_pos hj (hep j)).ne'
  have ha : Tendsto (fun j => (e j)^2) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using he.pow 2
    · exact .of_forall fun j => pow_pos (hep j) 2
  obtain ⟨hi,hi'⟩ := interaction_log_limit hd hc hA
  obtain ⟨hm,hm'⟩ := moment_log_limit hd.continuous hc hA hE
  obtain ⟨hu,hv⟩ := limits_exponents he hs ht
  have hpos := (hi.comp ha).eventually_const_lt zero_lt_one
  have hnpos := (hm.comp hn).eventually_const_lt zero_lt_one
  have hqpos := (hm.comp hq).eventually_const_lt zero_lt_one
  have defq (j : ℕ) : quotient (e j) (s j) f =
      interact ((e j)^2) f /
        ((moment 0 f (-e j))^(ea (e j) (s j)) * (moment 0 f (s j * e j))^(eb (e j) (s j))) := by
    rw [quotient,moment_eq,moment_eq,sub_eq_add_neg]
  constructor
  · filter_upwards [hpos,hnpos,hqpos] with j hi₁ hi₂ hi₃
    rw [defq]
    exact div_pos hi₁ (mul_pos (Real.rpow_pos_of_pos hi₂ _) (Real.rpow_pos_of_pos hi₃ _))
  · have hu' := hu.mul (hm'.comp hn)
    have hv' := hv.mul ((hm'.comp hq).mul (hs.pow 2))
    have hr := (hi'.comp ha).sub (hu'.add hv')
    have hval : J f - (t/(1+t) * (M f/2) + 1/(1+t) * (M f/2 * t^2)) = F t f := by
      unfold F
      have ht' : 0 < 1+t := by positivity
      field_simp
    rw [hval] at hr
    apply hr.congr'
    filter_upwards [hp,hpos,hnpos,hqpos] with j hj hi₁ hi₂ hi₃
    rw [defq]
    exact (log_identity hi₁ hi₂ hi₃ (hep j) hj).symm

end TF082Q
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
noncomputable section
namespace TF082Q

def target := fun (N : ℕ) (α p q : ℝ) =>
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
      ground

def density := fun (p : ℝ) (u : X → ℝ) (y : X) (x : X) =>
      let f := fun z : X => |u (y+z)|^p;
      let g := fun z : X => f z/Real.sqrt (area f);
      let L := Real.exp (-2*Ent g/3); L^((3:ℝ)/2)*g (L • x)

def tuple (e t : ℝ) (u : X → ℝ) := let p := 2/(2-e); target 3 (e^2) p (p*(2+t*e)) u
abbrev params (e t : ℝ) : Parameters := ⟨3,e^2,2/(2-e),2/(2-e)*(2+t*e)⟩

theorem params_ok {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t) :
    (params e t).IsAdmissible := by
  have hd : 0 < 2-e := by linarith
  have hp : 0 < 2/(2-e) := by positivity
  simp only [Parameters.IsAdmissible,Nat.cast_ofNat]
  refine ⟨by decide,pow_pos he 2,by nlinarith,?_,?_⟩
  · rw [div_lt_div_iff₀ (by norm_num : (0:ℝ)<3) hd]
    nlinarith [mul_pos he (show (0:ℝ) < 3-2*e+e^2 by nlinarith)]
  · apply lt_trans (b := 2/(2-e)*2)
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hp (pow_pos he 2)]
    · exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (mul_pos ht he)) hp

theorem ground_from_target {m : Parameters} (hm : m.IsAdmissible) {u : Profile m.N}
    (hu : target m.N m.alpha m.p m.q u) : IsGroundState m u := by
  obtain ⟨⟨h₂,hq,hn,hp⟩,hp₀,he,hl⟩ := hu
  refine ⟨hm,⟨⟨h₂,hq⟩,hp₀,hn,he⟩,⟨⟨h₂,hq⟩,hn,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]
    exact hp
  · rintro w ⟨⟨hw,hw'⟩,hn',hp'⟩
    rw [pohozaev_eq_localEnergy] at hp'
    exact hl w ⟨hw,hw',hn',hp'⟩

theorem ground {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple e t u) : IsGroundState (params e t) u :=
  ground_from_target (params_ok he he' ht) hu

theorem ground_shift {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple e t u) (y : X) :
    IsGroundState (params e t) (fun x : X => u (y+x)) := by
  have h := (isGroundState_translate_iff (params e t) (-y) u).mpr (ground he he' ht hu)
  have hh : TfcTf000.translate (-y) u = fun x : X => u (y+x) := by
    funext x
    simp [TfcTf000.translate,add_comm]
  rwa [hh] at h

theorem exponent_a {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t) :
    massExponent (params e t) = ea e t := by
  have hd : 0 < 2-e := by linarith
  have hdn : 2/(2-e)*(2+t*e)-2 ≠ 0 :=
    (sub_pos.mpr (params_ok he he' ht).q_gt_two).ne'
  simp only [massExponent,ea,Nat.cast_ofNat]
  rw [div_eq_iff (mul_ne_zero (by norm_num) hdn)]
  field_simp
  ring

theorem exponent_b {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t) :
    localExponent (params e t) = eb e t := by
  have hd : 0 < 2-e := by linarith
  have hdn : 2/(2-e)*(2+t*e)-2 ≠ 0 :=
    (sub_pos.mpr (params_ok he he' ht).q_gt_two).ne'
  simp only [localExponent,eb,Nat.cast_ofNat]
  rw [div_eq_iff (mul_ne_zero (by norm_num) hdn)]
  field_simp
  ring

theorem interact_abs (e t : ℝ) (u : X → ℝ) :
    interact (e^2) (absPow (params e t).p u) = interaction (params e t) u := by
  simp only [interact,interaction,potential,rieszKernel,rieszKernelWithOrigin,rieszConstant,
    params,lebesgue,Nat.cast_ofNat]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [sub_eq_zero]

theorem pow_moments {e t : ℝ} (he' : e < 1) (u : X → ℝ) :
    (∫ x, |absPow (params e t).p u x|^(2-e)) = massL2 u ∧
    (∫ x, |absPow (params e t).p u x|^(2+t*e)) = localLq (params e t).q u := by
  have hp : 2/(2-e)*(2-e) = 2 := div_mul_cancel₀ _ (by linarith)
  simp only [absPow,localLq,massL2,lebesgue,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul (abs_nonneg _),hp,Real.rpow_two]
  simp

theorem quotient_abs {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t) (u : X → ℝ) :
    quotient e t (absPow (params e t).p u) = TfcTf000.AlphaZero.quotient (params e t) u := by
  obtain ⟨ha,hb⟩ := pow_moments (t := t) he' u
  unfold TF082Q.quotient TfcTf000.AlphaZero.quotient
  rw [interact_abs,ha,hb,momentProduct,
    exponent_a he he' ht,exponent_b he he' ht]

end TF082Q
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
noncomputable section
namespace TF082Q

theorem root_eq {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p) : (z^p⁻¹)^p = z := by
  rw [← Real.rpow_mul hz,inv_mul_cancel₀ hp.ne',Real.rpow_one]

theorem q_large {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t) :
    2 * (params e t).p ≤ (params e t).q := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_pos ht he).le)
    (params_ok he he' ht).p_pos.le

theorem abs_area_pos {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : IsGroundState (params e t) u) :
    0 < area (absPow (params e t).p u) := by
  have hLp := density_memLp_two hu.isAdmissible hu.isSolution.1 (q_large he he' ht)
  have had : AdmissibleFunction ⟨3,1,1,2⟩ (absPow (params e t).p u) := by
    refine ⟨hLp,?_⟩
    change MemLp _ (ENNReal.ofReal 2) (lebesgue 3)
    simpa using hLp
  rw [← mass_eq]
  apply had.massL2_pos
  intro hz
  apply hu.isSolution.2.2.1
  filter_upwards [hz] with x hx
  change |u x| ^ (params e t).p = 0 at hx
  change u x = 0
  by_contra h
  exact (Real.rpow_pos_of_pos (abs_pos.mpr h) _).ne' hx

theorem density_witness {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple e t u) (y : X) :
    ∃ v : X → ℝ, AdmissibleFunction (params e t) v ∧ NonzeroAE v ∧
    density (params e t).p u y = absPow (params e t).p v ∧
    TfcTf000.AlphaZero.quotient (params e t) v =
      TfcTf000.AlphaZero.quotient (params e t) (fun x : X => u (y+x)) := by
  let w := fun x : X => u (y+x)
  let p := (params e t).p
  let R := Real.sqrt (area (absPow p w))
  let g := fun x : X => absPow p w x / R
  let L := Real.exp (-2*Ent g/3)
  let b := L^((3:ℝ)/2)/R
  let c := b^p⁻¹
  have hw : IsGroundState (params e t) w := ground_shift he he' ht hu y
  have ha := hw.isSolution.1
  have hn := hw.isSolution.2.2.1
  have hp : 0 < p := hw.isAdmissible.p_pos
  have hR : 0 < R := Real.sqrt_pos_of_pos (abs_area_pos he he' ht hw)
  have hL : 0 < L := Real.exp_pos _
  have hb : 0 < b := div_pos (Real.rpow_pos_of_pos hL _) hR
  have hc : 0 < c := Real.rpow_pos_of_pos hb _
  refine ⟨P2Mass.amplitude c (dilate L⁻¹ w),
    P2Mass.amplitude_admissible (ha.dilate (inv_pos.mpr hL)) _,
    P2Mass.amplitude_nonzero (hn.dilate (inv_pos.mpr hL)) hc.ne',?_,
    quotient_amplitude_dilate hw.isAdmissible ha hn hc (inv_pos.mpr hL)⟩
  funext x
  change L^((3:ℝ)/2)*(absPow p w (L • x) / R) =
    absPow p (P2Mass.amplitude c (dilate L⁻¹ w)) x
  rw [P2Mass.absPow_amplitude _ _ hc.le,show c^p = b from root_eq hb.le hp]
  unfold b absPow dilate
  rw [inv_inv]
  ring

theorem density_pair {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple e t u) (y : X) :
    let f := density (2/(2-e)) u y
    Integrable (pairIntegrand (rieszKernel 3 (e^2)) f f) ((lebesgue 3).prod (lebesgue 3)) ∧
    interact (e^2) f = pairEnergy (rieszKernel 3 (e^2)) f f := by
  obtain ⟨v,hv,_,hf,_⟩ := density_witness he he' ht hu y
  have hp := params_ok he he' ht
  dsimp only
  change density (2/(2-e)) u y = _ at hf
  rw [hf]
  constructor
  · exact (hv.coulomb_integrable hp).congr (.of_forall fun z => by
      simp only [pairIntegrand,mul_assoc])
  · exact (interact_abs e t v).trans (interaction_eq_pairEnergy hp hv)

end TF082Q
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
noncomputable section
namespace TF082Q

theorem test_witness {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t)
    {f : X → ℝ} (hd : Continuous f) (hc : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (hA : area f = 1) :
    ∃ w : X → ℝ, AdmissibleFunction (params e t) w ∧ NonzeroAE w ∧
      f = absPow (params e t).p w := by
  let p := (params e t).p
  let w := fun x : X => (f x)^p⁻¹
  have hp : 0 < p := (params_ok he he' ht).p_pos
  have hd' : Continuous w := hd.rpow_const fun _ => .inr (inv_pos.mpr hp).le
  have hc' : HasCompactSupport w := by
    apply hc.mono
    intro x hx hx'
    change f x = 0 at hx'
    exact hx (by simp only [w,hx',Real.zero_rpow (inv_pos.mpr hp).ne'])
  have hfw : f = absPow p w := by
    funext x
    unfold absPow w
    rw [abs_of_nonneg (Real.rpow_nonneg (hn x) _),root_eq (hn x) hp]
  refine ⟨w,⟨hd'.memLp_of_hasCompactSupport (μ := volume) hc',hd'.memLp_of_hasCompactSupport (μ := volume) hc'⟩,?_,hfw⟩
  intro hz
  have h0 : area f = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    change w x = 0 at hx
    rw [hfw,absPow,hx,abs_zero,Real.zero_rpow hp.ne']
    norm_num
  exact zero_ne_one (h0.symm.trans hA)

theorem density_quotient {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple e t u) (y : X) :
    quotient e t (density (2/(2-e)) u y) =
      TfcTf000.AlphaZero.quotient (params e t) (fun x : X => u (y+x)) := by
  obtain ⟨v,_,_,hf,hq⟩ := density_witness he he' ht hu y
  change density (2/(2-e)) u y = _ at hf
  rw [hf,quotient_abs he he' ht,hq]

theorem test_le_density {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple e t u) (y : X)
    {f : X → ℝ} (hd : Continuous f) (hc : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (hA : area f = 1) :
    quotient e t f ≤ quotient e t (density (2/(2-e)) u y) := by
  obtain ⟨w,hw,hw',hfw⟩ := test_witness he he' ht hd hc hn hA
  have hg := ground_shift he he' ht hu y
  have h := ground_quotient_bound_nonzero hg hw hw'
  rw [hfw,quotient_abs he he' ht,density_quotient he he' ht hu y]
  exact (div_le_iff₀ (momentProduct_pos hw hg.isAdmissible.q_pos hw')).mpr h

theorem density_positive {e t : ℝ} (he : 0 < e) (he' : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple e t u) (y : X) :
    0 < quotient e t (density (2/(2-e)) u y) := by
  have hg := ground_shift he he' ht hu y
  rw [density_quotient he he' ht hu y]
  exact div_pos (hg.isPohozaevCompetitor.interaction_pos hg.isAdmissible)
    (momentProduct_pos hg.isSolution.1 hg.isAdmissible.q_pos hg.isSolution.2.2.1)

theorem trial_lower {e s : ℕ → ℝ} {t : ℝ} {u : ℕ → X → ℝ} (y : ℕ → X)
    (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t)) (ht : 0 < t)
    (hd : ∀ j, 0 < e j ∧ e j < 1 ∧ 0 < s j ∧ tuple (e j) (s j) (u j))
    {f : X → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (hA : area f = 1) (hE : Ent f = 0) {a : ℝ} (ha : a < F t f) :
    ∀ᶠ j in atTop, a < Real.log (quotient (e j) (s j)
      (density (2/(2-e j)) (u j) (y j))) / (e j)^2 := by
  obtain ⟨hp,hl⟩ := test_quotient he hs ht (fun j => (hd j).1) hf hc hA hE
  filter_upwards [hp,hl.eventually_const_lt ha] with j hj hj'
  obtain ⟨hj₀,hj₁,hj₂,hj₃⟩ := hd j
  exact lt_of_lt_of_le hj' (div_le_div_of_nonneg_right (Real.log_le_log hj
    (test_le_density hj₀ hj₁ hj₂ hj₃ (y j) hf.continuous hc hn hA)) (sq_nonneg _))

end TF082Q
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
noncomputable section
namespace TF082Q

def S (t : ℝ) := sSup {a : ℝ | ∃ f, TF082.valid f ∧ a = F t f}

def profile (e : ℕ → ℝ) (u : ℕ → X → ℝ) (y : ℕ → X) (j : ℕ) :=
  density (2/(2-e j)) (u j) (y j)

def scaled (e s : ℕ → ℝ) (u : ℕ → X → ℝ) (y : ℕ → X) (j : ℕ) :=
  Real.log (quotient (e j) (s j) (profile e u y j)) / (e j)^2

def data (a b : ℝ) (e s : ℕ → ℝ) (u : ℕ → X → ℝ) (y : ℕ → X) :=
  ∀ j, 0 < e j ∧ e j < 1 ∧ a ≤ s j ∧ s j ≤ b ∧ tuple (e j) (s j) (u j) ∧
    TF082.centered (fun x => u j (y j+x))

theorem profile_regular {a b : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b e s u y) (j : ℕ) :
    TF082.valid (profile e u y j) ∧ TF082.centered (profile e u y j) ∧
    (∀ x, 0 ≤ profile e u y j x) ∧ TF082.Density.powers (e j) (s j*e j) (profile e u y j) := by
  obtain ⟨he,he',hs,_,hu,hr⟩ := hd j
  have hg := (ground he he' (ha.trans_le hs) hu).isSolution
  exact TF082.Density.density_valid he he' (mul_pos (ha.trans_le hs) he) rfl
    hg.1.1 hg.1.2 hg.2.2.1 hg.2.1 hr

theorem profile_positive {a b : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b e s u y) (j : ℕ) :
    0 < quotient (e j) (s j) (profile e u y j) := by
  obtain ⟨he,he',hs,_,hu,_⟩ := hd j
  exact density_positive he he' (ha.trans_le hs) hu (y j)

theorem lower_all {a b t : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b e s u y) {g : X → ℝ} (hg : TF082.valid g) {r : ℝ} (hr : r < F t g) :
    ∀ᶠ j in atTop, r < scaled e s u y j := by
  have ht : 0 < t := ha.trans_le (ge_of_tendsto' hs fun j => (hd j).2.2.1)
  obtain ⟨f,hf,hdf,hc,hn,hv⟩ := TF082.Approx.approximate (κ := κ) (t := t) hg hr
  refine trial_lower (u := u) y he hs ht ?_ (hdf 1) hc hn hf.2.2.2.2.1 hf.2.2.2.2.2.1 hv
  intro j
  obtain ⟨h₁,h₂,h₃,_,h₄,_⟩ := hd j
  exact ⟨h₁,h₂,ha.trans_le h₃,h₄⟩

theorem lower_sup {a b t : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b e s u y) :
    ∀ r < S t, ∀ᶠ j in atTop, r < scaled e s u y j := by
  intro r hr
  have hn : {c : ℝ | ∃ f, TF082.valid f ∧ c = F t f}.Nonempty :=
    ⟨_,_,(profile_regular ha hd 0).1,rfl⟩
  obtain ⟨_,⟨f,hf,rfl⟩,hh⟩ := exists_lt_of_lt_csSup hn hr
  exact lower_all ha he hs hd hf hh

theorem lower_liminf {a b t : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b e s u y) (hu : IsCoboundedUnder (· ≥ ·) atTop (scaled e s u y)) :
    S t ≤ liminf (scaled e s u y) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  exact fun r hr => le_liminf_of_le hu ((lower_sup ha he hs hd r hr).mono fun _ h => h.le)

theorem upper_suffices {a b t : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b e s u y)
    (hu : ∀ r > S t, ∀ᶠ j in atTop, scaled e s u y j < r) :
    Tendsto (scaled e s u y) atTop (𝓝 (S t)) :=
  tendsto_order.mpr ⟨lower_sup ha he hs hd,hu⟩

end TF082Q
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)

open TfcTf000 TfcTf000.AlphaZero
open TF086transfer (mp shear near_fiber far_fiber)


theorem hiNear_integrable {α : ℝ} (ha : 0 < α) {f : X → ℝ} (hf : valid f) :
    Integrable (hiNear α f) μ := by
  have he := ((adm_iff _).mpr hf).1
  have hm : Measurable (fun z : X × X => ‖z.1-z.2‖^α) := by fun_prop
  refine he.2.1.mono' (hm.aestronglyMeasurable.mul
    (near_meas hf.mem.aestronglyMeasurable hf.mem.aestronglyMeasurable)) ?_
  filter_upwards with z
  change ‖‖z.1-z.2‖^α * near f f z‖ ≤ near f f z
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (near_nn f z))]
  by_cases h : ‖z.1-z.2‖ < 1
  · exact mul_le_of_le_one_left (near_nn f z) (Real.rpow_le_one (norm_nonneg _) h.le ha.le)
  · simp [near,h]

theorem hiFar_integrable {α : ℝ} (ha : 0 < α) (ha3 : α < (↑(3:ℕ):ℝ)) {f : X → ℝ}
    (hpair : Integrable (pairIntegrand (rieszKernel 3 α) f f) ((lebesgue 3).prod (lebesgue 3))) :
    Integrable (hiFar α f) μ := by
  have hc := rieszConstant_pos ha ha3
  let S := {z : X × X | 1 ≤ ‖z.1-z.2‖}
  have hs : MeasurableSet S := by unfold S; measurability
  apply ((hpair.div_const (rieszConstant 3 α)).indicator hs).congr
  filter_upwards with z
  by_cases h : 1 ≤ ‖z.1-z.2‖
  · rw [indicator_of_mem (show z ∈ S from h)]
    have hz : 0 < ‖z.1-z.2‖ := zero_lt_one.trans_le h
    simp only [hiFar,far,h,ite_true,pairIntegrand,rieszKernel,rieszKernelWithOrigin,
      (norm_pos_iff.mp hz),ite_false,Real.rpow_sub hz,Real.rpow_natCast]
    field_simp
  · rw [indicator_of_notMem (show z ∉ S from h)]
    simp [hiFar,far,h]

theorem weighted_fiber (G : X × X → ℝ) (α : ℝ) (z : X) :
    (∫ x, ‖(shear (x,z)).1 - (shear (x,z)).2‖^α * G (shear (x,z))) =
    ‖z‖^α * (∫ x, G (shear (x,z))) := by
  have hh (x : X) : ‖(shear (x,z)).1 - (shear (x,z)).2‖ = ‖z‖ := by
    change ‖x-(x+z)‖ = ‖z‖
    rw [show x-(x+z) = -z by abel,norm_neg]
  simp_rw [hh,integral_const_mul]

theorem hiNear_eq {α : ℝ} {f : X → ℝ} (hi : Integrable (hiNear α f) μ) :
    (∫ z, hiNear α f z ∂μ) = nearTranslationIntegral α f := by
  have h := mp.integrable_comp_of_integrable hi
  rw [← mp.integral_comp' (hiNear α f)]
  refine (integral_prod_symm _ h).trans ?_
  apply integral_congr_ae
  filter_upwards [(volume : Measure X).ae_ne (0:X)] with z hz
  have ht : translationError f z = inc f z := by
    unfold translationError inc
    rw [TF082Q.mass_eq,TF082Q.area,← integral_add_right_eq_self _ z]
    simp only [Pi.sub_apply,TfcTf000.translate,add_sub_cancel_right]
  change (∫ x, hiNear α f (shear (x,z))) = criticalNearKernel 3 α z * translationError f z
  have hz' := norm_pos_iff.mpr hz
  rw [ht]
  unfold hiNear
  rw [weighted_fiber,near_fiber]
  simp only [nr,hz',true_and,criticalNearKernel,Set.indicator,mem_ball_zero_iff,kernel_eq,
    Real.rpow_sub hz',Real.rpow_natCast]
  split <;> ring

theorem hiFar_eq {α : ℝ} {f : X → ℝ} (hi : Integrable (hiFar α f) μ) :
    (∫ z, hiFar α f z ∂μ) = farCorrelationIntegral α f := by
  have h := mp.integrable_comp_of_integrable hi
  rw [← mp.integral_comp' (hiFar α f)]
  refine (integral_prod_symm _ h).trans ?_
  apply integral_congr_ae
  have hs : ∀ᵐ z : X ∂volume, ‖z‖ ≠ 1 := by
    rw [ae_iff]
    have he : {z : X | ¬ ‖z‖ ≠ 1} = sphere (0 : X) 1 := by ext z; simp
    rw [he,Measure.addHaar_sphere]
  filter_upwards [(volume : Measure X).ae_ne (0:X),hs,far_fiber f] with z hz h1 hf
  have hc : correlation f z = corr f z := by
    unfold correlation lebesgue corr
    rw [← integral_add_right_eq_self _ z]
    simp only [add_sub_cancel_right,mul_comm]
  change (∫ x, hiFar α f (shear (x,z))) = criticalFarKernel 3 α z * correlation f z
  have hz' := norm_pos_iff.mpr hz
  change (∫ x, far f f (shear (x,z))) = fr 1 f z at hf
  unfold hiFar
  rw [weighted_fiber,hf,hc]
  simp only [fr,criticalFarKernel,Set.indicator,mem_compl_iff,mem_ball_zero_iff,
    not_lt,le_iff_lt_or_eq,Ne.symm h1,or_false,kernel_eq,Real.rpow_sub hz',Real.rpow_natCast]
  split <;> ring

theorem exact_interact {α : ℝ} (ha : 0 < α) (ha1 : α < 1) {f : X → ℝ} (hf : valid f)
    (hpair : Integrable (pairIntegrand (rieszKernel 3 α) f f) ((lebesgue 3).prod (lebesgue 3)))
    (heq : TF082Q.interact α f = pairEnergy (rieszKernel 3 α) f f) :
    Integrable (hiNear α f) μ ∧ Integrable (hiFar α f) μ ∧
    TF082Q.interact α f = kernelMassFactor 3 α * (1 + α / σ *
      ((∫ z, hiFar α f z ∂μ) - (∫ z, hiNear α f z ∂μ)/2)) := by
  have ha3 : α < (↑(3:ℕ):ℝ) := by norm_num; linarith
  have hn := hiNear_integrable ha hf
  have hF := hiFar_integrable ha ha3 hpair
  refine ⟨hn,hF,?_⟩
  have hh := (pairEnergy_first_order_identity (N := 3) (by decide) ha ha3 hf.mem hpair).2
  have hA : massL2 f = 1 := (TF082Q.mass_eq f).trans hf.2.2.2.2.1
  have hk : kernelMassFactor 3 α = rieszConstant 3 α * σ / α := by
    rw [kernelMassFactor_eq_rieszConstant (by decide) ha,TF082Q.sphere_eq]
    rfl
  rw [hA,hk] at hh
  rw [heq,hk,hiNear_eq hn,hiFar_eq hF]
  have hs : 0 < σ := by unfold σ; positivity
  field_simp at hh ⊢
  linarith only [hh]

end TF082.Seq
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)


theorem hiNear_nonneg (α : ℝ) (f : X → ℝ) (z : X × X) : 0 ≤ hiNear α f z :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (near_nn f z)

theorem hiNear_limit {F : ℕ → X → ℝ} {f : X → ℝ} {α : ℕ → ℝ}
    (hα : Tendsto α atTop (𝓝 0))
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ∀ᵐ z ∂μ, Tendsto (fun n => hiNear (α n) (F n) z) atTop (𝓝 (near f f z)) := by
  filter_upwards [near_limit hl] with z hz
  by_cases h : ‖z.1 - z.2‖ = 0
  · simp [hiNear,near,h]
  · have hp : Continuous (fun t : ℝ => ‖z.1-z.2‖ ^ t) := by fun_prop
    have ht : Tendsto (fun n => ‖z.1-z.2‖ ^ α n) atTop (𝓝 (‖z.1-z.2‖ ^ (0:ℝ))) :=
      (hp.tendsto 0).comp hα
    simpa only [hiNear,Real.rpow_zero,one_mul] using ht.mul hz

theorem hi_limit_valid {F : ℕ → X → ℝ} {f : X → ℝ} {α : ℕ → ℝ} {C D : ℝ}
    (hα : Tendsto α atTop (𝓝 0))
    (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n)) (hm : ∀ n, M (F n) ≤ C)
    (hi : ∀ n, Integrable (hiNear (α n) (F n)) μ)
    (hn : ∀ n, (∫ z, hiNear (α n) (F n) z ∂μ) ≤ D)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (hg : decreasing f) :
    valid f ∧ ∀ a : ℝ, a < (H f).toReal → ∀ᶠ n in atTop, a < ∫ z, hiNear (α n) (F n) z ∂μ := by
  obtain ⟨hmem,hp,ha,_⟩ := sq_limit hf hr hm hl
  obtain ⟨he,hE,_⟩ := ent_limit hf hr hm hl
  have ht := hiNear_limit hα hl
  have hnear : Integrable (near f f) μ := by
    apply l1_closed (C := D) hi ht
    intro n
    simp_rw [Real.norm_of_nonneg (hiNear_nonneg _ _ _)]
    exact hn n
  have hM : Integrable (fun x => mom (f x)) volume := by
    apply l1_closed (C := C) (F := fun n x => mom (F n x)) (fun n => (hf n).2.2.2.2.2.2)
    · filter_upwards [hl] with x hx using ((Real.continuous_mul_log.tendsto _).comp hx).pow 2
    · intro n
      simp only [mom,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
      exact hm n
  have hv : valid f := ⟨hmem.aemeasurable,hp,(H_iff hmem).mp hnear,
    weight_bound hg hmem hp ha he,ha,hE,hM⟩
  refine ⟨hv,?_⟩
  intro a ha'
  rw [← TF086transfer.H_eq ((adm_iff _).mpr hv).1] at ha'
  exact lower_pass hi hnear (fun n => .of_forall (hiNear_nonneg _ _)) ht ha'

theorem hi_compact {F : ℕ → X → ℝ} {α : ℕ → ℝ} {C D : ℝ}
    (hα : Tendsto α atTop (𝓝 0))
    (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n)) (hm : ∀ n, M (F n) ≤ C)
    (hi : ∀ n, Integrable (hiNear (α n) (F n)) μ)
    (hn : ∀ n, (∫ z, hiNear (α n) (F n) z ∂μ) ≤ D) :
    ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ valid f ∧ decreasing f ∧
    Tendsto (fun n => eLpNorm (fun x => F (j n) x - f x) (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
    (∀ᵐ x ∂volume, Tendsto (fun n => F (j n) x) atTop (𝓝 (f x))) ∧
    (∀ a : ℝ, a < (H f).toReal → ∀ᶠ n in atTop, a < ∫ z, hiNear (α (j n)) (F (j n)) z ∂μ) := by
  obtain ⟨j,f,hj,hg,hl⟩ := radial_extract hf hr
  have hf' := fun n => hf (j n)
  have hr' := fun n => hr (j n)
  have hm' := fun n => hm (j n)
  obtain ⟨hv,h⟩ := hi_limit_valid (hα.comp hj.tendsto_atTop) hf' hr' hm'
    (fun n => hi (j n)) (fun n => hn (j n)) hl hg
  exact ⟨j,f,hj,hv,hg,(sq_limit hf' hr' hm' hl).2.2.2,hl,h⟩

end TF082.Seq
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)

open TfcTf000.AlphaZero
open TF082Q (profile profile_regular data)

theorem profile_identity {a b : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b e s u y) (j : ℕ) :
    Integrable (hiNear (e j ^ 2) (profile e u y j)) μ ∧
    Integrable (hiFar (e j ^ 2) (profile e u y j)) μ ∧
    TF082Q.interact (e j ^ 2) (profile e u y j) = kernelMassFactor 3 (e j ^ 2) *
      (1 + e j ^ 2 / σ * ((∫ z, hiFar (e j ^ 2) (profile e u y j) z ∂μ) -
        (∫ z, hiNear (e j ^ 2) (profile e u y j) z ∂μ)/2)) := by
  obtain ⟨he,he',hs,_,hu,_⟩ := hd j
  obtain ⟨hp,hq⟩ := TF082Q.density_pair he he' (ha.trans_le hs) hu (y j)
  exact exact_interact (pow_pos he 2) (by nlinarith) (profile_regular ha hd j).1 hp hq

theorem profile_decreasing {a b : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b e s u y) (j : ℕ) : decreasing (profile e u y j) := by
  obtain ⟨g,hg,hg'⟩ := (profile_regular ha hd j).2.1
  exact ⟨g,hg.mono Ioi_subset_Ici_self,hg'⟩

theorem profile_compact {a b C D : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b e s u y) (he : Tendsto e atTop (𝓝 0))
    (hm : ∀ j, M (profile e u y j) ≤ C)
    (hn : ∀ j, (∫ z, hiNear (e j ^ 2) (profile e u y j) z ∂μ) ≤ D)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) :
    ∃ (k : ℕ → ℕ) (f : X → ℝ), StrictMono k ∧ valid f ∧ decreasing f ∧
    Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (k n)) x - f x)
      (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
    (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (k n)) x) atTop (𝓝 (f x))) ∧
    (∀ r : ℝ, r < (H f).toReal → ∀ᶠ n in atTop,
      r < ∫ z, hiNear (e (sub (k n)) ^ 2) (profile e u y (sub (k n))) z ∂μ) := by
  have hα : Tendsto (fun n => e (sub n)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_pow (by norm_num : 2 ≠ 0)] using
      (he.comp hsub.tendsto_atTop).pow 2
  exact hi_compact (F := fun n => profile e u y (sub n)) (α := fun n => e (sub n)^2)
    (C := C) (D := D) hα (fun n => (profile_regular ha hd (sub n)).1)
    (fun n => profile_decreasing ha hd (sub n)) (fun n => hm (sub n))
    (fun n => (profile_identity ha hd (sub n)).1) (fun n => hn (sub n))

end TF082.Seq
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)

open TF082Q (F S profile scaled data lower_all upper_suffices)

theorem lower_upper_max {a b t : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b e s u y) {sub : ℕ → ℕ} (hsub : StrictMono sub)
    {f : X → ℝ} (hu : ∀ r : ℝ, F t f < r → ∀ᶠ n in atTop, scaled e s u y (sub n) < r) :
    ∀ g, valid g → F t g ≤ F t f := by
  intro g hg
  by_contra! h
  obtain ⟨r,h₁,h₂⟩ := exists_between h
  have hlow := hsub.tendsto_atTop.eventually (lower_all ha he hs hd hg h₂)
  obtain ⟨n,hl,hh⟩ := (hlow.and (hu r h₁)).exists
  exact hl.not_ge hh.le

theorem max_value {t : ℝ} {f : X → ℝ} (hf : valid f) (hm : ∀ g, valid g → F t g ≤ F t f) :
    S t = F t f := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨f,hf,rfl⟩,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact hm g hg

theorem finish {a b t : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b e s u y)
    (hupper : ∀ (sub : ℕ → ℕ), StrictMono sub →
      ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ valid f ∧ decreasing f ∧
        Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (j n)) x - f x)
          (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
        (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (j n)) x) atTop (𝓝 (f x))) ∧
        (∀ r : ℝ, F t f < r → ∀ᶠ n in atTop, scaled e s u y (sub (j n)) < r)) :
    Tendsto (scaled e s u y) atTop (𝓝 (S t)) ∧
    (∀ sub : ℕ → ℕ, StrictMono sub → ∃ (k : ℕ → ℕ) (g : X → ℝ), StrictMono k ∧
      (valid g ∧ centered g ∧ ∀ f, valid f → F t f ≤ F t g) ∧
      Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (k n)) x - g x)
        (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (k n)) x) atTop (𝓝 (g x)))) := by
  have ht : 0 < t := ha.trans_le (ge_of_tendsto' hs fun j => (hd j).2.2.1)
  constructor
  · apply upper_suffices ha he hs hd
    intro r hr
    by_contra h
    obtain ⟨sub,hsub,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
    obtain ⟨j,f,hj,hf,_,_,_,hu⟩ := hupper sub hsub
    have hm := lower_upper_max ha he hs hd (hsub.comp hj) (f := f) hu
    rw [max_value hf hm] at hr
    obtain ⟨n,hn⟩ := (hu r hr).exists
    exact hbad (j n) hn
  · intro sub hsub
    obtain ⟨j,f,hj,hf,hr,h₂,hl,hu⟩ := hupper sub hsub
    have hm := lower_upper_max ha he hs hd (hsub.comp hj) (f := f) hu
    have hc := optimizer_centered (κ := TF082Q.κ) ht hf hr hm
    exact ⟨j,f,hj,⟨hf,hc,hm⟩,h₂,hl⟩

end TF082.Seq
end
end
