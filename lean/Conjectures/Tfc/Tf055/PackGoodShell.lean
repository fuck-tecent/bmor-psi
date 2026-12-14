import Conjectures.Tfc.Tf055.PackBadShell
import Conjectures.Tfc.Tf055.PackGoodSeq
import Conjectures.Tfc.Tf055.PackKernel

-- Conjectures.Tfc.Tf055.GoodSmall
section UnitConjecturesTfcTf055GoodSmall
open MeasureTheory Filter Topology TfcTf000 AlphaZero Metric Set
namespace TF55
variable {N : ℕ} {q m R : ℝ}

theorem goodInt {h : Profile N} (hn : 2 ≤ N) (hm : 1 < m) (hu : m<2) (hR : 0<R)
    (hh : Dot042.Domain m h) : Integrable (fun x => shell (R⁻¹ • x)*|h x|) volume :=
  (domainScale (shellDomain hn hm hu) (inv_pos.mpr hR)).l2.integrable_mul hh.l2.abs

private theorem goodBound {h : Profile N} (hn : 2 ≤ N) (hR : 0<R)
    (hh : Dot042.Domain m h)
    (hb : massL2 (fun x => shell (R⁻¹ • x)*h x) / R^((N:ℝ)-2*q) ≤ 1) :
    (∫ x,shell (R⁻¹ • x)*|h x|) ≤
      R^((N:ℝ)-q) * (volume.real (ball (0:Space N) 2)+1) := by
  let w := fun x => shell (R⁻¹ • x)*h x
  let I : Profile N := (ball (0:Space N) 2).indicator (fun _ => (1:ℝ))
  have hi : Integrable I volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hj := hi.comp_smul (inv_ne_zero hR.ne')
  have hd : MemLp w 2 volume := (cutDomain hn hR hh).1.l2
  have he : (∫ x,I (R⁻¹ • x)) = R^(N:ℝ)*volume.real (ball (0:Space N) 2) := by
    rw [Measure.integral_comp_inv_smul_of_nonneg volume I hR.le,finrank_euclideanSpace_fin,
      smul_eq_mul,Real.rpow_natCast]
    simp only [I,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one]
  have hp : 0 < R^(-q) := by positivity
  have hge : (R^(-q))^2 = R^(-(2*q)) := by
    rw [←Real.rpow_mul_natCast hR.le]
    congr 1; push_cast; ring
  have hi' : Integrable (fun x => I (R⁻¹ • x)) volume := hj
  have hcomp : (∫ x,R^(-q)*(shell (R⁻¹ • x)*|h x|)) ≤
      ∫ x,R^(-(2*q))*I (R⁻¹ • x)+w x^2 := by
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg hp.le
      (mul_nonneg (shellBound _).1 (abs_nonneg _)))
      ((hi'.const_mul _).add hd.integrable_sq) ?_
    filter_upwards with x
    by_cases h0 : R⁻¹ • x ∈ ball (0:Space N) 2
    · have h1 : I (R⁻¹ • x)=1 := indicator_of_mem h0 _
      have h2 : shell (R⁻¹ • x)*|h x| = |w x| := by
        rw [show w x = _ from rfl,abs_mul,abs_of_nonneg (shellBound _).1]
      change _ ≤ R^(-(2*q))*I (R⁻¹ • x)+w x^2
      rw [h1,h2,←hge]
      nlinarith [sq_nonneg (R^(-q)-|w x|),sq_abs (w x)]
    have h1 : I (R⁻¹ • x)=0 := indicator_of_notMem h0 _
    have h2 : shell (R⁻¹ • x) = 0 := le_antisymm (not_lt.mp fun hh' =>
      h0 (by simpa using ((shellPos _).mp hh').2)) (shellBound _).1
    change _ ≤ R^(-(2*q))*I (R⁻¹ • x)+w x^2
    rw [h1,h2,zero_mul,mul_zero,mul_zero,zero_add]
    exact sq_nonneg _
  have hv : (∫ x,w x^2) ≤ R^((N:ℝ)-2*q) := by
    simpa only [massL2,lebesgue,sq_abs,one_mul,w] using (div_le_iff₀ (by positivity : 0 < R^((N:ℝ)-2*q))).mp hb
  rw [integral_const_mul,integral_add (hi'.const_mul _) hd.integrable_sq,integral_const_mul,he] at hcomp
  apply le_of_mul_le_mul_left _ hp
  apply hcomp.trans
  rw [←mul_assoc,←Real.rpow_add hR,←mul_assoc,←Real.rpow_add hR,
    show -(2*q)+(N:ℝ) = N-2*q by ring,show -q+((N:ℝ)-q) = N-2*q by ring]
  linarith

theorem goodSmall {h : ℕ → Profile N} {R : ℕ → ℝ} (hn : 2 ≤ N)
    (hq : (N:ℝ)<q) (hh : ∀ i, Dot042.Domain m (h i)) (tr : Tendsto R atTop atTop)
    (tm : Tendsto (fun i => massL2 (fun x => shell ((R i)⁻¹ • x)*h i x) /
      (R i)^((N:ℝ)-2*q)) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x,shell ((R i)⁻¹ • x)*|h i x|) atTop (𝓝 0) := by
  have te := ((tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp tr).mul_const
    (volume.real (ball (0:Space N) 2)+1)
  rw [zero_mul] at te
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds te
    (.of_forall fun _ => integral_nonneg fun x => mul_nonneg (shellBound _).1 (abs_nonneg _)) ?_
  filter_upwards [tr.eventually (eventually_gt_atTop 0),tm.eventually_lt_const zero_lt_one] with i hi hi'
  simpa only [Function.comp_apply,neg_sub] using goodBound hn hi (hh i) hi'.le

end TF55
end UnitConjecturesTfcTf055GoodSmall

-- Conjectures.Tfc.Tf055.GoodFar
section UnitConjecturesTfcTf055GoodFar
open MeasureTheory TfcTf000 AlphaZero Filter Topology Set Metric
namespace TF55
variable {N : ℕ} {r a ε : ℝ} {h : Profile N}

private theorem ratioClose (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ x z : Space N, R < ‖x‖ → x+z ∈ ball 0 r →
      |‖x‖^N * criticalFarKernel N 0 z - 1| ≤ ε := by
  have hc : ContinuousAt (fun v : ℝ => (v^N)⁻¹) 1 :=
    (continuousAt_id.pow N).inv₀ (by simp)
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp hc ε he
  filter_upwards [eventually_gt_atTop (r+1),eventually_gt_atTop (r/δ)] with R hR hR'
  intro x z hx hz
  rw [mem_ball,dist_zero_right] at hz
  have hp : 0 < ‖x‖ := by linarith
  have hab : |‖z‖-‖x‖| < r := by
    have h := abs_norm_sub_norm_le z (-x)
    rw [norm_neg,sub_neg_eq_add,add_comm] at h
    exact h.trans_lt hz
  have hd' : dist (‖z‖/‖x‖) 1 < δ := by
    rw [Real.dist_eq,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp,mul_comm]
    exact hab.trans ((div_lt_iff₀ hd).mp (hR'.trans hx))
  have hout : z ∈ (ball (0 : Space N) 1)ᶜ := by
    rw [mem_compl_iff,mem_ball,dist_zero_right,not_lt]
    linarith only [hR,hx,(abs_lt.mp hab).1]
  have q := hδ hd'
  simp only [Real.dist_eq,div_pow,inv_div,one_pow,inv_one] at q
  rw [criticalFarKernel,indicator_of_mem hout,zero_sub,Real.rpow_neg (norm_nonneg z),
    Real.rpow_natCast,←div_eq_mul_inv]
  exact q.le

private theorem goodMajor (_hr : 0 < r) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : Profile N, MemLp h 2 volume → massL2 h = 1 →
      (∫ y in ball (0:Space N) r, h y) ≤ -a →
      let G := (ball (0:Space N) r).indicator (fun y => h y+ε*(1+h y^2))
      Integrable G volume ∧ (∫ y, G y) ≤ -a/2 := by
  let B := ball (0:Space N) r
  let L := ∫ y in B, (1:ℝ)
  have hl : 0 ≤ L := integral_nonneg (fun _ => zero_le_one)
  let e := a/2/(L+1)
  have he : 0 < e := by unfold e; positivity
  refine ⟨e,he,?_⟩
  intro h hh hm hA G
  have h1 : IntegrableOn (fun _ => (1:ℝ)) B volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hi : Integrable (fun y => h y^2) volume := hh.integrable_sq
  have hb : IntegrableOn h B volume := by
    apply (h1.add hi.integrableOn).mono' hh.aestronglyMeasurable.restrict
    filter_upwards with y
    change ‖h y‖ ≤ 1+h y^2
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (h y-1),sq_nonneg (h y+1)]
  have h2 : IntegrableOn (fun y => 1+h y^2) B volume := h1.add hi.integrableOn
  have h3 : IntegrableOn (fun y => h y+e*(1+h y^2)) B volume := hb.add (h2.const_mul e)
  refine ⟨h3.integrable_indicator measurableSet_ball,?_⟩
  have hu : (∫ y in B, h y^2) ≤ 1 := by
    refine (setIntegral_le_integral hi (Filter.Eventually.of_forall fun y => sq_nonneg (h y))).trans_eq ?_
    simpa only [massL2,lebesgue,sq_abs] using hm
  change (∫ y, B.indicator (fun z => h z+e*(1+h z^2)) y) ≤ _
  rw [integral_indicator measurableSet_ball,integral_add hb (h2.const_mul e),
    integral_const_mul,integral_add h1 hi.integrableOn]
  have e1 : e*(L+1) = a/2 := div_mul_cancel₀ _ (by positivity)
  change (∫ y in B,h y)+e*(L+∫ y in B,h y^2) ≤ _
  exact (add_le_add hA (mul_le_mul_of_nonneg_left (add_le_add_right hu L) he.le)).trans_eq
    (by rw [e1];ring)

private theorem goodRow {x : Space N} {R : ℝ} (hR : 0 < R) (ha : 0 < a)
    (he : 0 < ε) (hs : ∀ᵐ y ∂volume, r ≤ ‖y‖ → h y ≤ 0)
    (hc : ∀ x z : Space N, R < ‖x‖ → x+z ∈ ball 0 r →
      |‖x‖^N * criticalFarKernel N 0 z - 1| ≤ ε)
    (hg : let G := (ball (0:Space N) r).indicator (fun y => h y+ε*(1+h y^2))
          Integrable G volume ∧ (∫ y,G y) ≤ -a/2)
    (hi : Integrable (fun z => criticalFarKernel N 0 z * (h (x+z)*shell (R⁻¹ • x)^2)) volume) :
    (∫ z, criticalFarKernel N 0 z * (h (x+z)*shell (R⁻¹ • x)^2)) ≤
      (-a/2)/(2*R)^N * shell (R⁻¹ • x)^2 := by
  let w := shell (R⁻¹ • x)^2
  rcases (shellBound (R⁻¹ • x)).1.eq_or_lt with hz|hz
  · simp [←hz]
  obtain ⟨hx,ux⟩ := goodRegion hR x hz
  let G := (ball (0:Space N) r).indicator (fun y => h y+ε*(1+h y^2))
  have hm := measurePreserving_add_left (volume : Measure (Space N)) x
  have hj : Integrable (fun z => G (x+z)*w) volume :=
    (hm.integrable_comp_of_integrable hg.1).mul_const w
  have hw : 0 ≤ w := sq_nonneg _
  have P := pow_pos (hR.trans hx) N
  have H : ‖x‖^N*(∫ z, criticalFarKernel N 0 z * (h (x+z)*w)) ≤ (-a/2)*w := by
    rw [←integral_const_mul]
    refine (integral_mono_ae (hi.const_mul _) hj ?_).trans ?_
    swap
    · rw [integral_mul_const,integral_add_left_eq_self]
      exact mul_le_mul_of_nonneg_right hg.2 hw
    filter_upwards [hm.quasiMeasurePreserving.ae hs] with z hz'
    simp only [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hw
    by_cases hb : x+z ∈ ball (0:Space N) r
    · rw [show G (x+z)=_ from indicator_of_mem hb (fun y => h y+ε*(1+h y^2))]
      have eh : |h (x+z)| ≤ 1+h (x+z)^2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (h (x+z)-1),sq_nonneg (h (x+z)+1)]
      have ht := mul_le_mul (hc x z hx hb) eh (abs_nonneg _) he.le
      rw [←abs_mul] at ht
      linarith only [le_abs_self ((‖x‖^N*criticalFarKernel N 0 z-1)*h (x+z)),ht]
    rw [show G (x+z) = 0 from indicator_of_notMem hb _]
    have hk : 0 ≤ criticalFarKernel N 0 z := indicator_nonneg (fun _ _ => by positivity) z
    apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg P.le hk)
    apply hz'
    simpa only [mem_ball,dist_zero_right,not_lt] using hb
  have hd : (-a/2)/‖x‖^N ≤ (-a/2)/(2*R)^N := by
    rw [div_le_div_iff₀ P (by positivity)]
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg x) ux.le N) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd hw)
  rw [div_mul_eq_mul_div,le_div_iff₀ P,mul_comm _ (‖x‖^N)]
  exact H

theorem goodFar {m : ℝ} {h : ℕ → Profile N} {R : ℕ → ℝ}
    (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) (hh : ∀ i, Dot042.Domain m (h i))
    (hu' : ∀ i, massL2 (h i) = 1) (hr : 0 < r) (ha : 0 < a)
    (hb : ∀ᶠ i in atTop, (∀ᵐ x ∂volume, r ≤ ‖x‖ → h i x ≤ 0) ∧
      (∫ x in ball (0 : Space N) r, h i x) ≤ -a)
    (tr : Tendsto R atTop atTop) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop,
      (∫ z, farPair (h i) (fun x => shell ((R i)⁻¹ • x)^2) z) ≤ -b := by
  let _ : NeZero N := ⟨by omega⟩
  have hp : 0 < ∫ x : Space N,shell x^2 := by
    obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (by norm_num : (0:ℝ) ≤ 3/2)
    exact ((shellLip N).continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (by simp only [sq]; exact HasCompactSupport.mul_right (f':=shell) (shellCompact N)) (fun y => sq_nonneg _) (pow_ne_zero 2
        ((shellPos x).mpr (by rw [hx];norm_num)).ne')
  obtain ⟨ε,he,hG⟩ := goodMajor (N:=N) hr ha
  refine ⟨(a/2)/(2:ℝ)^N*(∫ x : Space N,shell x^2),by positivity,?_⟩
  filter_upwards [hb,tr.eventually (eventually_gt_atTop 0),
    tr.eventually (ratioClose (N:=N) hr he)] with i hbi hR hc
  let g := fun x : Space N => shell ((R i)⁻¹ • x)^2
  have ig := farPair_prod_int hn hm hu (hh i) (shellSqDom hn hm hu hR)
  let F := fun x z => criticalFarKernel N 0 z * (h i (x+z)*g x)
  have eg : (∫ x,g x) = R i^N*(∫ x : Space N,shell x^2) := by
    simpa only [g,smul_eq_mul,finrank_euclideanSpace_fin] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space N))
        (fun x => shell x^2) hR.le
  have gi : Integrable g volume := by
    by_contra hi
    exact (mul_pos (pow_pos hR N) hp).ne' (eg.symm.trans (integral_undef hi))
  calc
    _ = ∫ z, ∫ x, F x z := by simp only [F,g,farPair,integral_const_mul]
    _ = ∫ x, ∫ z, F x z := (integral_integral_swap (f:=F) ig).symm
    _ ≤ ∫ x, (-a/2)/(2*R i)^N*g x := by
      apply integral_mono_ae ig.integral_prod_left (gi.const_mul _)
      filter_upwards [ig.prod_right_ae] with x hx
      exact goodRow hR ha he hbi.1 hc (hG _ (hh i).l2 (hu' i) hbi.2) hx
    _ = _ := by
      rw [integral_const_mul,eg,mul_pow]
      field_simp

end TF55
end UnitConjecturesTfcTf055GoodFar

-- Conjectures.Tfc.Tf055.GoodMixed
section UnitConjecturesTfcTf055GoodMixed
open MeasureTheory TfcTf000 AlphaZero Filter Topology Set
open Dot042 (Domain dot mixed)

namespace TF55
variable {N : ℕ} {q m r a : ℝ}

private theorem nearStep {u v b d s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (h : |u-v| ≤ s) (hb : v < u → d ≤ 0) (hd : u < v → b ≤ 0) :
    -(2*s*(u*|b|+v*|d|)) ≤ (b-d)*(u^2-v^2) := by
  have step (u v b d : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : v ≤ u)
      (h : u-v ≤ s) (hd : d ≤ 0) :
      -(2*s*(u*|b|+v*|d|)) ≤ (b-d)*(u^2-v^2) := by
    have h2 : u^2-v^2 ≤ s*(2*u) := by
      rw [sq_sub_sq, mul_comm (u+v)]
      exact mul_le_mul h (by linarith) (by positivity) hs
    have h3 := mul_le_mul_of_nonneg_right (show -|b| ≤ b-d by linarith [neg_abs_le b])
      (show 0 ≤ u^2-v^2 by rw [sq_sub_sq, mul_comm (u+v)]; exact mul_nonneg (sub_nonneg.mpr hl) (by positivity))
    linarith only [h3, mul_le_mul_of_nonneg_left h2 (abs_nonneg b),
      mul_nonneg hs (mul_nonneg hv (abs_nonneg d))]
  rcases lt_trichotomy u v with h'|h'|h'
  · have hh := step v u d b hv hu h'.le (by linarith [(abs_le.mp h).1]) (hd h')
    linarith only [hh]
  · rw [h',sub_self,mul_zero]
    exact neg_nonpos.mpr (by positivity)
  exact step u v b d hu hv h'.le (abs_le.mp h).2 (hb h')

private theorem nearLocal {R : ℝ} {h : Profile N} (hr : 0 < r) (hR : r+1 ≤ R)
    (hh : Domain m h) (hg : Domain m (fun x : Space N => shell (R⁻¹ • x)^2))
    (hf : ∀ᵐ x ∂volume, r ≤ ‖x‖ → h x ≤ 0)
    (hi : Integrable (fun x => shell (R⁻¹ • x)*|h x|) volume)
    {z : Space N} (hz : ‖z‖ < 1) :
    -(8*‖z‖*(∫ x,shell (R⁻¹ • x)*|h x|)) ≤
      ∫ x,(h (x+z)-h x)*(shell (R⁻¹ • (x+z))^2-shell (R⁻¹ • x)^2) := by
  let χ := fun x : Space N => shell (R⁻¹ • x)
  let F := fun x => χ x * |h x|
  have hRp : 0 < R := by linarith
  have hj (g : Profile N) (hd : Domain m g) :
      MemLp (fun x => g (x+z)-g x) 2 volume :=
    (hd.l2.comp_measurePreserving (measurePreserving_add_right volume z)).sub hd.l2
  have hi' : Integrable (fun x => F (x+z)) volume := hi.comp_add_right z
  have he : -(8*‖z‖*(∫ x,F x)) = ∫ x, -(2*(2*‖z‖)*(F (x+z)+F x)) := by
    rw [integral_neg,integral_const_mul,integral_add hi' hi,integral_add_right_eq_self]
    ring
  rw [he]
  apply integral_mono_ae (((hi'.add hi).const_mul _).neg)
    ((hj h hh).integrable_mul (hj _ hg))
  filter_upwards [hf,(measurePreserving_add_right volume z).quasiMeasurePreserving.ae hf] with x hx hy
  change r ≤ ‖x+z‖ → h (x+z) ≤ 0 at hy
  apply nearStep (shellBound _).1 (shellBound _).1 (by positivity)
  · have he' := (shellLip N).dist_le_mul (R⁻¹ • (x+z)) (R⁻¹ • x)
    rw [Real.dist_eq, NNReal.coe_ofNat, dist_eq_norm, ← smul_sub,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hRp).le] at he'
    exact he'.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))) two_pos.le)
  · intro ht
    have hpos := goodRegion hRp (x+z) ((shellBound _).1.trans_lt ht)
    exact hx (by linarith [hpos.1,norm_add_le x z])
  intro ht
  have hpos := goodRegion hRp x ((shellBound _).1.trans_lt ht)
  have he' : ‖x‖ ≤ ‖x+z‖+‖z‖ := by simpa using norm_sub_le (x+z) z
  exact hy (by linarith [hpos.1])

private theorem goodNear {R : ℝ} {h : Profile N} (hn : 2 ≤ N) (hr : 0<r) (hR : r+1 ≤ R)
    (hh : Domain m h) (hg : Domain m (fun x : Space N => shell (R⁻¹ • x)^2))
    (hf : ∀ᵐ x ∂volume, r ≤ ‖x‖ → h x ≤ 0)
    (hi : Integrable (fun x => shell (R⁻¹ • x)*|h x|) volume) :
    -(8*(∫ z, criticalNearKernel N 1 z)*(∫ x,shell (R⁻¹ • x)*|h x|)) ≤
      ∫ z,nearPair h (fun x => shell (R⁻¹ • x)^2) z := by
  let _ : NeZero N := ⟨by omega⟩
  let A := ∫ x,shell (R⁻¹ • x)*|h x|
  have hin : Integrable (criticalNearKernel N 1) volume :=
    criticalNearKernel_integrable (by omega) one_pos (by exact_mod_cast (by omega : 1 < N))
  rw [mul_assoc,← integral_mul_const, ← integral_const_mul,← integral_neg]
  apply integral_mono_ae (((hin.mul_const A).const_mul _).neg) (nearPair_int hh hg)
  filter_upwards [volume.ae_ne (0 : Space N)] with z hz
  rw [Pi.neg_apply]
  by_cases h1 : z ∈ Metric.ball (0 : Space N) 1
  · have h2 : ‖z‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using h1
    unfold nearPair criticalNearKernel
    rw [indicator_of_mem h1,indicator_of_mem h1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (nearLocal hr hR hh hg hf hi h2)
      (Real.rpow_nonneg (norm_nonneg _) _))
    rw [show 1-(N:ℝ) = 0-N+1 by ring, Real.rpow_add_one (norm_pos_iff.mpr hz).ne']
    exact le_of_eq (by unfold A; ring)
  simp only [nearPair,criticalNearKernel,indicator_of_notMem h1, zero_mul,mul_zero,neg_zero,le_refl]

private theorem dotGood {R : ℝ} {h : Profile N}
    (hi : Integrable (fun x => shell (R⁻¹ • x)*|h x|) volume) :
    |dot h (fun x => shell (R⁻¹ • x)^2)| ≤ ∫ x,shell (R⁻¹ • x)*|h x| := by
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (shell (R⁻¹ • x))), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by rw [sq]; exact mul_le_of_le_one_right (shellBound _).1 (shellBound _).2) (abs_nonneg _)

theorem goodMixed {h : ℕ → Profile N} {R : ℕ → ℝ}
    (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) (hq : (N:ℝ)<q)
    (hh : ∀ i, Domain m (h i)) (hu' : ∀ i, massL2 (h i) = 1) (hr : 0<r) (ha : 0<a)
    (hb : ∀ᶠ i in atTop, (∀ᵐ x ∂volume, r ≤ ‖x‖ → h i x ≤ 0) ∧
      (∫ x in Metric.ball (0 : Space N) r, h i x) ≤ -a)
    (tr : Tendsto R atTop atTop)
    (tm : Tendsto (fun i => massL2 (fun x => shell ((R i)⁻¹ • x)*h i x) /
      (R i)^((N:ℝ)-2*q)) atTop (𝓝 0))
    (te : Tendsto (fun i => mixed (h i) (fun x=>shell ((R i)⁻¹ • x)^2)) atTop (𝓝 0))
    : False := by
  obtain ⟨b,bp,bf⟩ := goodFar hn hm hu hh hu' hr ha hb tr
  have hs := goodSmall hn hq hh tr tm
  have sp := inv_pos.mpr (sphereCoefficient_pos (show 1 ≤ N by omega))
  have hp := hs.const_mul |firstCoefficient N|
  have hy := (hs.const_mul (8 * ∫ z, criticalNearKernel N 1 z)).neg
  have ht := hp.add ((((hy.const_mul (1/2)).const_sub (-b))).const_mul (sphereCoefficient N)⁻¹)
  have hf := le_of_tendsto_of_tendsto te ht
  simp only [mul_zero, neg_zero, sub_zero, zero_add] at hf
  apply (mul_neg_of_pos_of_neg sp (neg_lt_zero.mpr bp)).not_ge
  apply hf
  filter_upwards [hb,bf,tr.eventually (eventually_ge_atTop (r+1))] with i hi fi ri
  have rp : 0 < R i := by linarith
  have ig := goodInt hn hm hu rp (hh i)
  have dg := shellSqDom hn hm hu rp
  rw [kernel hn hm hu (hh i) dg]
  apply add_le_add
  · exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (dotGood ig) (abs_nonneg _)))
  · exact mul_le_mul_of_nonneg_left (sub_le_sub fi
      (mul_le_mul_of_nonneg_left (goodNear hn hr ri (hh i) dg hi.1 ig) (by norm_num))) sp.le

end TF55
end UnitConjecturesTfcTf055GoodMixed

-- Conjectures.Tfc.Tf055.GoodShell
section UnitConjecturesTfcTf055GoodShell
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h v : Profile N}
open Dot042 (Domain dot mixed perturb testPair)

theorem goodShell {h : ℕ → Profile N} {R : ℕ → ℝ}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) (hf : Champion p t f)
    (hh : ∀ i, Mode p t f (h i)) (ho : ∀ i, S.One (h i))
    (hs : TF45.Strong h v) (hv : Mode p t f v) (hv' : S.One v) (tr : Tendsto R atTop atTop)
    (tm : Tendsto (fun i => massL2 (fun x => shell ((R i)⁻¹ • x)*h i x) /
      (R i)^((N:ℝ)-2*((N:ℝ)/(2/p-1)))) atTop (𝓝 0)) : False := by
  obtain ⟨r,a,hr,ha,hb⟩ := goodSeq hn hp hu ht hf hh ho hs hv hv'
  obtain ⟨hm,hm'⟩ := indices hp hu
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hq : (N:ℝ) < (N:ℝ)/(2/p-1) := by
    apply (lt_div_iff₀ (sub_pos.mpr hm)).mpr
    nlinarith
  exact goodMixed hn hm hm' hq (fun i=>(hh i).dom) (fun i=>(hh i).unit) hr ha hb tr tm
    (goodLimit hn hp hu ht hf hh tr tm)

end TF55
end
end UnitConjecturesTfcTf055GoodShell
