import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf055.PackKernel
import Conjectures.Tfc.Tf055.PackUpgrade
import Conjectures.Tfc.Tf055.PackShellKernel

-- Conjectures.Tfc.Tf055.CompactCost
section UnitConjecturesTfcTf055CompactCost
open MeasureTheory Set Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f : ℕ → Profile N} {g : Profile N}

-- The logarithmic moment comparison also enters TF052.
theorem champEntropy {f : Profile N} (hp : 1 < p) (ch : Champion p t f) :
    0 ≤ entropy f := by
  change 0 ≤ ∫ x, ent (f x) ∂lebesgue N
  by_cases hi : Integrable (fun x => ent (f x)) (lebesgue N)
  · have hp' := zero_lt_one.trans hp
    have hm : 0 < 2/p := by positivity
    have hu : 0 < 2-2/p := sub_pos.mpr ((div_lt_iff₀ hp').mpr (by linarith))
    have im : Integrable (fun x => |f x|^(2/p)) (lebesgue N) := by
      by_contra h
      exact one_ne_zero (ch.mass.symm.trans (integral_undef h))
    have i2 : Integrable (fun x => |f x|^2) (lebesgue N) := by
      by_contra h
      exact one_ne_zero (ch.unit.symm.trans (integral_undef h))
    have h := integral_mono_ae (i2.sub im) (hi.const_mul (2-2/p)) (by
      filter_upwards [ch.nn] with x hx
      change |f x|^2 - |f x|^(2/p) ≤ (2-2/p)*ent (f x)
      rw [abs_of_nonneg hx]
      rcases hx.eq_or_lt with hz|hz
      · simp [← hz,ent,Real.zero_rpow hm.ne']
      have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz (2/p-2))
      rw [Real.log_rpow hz] at hlog
      have he : f x ^ (2/p-2) * f x ^ 2 = f x ^ (2/p) := by
        rw [← Real.rpow_two,← Real.rpow_add hz,sub_add_cancel]
      have hmul := mul_le_mul_of_nonneg_right hlog (sq_nonneg (f x))
      rw [sub_mul (f x ^ (2/p-2)) 1,he] at hmul
      unfold ent
      linarith only [hmul])
    simp only [Pi.sub_apply,integral_sub i2 im,integral_const_mul] at h
    change massL2 f - localLq (2/p) f ≤ _ at h
    rw [ch.unit,ch.mass,sub_self] at h
    exact nonneg_of_mul_nonneg_right h hu
  · rw [integral_undef hi]


theorem championBox (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : ∀ i, Champion p t (f i)) (i : ℕ) :
    criticalForm (f i) ∈ Icc (J t (f 0)) (firstCoefficient N + tailBound N p 1/sphereCoefficient N) := by
  have hn1 : 1 ≤ N := by omega
  have hs := sphereCoefficient_pos hn1
  constructor
  · exact ((hf i).le hp (hf 0)).trans (sub_le_self _ (mul_nonneg ht.le (champEntropy hp (hf i))))
  have hfar := (le_abs_self _).trans (farBound_upper hn hp hu (hf i).lm (hf i).mass
    (alphaZeroWindow_pos hn1 hp).le)
  rw [criticalForm,(hf i).unit,mul_one]
  exact add_le_add (sub_le_self _ (div_nonneg (nearTranslationIntegral_nonneg _ _)
    (mul_pos two_pos hs).le)) (div_le_div_of_nonneg_right hfar hs.le)

theorem championPass (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : ∀ i, Champion p t (f i)) (hg : Partial p f g)
    {L : ℝ} (hl : Tendsto (fun i=>criticalForm (f i)) atTop (𝓝 L)) (he : L ≤ criticalForm g) :
    Champion p t g := by
  let w := fun i=>t*entropy (f i)
  have hval (i) : J t (f i) = J t (f 0) := le_antisymm ((hf 0).le hp (hf i)) ((hf i).le hp (hf 0))
  have eq (i) : w i = criticalForm (f i) - J t (f 0) := by
    rw [← hval i,J]; unfold w; ring
  have hb : ∀ᶠ i in atTop, w i ≤
      firstCoefficient N + tailBound N p 1/sphereCoefficient N - J t (f 0) := by
    refine Eventually.of_forall fun i => ?_
    rw [eq]
    exact sub_le_sub (championBox hn hp hu ht hf i).2 le_rfl
  have hp0 := zero_lt_one.trans hp
  have hm : 0 < 2/p := by positivity
  have hcost (δ C : ℝ) (_ : ∀ z, 0 ≤ z → 0 ≤ cost (2/p) δ C z) (i : ℕ) :
      Integrable (fun x=>t*cost (2/p) δ C (f i x)) (lebesgue N) ∧
      (∫ x,t*cost (2/p) δ C (f i x) ∂lebesgue N) ≤ w i+t*(δ+C) := by
    have hi := (hf i).proper ht.ne'
    have hc := corr_int hm (hf i).lm (hf i).l2 δ C
    refine ⟨(hi.add hc).const_mul _,?_⟩
    rw [integral_const_mul]
    unfold cost
    rw [integral_add hi hc,corr_formula hm (hf i).lm (hf i).l2,(hf i).mass,(hf i).unit,
      mul_one,mul_one,mul_add]
    exact le_rfl
  obtain ⟨hp',hlo⟩ := entropy_lsc (s:=fun _=>t) hp ht tendsto_const_nhds
    (fun _=>ht.le) (fun i=>(hf i).nn) hg.toBase hg.point hb hcost
  have hupper : t*entropy g ≤ L-J t (f 0) := by
    by_contra! hbad
    obtain ⟨r,hr,hr'⟩ := exists_between hbad
    obtain ⟨i,h₁,h₂⟩ := (((hl.sub_const _).eventually_lt_const hr).and (hlo r hr')).exists
    exact h₂.not_ge (by rw [eq]; exact h₁.le)
  refine hg.recover hn hp ht.le hp' ?_
  intro u hu' ht'
  exact ((hf 0).win u hu' ht').trans (show J t (f 0) ≤ J t g by
    change J t (f 0) ≤ criticalForm g-t*entropy g
    linarith only [hupper,he])
end TF55
end UnitConjecturesTfcTf055CompactCost

-- Conjectures.Tfc.Tf055.SubEq
section UnitConjecturesTfcTf055SubEq
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal

namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}

open Dot042 (Domain dot)
def wt (q : ℝ) (x : Space N) : ℝ := (1+‖x‖)^(-q)

theorem wt_pos (q : ℝ) (x : Space N) : 0 < wt q x := by unfold wt; positivity

theorem wt_le {q : ℝ} (hq : 0 ≤ q) (x : Space N) : wt q x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr hq)

def SubEq (m q a b ε : ℝ) (h : Profile N) : Prop :=
  ∀ g : Profile N, Domain m g → (∀ᵐ x ∂volume, 0 ≤ g x ∧ g x ≤ wt q x ∧
    (0 < g x → 0 ≤ h x)) →
    (∫ z, nearPair h g z) + a * (∫ x, wt N x / wt q x * h x * g x) ≤
      b * dot h g + ε * (∫ x, wt N x * g x)

theorem wtInt (hq : (N:ℝ) < q) : Integrable (wt q (N:=N)) volume := by
  apply integrable_one_add_norm
  simpa [Space] using hq

end TF55
end
end UnitConjecturesTfcTf055SubEq

-- Conjectures.Tfc.Tf055.CoreMass
section UnitConjecturesTfcTf055CoreMass
open MeasureTheory Filter TfcTf000 AlphaZero CriticalProfile Tf051Proof Set
namespace TF55

variable {N : ℕ} {p t₀ : ℝ}

private theorem smallPower {x m : ℝ} (hm : m < 2) (hx : 0 ≤ x)
    (he : x ≤ (1/2:ℝ)^((2-m)⁻¹)) : |x|^2 ≤ (1/2:ℝ)*|x|^m := by
  rw [abs_of_nonneg hx]
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hm' := sub_pos.mpr hm
  have hl := Real.rpow_le_rpow hx he hm'.le
  rw [Real.rpow_inv_rpow (by norm_num) hm'.ne'] at hl
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hx m))
  rw [← Real.rpow_add h,sub_add_cancel,Real.rpow_two]

theorem coreMass (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t₀) (M : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ (t : ℝ) (f : Profile N), Family p t₀ M t f →
      b ≤ ∫ x in Metric.ball (0 : Space N) 1, f x := by
  obtain ⟨B,hB,hb⟩ := peak hn hp hu ht M
  have hb0 := zero_lt_one.trans_le hB
  let δ := (1/2:ℝ)^((2-2/p)⁻¹)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨min (unitVolume N * δ) ((1/2)/B),lt_min (mul_pos (unitVolume_pos N) hd)
    (by positivity),?_⟩
  intro t f hf
  obtain ⟨U,hU⟩ := Family.radial hn hf
  have hmax := hb t hf.low hf.high f hf.champ hf.cost
  let S := Metric.ball (0 : Space N) 1
  have hnn : ∀ᵐ x ∂volume, 0 ≤ f x := hf.champ.nn
  have hi : IntegrableOn f S volume := by
    have hc : Integrable (fun _ : Space N => B) (volume.restrict S) :=
      integrableOn_const measure_ball_lt_top.ne
    apply hc.mono' hf.champ.l2.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_of_ae hmax,ae_restrict_of_ae hnn] with x hx hx'
    rwa [Real.norm_eq_abs,abs_of_nonneg hx']
  by_cases he : δ ≤ U 1
  · apply le_trans (min_le_left _ _)
    change volume.real S * δ ≤ ∫ x in S, f x
    rw [← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hi
    filter_upwards [ae_restrict_of_ae hU.rep,ae_restrict_mem measurableSet_ball] with x hx hx'
    rw [Metric.mem_ball,dist_zero_right] at hx'
    exact he.trans ((hU.anti hx.1 (mem_Ioi.mpr zero_lt_one) hx'.le).trans_eq hx.2.symm)
  apply le_trans (min_le_right _ _)
  have hfi := hi.integrable_indicator measurableSet_ball
  have hmi : Integrable (absPow (2/p) f) volume :=
    finite_power_integrable (zero_lt_one.trans (indices hp hu).1) hf.champ.lm
  have hle : (∫ x, |f x|^2) ≤ ∫ x, B*S.indicator f x+(1/2:ℝ)*absPow (2/p) f x := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
      ((hfi.const_mul B).add (hmi.const_mul (1/2:ℝ)))
    filter_upwards [hU.rep,hmax,hnn] with x hx hxb hxn
    change |f x|^2 ≤ B*S.indicator f x+(1/2:ℝ)*|f x|^(2/p)
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs,abs_of_nonneg hxn,sq]
      exact (mul_le_mul_of_nonneg_right hxb hxn).trans (le_add_of_nonneg_right (by positivity))
    rw [indicator_of_notMem hs,mul_zero,zero_add]
    apply smallPower (indices hp hu).2 hxn
    have hr : 1 ≤ ‖x‖ := le_of_not_gt (by simpa only [S,Metric.mem_ball,dist_zero_right] using hs)
    exact hx.2.trans_le ((hU.anti (mem_Ioi.mpr zero_lt_one) hx.1 hr).trans (not_le.mp he).le)
  rw [integral_add (hfi.const_mul B) (hmi.const_mul (1/2:ℝ)),integral_const_mul,
    integral_const_mul,integral_indicator measurableSet_ball] at hle
  change massL2 f ≤ B*(∫ x in S,f x)+(1/2:ℝ)*localLq (2/p) f at hle
  rw [hf.champ.unit,hf.champ.mass] at hle
  apply (div_le_iff₀' hb0).mpr
  linarith only [hle]

end TF55
end UnitConjecturesTfcTf055CoreMass

-- Conjectures.Tfc.Tf055.SharpUpper
section UnitConjecturesTfcTf055SharpUpper
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}

theorem sharpUpper (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t₀) (M : ℝ) :
    Decay N p t₀ M ((N:ℝ)/(2/p-1)) := by
  have hN : 1 ≤ N := by omega
  have nh : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hm,hm'⟩ := indices hp hu
  have hs := sub_pos.mpr hm
  apply iterate_power nh hs (by linarith) (baseDecay hn hp hu ht M)
  · exact fun _ h => decay_down h
  intro q hq hne hd
  obtain ⟨B,hb,hf⟩ := hd
  have bp := zero_lt_one.trans_le hb
  obtain ⟨c,_,hc,_,hC⟩ := shellCompare hn hp hu ht hq bp M
  obtain ⟨_,D,_,hd',hd⟩ := shellKernel hn hm hm' hq
  obtain ⟨A,ha,hA⟩ := coreBound hN hq hne
  refine upgrade hn hs (lt_min hq nh) hb
    (by positivity : 0 < D*(A*B+B)/c)
    (fun t f h => (hf t f h).mono fun _ hx => hx.1) ?_
  filter_upwards [hC,eventually_ge_atTop (1:ℝ)] with r hr hr'
  intro t f U h hU
  have b := hf t f h
  have rp := zero_lt_one.trans_le hr'
  have u := (hd _ _ (domainScale h.domain rp) (h.scaleNN rp)
    (by positivity : 0 ≤ B*r^(-q)) (b.scale hr')).2
  have est := hA B f r bp.le h.champ.l2.aestronglyMeasurable h.champ.nn b hr'
  have eq := (hr t f U h b hU).1.trans u
  have le := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr'
    (neg_le_neg (min_le_left q (N:ℝ)))) bp.le
  have he := eq.trans (mul_le_mul_of_nonneg_left (add_le_add est le) hd'.le)
  apply le_of_mul_le_mul_left _ hc
  exact he.trans_eq (by field_simp)

end TF55
end
end UnitConjecturesTfcTf055SharpUpper

-- Conjectures.Tfc.Tf055.SharpLower
section UnitConjecturesTfcTf055SharpLower
open Tf051Proof MeasureTheory TfcTf000 Filter Set Topology
namespace TF55
variable {N : ℕ} {p t₀ : ℝ}

private lemma shellErrorSmall {n q d D : ℝ} (hq : n < q) (hd : 0 < d) :
    ∀ᶠ r : ℝ in atTop, D * r^(-q) ≤ d/2 * r^(-n) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).const_mul D
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually_lt_const (half_pos hd)] with r hr h1
  have hh := mul_le_mul_of_nonneg_right h1.le (Real.rpow_nonneg hr.le (-n))
  rw [mul_assoc,←Real.rpow_add hr,show -(q-n)+ -n= -q by ring] at hh
  exact hh

private theorem lowerFromRadial {M a s : ℝ} (hn : 2 ≤ N) (hs : 0 < s) (ha : 0 < a)
    (h : ∀ᶠ r : ℝ in atTop, ∀ t (f : Profile N) (U : ℝ → ℝ),
      Family p t₀ M t f → RadialInfo f U → a*r^(-(N:ℝ)) ≤ U (2*r)^s) :
    ∃ b : ℝ, 0 < b ∧ ∀ t (f : Profile N), Family p t₀ M t f →
      ∀ᵐ x ∂volume, b*(1+‖x‖)^(-((N:ℝ)/s)) ≤ f x := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and h)
  have h1 := (hR R le_rfl).1
  have hr := zero_lt_one.trans_le h1
  refine ⟨a^s⁻¹ * R^(-((N:ℝ)/s)),by positivity,?_⟩
  intro t f hf
  obtain ⟨U,hU⟩ := hf.radial hn
  have rep : ∀ᵐ x ∂volume, 0 < ‖x‖ ∧ f x = U ‖x‖ := hU.rep
  filter_upwards [rep] with x hx
  let r := R*(1+‖x‖)
  have hRr : R ≤ r := le_mul_of_one_le_right hr.le (by simp)
  have hx' : ‖x‖ ≤ 2*r := by
    have he : 1+‖x‖ ≤ r := le_mul_of_one_le_left (by positivity) h1
    linarith
  have hr' := hr.trans_le hRr
  have E := (hR r hRr).2 t f U hf hU
  have hl := Real.rpow_le_rpow (by positivity) E (inv_pos.mpr hs).le
  rw [Real.rpow_rpow_inv (hU.nn _ (by positivity)) hs.ne',
    Real.mul_rpow ha.le (Real.rpow_nonneg hr'.le _),← Real.rpow_mul hr'.le,
    show -(N:ℝ)*s⁻¹ = -((N:ℝ)/s) by ring] at hl
  rw [hx.2,mul_assoc,←Real.mul_rpow hr.le (by positivity)]
  exact hl.trans (hU.anti hx.1 (mem_Ioi.mpr (by positivity : 0 < 2*r)) hx')

theorem sharpLower (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t₀) (M : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ t (f : Profile N), Family p t₀ M t f →
      ∀ᵐ x ∂volume, b*(1+‖x‖)^(-((N:ℝ)/(2/p-1))) ≤ f x := by
  obtain ⟨hm,hm'⟩ := indices hp hu
  have hs := sub_pos.mpr hm
  let q := (N:ℝ)/(2/p-1)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : (N:ℝ) < q := (lt_div_iff₀ hs).mpr
    (mul_lt_of_lt_one_right hN (by linarith))
  have q0 := hN.trans hq
  obtain ⟨B,hB,hb⟩ := sharpUpper hn hp hu ht M
  have bp := zero_lt_one.trans_le hB
  obtain ⟨d,hd,hcore⟩ := coreMass hn hp hu ht M
  obtain ⟨_,C,_,hc,hcomp⟩ := shellCompare hn hp hu ht q0 bp M
  obtain ⟨c,D,hc',_,hk⟩ := shellKernel hn hm hm' q0
  apply lowerFromRadial hn hs (by positivity : 0 < c*d/2/C)
  filter_upwards [hcomp,eventually_ge_atTop (1:ℝ),
    shellErrorSmall (D:=D*B) hq (mul_pos hc' hd)] with r hcmp hr he
  intro t f U hf hU
  have b := hb t f hf
  have rp := zero_lt_one.trans_le hr
  have hi : IntegrableOn f (Metric.ball 0 r) volume := by
    have hsmeas : AEStronglyMeasurable f volume := hf.champ.l2.aestronglyMeasurable
    apply (integrableOn_const (μ:=volume) (C:=B) measure_ball_lt_top.ne).mono'
      hsmeas.restrict
    filter_upwards [ae_restrict_of_ae b,ae_restrict_of_ae hf.champ.nn] with x hx hx'
    rw [Real.norm_eq_abs,abs_of_nonneg hx']
    exact hx.1
  have hm0 := (mul_le_mul_of_nonneg_left (hcore t f hf)
    (Real.rpow_nonneg rp.le (-(N:ℝ)))).trans (coreLower hr hi hf.champ.nn)
  have hm1 := mul_le_mul_of_nonneg_left hm0 hc'.le
  have hlo := (hk _ _ (domainScale hf.domain rp) (hf.scaleNN rp)
    (by positivity : 0 ≤ B*r^(-q)) (b.scale hr)).1
  have heq := hlo.trans (hcmp t f U hf b hU).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hc).mpr
  linarith only [hm1,he,heq]

end TF55
end UnitConjecturesTfcTf055SharpLower

-- Conjectures.Tfc.Tf055.TwoSided
section UnitConjecturesTfcTf055TwoSided
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
namespace TF55
variable {N : ℕ} {p t₀ : ℝ}

private lemma weightedBound {q A : ℝ} {f : Profile N} (hq : 0 < q) (ha : 0 < A)
    (hf : Bound A q f) : ∀ᵐ x ∂volume, f x ≤ A*2^q*wt q x := by
  filter_upwards [hf] with x hx
  let r := max 1 ‖x‖
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  have he : f x ≤ A*r^(-q) := by
    rcases le_total 1 ‖x‖ with h|h
    · simpa only [r,max_eq_right h] using hx.2 h
    simpa only [r,max_eq_left h,Real.one_rpow,mul_one] using hx.1
  have hk : 1+‖x‖ ≤ 2*r := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hl := Real.rpow_le_rpow_of_nonpos (by positivity) hk (neg_nonpos.mpr hq.le)
  rw [Real.mul_rpow two_pos.le hr.le] at hl
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl (mul_pos ha
    (Real.rpow_pos_of_pos two_pos q)).le))
  rw [←mul_assoc, mul_assoc A, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero,mul_one]

theorem twoSided (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t₀) (M : ℝ) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ t (f : Profile N), Family p t₀ M t f →
      ∀ᵐ x ∂volume, b*wt ((N:ℝ)/(2/p-1)) x ≤ f x ∧ f x ≤ B*wt ((N:ℝ)/(2/p-1)) x := by
  obtain ⟨b,hb,hlo⟩ := sharpLower hn hp hu ht M
  obtain ⟨A,hA,hhi⟩ := sharpUpper hn hp hu ht M
  have hq := div_pos (Nat.cast_pos.mpr (by omega : 0 < N) : (0:ℝ)<N)
    (sub_pos.mpr (indices hp hu).1)
  have ha := zero_lt_one.trans_le hA
  exact ⟨b,A*2^((N:ℝ)/(2/p-1)),hb,by positivity,
    fun t f hf => (hlo t f hf).and (weightedBound hq ha (hhi t f hf))⟩

theorem uniformCost (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t₀)
    {u : Profile N} (hc : Champion p t₀ u) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, t₀/2 ≤ t → t ≤ 2*t₀ →
      ∀ f : Profile N, Champion p t f → |J t f| ≤ M := by
  let H := firstCoefficient N + tailBound N p 1/sphereCoefficient N
  let L := J (2*t₀) u
  refine ⟨|H| + |L| + 1, by positivity, ?_⟩
  intro t hl hu' f hf
  have ht' := (half_pos ht).trans_le hl
  have hi : J t f ≤ H :=
    (sub_le_self _ (mul_nonneg ht'.le (champEntropy hp hf))).trans
      (championBox (f:=fun _ => f) hn hp hu ht' (fun _ => hf) 0).2
  have lo : L ≤ J t f := by
    have he := hf.win u (hc.toBase.raw hp) (fun _ => hc.proper ht.ne')
    rw [hc.toBase.objective_unit hc.mass] at he
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hu' (champEntropy hp hc)) _) he
  rw [abs_le]
  constructor <;> linarith [abs_nonneg H, abs_nonneg L, neg_abs_le L, le_abs_self H]

end TF55
end UnitConjecturesTfcTf055TwoSided
