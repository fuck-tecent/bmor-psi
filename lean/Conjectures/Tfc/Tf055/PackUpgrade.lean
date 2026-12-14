import Mathlib
import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf055.PackKernel
import Conjectures.Tfc.Tf055.PackShellKernel

-- Conjectures.Tfc.Tf055.ShellScalar
section UnitConjecturesTfcTf055ShellScalar
open Real Filter Topology Set
namespace TF55

-- The upper bound on x also controls log R by (log B - log x)/q.
-- This reduces the entire remainder to a single limit at x = 0.
private theorem smallLog {s q l B M : ℝ} (hs : s < 1) (hl : 0 < l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ →
      (2*M + log B/q - (M+1/q)*log x)*x^(1-s) < l/2 := by
  have ha := sub_pos.mpr hs
  have hp : Tendsto (fun x : ℝ => x^(1-s)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne'] using
      (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const
        (p:=1-s) (Or.inr ha.le)
  have ht := (hp.const_mul (2*M+log B/q)).sub
    ((tendsto_log_mul_rpow_nhdsGT_zero ha).const_mul (M+1/q))
  rw [mul_zero,mul_zero,sub_zero] at ht
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.eventually_lt_const (half_pos hl))
  refine ⟨δ,hδ,fun x hx hx' => ?_⟩
  rw [sub_mul,mul_assoc (M+1/q)]
  exact h ⟨hx,hx'⟩

theorem shellScalar {s q l B M : ℝ} (hs : 0 < s) (hs1 : s < 1) (hq : 0 < q)
    (hl : 0 < l) (hB : 0 < B) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ x J t L : ℝ, 0 ≤ x → x ≤ B*R^(-q) →
      |J| ≤ M → 0 ≤ t → t ≤ M → l ≤ L → L ≤ M →
      let W := (J-L-Real.log R)*x + L*x^s + t*(x*Real.log x)
      l/2*x^s ≤ W ∧ W ≤ C*x^s := by
  obtain ⟨δ,hδ,hd⟩ := smallLog (q:=q) (B:=B) (M:=M) hs1 hl
  have ht := (tendsto_rpow_neg_atTop hq).const_mul B
  rw [mul_zero] at ht
  refine ⟨M+l/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually_lt_const hδ,
    ht.eventually_lt_const zero_lt_one] with R hR hδ' h1
  intro x J t L hx hx' hJ ht0 htm hl' hL
  dsimp only
  rcases hx.eq_or_lt with rfl | hx0
  · simp [Real.zero_rpow hs.ne']
  have hR0 := zero_lt_one.trans_le hR
  have hlx := Real.log_nonpos hx0.le (hx'.trans h1.le)
  have hlR := Real.log_nonneg hR
  have hlog := Real.log_le_log hx0 hx'
  rw [Real.log_mul hB.ne' (Real.rpow_pos_of_pos hR0 _).ne', Real.log_rpow hR0] at hlog
  have hscale : log R ≤ (log B-log x)/q :=
    (le_div_iff₀ hq).mpr (by linarith only [hlog])
  have hupper : |J-L-log R+t*log x| ≤ 2*M + log B/q - (M+1/q)*log x := by
    have ht' := mul_le_mul_of_nonpos_right htm hlx
    have hneg := mul_nonpos_of_nonneg_of_nonpos ht0 hlx
    rw [sub_div,div_eq_inv_mul (log x)] at hscale
    rw [abs_le,one_div]
    constructor <;> linarith only [hscale,ht',hneg,hlR,hL,hl',hl,hM,(abs_le.mp hJ).1,(abs_le.mp hJ).2]
  have hf := (mul_le_mul_of_nonneg_right hupper (Real.rpow_nonneg hx0.le (1-s))).trans
    (hd x hx0 (hx'.trans_lt hδ')).le
  have he := mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hx0.le s)
  rw [mul_assoc,← Real.rpow_add hx0,sub_add_cancel,Real.rpow_one] at he
  have hpos := Real.rpow_nonneg hx0.le s
  have hlower := mul_le_mul_of_nonneg_right (neg_le_abs (J-L-log R+t*log x)) hx0.le
  have hupper' := mul_le_mul_of_nonneg_right (le_abs_self (J-L-log R+t*log x)) hx0.le
  constructor <;> linarith only [hlower,hupper',he,mul_le_mul_of_nonneg_right hl' hpos,
    mul_le_mul_of_nonneg_right hL hpos]

end TF55
end UnitConjecturesTfcTf055ShellScalar

-- Conjectures.Tfc.Tf055.Iteration
section UnitConjecturesTfcTf055Iteration
open Filter Topology
namespace TF55

theorem iterate_power {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (hu : s < 1)
    {P : ℝ → Prop} (hstart : P (d/2))
    (down : ∀ {x y : ℝ}, 0 < y → y ≤ x → P x → P y)
    (step : ∀ q : ℝ, 0 < q → q ≠ d → P q → P (min q d / s)) :
    P (d/s) := by
  have h (n : ℕ) : P (d/2 * s⁻¹ ^ n) ∨ P (d/s) := by
    induction n with
    | zero => left; simpa using hstart
    | succ n ih =>
      rcases ih with h|h
      · let x := d/2 * s⁻¹ ^ n
        have hx : 0 < x := by unfold x; positivity
        rcases lt_trichotomy x d with l|e|g
        · left
          have he := step x hx l.ne h
          rw [min_eq_left l.le,div_eq_mul_inv] at he
          rwa [pow_succ,← mul_assoc]
        · right
          let y := (1+s)*d/2
          have hy : 0 < y := by unfold y; positivity
          have yl : y < d := by unfold y; nlinarith
          have yg : d < y/s := (lt_div_iff₀ hs).mpr (by unfold y; nlinarith)
          have he := step y hy yl.ne (down hy (yl.le.trans_eq e.symm) h)
          rw [min_eq_left yl.le] at he
          simpa [min_eq_right yg.le] using step _ (hd.trans yg) yg.ne' he
        · right
          simpa [min_eq_right g.le] using step x hx g.ne' h
      · exact Or.inr h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (d/s/(d/2)) (one_lt_inv₀ hs |>.mpr hu)
  rcases h n with hh|hh
  · exact down (by positivity) ((div_lt_iff₀' (half_pos hd)).mp hn).le hh
  exact hh

end TF55
end UnitConjecturesTfcTf055Iteration

-- Conjectures.Tfc.Tf055.Peak
section UnitConjecturesTfcTf055Peak
-- Uniform version of the clipping argument in Tf051.Variational.
open MeasureTheory Filter Topology Set TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Tf051Proof
namespace TF55

variable {N : ℕ} {p t₀ t : ℝ} {f : Profile N}

private theorem budgetPeak (hn : 1 ≤ N) (hf : Champion p t f) :
    farBudget f ≤ massL2 (criticalFarKernel N 0)^((1:ℝ)/2) * ((2:ℝ)^N)^((1:ℝ)/2) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hk := criticalFarKernel_memLp (a := (N : ℝ)/4) (t := 2)
    hn (by positivity) (by linarith) (by norm_num) (by linarith)
  have h₀ := criticalTailKernel_memLp (R := 1) (alpha := 0) hk (by positivity)
  rw [criticalTailKernel_one, ENNReal.ofReal_ofNat] at h₀
  have h := crossCorrelation_abs_le h₀ (memLp_dilate hf.l2 two_pos) (0 : Space N)
  rw [massL2_dilate f two_pos,hf.unit,mul_one] at h
  apply le_trans (le_abs_self _)
  simpa only [crossCorrelation,sub_zero,farBudget] using h

private theorem costPeak (hn : 1 ≤ N) (hp : 1 < p) (ht : 0 < t₀)
    (M : ℝ) : ∃ C : ℝ, ∀ t : ℝ, t₀/2 ≤ t → t ≤ 2*t₀ →
      ∀ f : Profile N, Champion p t f → |J t f| ≤ M → capCost p t f ≤ C := by
  let L := 1/(N:ℝ) + liftA N p (2*t₀)
  refine ⟨2*sphereCoefficient N*(firstCoefficient N+(M+L)) +
    4*(massL2 (criticalFarKernel N 0)^((1:ℝ)/2)*((2:ℝ)^N)^((1:ℝ)/2)),?_⟩
  intro t ht₁ ht₂ f hf hm
  have hp₀ := zero_lt_one.trans hp
  have hden : 0 < 2-2/p := sub_pos.mpr ((div_lt_iff₀ hp₀).mpr (by linarith))
  have ht' := (half_pos ht).trans_le ht₁
  have ha : 0 ≤ liftA N p t := by unfold liftA; positivity
  have ha' : liftA N p t ≤ liftA N p (2*t₀) :=
    div_le_div_of_nonneg_right (add_le_add_left ht₂ _) hden.le
  have hb : |liftB N p t| ≤ L := by
    unfold liftB L
    rw [abs_le]
    constructor <;> linarith only [ha,ha',show 0 ≤ 1/(N:ℝ) by positivity]
  unfold capCost
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add hm hb)) (mul_nonneg two_pos.le (sphereCoefficient_pos hn).le))
    (mul_le_mul_of_nonneg_left (budgetPeak hn hf) (by norm_num))

private theorem radialPeak (hn : 1 ≤ N) (hp : 1 < p) (hf : Champion p t f) :
    ∃ U : ℝ → ℝ, RadialInfo f U ∧ ∀ R : ℝ, 0 < R → U R ≤ radialEnvelope N 2 R := by
  obtain ⟨U,hU,hnn,he⟩ := centered_to_radial hn hf.center hf.nn
  have hc : DensityClass N (2/p) f := ⟨hf.nn,hf.lm,hf.l2,hf.mass,hf.unit⟩
  refine ⟨U,⟨hU,hnn,?_⟩,fun R hR =>
    (hc.radial_envelopes hn (div_pos two_pos (zero_lt_one.trans hp)) hU hnn he R hR).2⟩
  let _ : NeZero N := ⟨by omega⟩
  filter_upwards [he,volume.ae_ne (0 : Space N)] with x hx hx'
  exact ⟨norm_pos_iff.mpr hx',by
    simpa only [OriginalRearrangement.radialRepresentative,ite_eq_right hx'] using hx⟩

theorem peak (hn : 2 ≤ N) (hp : 1 < p) (_hu : p < 2) (ht : 0 < t₀) (M : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, t₀/2 ≤ t → t ≤ 2*t₀ →
    ∀ f : Profile N, Champion p t f → |J t f| ≤ M → ∀ᵐ x ∂volume, f x ≤ B := by
  have hN : 1 ≤ N := by omega
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨C,hC⟩ := costPeak hN hp ht M
  let m := fun j : ℕ => (j:ℝ)+1
  have hm (j : ℕ) : 1 ≤ m j := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlim : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop)
  by_contra h
  have bad (j : ℕ) : ∃ (t : ℝ) (f : Profile N), t₀/2 ≤ t ∧ t ≤ 2*t₀ ∧
      Champion p t f ∧ |J t f| ≤ M ∧ 0 < loss (m j) f := by
    by_contra hn'
    refine h ⟨m j,hm j,?_⟩
    intro t ht₁ ht₂ f hf hJ
    apply zero_loss hf.l2 (hm j)
    exact le_antisymm (le_of_not_gt fun hpos => hn' ⟨t,f,ht₁,ht₂,hf,hJ,hpos⟩)
      (loss_nn hf.l2 (hm j))
  choose a g ha hb hg hJ hL using bad
  choose U hr hu using fun i => radialPeak hN hp (hg i)
  apply criticalNearKernel_zero_not_integrable hN
  refine dominated_lower_limit (F := fun j => nearRatio (m j) (g j)) (C := C)
    ((measurable_norm.pow_const _).indicator measurableSet_ball) (nearK_nn N)
    (fun j => ratio_int (hg j).toBase (hm j)) (fun j => ratio_nn (hg j).toBase (hm j)) ?_ ?_
  · filter_upwards [volume.ae_ne (0 : Space N)] with z hz
    have hz' := norm_pos_iff.mpr hz
    filter_upwards [hlim.eventually (eventually_ge_atTop
      (4 * radialEnvelope N 2 (‖z‖/2)))] with j hj
    exact (hr j).ratio_ge (hg j).toBase (hm j) (hL j) hz'
      ((mul_le_mul_of_nonneg_left (hu j _ (half_pos hz')) (by norm_num)).trans hj)
  · filter_upwards [hlim.eventually (eventually_ge_atTop (radialEnvelope N 2 (1/2)))] with j hj
    have ht' := ((half_pos ht).trans_le (ha j)).le
    exact ((hr j).ratio_bound hN hp ht' (hg j).toBase (hg j).mass (hg j).proper
      (hg j).win (hm j) ((hu j _ (by norm_num : (0:ℝ)<1/2)).trans hj) (hL j)).trans
      (hC _ (ha j) (hb j) _ (hg j) (hJ j))

end TF55
end UnitConjecturesTfcTf055Peak

-- Conjectures.Tfc.Tf055.Decay
section UnitConjecturesTfcTf055Decay
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}

structure Family (p t₀ M t : ℝ) (f : Profile N) : Prop where
  low : t₀/2 ≤ t
  high : t ≤ 2*t₀
  champ : Champion p t f
  cost : |J t f| ≤ M

def Bound (B q : ℝ) (f : Profile N) : Prop :=
  ∀ᵐ x ∂volume, f x ≤ B ∧ (1 ≤ ‖x‖ → f x ≤ B * ‖x‖ ^ (-q))

def Decay (N : ℕ) (p t₀ M q : ℝ) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ (t : ℝ) (f : Profile N), Family p t₀ M t f → Bound B q f

theorem decay_down {q' : ℝ} (le : q' ≤ q) (d : Decay N p t₀ M q) : Decay N p t₀ M q' := by
  obtain ⟨b,hb,h⟩ := d
  refine ⟨b,hb,fun t f hf => ?_⟩
  filter_upwards [h t f hf] with x hx
  exact ⟨hx.1,fun hr => (hx.2 hr).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr (neg_le_neg le)) (zero_le_one.trans hb))⟩

theorem baseDecay (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t₀) (M : ℝ) :
    Decay N p t₀ M ((N:ℝ)/2) := by
  obtain ⟨b,hb,h⟩ := peak hn hp hu ht M
  let c := (unitVolume N) ^ (-(1:ℝ)/2)
  refine ⟨max b c,hb.trans (le_max_left _ _),?_⟩
  intro t f hf
  have hN : 1 ≤ N := by omega
  obtain ⟨U,hU,hnn,he⟩ := centered_to_radial hN hf.champ.center hf.champ.nn
  have hc : DensityClass N (2/p) f :=
    ⟨hf.champ.nn,hf.champ.lm,hf.champ.l2,hf.champ.mass,hf.champ.unit⟩
  filter_upwards [he,h t hf.low hf.high f hf.champ hf.cost] with x hx hb'
  refine ⟨hb'.trans (le_max_left _ _), fun h1 => ?_⟩
  have hr := zero_lt_one.trans_le h1
  have hz := norm_pos_iff.mp hr
  have hv := (hc.radial_envelopes hN (div_pos two_pos (zero_lt_one.trans hp)) hU hnn he ‖x‖ hr).2
  rw [hx, OriginalRearrangement.radialRepresentative, ite_eq_right hz]
  apply hv.trans
  have hvol := unitVolume_pos N
  rw [radialEnvelope,one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) hvol.le,
    ← Real.rpow_natCast_mul hr.le, mul_inv, mul_comm]
  apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_right (le_max_right b c)
    (Real.rpow_nonneg hr.le (-((N:ℝ)/2))))
  unfold c
  rw [show -(1:ℝ)/2=-(1/2:ℝ) by ring,Real.rpow_neg hvol.le,
    Real.rpow_neg hr.le,show (N:ℝ)*(1/2)=N/2 by ring]

end TF55
end
end UnitConjecturesTfcTf055Decay

-- Conjectures.Tfc.Tf055.ScaleBound
section UnitConjecturesTfcTf055ScaleBound
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}


theorem Bound.scale {r : ℝ} (hb : Bound B q f) (hr : 1 ≤ r) :
    ∀ᵐ x ∂volume, 1 ≤ ‖x‖ → f (r • x) ≤ B*r^(-q)*‖x‖^(-q) := by
  have hr₀ := zero_lt_one.trans_le hr
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) hr₀.ne').ae hb]
    with x hx hx'
  have he : ‖r • x‖ = r*‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hr₀.le]
  have hh := hx.2 (by rw [he]; exact one_le_mul_of_one_le_of_one_le hr hx')
  rwa [he,Real.mul_rpow hr₀.le (norm_nonneg x),← mul_assoc] at hh

theorem Family.radial (hn : 2 ≤ N) (hf : Family p t₀ M t f) :
    ∃ U, RadialInfo f U := by
  have hN : 1 ≤ N := by omega
  obtain ⟨U,hU,hnn,he⟩ := centered_to_radial hN hf.champ.center hf.champ.nn
  refine ⟨U,hU,hnn,?_⟩
  let _ : NeZero N := ⟨by omega⟩
  filter_upwards [he,volume.ae_ne (0 : Space N)] with x hx hx'
  exact ⟨norm_pos_iff.mpr hx',by
    simpa only [OriginalRearrangement.radialRepresentative,ite_eq_right hx'] using hx⟩

theorem Family.domain (hf : Family p t₀ M t f) : Dot042.Domain (2/p) f :=
  ⟨hf.champ.lm,hf.champ.l2,hf.champ.near⟩

theorem Family.scaleNN (hf : Family p t₀ M t f) {r : ℝ} (hr : 0 < r) :
    NonnegativeAE (fun x => f (r • x)) :=
by
  have he : ∀ᵐ x ∂volume, 0 ≤ f x := hf.champ.nn
  have eq := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) hr.ne').ae he
  exact eq

theorem Family.tp (hf : Family p t₀ M t f) (ht : 0 < t₀) : 0 < t :=
  (half_pos ht).trans_le hf.low

theorem indices (hp : 1 < p) (hu : p < 2) :
    1 < 2/p ∧ 2/p < 2 := by
  have h := zero_lt_one.trans hp
  exact ⟨(one_lt_div h).mpr hu,(div_lt_iff₀ h).mpr (by linarith)⟩

theorem coeffBound (N : ℕ) (hp : 1 < p) (hu : p < 2) (ht : 0 < t₀) (M : ℝ) :
    ∃ l D : ℝ, 0 < l ∧ 0 ≤ D ∧ ∀ (t : ℝ) (f : Profile N), Family p t₀ M t f →
      |J t f| ≤ D ∧ t ≤ D ∧ l ≤ (2/p)*liftA N p t/2 ∧ (2/p)*liftA N p t/2 ≤ D := by
  have h := zero_lt_one.trans hp
  have hd := sub_pos.mpr (indices hp hu).2
  let L := fun u : ℝ => (2/p)*liftA N p u/2
  have hl : Monotone L := fun _ _ he => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add_left he _) hd.le)
      (by positivity)) (by norm_num)
  refine ⟨L (t₀/2),max (max M (2*t₀)) (L (2*t₀)),by unfold L liftA; positivity,
    le_trans (by positivity : 0 ≤ 2*t₀) ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  intro t f hf
  exact ⟨hf.cost.trans ((le_max_left _ _).trans (le_max_left _ _)),
    hf.high.trans ((le_max_right _ _).trans (le_max_left _ _)),hl hf.low,
    (hl hf.high).trans (le_max_right _ _)⟩

end TF55
end
end UnitConjecturesTfcTf055ScaleBound

-- Conjectures.Tfc.Tf055.ShellCompare
section UnitConjecturesTfcTf055ShellCompare
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}

open Dot042 (mixed)
set_option maxHeartbeats 650000 in
theorem shellCompare (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t₀)
    (hq : 0 < q) (hb : 0 < B) (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      ∀ (t:ℝ) (f:Profile N) (U:ℝ → ℝ), Family p t₀ M t f → Bound B q f → RadialInfo f U →
        c * U (4*r)^(2/p-1) ≤ mixed (fun x=>f (r • x)) shell2 ∧
        mixed (fun x=>f (r • x)) shell2 ≤ C * U (2*r)^(2/p-1) := by
  obtain ⟨l,D,hl,hD,hcoef⟩ := coeffBound N hp hu ht M
  obtain ⟨hm,hm'⟩ := indices hp hu
  have hs := sub_pos.mpr hm
  obtain ⟨C,hC,h⟩ := shellScalar hs (by linarith) hq hl hb hD
  let A := ∫ x : Space N, shell2 x
  have ha : 0 < A := shell2Int hn
  have hi : Integrable (shell2 (N:=N)) volume := by
    by_contra hi
    exact ha.ne' (integral_undef hi)
  refine ⟨l/2*A,C*A,by positivity,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with r hr hr'
  intro t f U hf b hu'
  have rp := zero_lt_one.trans_le hr'
  have tp := hf.tp ht
  obtain ⟨hc,hd,he,hg⟩ := hcoef t f hf
  let L := (2/p)*liftA N p t/2
  let w := fun x : Space N => ((J t f-L-Real.log r)*f (r • x) + L*f (r • x)^(2/p-1) +
      t*(f (r • x)*Real.log (f (r • x))))*shell2 x
  obtain ⟨hw,eq⟩ := shellELInt hn hp hu tp hf.champ rp
  have est : ∀ᵐ x ∂volume, l/2 * U (4*r)^(2/p-1)*shell2 x ≤ w x ∧
      w x ≤ C * U (2*r)^(2/p-1)*shell2 x := by
    have hh : ∀ᵐ x ∂volume, 0 < ‖x‖ ∧ f x = U ‖x‖ := hu'.rep
    filter_upwards [b.scale hr',(Measure.quasiMeasurePreserving_smul
      (volume : Measure (Space N)) rp.ne').ae hh] with x hx hx'
    rcases (shell2Bound x).1.eq_or_lt with hz|hz
    · simp [w,←hz]
    obtain ⟨h1,h2⟩ := (shell2Pos x).mp hz
    have h3 : 1 ≤ ‖x‖ := by linarith
    have h4 := (hx h3).trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos h3 (neg_nonpos.mpr hq.le)))
    change 0 < ‖r • x‖ ∧ f (r • x) = U ‖r • x‖ at hx'
    have h5 : 0 ≤ f (r • x) := hx'.2.symm ▸ hu'.nn _ hx'.1
    have h6 := hr _ _ _ _ h5 h4 hc tp.le hd he hg
    have nr : ‖r • x‖ = r*‖x‖ := by rw [norm_smul,Real.norm_of_nonneg rp.le]
    have v : U (4*r) ≤ f (r • x) := hx'.2.symm ▸ hu'.anti hx'.1
      (mem_Ioi.mpr (by positivity : 0 < 4*r)) (by change ‖r • x‖ ≤ 4*r; rw [nr,mul_comm 4]; gcongr)
    have u : f (r • x) ≤ U (2*r) := hx'.2.symm ▸ hu'.anti
      (mem_Ioi.mpr (by positivity : 0 < 2*r)) hx'.1 (by change 2*r ≤ ‖r • x‖; rw [nr,mul_comm 2]; gcongr)
    exact ⟨mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (hu'.nn _ (by positivity)) v hs.le) (half_pos hl).le).trans h6.1) hz.le,
      mul_le_mul_of_nonneg_right (h6.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h5 u hs.le) hC.le)) hz.le⟩
  rw [eq,mul_right_comm (l/2),mul_right_comm C]
  unfold A
  rw [←integral_const_mul,←integral_const_mul]
  exact ⟨integral_mono_ae (hi.const_mul _) hw (est.mono fun _ hx => hx.1),
    integral_mono_ae hw (hi.const_mul _) (est.mono fun _ hx => hx.2)⟩

end TF55
end
end UnitConjecturesTfcTf055ShellCompare

-- Conjectures.Tfc.Tf055.Upgrade
section UnitConjecturesTfcTf055Upgrade
open MeasureTheory Filter TfcTf000 Tf051Proof
namespace TF55

variable {N : ℕ} {p t₀ M s k B C : ℝ}

theorem upgrade (hn : 2 ≤ N) (hs : 0 < s) (hk : 0 < k) (hb : 1 ≤ B) (hc : 0 < C)
    (hp : ∀ (t : ℝ) (f : Profile N), Family p t₀ M t f → ∀ᵐ x ∂volume, f x ≤ B)
    (hh : ∀ᶠ R : ℝ in atTop, ∀ (t : ℝ) (f : Profile N) (U : ℝ → ℝ),
      Family p t₀ M t f → RadialInfo f U → U (4*R)^s ≤ C*R^(-k)) :
    Decay N p t₀ M (k/s) := by
  obtain ⟨r,hh'⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and hh)
  have hr := (hh' r le_rfl).1
  have h := fun R hR => (hh' R hR).2
  let D := C^s⁻¹ / (4:ℝ)^(-(k/s))
  let b := max (B*(4*r)^(k/s)) D
  have h1 : 1 ≤ 4*r := by linarith
  have hb0 := zero_lt_one.trans_le hb
  have hq := div_pos hk hs
  have hb' : B ≤ b := (le_mul_of_one_le_right hb0.le
    (Real.one_le_rpow h1 hq.le)).trans (le_max_left _ _)
  refine ⟨b,hb.trans hb',?_⟩
  intro t f hf
  obtain ⟨U,hU⟩ := Family.radial hn hf
  have hrep : ∀ᵐ x ∂volume, 0 < ‖x‖ ∧ f x = U ‖x‖ := hU.rep
  filter_upwards [hrep,hp t f hf] with x hx hB
  refine ⟨hB.trans hb',fun _ => ?_⟩
  by_cases hl : ‖x‖ ≤ 4*r
  · rw [Real.rpow_neg hx.1.le,←div_eq_mul_inv]
    exact hB.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hx.1 _)).mpr
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hl hq.le) hb0.le).trans
        (le_max_left _ _)))
  have ht := h (‖x‖/4) (by linarith) t f U hf hU
  rw [show 4*(‖x‖/4)=‖x‖ by ring] at ht
  have hf' := Real.rpow_le_rpow (Real.rpow_nonneg (hU.nn _ hx.1) s) ht (inv_pos.mpr hs).le
  rw [Real.rpow_rpow_inv (hU.nn _ hx.1) hs.ne', Real.mul_rpow hc.le
      (Real.rpow_nonneg (by positivity) _), ←Real.rpow_mul (by positivity),
      show -k*s⁻¹ = -(k/s) by rw [div_eq_mul_inv,neg_mul],
      Real.div_rpow hx.1.le (by norm_num), ←mul_div_assoc, mul_comm (C^s⁻¹),
      mul_div_assoc, mul_comm (‖x‖^(-(k/s)))] at hf'
  rw [hx.2]
  exact hf'.trans (mul_le_mul_of_nonneg_right (le_max_right _ D)
    (Real.rpow_nonneg hx.1.le _))

end TF55
end UnitConjecturesTfcTf055Upgrade
