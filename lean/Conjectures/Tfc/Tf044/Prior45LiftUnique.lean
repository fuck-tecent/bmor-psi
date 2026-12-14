import Conjectures.Tfc.Tf044.Prior45LiftLimit
import Conjectures.Tfc.Tf044.Prior45LiftPair
import Conjectures.Tfc.Tf044.Prior45LiftRearr
import Conjectures.Tfc.Tf044.Prior45LocalEL
import Conjectures.Tfc.Tf044.Prior041Midpoint

-- Adapted from Goldbach Proofs Tf045.Lift (Apache-2.0).
section Prior45Lift
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Topology

namespace TF45

theorem localLift {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {f : Profile N} (hf : IsGlobalMaximizer N (2 / p) f) (hr : CenteredRadial f)
    {r : ℝ} (hr0 : 0 < r) (hi : ∀ u : Profile N, CenteredRadial u →
      IsGlobalMaximizer N (2/p) u → massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ g : Profile N, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      DensityClass N (2/p) g ∧ CenteredRadial g ∧ 1-r < l2Pairing g f ∧
      ∀ v : Profile N, DensityClass N (2/p) v → 1-r < l2Pairing v f →
        rieszDensityEnergy N α v ≤ rieszDensityEnergy N α g := by
  refine localLiftCore hN hp hp2 hf hr hr0 hi (gaugeNear hN hp hp2 hf.1 hr hr0) ?_
  intro α ha haN hac g hg hb ε he
  exact centeredImprovement hN hp hp2 ha haN hac hf.1 hr hg hb he

end TF45
end Prior45Lift

-- Adapted from Goldbach Proofs Tf045.LiftUniqueCore (Apache-2.0).
section Prior45LiftUniqueCore
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Topology
open Tf44Prior041.Height041 Tf44Prior041.Selection033

namespace TF45

def LiftPoint {N : ℕ} (p α r : ℝ) (f g : Profile N) : Prop :=
  Measurable g ∧ (∀ x, 0 ≤ g x) ∧ DensityClass N (2/p) g ∧ CenteredRadial g ∧
    LocalQ p α g ∧ 1-r < l2Pairing g f ∧ rieszDensityEnergy N α f ≤ rieszDensityEnergy N α g

private theorem liftPointConvergence {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {f : Profile N} (hf : IsGlobalMaximizer N (2 / p) f)
    {r : ℝ} (hi : ∀ u : Profile N, CenteredRadial u →
      IsGlobalMaximizer N (2/p) u → massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f)
    {α : ℕ → ℝ} {g : ℕ → Profile N} (ha : Tendsto α atTop (𝓝[>] 0))
    (hg : ∀ n, LiftPoint p (α n) r f (g n)) :
    Tendsto (fun n => massL2 (g n - f)) atTop (𝓝 0) := by
  apply localLiftLimit hN hp hp2 hf hi ha
  exact Eventually.of_forall fun n =>
    ⟨(hg n).2.2.1, (hg n).2.2.2.1, (hg n).2.2.2.2.2⟩

theorem liftUniqueCore {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (lift : ∀ {f : Profile N}, IsGlobalMaximizer N (2/p) f → CenteredRadial f →
      ∀ {r : ℝ}, 0 < r → (∀ u : Profile N, CenteredRadial u →
        IsGlobalMaximizer N (2/p) u → massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f) →
      ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ g : Profile N, LiftPoint p α r f g)
    (isolated : ∀ {f : Profile N}, IsGlobalMaximizer N (2/p) f → CenteredRadial f →
      ∃ r : ℝ, 0 < r ∧ ∀ u : Profile N, CenteredRadial u →
        IsGlobalMaximizer N (2/p) u → massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f)
    (unique : ∀ᶠ α : ℝ in 𝓝[>] 0, ∀ g h : Profile N, Measurable g → (∀ x, 0 ≤ g x) →
      DensityClass N (2/p) g → CenteredRadial g → LocalQ p α g →
      Measurable h → (∀ x, 0 ≤ h x) → DensityClass N (2/p) h → CenteredRadial h →
      LocalQ p α h → g =ᵐ[lebesgue N] h) :
    UniqueAt N p := by
  intro f u hf hu cf cu
  have rf := centered_to_radial hN cf hf.1.nonnegative
  have ru := centered_to_radial hN cu hu.1.nonnegative
  obtain ⟨r,hr,ir⟩ := isolated hf rf
  obtain ⟨s,hs,is⟩ := isolated hu ru
  obtain ⟨α,ha,hw⟩ := exists_seq_forall_of_frequently
    ((lift hf rf hr ir).and ((lift hu ru hs is).and unique)).frequently
  choose g hg using fun n => (hw n).1
  choose h hh using fun n => (hw n).2.1
  have hgf := liftPointConvergence hN hp hp2 hf ir ha hg
  have hhu := liftPointConvergence hN hp hp2 hu is ha hh
  have hgu : Tendsto (fun n => massL2 (g n - u)) atTop (𝓝 0) := by
    apply hhu.congr'
    refine Eventually.of_forall fun n => ?_
    obtain ⟨mg,ng,dg,rg,qg,_⟩ := hg n
    obtain ⟨mh,nh,dh,rh,qh,_⟩ := hh n
    have eq := (hw n).2.2 _ _ mg ng dg rg qg mh nh dh rh qh
    exact massL2_congr_ae (eq.symm.sub (EventuallyEq.rfl : u =ᵐ[lebesgue N] u))
  have bound (n : ℕ) : massL2 (f-u) ≤ 2 * massL2 (g n - u) + 2 * massL2 (g n - f) := by
    have gm := (hg n).2.2.1.memLp_two
    rw [show f-u = (g n-u)-(g n-f) by abel]
    exact massL2_sub_le_twice (gm.sub hu.1.memLp_two) (gm.sub hf.1.memLp_two)
  have hz : massL2 (f-u) = 0 := by
    have z := ge_of_tendsto' ((hgu.const_mul 2).add (hgf.const_mul 2)) bound
    exact le_antisymm (by simpa using z) (massL2_nonneg _)
  have ha2 : AdmissibleFunction (AlphaZero.zeroParameters N p (2/p) 0) (f-u) :=
    ⟨hf.1.memLp_two.sub hu.1.memLp_two, hf.1.memLp_m.sub hu.1.memLp_m⟩
  filter_upwards [ha2.massL2_eq_zero_iff.mp hz] with x hx
  exact sub_eq_zero.mp (show f x - u x = 0 from hx)

end TF45
end Prior45LiftUniqueCore

-- Adapted from Goldbach Proofs Tf045.LiftPairLocal (Apache-2.0).
section Prior45LiftPairLocal
noncomputable section
namespace TF45
open MeasureTheory TfcTf000 TfcTf000.CriticalProfile TfcTf000.AlphaZero Filter Topology

private lemma pairingLim {N : ℕ} {f g : Profile N} {v : ℕ → Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N))
    (hv : ∀ i, MemLp (v i) 2 (lebesgue N))
    (ht : Tendsto (fun i => massL2 (v i-g)) atTop (𝓝 0)) :
    Tendsto (fun i => l2Pairing (v i) f) atTop (𝓝 (l2Pairing g f)) := by
  have hh := ht.sqrt.mul_const (Real.sqrt (massL2 f))
  rw [Real.sqrt_zero,zero_mul] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _=> norm_nonneg _) ?_
  intro i
  have e : l2Pairing (v i-g) f = l2Pairing (v i) f - l2Pairing g f := by
    simp only [l2Pairing,Pi.sub_apply,sub_mul]
    exact integral_sub ((hv i).integrable_mul hf) (hg.integrable_mul hf)
  dsimp only
  rw [Real.norm_eq_abs,← e]
  exact liftPairCS hf ((hv i).sub hg)

theorem localQ {N : ℕ} (hN : 1 ≤ N) {p α : ℝ} (hp : 1 < p) (_hp2 : p < 2)
    (ha : 0 < α) (haN : α < (N : ℝ)) (hac : α < (N:ℝ)*(p-1))
    {f g : Profile N} {r : ℝ} (hf : DensityClass N (2/p) f) (hr : CenteredRadial f)
    (hg : DensityClass N (2/p) g) (hpair : 1-r < l2Pairing g f)
    (hmax : ∀ v : Profile N, DensityClass N (2/p) v → 1-r < l2Pairing v f →
      rieszDensityEnergy N α v ≤ rieszDensityEnergy N α g) : LocalQ p α g := by
  unfold LocalQ
  by_contra! hn
  let e i := 1 / ((i:ℕ) + 1 : ℝ)
  have te : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hv hm hv2 h0 h1 hbad using fun i => hn (e i) (by unfold e; positivity)
  have t0 : Tendsto (fun i => massL2 (v i-g)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds te
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => (h0 i).le)
  have t1 : Tendsto (fun i => localLq (2/p) (v i)) atTop (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds te (fun _ => norm_nonneg _)
        (fun i => by rw [Real.norm_eq_abs]; exact (h1 i).le))
  have t2 : Tendsto (fun i => massL2 (v i)) atTop (𝓝 1) := by
    have h := (t0.add ((pairingLim hg.memLp_two hg.memLp_two hv2 t0).const_mul 2)).sub_const 1
    have e' : l2Pairing g g = massL2 g := by simp only [l2Pairing,massL2,pow_two,abs_mul_abs_self]
    rw [e',hg.moment_two,show (0:ℝ)+2*1-1=1 by norm_num] at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    linarith only [liftSub hg.memLp_two (hv2 i),hg.moment_two]
  obtain ⟨B,hb,hB⟩ := exists_between hpair
  have ev := gaugeEventual hN hp hf hr hb (a:=fun _ => α) t1 t2 (by
    filter_upwards [(pairingLim hf.memLp_two hg.memLp_two hv2 t0).eventually
      (lt_mem_nhds hB)] with i hi using ⟨hv i,hv2 i,hi.le⟩)
  obtain ⟨i,hi,hm1,hm2⟩ := (ev.and ((t1.eventually (lt_mem_nhds zero_lt_one)).and
    (t2.eventually (lt_mem_nhds zero_lt_one)))).exists
  have e' : densityRestoringQuotient p g α = rieszDensityEnergy N α g := by
    simp [densityRestoringQuotient,criticalTrialDenominator,hg.moment_m,hg.moment_two,rieszDensityEnergy]
  have hq := hbad i
  rw [e'] at hq
  have he : 0 < rieszDensityEnergy N α (v i) := by
    have ht := (hg.rieszDensityEnergy_pos hN hp ha haN hac).trans hq
    have ht0 := (lt_div_iff₀ (criticalTrialDenominator_pos N p hm1 hm2 α)).mp ht
    simpa only [zero_mul] using! ht0
  obtain ⟨_,_,hd,heq⟩ := densityGauge_data hN hp ha haN hac (hv i) (hm i) (hv2 i) he
  have hle := hmax _ hd hi
  rw [heq] at hle
  exact hq.not_ge hle
end TF45
end
end Prior45LiftPairLocal

-- Adapted from Goldbach Proofs Tf045.LiftUnique (Apache-2.0).
section Prior45LiftUnique
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Topology
open Tf44Prior041.Height041

namespace TF45

theorem liftUnique {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (isolated : ∀ {f : Profile N}, IsGlobalMaximizer N (2/p) f → CenteredRadial f →
      ∃ r : ℝ, 0 < r ∧ ∀ u : Profile N, CenteredRadial u →
        IsGlobalMaximizer N (2/p) u → massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f)
    (unique : ∀ᶠ α : ℝ in 𝓝[>] 0, ∀ g h : Profile N, Measurable g → (∀ x, 0 ≤ g x) →
      DensityClass N (2/p) g → CenteredRadial g → LocalQ p α g →
      Measurable h → (∀ x, 0 ≤ h x) → DensityClass N (2/p) h → CenteredRadial h →
      LocalQ p α h → g =ᵐ[lebesgue N] h) :
    UniqueAt N p := by
  refine liftUniqueCore hN hp hp2 ?_ isolated unique
  intro f hf hr r hr0 hi
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  filter_upwards [localLift hN hp hp2 hf hr hr0 hi,
    eventually_mem_nhdsWithin, (gt_mem_nhds hn).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (mul_pos hn (sub_pos.mpr hp))).filter_mono nhdsWithin_le_nhds]
    with α h hα haN hac
  obtain ⟨g,mg,ng,dg,rg,hg,hmax⟩ := h
  have hq := localQ hN hp hp2 (show 0 < α from hα) haN hac hf.1 hr dg hg hmax
  refine ⟨g,mg,ng,dg,rg,hq,hg,hmax f hf.1 ?_⟩
  rw [liftPairSelf hf.1]
  exact sub_lt_self _ hr0

end TF45
end Prior45LiftUnique
