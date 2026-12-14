import Conjectures.Tfc.Tf052.Prior45LiftLimit
import Conjectures.Tfc.Tf052.Prior45LocalDefs
import Conjectures.Tfc.Tf052.Prior041Midpoint

open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Topology
open Tf52Prior041.Height041 Tf52Prior041.Selection033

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
