import Conjectures.Tfc.Tf044.Prior45MorsePhysical
import Conjectures.Tfc.Tf044.Prior45LocalRegular
import Conjectures.Tfc.Tf044.Prior45Morse
import Conjectures.Tfc.Tf044.Prior45BaseFinish

-- Adapted from Goldbach Proofs Tf045.MorseJoin (Apache-2.0).
section Prior45MorseJoin
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Topology

namespace TF45
variable {N : ℕ} {p α : ℝ} {g : Profile N}

theorem physicalGood (d : TF45Base.Domain N α p (2*p))
    (mg : Measurable g) (ng : ∀ x, 0 ≤ g x) (dg : DensityClass N (2/p) g)
    (rg : CenteredRadial g) (hg : LocalQ p α g) :
    TF45Base.Good N α p (2*p) (physPot p α g) := by
  obtain ⟨u,v,U,hv,G,C,he⟩ := localFull d mg ng dg rg hg
  have hw := N11.weight d.adm d.hp d.hq d.low U
  obtain ⟨T,ht,_⟩ := N11.C11.construct hw
  have hm := physicalMorseQ d dg hg he
  exact ⟨u,v,T,U,hv,ht,morse d U G C hm hw ht⟩

theorem localQUnique (hN : 1 ≤ N) (hp : 1 < p) (hp2 : p < 2) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ g h : Profile N, Measurable g → (∀ x, 0 ≤ g x) →
      DensityClass N (2/p) g → CenteredRadial g → LocalQ p a g →
      Measurable h → (∀ x, 0 ≤ h x) → DensityClass N (2/p) h → CenteredRadial h →
      LocalQ p a h → g =ᵐ[lebesgue N] h := by
  filter_upwards [liftDomain hN hp hp2] with a d
  intro g h mg ng dg rg hg mh nh dh rh hh
  exact localRecover d mg ng dg rg hg mh nh dh rh hh (TF45Base.uniqueGood d _ _
    (physicalGood d mg ng dg rg hg) (physicalGood d mh nh dh rh hh))

end TF45
end Prior45MorseJoin
