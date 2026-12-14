import Conjectures.Tfc.Tf052.Prior45Collision
import Conjectures.Tfc.Tf052.Prior45Tangent
import Conjectures.Tfc.Tf052.Prior45Gap
import Conjectures.Tfc.Tf052.Prior45Weight
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

open Dot042 Tf042Selection.Selection033

theorem degenerate (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hp : ∀ᵐ x ∂volume, 0 < f x)
    (u : ℕ → Profile N) (hg : ∀ i, maxer (offset N) m (u i))
    (hne : ∀ i, ¬ f =ᵐ[volume] u i)
    (ht : Tendsto (fun i => massL2 (u i-f)) atTop (𝓝 0)) :
    ∃ g : Profile N, Domain m g ∧ massL2 g = 1 ∧
      (∃ F : ℝ → ℝ, ∀ᵐ x ∂volume, g x = F ‖x‖) ∧ dot f g = 0 ∧
      Integrable (fun x => jac m f x*g x^2) volume ∧
      (∫ x, jac m f x*g x^2) = criticalForm g ∧ testPair m f g = 0 ∧ mixed f g = 0 := by
  obtain ⟨g,hg,ng,rg,hnear,hi,hd,hl⟩ := collision hn hm hu hf hg hne ht
  have wi := jacInt hg hi
  obtain ⟨dg,hle,he⟩ := tangent hn hm hu hf hp hg hnear wi hd
  have eq : (∫ x, jac m f x*g x^2) = criticalForm g := by
    refine le_antisymm ?_ hle
    rw [jacExpand hg hi,ng,mul_one]
    exact hl
  exact ⟨g,dg,ng,rg,hd,wi,eq,he eq.symm⟩

theorem hessianBound (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hp : ∀ᵐ x ∂volume, 0 < f x) :
    NonnegOn f (jac m f) := by
  intro h hh _ hd hn' hi
  exact (tangent hn hm hu hf hp hh hn' hi hd).2.1
end TF45
