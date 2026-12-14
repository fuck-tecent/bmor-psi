import Conjectures.Tfc.Tf052.Bridge
import Conjectures.Tfc.Tf052.Pair
import Conjectures.Tfc.Tf052.Contradict
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof TF45
namespace TF52
variable {N : ℕ} {m p t A K : ℝ} {f g R : Profile N}

theorem unique (N : ℕ) (p : ℝ) (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) :
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 ≤ t → t < b →
      ∀ f g : Profile N, Champion p t f → Champion p t g → g =ᵐ[volume] f := by
  by_contra! bad
  obtain ⟨b,_,hb,tb⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose t ht htb f g hf hg hne using fun i => bad (b i) (hb i)
  have tt : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tb ht (fun i => (htb i).le)
  obtain ⟨φ,hφ,u,hm,sf,sg,tj⟩ := pair hn hp hu ht tt hf hg
  exact contradictPair (f:=f ∘ φ) (g:=g ∘ φ) hn hp hu (fun i => ht (φ i)) (tt.comp hφ.tendsto_atTop)
    (fun i => hf _) (fun i => hg _) (fun i => hne _) hm sf sg tj
end TF52
