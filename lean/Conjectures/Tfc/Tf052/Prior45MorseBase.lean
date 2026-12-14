import Mathlib
import Conjectures.Tfc.Tf052.Prior45BaseCore
import Conjectures.Tfc.Tf039.CriticalProfilePhysicalNormalization
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45

def MorseQ {N : ℕ} (p alpha : ℝ) (rho : Profile N) : Prop :=
  ∃ δ:ℝ, 0<δ ∧ ∀v:Profile N, NonnegativeAE v →
    MemLp v (ENNReal.ofReal (2/p)) (lebesgue N) → MemLp v 2 (lebesgue N) →
    massL2 (v-rho)<δ → |localLq (2/p) v-localLq (2/p) rho|<δ →
    densityRestoringQuotient p v alpha ≤ densityRestoringQuotient p rho alpha
end TF45
