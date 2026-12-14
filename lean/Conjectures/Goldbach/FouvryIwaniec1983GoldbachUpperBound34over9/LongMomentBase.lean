import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part015

/-! Long-range second moment costs. The square decomposition is adapted from
logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 013–015 (Apache-2.0). -/

noncomputable section
namespace FIGold
open Finset Goldbach.Dyadic2k.HighModulus

def longFactor (H : ℕ) : ℝ :=
  (10:ℝ)^8 * (r3Tau (H^10):ℝ)^8 * (1 + Real.log H)^3

def longCost (H N R e F B : ℕ) : ℝ :=
  longFactor H * ((F:ℝ)*B*R^2*N^2/e + (F:ℝ)*B^2*R^5*N*Real.sqrt N)

end FIGold
