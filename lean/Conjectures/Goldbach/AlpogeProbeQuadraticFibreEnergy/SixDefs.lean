import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreDefs

noncomputable section
namespace ProbeSieve

def rootPair (p c d : ℕ) : Finset ℕ :=
  if p = 2 ∨ p ∣ d then ∅ else {((c : ZMod p) * (d : ZMod p)⁻¹).val, (-((c : ZMod p) * (d : ZMod p)⁻¹)).val}

def six (N u v h p : ℕ) : Finset ℕ :=
  rootPair p (N-h*v) u ∪ rootPair p (N+h*v) u ∪ rootPair p (N+h*u) v

end ProbeSieve
