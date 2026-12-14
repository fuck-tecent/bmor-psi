import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBasic

namespace OrdinaryPairInput
open Filter Topology

noncomputable section
open Real

def T (X : ℝ) (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, (u X p)^2

def moment (k : ℕ) (Y : ℝ) : ℝ :=
  ∑ p ∈ primes Y, (log (p:ℝ))^k / p

def kernel (X : ℝ) : ℝ :=
  ∑ p ∈ primes X, ((u X p)^2 / p) * (moment 2 (X/p) / (log X)^2)

def target (X : ℝ) (n : ℕ) : ℝ := S X n - 1/2

def indep (h : ℕ) (f : ℝ → ℕ → ℝ) : Prop :=
  Tendsto (fun X => avg X (fun n => f X n * f X (n+h)) - (avg X (f X))^2)
    atTop (𝓝 0)

end

end OrdinaryPairInput
