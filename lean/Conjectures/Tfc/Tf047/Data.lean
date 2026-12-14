import Conjectures.Tfc.Tf039.AlphaZeroMoments
import Conjectures.Tfc.Tf039.AlphaZeroBallLimit
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation

/- Normalized variables following the project reference note
   014-uniform-high-q-t0, §§2–3 (Goldbach Proofs, Apache-2.0). -/
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set
noncomputable section
namespace TF47

def g (m n θ t : ℝ) : ℝ := θ*t^(m-1)+(1-θ)*t^(n-1)

structure Family (N : ℕ) (p q₀ : ℝ) where
  hN : 2 ≤ N
  hp : 1 < p
  hp' : p < 2
  hq : 2*p < q₀
  α : ℕ → ℝ
  q : ℕ → ℝ
  ha : ∀ i, 0 < α i
  hq' : ∀ i, q₀ ≤ q i
  adm : ∀ i, Parameters.IsAdmissible ⟨N,α i,p,q i⟩
  ta : Tendsto α atTop (𝓝 0)

namespace Family
variable {N : ℕ} {p q₀ : ℝ} (s : Family N p q₀)
def par (i : ℕ) : Parameters := ⟨N,s.α i,p,s.q i⟩
def n (i : ℕ) := s.q i / p
def θ (i : ℕ) := massExponent (s.par i) / p
end Family

structure State {N : ℕ} {p q₀ : ℝ} (s : Family N p q₀) (C : ℕ → ℝ) where
  v : ℕ → Profile N
  ground : ∀ i, IsGroundState (s.par i) (v i)
  ρ : ℕ → Profile N
  norm : ∀ i, ρ i = absPow p (normalizedProfile (s.par i) (v i))
  sharp : ∀ i, C i = interaction (s.par i) (normalizedProfile (s.par i) (v i))
  pos : ∀ i x, 0 < ρ i x
  cont : ∀ i, Continuous (ρ i)
  anti : ∀ i x y, ‖x‖ ≤ ‖y‖ → ρ i y ≤ ρ i x
  l1 : ∀ i, Integrable (ρ i) volume
  mone : ∀ i, (∫ x, ρ i x ^ (2/p)) = 1
  none : ∀ i, (∫ x, ρ i x ^ (s.n i)) = 1
  row : ∀ i x, Integrable (fun y => rieszKernel N (s.α i) (x-y)*ρ i y) volume
  eq : ∀ i x, (∫ y, rieszKernel N (s.α i) (x-y)*ρ i y) =
    C i*g (2/p) (s.n i) (s.θ i) (ρ i x)
end TF47
