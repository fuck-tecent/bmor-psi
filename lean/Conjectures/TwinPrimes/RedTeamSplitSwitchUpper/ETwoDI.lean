import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorSmoothDiag

section
namespace TwinSwitch.ETwo

/-- The additive phase of an integer coefficient times a modular inverse. -/
noncomputable def phaseInv (a q : ℕ) (c : ℤ) : ℂ :=
  SwitchSqrt.eC ((c : ℝ) * (WeakChen17693.zmodInvNat q a : ℝ) / (q : ℝ))

end TwinSwitch.ETwo
end

section
open Finset
open scoped Classical

namespace TwinSwitch.ETwo

noncomputable section

/-- Physical double sum for the two smooth numerator and denominator variables.
The order of the inverse arguments is that of Li, (85), at auxiliary modulus 1. -/
def DIKernel (ψ : ℕ → ℝ) (N : ℝ) (u v : ℕ) (w : ℤ) : ℂ :=
  ∑ n₁ ∈ Icc 1 ⌈5*N⌉₊, ∑ n₂ ∈ Icc 1 ⌈5*N⌉₊,
    if Nat.Coprime (n₂*u) (n₁*v) then
      (ψ n₁ : ℂ) * (ψ n₂ : ℂ) * phaseInv (n₂*u) (n₁*v) w
    else 0

end

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo
noncomputable section

def diWindow (U : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*U⌋₊).filter fun u => U ≤ (u:ℝ)

def diSign (negative : Bool) (k : ℕ) : ℤ := if negative then -(k : ℤ) else k

def diCost (N U V W : ℝ) : ℝ :=
  N * V * (U * V + W) * (N + N * U) +
  N ^ 3 * V * Real.sqrt ((U * V + W) * U) + N ^ 2 * W * U

/-- Square-norm bound for a physical block, with both smooth variables at
scale N. The same majorant is used in every block. -/
def SpectralAt (x N C : ℝ) (ψ : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ ψ n ∧ ψ n ≤ 1) ∧
  (∀ n : ℕ, N ≤ (n : ℝ) → (n : ℝ) ≤ 2*N → ψ n = 1) ∧
  ∀ (U V W : ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ),
    1 ≤ V → 1 ≤ W → W ≤ U*V →
    x ^ (16/1000 : ℝ) ≤ U → U ≤ x → V ≤ x →
    ‖∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
      B u v (diSign negative k) * DIKernel ψ N u v (diSign negative k)‖ ^ 2 ≤
      C * x ^ (1/10^12 : ℝ) * diCost N U V W *
       (∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
         ‖B u v (diSign negative k)‖ ^ 2)

def SpectralInput : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ∀ N : ℝ, 1 < N → x ^ (3/10 : ℝ) ≤ N → N ≤ x →
    ∃ ψ : ℕ → ℝ, SpectralAt x N C ψ

end
end TwinSwitch.ETwo
end
