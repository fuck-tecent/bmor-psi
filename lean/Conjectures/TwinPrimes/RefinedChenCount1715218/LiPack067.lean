import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedPhase
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedMass

open Finset TwinSwitch.RChenETwo
open scoped Classical

namespace Chen1715.Li

noncomputable section

 
def shift (e v : ℕ) : ℕ := (-(v : ZMod e)⁻¹).val

def lift (e i j v : ℕ) : ℕ := (j + shift e v * i * v) / e

 
def kernelWith (ψ : ℕ → ℝ) (e : ℕ) (N : ℝ) (u v : ℕ) (w : ℤ) : ℂ :=
  if Nat.Coprime v e then
    ∑ i ∈ Icc 1 ⌈5*N⌉₊, ∑ j ∈ Icc 1 ⌈5*N⌉₊,
      if i % e = j % e ∧ Nat.Coprime (lift e i j v * u) (i * v) then
        (ψ i : ℂ) * (ψ j : ℂ) *
          phaseInv (lift e i j v * u) (i * v) w
      else 0
  else 0

def kernel (e : ℕ) (N : ℝ) (u v : ℕ) (w : ℤ) : ℂ :=
  kernelWith (spectralWeight N) e N u v w

def SpectralAt (e : ℕ) (x N C : ℝ) : Prop :=
  ∀ (U V W : ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ),
    1 ≤ V → 1 ≤ W → W ≤ U*V →
    x ^ (1/10^8 : ℝ) ≤ U → U ≤ x → V ≤ x →
    ‖∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
      B u v (diSign negative k) * kernel e N u v (diSign negative k)‖ ^ 2 ≤
      C * x ^ (1/10^12 : ℝ) * (e : ℝ)^6 * diCost N U V W *
       (∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
         ‖B u v (diSign negative k)‖ ^ 2)

def SpectralInput : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ∀ (e : ℕ), 1 ≤ e → (e : ℝ) ≤ x ^ (1/10^9 : ℝ) →
    ∀ N : ℝ, 1 < N → x ^ (3/10 : ℝ) ≤ N → N ≤ x → SpectralAt e x N C

end
end Chen1715.Li
