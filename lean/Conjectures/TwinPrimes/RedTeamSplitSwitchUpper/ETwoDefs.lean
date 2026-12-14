import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwoDI
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.SmoothPoisson

section
open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.ETwo
noncomputable section

def qWindow (Q : ℕ) : Finset ℕ :=
  (Icc 1 (3*Q)).filter fun q => Q ≤ 2*q ∧ Odd q

def freqs (H : ℕ) : Finset ℤ := (Icc (-(H:ℤ)) H).erase 0

def pairCond (q i j : ℕ) : Prop := i ≠ j ∧ Nat.Coprime i j ∧ i % q = j % q

def modCond (i j t u : ℕ) : Prop :=
  Nat.Coprime t u ∧ Odd t ∧ Odd u ∧ Nat.Coprime i t ∧ Nat.Coprime j u

def compDiv (q i j : ℕ) : ℤ := ((i : ℤ) - j) / (q : ℤ)

/-- The two elementary frequencies accompanying the modular inverse in Li (77).
The optional translation of the long cutoff is $M₀$. -/
def smoothPhase (M : ℕ) (M₀ : ℝ) (q i t u : ℕ) (h : ℤ) : ℂ :=
  bumpHat ((h:ℝ)*M / ((q:ℝ)*t*u)) *
    eC (-(h:ℝ)*M₀ / ((q:ℝ)*t*u)) *
    eC (2*(h:ℝ) / ((q:ℝ)*t*u*i))

def rawInner (lwt : ℕ → ℂ) (M H T : ℕ) (M₀ : ℝ) (q i j : ℕ) : ℂ :=
  ∑ t ∈ Icc T (4*T), ∑ u ∈ Icc T (4*T),
    if modCond i j t u then
      lwt t * conj (lwt u) / ((t:ℂ)*u) *
        ∑ h ∈ freqs H,
          (smoothPhase M M₀ q i t u h / (q:ℂ)) *
            phaseInv (j*t) (i*u) (2*h*compDiv q i j)
    else 0

/-- Li §4 and §11.2, with e = d = 1, residue 2 and distinct numerator primes.
Each modulus t is a product of two factors, so its window is [RS,4RS]. -/
def raw (α lwt : ℕ → ℂ) (M N Q R S H : ℕ) (M₀ : ℝ) : ℂ :=
  ∑ q ∈ qWindow Q, ∑ i ∈ Icc N (2*N), ∑ j ∈ Icc N (2*N),
    if pairCond q i j then
      (bumpFun ((q:ℝ)/Q):ℂ) * α i * conj (α j) *
        rawInner lwt M H (R*S) M₀ q i j
    else 0

def splitWeight (R S : ℕ) (w : ℕ → ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ s ∈ Icc S (2*S), ∑ r ∈ Icc R (2*R), if t = r*s then w r s else 0

end
end TwinSwitch.ETwo
end
