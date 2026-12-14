import Mathlib

/-! # Support and first moments of a one-dimensional sieve weight -/

noncomputable section

namespace FixedCluster
open Finset

def gDomain (W R : ℕ) : Finset ℕ :=
  (Icc 1 R).filter (fun n => Squarefree n ∧ n.Coprime W)
def tau (W R : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ gDomain W R, (g n)^2 / (n.totient : ℝ)
def lam (W R : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ gDomain W R, g n / (n.totient : ℝ)
def gMoment (W R : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ gDomain W R, (g n)^2 / (n.totient : ℝ) * Real.log n

structure GeometricPack (M : ℝ) (K X W R : ℕ) (g : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ g n
  le_one : ∀ n, g n ≤ 1
  one : g 1 = 1
  anti : Antitone g
  supp : ∀ n, g n ≠ 0 → n^8 ≤ R
  tau_ge : 1 ≤ tau W R g
  tau_le : tau W R g ≤ lam W R g
  moment : (K : ℝ) * gMoment W R g ≤ tau W R g * Real.log R / 16
  gain : M * tau W R g * Real.log X ≤
    (K : ℝ) * (lam W R g)^2 * ((W : ℝ) / W.totient)

end FixedCluster
