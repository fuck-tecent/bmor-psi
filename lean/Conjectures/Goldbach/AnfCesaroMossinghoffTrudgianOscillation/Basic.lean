import Mathlib

/-! Shared definitions for the two one-sided oscillation bounds. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace CesOsc

def goldCount (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k)

def err (n : ℕ) : ℝ := (∑ k ∈ Finset.Icc 1 n, goldCount k) - (n : ℝ)^2 / 2

def P (t : ℝ) : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) * t)
def D (t : ℝ) : ℝ := P t - 1 / t
def U (t : ℝ) : ℝ := ∑' n : ℕ, err n * Real.exp (-(n : ℝ) * t)

def hyp (s : ℝ) : Prop := (s = 1 ∨ s = -1) ∧
  ∀ᶠ n : ℕ in atTop, s * err n ≤ 2 / 25 * (n : ℝ)^((3 : ℝ) / 2)

def lowerD (s : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ᶠ t in 𝓝[>] (0 : ℝ), s * D t ≤ C * t ^ (-(1 : ℝ) / 2)

def rho (u : ℝ) : ℂ := (1 : ℂ) / 2 + (u : ℂ) * Complex.I
def mult (u : ℝ) : ℕ := analyticOrderNatAt riemannZeta (rho u)
def A (s u : ℝ) : ℂ :=
  if u = 0 then 2 / 25 else 2 * (s : ℂ) * (mult u : ℂ) / (rho u * (rho u + 1))

def ph (u t : ℝ) : ℂ := Complex.exp (((u * t : ℝ) : ℂ) * Complex.I)
def gain (u t : ℝ) : ℝ :=
  1 / ‖rho u‖ ^ 2 + (ph u t / (rho u * (rho u + 1))).re

def Positive (a : ℝ → ℂ) : Prop := ∀ (B : Finset ℝ) (z : ℝ → ℂ),
  0 ≤ (∑ i ∈ B, ∑ j ∈ B, z i * star (z j) * a (i - j)).re

def mell01 (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (z - 1) * (f t : ℂ)
def good01 (f : ℝ → ℝ) (z : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (f t : ℂ)) (Ioc (0 : ℝ) 1)
def dir (b : ℕ → ℝ) (z : ℂ) : ℂ := ∑' n : ℕ, (b n : ℂ) / (n : ℂ) ^ z

end CesOsc
