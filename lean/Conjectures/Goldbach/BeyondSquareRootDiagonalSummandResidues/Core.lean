import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Base

/- Common definitions for the variance, the truncated W-trick, and the two box averages.
The W-trick and sieve definitions follow Green and Tao and the project's GreenTao modules. -/
namespace GBDiag

noncomputable section
open Finset GreenTao Filter
open scoped BigOperators

def X (m : ℕ) : ℕ := m ^ 5
def R (m : ℕ) : ℕ := m ^ 3
def H (w m : ℕ) : ℕ := 2 * X m / gtW w
def Y (w m : ℕ) : ℕ := 2 * (H w m / R m + 1)
def T (w₀ m : ℕ) : ℕ := R m / gtW w₀
def level (m : ℕ) : ℕ := gtR 6 m
def seg (N : ℕ) : Finset ℤ := Icc 1 (N : ℤ)
def rad (N : ℕ) : Finset ℤ := Icc (-(N : ℤ)) (N : ℤ)
def band (D : ℕ) : Finset ℕ := Ico D (2 * D)
def boxT (N : ℕ) : Finset ℤ := Icc (N : ℤ) (3 * (N : ℤ))
def primeMods (m : ℕ) : Finset ℕ := (Ioc (R m) (2 * R m)).filter Nat.Prime
def unitsOf (W : ℕ) : Finset ℕ := (range W).filter fun b => Nat.Coprime b W
def delta (W : ℕ) : ℝ := (W.totient : ℝ) / (W : ℝ)
def theta (n : ℕ) : ℝ := if n.Prime then Real.log (n : ℝ) else 0
def truncTheta (m n : ℕ) : ℝ := if m < n then theta n else 0
def nu (W Z : ℕ) (n : ℤ) : ℝ := selbergG W Z * selbergSum W Z n.natAbs ^ 2

def bal (w b m : ℕ) (x : ℤ) : ℝ :=
  if x ∈ seg (H w m) then
    delta (gtW w) * truncTheta m (gtW w * x.toNat + b) - 1
  else 0

def quad (f : ℤ → ℝ) (x u v : ℤ) : ℝ :=
  f x * f (x + u) * f (x + v) * f (x + u + v)

def cube (N : ℕ) (f : ℤ → ℝ) (u v z : ℤ) : ℝ :=
  𝔼 x ∈ seg N, quad f x u v * quad f (x + z) u v

def energy (N M r : ℕ) (f : ℤ → ℝ) : ℝ :=
  ∑ x ∈ seg N, ∑ h ∈ rad M, ∑ g ∈ rad M, quad f x ((r : ℤ) * h) ((r : ℤ) * g)

def EnergySmall : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∀ b ∈ unitsOf (gtW w),
      (𝔼 r ∈ primeMods m, energy (H w m) (Y w m) r (bal w b m)) ≤
        ε * (H w m : ℝ) * (Y w m : ℝ) ^ 2

end
end GBDiag
