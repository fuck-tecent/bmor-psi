import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.DataDefs

open Finset
noncomputable section
namespace Slope

def dir (X : ℝ) (N : ℕ) : Finset ℕ :=
  (dy (X^9000)).filter (fun a => a.Prime ∧ Nat.Coprime a N)

def shift (N a b : ℕ) : ℤ := (N:ℤ) * ((b:ℤ)-a)
def setup (X M : ℝ) (N a b : ℕ) (Y : Finset ℕ) (g L α β : ℕ → ℂ) : Data where
  X := X
  a := a
  b := b
  A := shift N a b
  M := M
  D := ⌈3*M/X^19923⌉₊
  U := (Icc 1 ⌊2*X^10923⌋₊).filter (fun u => a*u ∈ dy (X^19923) ∧
    Int.gcd ((a*u:ℕ):ℤ) ((b:ℤ)*shift N a b) = 1)
  Y := Y
  S := (dy (X^10080)).filter (fun s => s.Prime ∧ Nat.Coprime s N ∧
    Int.gcd (s:ℤ) ((b:ℤ)*shift N a b) = 1)
  g := g
  L := L
  α := α
  β := β

def original (X M : ℝ) (N a b : ℕ) (Y : Finset ℕ) (g L α β : ℕ → ℂ) : ℂ :=
  let A := shift N a b
  ∑ q ∈ (dy (X^19923)).filter (fun q => a ∣ q),
    ∑ s ∈ (dy (X^10080)).filter (fun s => s.Prime ∧ Nat.Coprime s N ∧
        Int.gcd ((q*s : ℕ) : ℤ) ((b : ℤ)*A) = 1),
      ∑ n ∈ Y, ∑ m ∈ dy M,
        g q*L s*α n*β m*
          ((if ((q*s : ℕ) : ℤ) ∣ (b : ℤ)*n*m-A then 1 else 0) -
            (if (q : ℤ) ∣ (b : ℤ)*n*m-A then (s : ℂ)⁻¹ else 0))

end Slope
end
