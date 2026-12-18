import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccVolumeCell

open Finset OC OC.Grid
namespace Wedge717.Pack

def S : ℕ := 10000000
def base (d : ℕ) := (2^50 : ℕ) ^ (d+1)
def bot (n j : ℕ) := n * (endpoints[j]?.getD 0) / 96000
def hi (n j : ℕ) := n * (endpoints[j+1]?.getD 0)
def w (n j k : ℕ) := if bot n j ≤ k ∧ k*96000 < hi n j then S / k + 1 else 0
def lastW (d n j k : ℕ) :=
  if bot n j ≤ k ∧ (k-d)*96000 < hi n j then n*S / max (bot n j) (k-d) + 1 else 0

def code (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => code b f r + f r * b^r

def block (d n j : ℕ) := code (base d) (w n j) n
def tailBlock (d n j : ℕ) := code (base d) (lastW d n j) (n+1)

def extract (d n p : ℕ) := (p / (base d)^n) % base d

end Wedge717.Pack
