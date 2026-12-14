import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

/- The three stages of the box argument. In the last two stages, a short
translated block of consecutive steps replaces independent sampling. -/

namespace GBDiag.Schedule
open Finset
noncomputable section

abbrev Sample := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

def space (Z Y P Q : ℕ) : Finset Sample :=
  (rad Z ×ˢ rad Y) ×ˢ ((seg P ×ˢ seg P) ×ˢ (seg Q ×ˢ seg Q))

def u (j a : ℕ) (s : Sample) : ℤ :=
  (a : ℤ) * (if j = 1 then 1 else s.1.1) * (s.2.1.2 - s.2.1.1)

def v (j b : ℕ) (s : Sample) : ℤ :=
  (b : ℤ) * (if j = 3 then s.1.2 else 1) * (s.2.2.2 - s.2.2.1)

def step (j : ℕ) (s : Sample) (i : ℕ) : ℤ :=
  (i : ℤ) * (if j = 3 then s.1.1 else 1) + s.1.2

def k (j C : ℕ) (s : Sample) (i : ℕ) : ℤ :=
  (C : ℤ) * step j s i

def disc (j a b C B : ℕ) (s : Sample) : ℤ :=
  u j a s * v j b s * (u j a s - v j b s) * (u j a s + v j b s) *
    ∏ i ∈ band B, k j C s i

def Regular (j a b C B : ℕ) (s : Sample) : Prop :=
  s.1.1 ≠ 0 ∧ s.1.2 ≠ 0 ∧ disc j a b C B s ≠ 0

def Wide (j B Y : ℕ) (s : Sample) : Prop :=
  s.1.1.gcd s.1.2 ≤ B^2 ∧ ∀ i ∈ band B, Y ≤ B^4 * (step j s i).natAbs

structure Scales (B H Y C N M L m : ℕ) : Prop where
  short : 4 * C * Y * B ≤ N
  support : 4 * C * Y * N ≤ 100 * H
  spread : B^5 * (L * M) ≤ C * Y * N
  error : (H : ℝ) * (m : ℝ)^(1/2 : ℝ) * B ≤ (N : ℝ)^2
  length : L * M ≤ H
  div : ∀ d : ℕ, 0 < d → d ≤ C * B * (B^2) → d ∣ L

end
end GBDiag.Schedule
