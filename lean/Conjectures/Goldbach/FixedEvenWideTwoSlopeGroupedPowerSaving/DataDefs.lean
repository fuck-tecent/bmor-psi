import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.PhaseDefs

open Finset
noncomputable section
namespace Slope

/-- Common parameters in one pair of distinct prime directions. -/
structure Data where
  X : ℝ
  a : ℕ
  b : ℕ
  A : ℤ
  M : ℝ
  D : ℕ
  U : Finset ℕ
  Y : Finset ℕ
  S : Finset ℕ
  g : ℕ → ℂ
  L : ℕ → ℂ
  α : ℕ → ℂ
  β : ℕ → ℂ

namespace Data
variable (p : Data)

def q (u : ℕ) : ℕ := p.a * u
def val (n m : ℕ) : ℤ := (p.b : ℤ) * n * m - p.A
def delta (u s n m : ℕ) : ℂ :=
  (if ((p.q u * s : ℕ) : ℤ) ∣ p.val n m then 1 else 0) -
  (if (p.q u : ℤ) ∣ p.val n m then (s : ℂ)⁻¹ else 0)
def total : ℂ := ∑ u ∈ p.U, ∑ s ∈ p.S, ∑ n ∈ p.Y, ∑ m ∈ dy p.M,
  p.g (p.q u) * p.L s * p.α n * p.β m * p.delta u s n m

def ys (u : ℕ) := p.Y.filter (fun n => (p.q u).Coprime n)
def ss (n : ℕ) := p.S.filter (fun s => ¬s ∣ n)
def m0 (u n : ℕ) : ℕ :=
  ((p.A : ZMod (p.q u)) * ((p.b : ZMod (p.q u)) * n)⁻¹).val
def d (u n : ℕ) : ℤ := p.val n (p.m0 u n) / (p.q u : ℤ)
def res (u n s : ℕ) : ℕ :=
  ((-(p.d u n : ZMod s)) * ((p.b : ZMod s) * n)⁻¹).val
def line (u n k : ℕ) : ℂ := ∑ s ∈ p.ss n, p.L s * center s (p.res u n s) k
def block (u m k : ℕ) : ℂ :=
  ∑ n ∈ (p.ys u).filter (fun n => p.m0 u n = m), p.α n * p.line u n k
def core : ℂ := ∑ u ∈ p.U, ∑ m ∈ dy p.M,
  p.g (p.q u) * p.β m * p.block u (m % p.q u) (m / p.q u)

structure OKBase (w200000 w9000 w69000 w39999 w40001 w20075 w20080 w10923 w19923 w20000 w10080 : ℝ) : Prop where
  big : 1000000 ≤ p.X
  tau : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ w200000 → (m.divisors.card:ℝ) ≤ p.X
  a_pos : 0 < p.a
  b_pos : 0 < p.b
  a_lo : w9000 < (p.a:ℝ)
  b_lo : w9000 < (p.b:ℝ)
  b_hi : (p.b:ℝ) ≤ 2*w9000
  A_ne : p.A ≠ 0
  A_hi : |(p.A:ℝ)| ≤ 4*w69000
  b_bad : ¬(p.b:ℤ) ∣ p.A
  M_lo : w39999 ≤ p.M
  M_hi : p.M ≤ w40001
  D_lo : w20075 ≤ (p.D:ℝ)
  D_hi : (p.D:ℝ) ≤ w20080
  u_range : ∀ u ∈ p.U, 0 < u ∧ (u:ℝ) ≤ 2*w10923
  q_pos : ∀ u ∈ p.U, 0 < p.q u
  q_lo : ∀ u ∈ p.U, w19923 < (p.q u:ℝ)
  q_hi : ∀ u ∈ p.U, (p.q u:ℝ) ≤ 2*w19923
  q_win : ∀ u ∈ p.U, 2*p.M ≤ (p.q u:ℝ)*p.D ∧ (p.q u:ℝ)*p.D ≤ 10*p.M
  q_b : ∀ u ∈ p.U, (p.q u).Coprime p.b
  q_A : ∀ u ∈ p.U, (p.q u).Coprime p.A.natAbs
  y_pos : ∀ y ∈ p.Y, 0 < y
  y_lo : ∀ y ∈ p.Y, w20000 < (y:ℝ)
  y_hi : ∀ y ∈ p.Y, (y:ℝ) ≤ 2*w20000
  prime : ∀ s ∈ p.S, s.Prime
  s_big : ∀ s ∈ p.S, 4 < s
  s_lo : ∀ s ∈ p.S, w10080 < (s:ℝ)
  s_hi : ∀ s ∈ p.S, (s:ℝ) ≤ 2*w10080
  s_b : ∀ s ∈ p.S, s.Coprime p.b
  s_A : ∀ s ∈ p.S, s.Coprime p.A.natAbs
  U_card : (p.U.card:ℝ) ≤ 2*w10923
  Y_card : (p.Y.card:ℝ) ≤ 2*w20000
  S_card : (p.S.card:ℝ) ≤ 2*w10080
  g_le : ∀ q, ‖p.g q‖ ≤ 1
  L_le : ∀ s, ‖p.L s‖ ≤ 1
  α_le : ∀ y, ‖p.α y‖ ≤ 1
  β_le : ∀ m, ‖p.β m‖ ≤ 1
  a_hi : (p.a:ℝ) ≤ 2*w9000

abbrev OK := p.OKBase (p.X^200000) (p.X^9000) (p.X^69000) (p.X^39999) (p.X^40001) (p.X^20075) (p.X^20080) (p.X^10923) (p.X^19923) (p.X^20000) (p.X^10080)

end Data
end Slope
end
