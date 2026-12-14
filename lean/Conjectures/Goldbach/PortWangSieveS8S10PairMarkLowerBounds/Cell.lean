import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Marks

/-! Fixed exponent windows for the two distinguished primes. The level of
the lower sieve is constant throughout each rectangle. -/

noncomputable section
namespace PM

structure Cell where
  s : ℝ
  S : ℝ
  t : ℝ
  T : ℝ
  H : ℝ

namespace Cell

def h (c : Cell) : ℝ := 2*c.H - 0.9998
def R (c : Cell) : ℝ := c.H - c.S - c.T - 0.00001
def d (c : Cell) : ℝ := c.H - c.S - c.T - 0.00006
def level (c : Cell) (N : ℕ) : ℕ := ⌊(N:ℝ)^c.d⌋₊
def left (c : Cell) (N : ℕ) := WangS4.marks N c.s c.S
def right (c : Cell) (N : ℕ) := WangS4.marks N c.t c.T
def bad (c : Cell) (x y : ℝ) : Prop :=
  c.t < c.h ∧ 0.2469 < c.S + 0.000001 + 1.5*y ∧ c.R - x - 3*y < c.h - c.s
def pass (c : Cell) (A : Multiset ℝ) : Prop :=
  ∀ x y : ℝ, y ≤ x → A = {x,y} → ¬ c.bad x y

structure Valid (c : Cell) : Prop where
  slo : 0.09 < c.s
  sS : c.s < c.S
  shi : c.S ≤ 0.155
  st : c.s ≤ c.t
  tT : c.t < c.T
  thi : c.T ≤ 0.232
  hlo : 0.52 ≤ c.H
  hhi : c.H ≤ 0.59495
  dpos : 0.18 < c.d
  sep : (c.s = c.t ∧ c.S = c.T) ∨ c.S ≤ c.t

structure Double (c : Cell) : Prop where
  split : c.T ≤ 0.1953125 ∨ (c.h ≤ c.t ∧ c.T+(c.H+0.00002-0.495)/2 ≤ 0.246899)
  small : c.t < c.h → c.H ≤ 0.54925+0.30*c.s

structure Single (c : Cell) : Prop where
  lo : 0.168 ≤ c.t
  hi : c.T + 0.000001 ≤ 0.228
  cap : c.H ≤ 0.582
  bound : c.T + 0.000001 + 2*(2*(c.H+0.00002)-1) ≤ 2*0.24893

end Cell
end PM
end
