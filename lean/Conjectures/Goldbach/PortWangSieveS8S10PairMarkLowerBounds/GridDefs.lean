import Mathlib

/-! Integer computations for the three lower sums. All intervals are
half-open. The subdivision unit also accommodates the four fee slices. -/
namespace PM.Grid

def K : ℕ := 30720000
def M : ℕ := 1000000*K
def Q : ℕ := 1000000000000

structure Box where
  s : ℕ
  S : ℕ
  t : ℕ
  T : ℕ
  H : ℕ

namespace Box

def h (b : Box) := 2*b.H-999800*K
def d (b : Box) := b.H-b.S-b.T-60*K
def u (b : Box) := min (359800*K) (b.d-90*K)
def low (b : Box) := 2*(246895*K-b.S)/3
def high (b : Box) := min (90000*K) (b.d/4)
def dy (b : Box) := (b.high-b.low)/4
def y (b : Box) (i : ℕ) := b.low+i*b.dy
def F (b : Box) (i : ℕ) := min (b.h-b.s) (b.d-4*b.y i) + 3072

def part (b : Box) (i : ℕ) :=
  let y := b.y i
  let F := b.F i
  (Q*M*(b.dy+3072)*F*(2005*F+9*y))/(2000*y^4)+1

def fee (b : Box) :=
  if b.t < b.h ∧ b.low ≤ b.high then b.part 0 + b.part 1 + b.part 2 + b.part 3 else 0

def lower (u : ℕ) :=
  let x := u-180000*K
  8*M*Q*x*(315*u^8 + 105*u^6*x^2 + 63*u^4*x^4 + 45*u^2*x^6 + 35*x^8)/(315*u^10)

def basic (b : Box) : Bool := decide
  (90000*K < b.s ∧ b.s < b.S ∧ b.S ≤ 155000*K ∧ b.s ≤ b.t ∧
   b.t < b.T ∧ b.T ≤ 232000*K ∧ 520000*K ≤ b.H ∧ b.H ≤ 594950*K ∧
   b.S+b.T+180150*K ≤ b.H ∧ ((b.s=b.t ∧ b.S=b.T) ∨ b.S ≤ b.t))

def small (b : Box) : Bool := decide
  (2*b.T ≤ 390625*K ∧ (b.h ≤ b.t ∨ 10*b.H ≤ 5492500*K + 3*b.s))

def extra (b : Box) : Bool := decide
  (390625*K ≤ 2*b.t ∧ 10*b.H ≤ 5492600*K + 3*b.s ∧
    b.H + (b.T + K) ≤ 819700*K ∧ (b.H + 2*(b.T + K) ≤ 999800*K ∨
      (b.H + 3*(b.T + K) ≤ 1240600*K ∧ b.H + 7*(b.T + K) ≤ 1999600*K + b.s)))

def tidy (b : Box) : Bool := decide
  ((b.h ≤ b.t ∨ 5*b.h + 2*b.S ≤ 493790*K + 5*b.s) ∧
   3*b.low = 2*(246895*K-b.S) ∧ 4*b.high = min (360000*K) b.d ∧
   4*b.dy = b.high-b.low)

def check (b : Box) := b.basic && (b.small || b.extra) && b.tidy
def score (b : Box) :=
  if b.check then
    4*(b.S-b.s)*(b.T-b.t)*(lower b.u-b.fee) /
      ((b.S+b.s)*(b.T+b.t)*(if b.s=b.t then 2 else 1))
  else 0

end Box
end PM.Grid
