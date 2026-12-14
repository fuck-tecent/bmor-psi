import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Core

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Base.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

open scoped BigOperators
namespace Q27MaxCore
structure QuadParams where
  D : ℕ
  hD : 0 < D
  B : ℕ
  hB : 0 < B
  B4 : ℕ
  hB4 : 0 < B4
  b₂ : ℤ
  b₃ : ℤ
  w : ℕ → ℤ → ℂ

def QuadParams.A (P : QuadParams) := P.D
def QuadParams.b₁ (_ : QuadParams) : ℤ := 1
def QuadParams.c (_ : QuadParams) : ℤ := 0

def QuadParams.trip (P : QuadParams) : QuadParams :=
  {P with D := P.B, hD := P.hB}

theorem QuadParams.tripA (P : QuadParams) : P.trip.A = P.B := rfl

def QuadParams.trip4 (P : QuadParams) : QuadParams :=
  {P with D := P.B4, hD := P.hB4}

theorem QuadParams.trip4A (P : QuadParams) : P.trip4.A = P.B4 := rfl

noncomputable def QuadParams.f (P : QuadParams) (b : ℤ) (x : ℝ) : ℝ :=
  (P.A : ℝ) * x ^ 2 + (b : ℝ) * x

def QuadParams.fInt (P : QuadParams) (b : ℤ) (x : ℤ) : ℤ :=
  (P.A : ℤ) * x ^ 2 + b * x

def QuadParams.FInt (P : QuadParams) (x₁ x₂ x₃ : ℤ) : ℤ :=
  P.c + P.fInt P.b₁ x₁ + P.trip.fInt P.b₂ x₂ + P.trip4.fInt P.b₃ x₃

def QuadParams.W (P : QuadParams) := P.A + P.B + P.B4
def QuadParams.V (P : QuadParams) := 6 * (P.A + P.B + P.B4)
def QuadParams.lo (P : QuadParams) (T : ℕ) := 3 * P.W * T ^ 2 / 4
def QuadParams.hi (P : QuadParams) (T : ℕ) := 5 * P.W * T ^ 2

def QuadParams.U (P : QuadParams) (T : ℕ) : ℕ :=
  P.V * T ^ 2

noncomputable def L (T : ℕ) : ℝ :=
  Real.log (2 * (T : ℝ))

noncomputable def Qcut (T : ℕ) : ℕ :=
  Nat.floor ((L T) ^ 20)

noncomputable def Δ (T : ℕ) : ℝ :=
  (L T) ^ 20 / ((T : ℝ) ^ 2)

noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

noncomputable def QuadParams.S (P : QuadParams) (b : ℤ) (T : ℕ) (α : ℝ) : ℂ :=
  ∑ t ∈ Finset.Ioc (T : ℤ) (2 * (T : ℤ)), e (α * (P.fInt b t : ℝ))

noncomputable def QuadParams.Psum (P : QuadParams) (T : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (0 : ℤ) ((P.U T : ℕ) : ℤ), P.w T n * e (-(n : ℝ) * α)

noncomputable def QuadParams.Gsum (P : QuadParams) (b : ℤ) (a q : ℕ) : ℂ :=
  ∑ r ∈ Finset.range q, e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / (q : ℝ))

noncomputable def QuadParams.Iint (P : QuadParams) (b : ℤ) (T : ℕ) (β : ℝ) : ℂ :=
  ∫ x in (T : ℝ)..(2 * (T : ℝ)), e (β * P.f b x)

noncomputable def QuadParams.Jint (P : QuadParams) (T : ℕ) (β : ℝ) : ℂ :=
  ∫ t in ((P.lo T : ℕ) : ℝ)..((P.hi T : ℕ) : ℝ), e (-β * t)

def QuadParams.Bounded (P : QuadParams) (T : ℕ) : Prop :=
  ∀ n ∈ Finset.Icc (0 : ℤ) ((P.U T : ℕ) : ℤ), ‖P.w T n‖ ≤ L T ^ 3

noncomputable def QuadParams.cq (P : QuadParams) (M : ℕ → ℕ → ℂ) (q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    M q a * P.Gsum P.b₁ a q * P.trip.Gsum P.b₂ a q * P.trip4.Gsum P.b₃ a q / ((q:ℂ)^3)

noncomputable def QuadParams.integrand (P : QuadParams) (T : ℕ) (α : ℝ) : ℂ :=
  e ((P.c : ℝ) * α) * P.S P.b₁ T α * P.trip.S P.b₂ T α * P.trip4.S P.b₃ T α * P.Psum T α

noncomputable def QuadParams.Rcount (P : QuadParams) (T : ℕ) : ℂ :=
  ∫ α in (-2 * Δ T)..(1 - 2 * Δ T), P.integrand T α

noncomputable def QuadParams.archMain (P : QuadParams) (T : ℕ) : ℂ :=
  ∫ β in (-Δ T)..(Δ T),
    e ((P.c : ℝ) * β) * P.Iint P.b₁ T β * P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β

noncomputable def majorArc (T a q : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - Δ T) ((a : ℝ) / (q : ℝ) + Δ T)

noncomputable def majorSet (T : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (Qcut T),
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), majorArc T a q

end Q27MaxCore

namespace Q27
open Q27MaxCore
def Params.plan (P : Params) (w : ℕ → ℤ → ℂ) : QuadParams :=
  ⟨P.a, P.ha, P.b, P.hb, P.b4, P.hb4, P.b₂, P.b₃, w⟩
def Params.W (P : Params) := P.a + P.b + P.b4
def Params.lo (P : Params) (T : ℕ) := 3 * P.W * T ^ 2 / 4
def Params.hi (P : Params) (T : ℕ) := 5 * P.W * T ^ 2
def Params.g (P : Params) (t : ℤ) : ℤ := P.d*t^2 + P.bt*t

noncomputable def H (T : ℕ) : ℕ := ⌊L T ^ 1000⌋₊
noncomputable def θ (n : ℤ) : ℝ := if n.natAbs.Prime then Real.log (n.natAbs:ℝ) else 0

end Q27
