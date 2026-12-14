import Mathlib

open scoped BigOperators

namespace MaxCore

structure QuadParams where
  D : ℕ
  hD : 0 < D
  h3 : 3 ∣ D
  b₁ : ℤ
  b₂ : ℤ
  b₃ : ℤ
  c : ℤ
  hc : 0 < c
  hcop : ∀ p : ℕ, p.Prime → p ∣ 4 * D → ¬ ((p : ℤ) ∣ c)
  hb_even : (2 : ℤ) ∣ b₁ ∧ (2 : ℤ) ∣ b₂ ∧ (2 : ℤ) ∣ b₃

def QuadParams.A (P : QuadParams) : ℕ := 4 * P.D

def QuadParams.trip (P : QuadParams) : QuadParams :=
  { P with D := 3 * P.D
           hD := Nat.mul_pos (by decide) P.hD
           h3 := dvd_mul_right _ _
           hcop := by
             intro p hp hd
             apply P.hcop p hp
             rw [show 4 * (3 * P.D) = 3 * (4 * P.D) by ring] at hd
             rcases hp.dvd_mul.mp hd with h | h
             · exact h.trans (P.h3.trans (dvd_mul_left _ _))
             · exact h }

theorem QuadParams.tripA (P : QuadParams) : P.trip.A = 3 * P.A := by
  simp only [QuadParams.trip, QuadParams.A]
  ring

noncomputable def QuadParams.f (P : QuadParams) (b : ℤ) (x : ℝ) : ℝ :=
  (P.A : ℝ) * x ^ 2 + (b : ℝ) * x

def QuadParams.fInt (P : QuadParams) (b : ℤ) (x : ℤ) : ℤ :=
  (P.A : ℤ) * x ^ 2 + b * x

def QuadParams.FInt (P : QuadParams) (x₁ x₂ x₃ : ℤ) : ℤ :=
  P.c + P.fInt P.b₁ x₁ + P.trip.fInt P.b₂ x₂ + P.trip.fInt P.b₃ x₃

def QuadParams.V (P : QuadParams) : ℕ :=
  30 * P.A + 10 * (1 + P.c.natAbs + P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs)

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
  ∑ p ∈ (Finset.Iic (P.U T)).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * e (-(p : ℝ) * α)

noncomputable def QuadParams.Gsum (P : QuadParams) (b : ℤ) (a q : ℕ) : ℂ :=
  ∑ r ∈ Finset.range q, e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / (q : ℝ))

noncomputable def QuadParams.Iint (P : QuadParams) (b : ℤ) (T : ℕ) (β : ℝ) : ℂ :=
  ∫ x in (T : ℝ)..(2 * (T : ℝ)), e (β * P.f b x)

noncomputable def QuadParams.Jint (P : QuadParams) (T : ℕ) (β : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..((P.U T : ℕ) : ℝ), e (-β * t)

noncomputable def QuadParams.cq (P : QuadParams) (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) /
    ((Nat.totient q : ℂ) * ((q : ℂ) ^ 3)) *
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      e ((a : ℝ) * (P.c : ℝ) / (q : ℝ)) *
        P.Gsum P.b₁ a q * P.trip.Gsum P.b₂ a q * P.trip.Gsum P.b₃ a q

noncomputable def QuadParams.integrand (P : QuadParams) (T : ℕ) (α : ℝ) : ℂ :=
  e ((P.c : ℝ) * α) * P.S P.b₁ T α * P.trip.S P.b₂ T α * P.trip.S P.b₃ T α * P.Psum T α

noncomputable def QuadParams.Rcount (P : QuadParams) (T : ℕ) : ℂ :=
  ∫ α in (-2 * Δ T)..(1 - 2 * Δ T), P.integrand T α

noncomputable def QuadParams.archMain (P : QuadParams) (T : ℕ) : ℂ :=
  ∫ β in (-Δ T)..(Δ T),
    e ((P.c : ℝ) * β) * P.Iint P.b₁ T β * P.trip.Iint P.b₂ T β * P.trip.Iint P.b₃ T β * P.Jint T β

noncomputable def majorArc (T a q : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - Δ T) ((a : ℝ) / (q : ℝ) + Δ T)

noncomputable def majorSet (T : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (Qcut T),
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), majorArc T a q

end MaxCore
