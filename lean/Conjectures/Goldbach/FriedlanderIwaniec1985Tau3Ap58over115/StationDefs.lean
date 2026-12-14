import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCubic

/-!
# Local phases for prime powers

For the two exponential sums of Heath-Brown, *The divisor function d₃(n) in
arithmetic progressions*, Acta Arith. 47 (1986), pp. 35–40, we use multiplicative
coordinates on the group of units. The mixed difference of the quadratic term
is defined without division by two.
-/

noncomputable section
namespace Dwork.Tau.Station
open Finset

structure Layer (q m l : ℕ) : Prop where
  eqn : q = m * m * l
  dvd : l ∣ m

variable {q m l n : ℕ}

def kPhase (t : ZMod q) (x : Fin 2 → (ZMod q)ˣ) : ZMod q :=
  (x 0).val + (x 1).val + t * ((x 0 * x 1)⁻¹).val

def kGrad (t : ZMod q) (x : Fin 2 → (ZMod q)ˣ) : Fin 2 → ZMod q :=
  let a := t * ((x 0 * x 1)⁻¹).val
  ![(x 0).val - a, (x 1).val - a]

def kHess (t : ZMod q) (x : Fin 2 → (ZMod q)ˣ) (z : Fin 2 → ZMod q) : Fin 2 → ZMod q :=
  let a := t * ((x 0 * x 1)⁻¹).val
  ![a * (2 * z 0 + z 1), a * (z 0 + 2 * z 1)]

def sPhase (k t₁ t₂ : ZMod q) (x : Fin 5 → (ZMod q)ˣ) : ZMod q :=
  (x 0).val + (x 1).val - (x 2).val - (x 3).val +
    (x 4).val * (k + t₁ * ((x 0 * x 1)⁻¹).val - t₂ * ((x 2 * x 3)⁻¹).val)

def sGrad (k t₁ t₂ : ZMod q) (x : Fin 5 → (ZMod q)ˣ) : Fin 5 → ZMod q :=
  let a := t₁ * (x 4).val * ((x 0 * x 1)⁻¹).val
  let b := t₂ * (x 4).val * ((x 2 * x 3)⁻¹).val
  ![(x 0).val - a, (x 1).val - a, b - (x 2).val, b - (x 3).val, k * (x 4).val + a - b]

def sHess (t₁ t₂ : ZMod q) (x : Fin 5 → (ZMod q)ˣ) (z : Fin 5 → ZMod q) :
    Fin 5 → ZMod q :=
  let a := t₁ * (x 4).val * ((x 0 * x 1)⁻¹).val
  let b := t₂ * (x 4).val * ((x 2 * x 3)⁻¹).val
  ![a * (2 * z 0 + z 1 - z 4), a * (z 0 + 2 * z 1 - z 4),
    -b * (2 * z 2 + z 3 - z 4), -b * (z 2 + 2 * z 3 - z 4),
    -a * (z 0 + z 1) + b * (z 2 + z 3)]

theorem Layer.zero (h : Layer q m l) : (m : ZMod q) * m * l = 0 := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← h.eqn, ZMod.natCast_self]

theorem Layer.cube (h : Layer q m l) : (m : ZMod q) ^ 3 = 0 := by
  obtain ⟨a, ha⟩ := h.dvd
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  refine ⟨a, ?_⟩
  rw [h.eqn, pow_succ, pow_two, mul_assoc (m*m), ← ha]

private def stepUnit (h : Layer q m l) (u : ZMod q) : (ZMod q)ˣ :=
  ⟨1 + m * u, 1 - m * u + (m : ZMod q)^2 * u^2,
    by linear_combination u^3 * h.cube,
    by linear_combination u^3 * h.cube⟩

def shift (h : Layer q m l) (x : Fin n → (ZMod q)ˣ) (u : Fin n → ZMod q) :
    Fin n → (ZMod q)ˣ := fun i => x i * stepUnit h (u i)

theorem shift_val (h : Layer q m l) (x : Fin n → (ZMod q)ˣ) (u : Fin n → ZMod q)
    (i : Fin n) : (shift h x u i).val = (x i).val * (1 + m * u i) := rfl

theorem shift_inv (h : Layer q m l) (x : Fin n → (ZMod q)ˣ) (u : Fin n → ZMod q)
    (i : Fin n) : ((shift h x u i)⁻¹).val =
      ((x i)⁻¹).val * (1 - m * u i + (m : ZMod q)^2 * u i ^ 2) := by
  rw [shift, mul_inv]
  rfl

theorem sum_shift [NeZero q] (h : Layer q m l) (u : Fin n → ZMod q)
    (f : (Fin n → (ZMod q)ˣ) → ℂ) : ∑ x, f (shift h x u) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.mulRight (fun i => stepUnit h (u i))) f

structure Jet (h : Layer q m l) (F : (Fin n → (ZMod q)ˣ) → ZMod q)
    (G : (Fin n → (ZMod q)ˣ) → Fin n → ZMod q)
    (H : (Fin n → (ZMod q)ˣ) → (Fin n → ZMod q) → Fin n → ZMod q) : Prop where
  first : ∀ x u (i : Fin n),
    F (shift h x (u + Pi.single i (l : ZMod q))) - F (shift h x u) =
      (m : ZMod q) * l * G x i
  second : ∀ x u z (i : Fin n),
    F (shift h x (u + z + Pi.single i 1)) - F (shift h x (u + Pi.single i 1)) -
      F (shift h x (u + z)) + F (shift h x u) = (m : ZMod q)^2 * H x z i

end Dwork.Tau.Station
