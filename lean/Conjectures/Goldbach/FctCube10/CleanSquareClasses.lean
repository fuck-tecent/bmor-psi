import Mathlib.GroupTheory.QuotientGroup.Basic

/- Square classes used by the Cube10 arithmetic tests.
   All quotient constructions here are over Mathlib's ordinary power homomorphism. -/
namespace Units

abbrev ModPow (R : Type*) [CommMonoid R] (n : ℕ) :=
  Rˣ ⧸ (powMonoidHom n : Rˣ →* Rˣ).range

namespace ModPow

variable {R S : Type*} [CommMonoid R] [CommMonoid S]
variable {n : ℕ} {x y : Rˣ}

theorem pow_eq_one (q : ModPow R n) : q ^ n = 1 := by
  induction q using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨u, rfl⟩

theorem mk_eq_mk_iff :
    (x : ModPow R n) = y ↔ ∃ a : Rˣ, x = y * a ^ n := by
  rw [eq_comm]
  change QuotientGroup.mk' _ y = QuotientGroup.mk' _ x ↔ _
  rw [QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, h⟩
    exact ⟨a, h.symm⟩
  · rintro ⟨a, h⟩
    exact ⟨a ^ n, ⟨a, rfl⟩, h.symm⟩

theorem mk_eq_mk_iff_exists_eq_mul_pow :
    (x : ModPow R 2) = y ↔ ∃ a : R, (x : R) = (y : R) * a ^ 2 := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, ha⟩
    have hprod : IsUnit ((y : R) * a ^ 2) := ha ▸ x.isUnit
    have h : IsUnit a := (isUnit_pow_iff (by decide : 2 ≠ (0 : ℕ))).mp
      (isUnit_of_mul_isUnit_right hprod)
    exact ⟨h.unit, Units.ext (by rw [Units.val_mul, Units.val_pow_eq_pow_val, h.unit_spec, ha])⟩

theorem mk_eq_one_iff_exists_val_eq_pow :
    (x : ModPow R 2) = 1 ↔ ∃ a : R, (x : R) = a ^ 2 := by
  simpa only [QuotientGroup.mk_one, Units.val_one, one_mul] using
    (mk_eq_mk_iff_exists_eq_mul_pow (x := x) (y := 1))

theorem mk_eq_one_iff_isSquare :
    (x : ModPow R 2) = 1 ↔ IsSquare (x : R) := by
  rw [mk_eq_one_iff_exists_val_eq_pow, isSquare_iff_exists_sq]

theorem mk_eq_mk_iff_isSquare_mul :
    (x : ModPow R 2) = y ↔ IsSquare ((x : R) * (y : R)) := by
  change _ ↔ IsSquare ((x * y : Rˣ) : R)
  rw [← mk_eq_one_iff_isSquare, QuotientGroup.mk_mul]
  have h : (y : ModPow R 2) * y = 1 := by
    rw [← pow_two, pow_eq_one]
  exact ⟨fun he => by rw [he, h], fun hp => mul_right_cancel (hp.trans h.symm)⟩

def map (f : R →* S) (n : ℕ) : ModPow R n →* ModPow S n :=
  QuotientGroup.map _ _ (Units.map f) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨Units.map f a, (map_pow (Units.map f) a n).symm⟩)

theorem map_mk (f : R →* S) (n : ℕ) (u : Rˣ) :
    map f n (u : ModPow R n) = (Units.map f u : ModPow S n) := rfl

def congr (e : R ≃* S) (n : ℕ) : ModPow R n ≃* ModPow S n :=
  QuotientGroup.congr _ _ (Units.mapEquiv e) (by
    ext b
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨Units.mapEquiv e a, (map_pow (Units.mapEquiv e) a n).symm⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨a, rfl⟩ := (Units.mapEquiv e).surjective b
      exact ⟨a ^ n, ⟨a, rfl⟩, map_pow (Units.mapEquiv e) a n⟩)

theorem congr_mk (e : R ≃* S) (n : ℕ) (u : Rˣ) :
    congr e n (u : ModPow R n) = (Units.mapEquiv e u : ModPow S n) := rfl

end ModPow
end Units
