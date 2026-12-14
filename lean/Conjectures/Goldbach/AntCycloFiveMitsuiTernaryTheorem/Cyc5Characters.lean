import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared

/-!
# Finite Quotient Rings, Dirichlet Characters, and 3-Parameter Hecke Grossencharaktere on `Cyc5`

Self-contained character foundation for Pillar 3 of Mitsui's ternary Goldbach theorem in `ℤ[ζ₅]`:
* Concrete quotient ring `hecke_Mod q` (`Cyc5 / (q)`) with `CommRing`, `Fintype`, and unit count
  `Fintype.card (hecke_Mod q)ˣ = cTotientNat q`.
* Finite Dirichlet characters `hecke_Char q := MulChar (hecke_Mod q) ℂ` with cardinality,
  orthogonality in both directions, conjugation, and quadratic character characterization.
* 3-parameter associate-invariant Hecke Grossencharaktere `hecke_grossen q χ m k1 k2`
  compatible with `χ` on the full unit group `⟨-ζ, φ⟩`, with Fourier representation on the
  fundamental domain, conjugation/squaring closure, and exact triviality characterization.
-/

namespace Cyc5Mitsui

open Complex Real Finset

/-! ### Section 1: Concrete Quotient Ring `hecke_Mod q ≅ Cyc5 / (q)` -/

/-- Concrete 4-tuple model of the quotient ring `Cyc5 / (q)` over `ZMod q`. -/
structure hecke_Mod (q : ℕ) where
  c0 : ZMod q
  c1 : ZMod q
  c2 : ZMod q
  c3 : ZMod q
  deriving DecidableEq

namespace hecke_Mod

lemma ext {q : ℕ} {x y : hecke_Mod q} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp only [hecke_Mod.mk.injEq]; exact ⟨h0, h1, h2, h3⟩

def zero (q : ℕ) : hecke_Mod q := ⟨0, 0, 0, 0⟩
def one (q : ℕ) : hecke_Mod q := ⟨1, 0, 0, 0⟩

def add {q : ℕ} (x y : hecke_Mod q) : hecke_Mod q :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def neg {q : ℕ} (x : hecke_Mod q) : hecke_Mod q :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

def sub {q : ℕ} (x y : hecke_Mod q) : hecke_Mod q :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

def mul {q : ℕ} (x y : hecke_Mod q) : hecke_Mod q :=
  let s4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  ⟨x.c0 * y.c0 + (x.c2 * y.c3 + x.c3 * y.c2) - s4,
   (x.c0 * y.c1 + x.c1 * y.c0) + x.c3 * y.c3 - s4,
   (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0) - s4,
   (x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0) - s4⟩

instance (q : ℕ) : Zero (hecke_Mod q) := ⟨zero q⟩
instance (q : ℕ) : One (hecke_Mod q) := ⟨one q⟩
instance (q : ℕ) : Add (hecke_Mod q) := ⟨add⟩
instance (q : ℕ) : Neg (hecke_Mod q) := ⟨neg⟩
instance (q : ℕ) : Sub (hecke_Mod q) := ⟨sub⟩
instance (q : ℕ) : Mul (hecke_Mod q) := ⟨mul⟩
instance (q : ℕ) : NatCast (hecke_Mod q) := ⟨fun n => ⟨(n : ZMod q), 0, 0, 0⟩⟩
instance (q : ℕ) : IntCast (hecke_Mod q) := ⟨fun n => ⟨(n : ZMod q), 0, 0, 0⟩⟩

@[simp] lemma zero_c0 (q : ℕ) : (0 : hecke_Mod q).c0 = 0 := rfl
@[simp] lemma zero_c1 (q : ℕ) : (0 : hecke_Mod q).c1 = 0 := rfl
@[simp] lemma zero_c2 (q : ℕ) : (0 : hecke_Mod q).c2 = 0 := rfl
@[simp] lemma zero_c3 (q : ℕ) : (0 : hecke_Mod q).c3 = 0 := rfl
@[simp] lemma one_c0 (q : ℕ) : (1 : hecke_Mod q).c0 = 1 := rfl
@[simp] lemma one_c1 (q : ℕ) : (1 : hecke_Mod q).c1 = 0 := rfl
@[simp] lemma one_c2 (q : ℕ) : (1 : hecke_Mod q).c2 = 0 := rfl
@[simp] lemma one_c3 (q : ℕ) : (1 : hecke_Mod q).c3 = 0 := rfl
@[simp] lemma add_c0 {q : ℕ} (x y : hecke_Mod q) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 {q : ℕ} (x y : hecke_Mod q) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 {q : ℕ} (x y : hecke_Mod q) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 {q : ℕ} (x y : hecke_Mod q) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma neg_c0 {q : ℕ} (x : hecke_Mod q) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 {q : ℕ} (x : hecke_Mod q) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 {q : ℕ} (x : hecke_Mod q) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 {q : ℕ} (x : hecke_Mod q) : (-x).c3 = -x.c3 := rfl
@[simp] lemma sub_c0 {q : ℕ} (x y : hecke_Mod q) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 {q : ℕ} (x y : hecke_Mod q) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 {q : ℕ} (x y : hecke_Mod q) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 {q : ℕ} (x y : hecke_Mod q) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] lemma natCast_c0 (q n : ℕ) : ((n : hecke_Mod q)).c0 = (n : ZMod q) := rfl
@[simp] lemma natCast_c1 (q n : ℕ) : ((n : hecke_Mod q)).c1 = 0 := rfl
@[simp] lemma natCast_c2 (q n : ℕ) : ((n : hecke_Mod q)).c2 = 0 := rfl
@[simp] lemma natCast_c3 (q n : ℕ) : ((n : hecke_Mod q)).c3 = 0 := rfl
@[simp] lemma intCast_c0 (q : ℕ) (n : ℤ) : ((n : hecke_Mod q)).c0 = (n : ZMod q) := rfl
@[simp] lemma intCast_c1 (q : ℕ) (n : ℤ) : ((n : hecke_Mod q)).c1 = 0 := rfl
@[simp] lemma intCast_c2 (q : ℕ) (n : ℤ) : ((n : hecke_Mod q)).c2 = 0 := rfl
@[simp] lemma intCast_c3 (q : ℕ) (n : ℤ) : ((n : hecke_Mod q)).c3 = 0 := rfl

lemma mul_c0 {q : ℕ} (x y : hecke_Mod q) :
    (x * y).c0 = x.c0 * y.c0 + x.c2 * y.c3 + x.c3 * y.c2 -
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := by
  show x.c0 * y.c0 + (x.c2 * y.c3 + x.c3 * y.c2) -
    (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) = _
  ring

lemma mul_c1 {q : ℕ} (x y : hecke_Mod q) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + x.c3 * y.c3 -
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := by
  show (x.c0 * y.c1 + x.c1 * y.c0) + x.c3 * y.c3 -
    (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) = _
  ring

lemma mul_c2 {q : ℕ} (x y : hecke_Mod q) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 -
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl

lemma mul_c3 {q : ℕ} (x y : hecke_Mod q) :
    (x * y).c3 = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 -
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl

instance (q : ℕ) : CommRing (hecke_Mod q) := {
  zero_add := fun a => by apply hecke_Mod.ext <;> simp only [add_c0, add_c1, add_c2, add_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring, add_assoc := fun a b c => by apply hecke_Mod.ext <;> simp only [add_c0, add_c1, add_c2, add_c3] <;> ring, add_zero := fun a => by apply hecke_Mod.ext <;> simp only [add_c0, add_c1, add_c2, add_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring, add_comm := fun a b => by apply hecke_Mod.ext <;> simp only [add_c0, add_c1, add_c2, add_c3] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun a => by apply hecke_Mod.ext <;> simp only [add_c0, add_c1, add_c2, add_c3, neg_c0, neg_c1, neg_c2, neg_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring
  sub_eq_add_neg := fun a b => by apply hecke_Mod.ext <;> simp only [sub_c0, sub_c1, sub_c2, sub_c3, add_c0, add_c1, add_c2, add_c3, neg_c0, neg_c1, neg_c2, neg_c3] <;> ring
  mul_assoc := fun a b c => by apply hecke_Mod.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  one_mul := fun a => by apply hecke_Mod.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, one_c0, one_c1, one_c2, one_c3] <;> ring
  mul_one := fun a => by apply hecke_Mod.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, one_c0, one_c1, one_c2, one_c3] <;> ring
  left_distrib := fun a b c => by apply hecke_Mod.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, add_c0, add_c1, add_c2, add_c3] <;> ring
  right_distrib := fun a b c => by apply hecke_Mod.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, add_c0, add_c1, add_c2, add_c3] <;> ring
  zero_mul := fun a => by apply hecke_Mod.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring
  mul_zero := fun a => by apply hecke_Mod.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring
  mul_comm := fun a b => by apply hecke_Mod.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  natCast_zero := by apply hecke_Mod.ext <;> simp
  natCast_succ := fun n => by apply hecke_Mod.ext <;> simp
  intCast_ofNat := fun n => by apply hecke_Mod.ext <;> simp
  intCast_negSucc := fun n => by apply hecke_Mod.ext <;> simp
}

end hecke_Mod

/-- Coordinate equivalence between `hecke_Mod q` and `(ZMod q)^4`. -/
def hecke_modEquiv (q : ℕ) :
    hecke_Mod q ≃ ((ZMod q × ZMod q) × ZMod q) × ZMod q where
  toFun a := (((a.c0, a.c1), a.c2), a.c3)
  invFun p := ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by rcases p with ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩; rfl

instance hecke_fintypeMod (q : ℕ) [NeZero q] : Fintype (hecke_Mod q) :=
  Fintype.ofEquiv _ (hecke_modEquiv q).symm

lemma hecke_card_mod (q : ℕ) [NeZero q] : Fintype.card (hecke_Mod q) = q ^ 4 := by
  rw [Fintype.card_congr (hecke_modEquiv q)]
  simp only [Fintype.card_prod, ZMod.card]
  ring

/-- Canonical reduction ring homomorphism `Cyc5 →+* hecke_Mod q`. -/
def hecke_toMod (q : ℕ) : Cyc5 →+* hecke_Mod q where
  toFun x := ⟨(x.c0 : ZMod q), (x.c1 : ZMod q), (x.c2 : ZMod q), (x.c3 : ZMod q)⟩
  map_one' := by apply hecke_Mod.ext <;> simp
  map_zero' := by apply hecke_Mod.ext <;> simp
  map_add' x y := by apply hecke_Mod.ext <;> simp
  map_mul' x y := by
    apply hecke_Mod.ext
    · simp only [Cyc5.mul_c0, hecke_Mod.mul_c0, Int.cast_sub, Int.cast_add, Int.cast_mul]
    · simp only [Cyc5.mul_c1, hecke_Mod.mul_c1, Int.cast_sub, Int.cast_add, Int.cast_mul]
    · simp only [Cyc5.mul_c2, hecke_Mod.mul_c2, Int.cast_sub, Int.cast_add, Int.cast_mul]
    · simp only [Cyc5.mul_c3, hecke_Mod.mul_c3, Int.cast_sub, Int.cast_add, Int.cast_mul]

lemma hecke_toMod_surjective (q : ℕ) : Function.Surjective (hecke_toMod q) := by
  intro a
  rcases ZMod.intCast_surjective a.c0 with ⟨x0, hx0⟩
  rcases ZMod.intCast_surjective a.c1 with ⟨x1, hx1⟩
  rcases ZMod.intCast_surjective a.c2 with ⟨x2, hx2⟩
  rcases ZMod.intCast_surjective a.c3 with ⟨x3, hx3⟩
  refine ⟨⟨x0, x1, x2, x3⟩, ?_⟩
  apply hecke_Mod.ext <;> assumption

lemma hecke_toMod_eq_zero_iff (q : ℕ) (x : Cyc5) :
    hecke_toMod q x = 0 ↔ (q : Cyc5) ∣ x := by
  rw [natCast_dvd_iff]
  constructor
  · intro h
    have h0 : (x.c0 : ZMod q) = 0 := congrArg hecke_Mod.c0 h
    have h1 : (x.c1 : ZMod q) = 0 := congrArg hecke_Mod.c1 h
    have h2 : (x.c2 : ZMod q) = 0 := congrArg hecke_Mod.c2 h
    have h3 : (x.c3 : ZMod q) = 0 := congrArg hecke_Mod.c3 h
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x.c0 q).mp h0,
           (ZMod.intCast_zmod_eq_zero_iff_dvd x.c1 q).mp h1,
           (ZMod.intCast_zmod_eq_zero_iff_dvd x.c2 q).mp h2,
           (ZMod.intCast_zmod_eq_zero_iff_dvd x.c3 q).mp h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    apply hecke_Mod.ext
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd x.c0 q).mpr h0
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd x.c1 q).mpr h1
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd x.c2 q).mpr h2
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd x.c3 q).mpr h3

lemma hecke_toMod_eq_iff (q : ℕ) (x y : Cyc5) :
    hecke_toMod q x = hecke_toMod q y ↔ (q : Cyc5) ∣ (x - y) := by
  rw [← sub_eq_zero, ← map_sub, hecke_toMod_eq_zero_iff]

lemma hecke_toMod_natCast_self (q : ℕ) : hecke_toMod q (q : Cyc5) = 0 :=
  (hecke_toMod_eq_zero_iff q (q : Cyc5)).mpr dvd_rfl

lemma hecke_isUnit_toMod_iff (q : ℕ) (x : Cyc5) :
    IsUnit (hecke_toMod q x) ↔ IsCoprime x (q : Cyc5) := by
  constructor
  · intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
    rcases hecke_toMod_surjective q v with ⟨a, rfl⟩
    have h0 : hecke_toMod q (a * x - 1) = 0 := by
      rw [map_sub, map_mul, map_one, mul_comm, hv, sub_self]
    rcases (hecke_toMod_eq_zero_iff q (a * x - 1)).mp h0 with ⟨c, hc⟩
    refine ⟨a, -c, ?_⟩
    linear_combination hc
  · rintro ⟨a, b, hab⟩
    have h := congrArg (hecke_toMod q) hab
    rw [map_add, map_mul, map_mul, map_one, hecke_toMod_natCast_self, mul_zero, add_zero] at h
    exact isUnit_iff_exists_inv.mpr ⟨hecke_toMod q a, by rw [mul_comm]; exact h⟩

/-- Standard complete residue system `[0, q)^4` in `Cyc5` modulo `(q)`. -/
def hecke_completeRep (q : ℕ) : Finset Cyc5 :=
  (((Finset.range q ×ˢ Finset.range q) ×ˢ Finset.range q) ×ˢ Finset.range q).image
    fun p => ⟨(p.1.1.1 : ℤ), (p.1.1.2 : ℤ), (p.1.2 : ℤ), (p.2 : ℤ)⟩

lemma hecke_card_completeRep (q : ℕ) : (hecke_completeRep q).card = q ^ 4 := by
  unfold hecke_completeRep
  rw [Finset.card_image_of_injective]
  · simp only [Finset.card_product, Finset.card_range]; ring
  · rintro ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ h
    simp only [Cyc5.mk.injEq, Nat.cast_inj] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl

lemma hecke_sum_completeRep (q : ℕ) [NeZero q] (f : hecke_Mod q → ℂ) :
    ∑ x ∈ hecke_completeRep q, f (hecke_toMod q x) = ∑ a : hecke_Mod q, f a := by
  refine Finset.sum_bij (fun x _ => hecke_toMod q x) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x hx y hy hxy
    simp only [hecke_completeRep, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hy
    rcases hx with ⟨⟨⟨⟨x0, x1⟩, x2⟩, x3⟩, ⟨⟨⟨hx0, hx1⟩, hx2⟩, hx3⟩, rfl⟩
    rcases hy with ⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, ⟨⟨⟨hy0, hy1⟩, hy2⟩, hy3⟩, rfl⟩
    have hc0 : (x0 : ZMod q) = (y0 : ZMod q) := by simpa [hecke_toMod] using congrArg hecke_Mod.c0 hxy
    have hc1 : (x1 : ZMod q) = (y1 : ZMod q) := by simpa [hecke_toMod] using congrArg hecke_Mod.c1 hxy
    have hc2 : (x2 : ZMod q) = (y2 : ZMod q) := by simpa [hecke_toMod] using congrArg hecke_Mod.c2 hxy
    have hc3 : (x3 : ZMod q) = (y3 : ZMod q) := by simpa [hecke_toMod] using congrArg hecke_Mod.c3 hxy
    have e0 : x0 = y0 := by
      have := congrArg ZMod.val hc0
      rwa [ZMod.val_natCast_of_lt hx0, ZMod.val_natCast_of_lt hy0] at this
    have e1 : x1 = y1 := by
      have := congrArg ZMod.val hc1
      rwa [ZMod.val_natCast_of_lt hx1, ZMod.val_natCast_of_lt hy1] at this
    have e2 : x2 = y2 := by
      have := congrArg ZMod.val hc2
      rwa [ZMod.val_natCast_of_lt hx2, ZMod.val_natCast_of_lt hy2] at this
    have e3 : x3 = y3 := by
      have := congrArg ZMod.val hc3
      rwa [ZMod.val_natCast_of_lt hx3, ZMod.val_natCast_of_lt hy3] at this
    subst e0; subst e1; subst e2; subst e3; rfl
  · intro a _
    refine ⟨⟨(a.c0.val : ℤ), (a.c1.val : ℤ), (a.c2.val : ℤ), (a.c3.val : ℤ)⟩, ?_, ?_⟩
    · simp only [hecke_completeRep, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      exact ⟨(((a.c0.val, a.c1.val), a.c2.val), a.c3.val),
        ⟨⟨⟨ZMod.val_lt a.c0, ZMod.val_lt a.c1⟩, ZMod.val_lt a.c2⟩, ZMod.val_lt a.c3⟩, rfl⟩
    · apply hecke_Mod.ext <;> simp [hecke_toMod]
  · intro _ _; rfl

lemma hecke_card_units (q : ℕ) [NeZero q] :
    Fintype.card (hecke_Mod q)ˣ = cTotientNat q := by
  classical
  unfold cTotientNat
  symm
  refine Finset.card_bij
    (fun p hp =>
      ((hecke_isUnit_toMod_iff q ⟨(p.1.1.1 : ℤ), (p.1.1.2 : ℤ), (p.1.2 : ℤ), (p.2 : ℤ)⟩).mpr
        (Finset.mem_filter.mp hp).2).unit)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro p1 hp1 p2 hp2 h
    have hval : hecke_toMod q ⟨(p1.1.1.1 : ℤ), (p1.1.1.2 : ℤ), (p1.1.2 : ℤ), (p1.2 : ℤ)⟩ =
        hecke_toMod q ⟨(p2.1.1.1 : ℤ), (p2.1.1.2 : ℤ), (p2.1.2 : ℤ), (p2.2 : ℤ)⟩ := by
      have hv := congrArg Units.val h
      simpa only [IsUnit.unit_spec] using hv
    have hp1' := (Finset.mem_filter.mp hp1).1
    have hp2' := (Finset.mem_filter.mp hp2).1
    simp only [Finset.mem_product, Finset.mem_range] at hp1' hp2'
    have hc0 : (p1.1.1.1 : ZMod q) = (p2.1.1.1 : ZMod q) := by
      simpa [hecke_toMod] using congrArg hecke_Mod.c0 hval
    have hc1 : (p1.1.1.2 : ZMod q) = (p2.1.1.2 : ZMod q) := by
      simpa [hecke_toMod] using congrArg hecke_Mod.c1 hval
    have hc2 : (p1.1.2 : ZMod q) = (p2.1.2 : ZMod q) := by
      simpa [hecke_toMod] using congrArg hecke_Mod.c2 hval
    have hc3 : (p1.2 : ZMod q) = (p2.2 : ZMod q) := by
      simpa [hecke_toMod] using congrArg hecke_Mod.c3 hval
    have e0 : p1.1.1.1 = p2.1.1.1 := by
      have := congrArg ZMod.val hc0
      rwa [ZMod.val_natCast_of_lt hp1'.1.1.1, ZMod.val_natCast_of_lt hp2'.1.1.1] at this
    have e1 : p1.1.1.2 = p2.1.1.2 := by
      have := congrArg ZMod.val hc1
      rwa [ZMod.val_natCast_of_lt hp1'.1.1.2, ZMod.val_natCast_of_lt hp2'.1.1.2] at this
    have e2 : p1.1.2 = p2.1.2 := by
      have := congrArg ZMod.val hc2
      rwa [ZMod.val_natCast_of_lt hp1'.1.2, ZMod.val_natCast_of_lt hp2'.1.2] at this
    have e3 : p1.2 = p2.2 := by
      have := congrArg ZMod.val hc3
      rwa [ZMod.val_natCast_of_lt hp1'.2, ZMod.val_natCast_of_lt hp2'.2] at this
    rcases p1 with ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩
    rcases p2 with ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩
    simp only at e0 e1 e2 e3
    subst e0; subst e1; subst e2; subst e3; rfl
  · intro u _
    let a : hecke_Mod q := (u : hecke_Mod q)
    let p : ((ℕ × ℕ) × ℕ) × ℕ := (((a.c0.val, a.c1.val), a.c2.val), a.c3.val)
    have hmod : hecke_toMod q ⟨(p.1.1.1 : ℤ), (p.1.1.2 : ℤ), (p.1.2 : ℤ), (p.2 : ℤ)⟩ = a := by
      apply hecke_Mod.ext <;> simp [hecke_toMod, p]
    have hcop : IsCoprime (⟨(p.1.1.1 : ℤ), (p.1.1.2 : ℤ), (p.1.2 : ℤ), (p.2 : ℤ)⟩ : Cyc5)
        (q : Cyc5) := by
      rw [← hecke_isUnit_toMod_iff, hmod]
      exact u.isUnit
    have hmem : p ∈ ((((Finset.range q ×ˢ Finset.range q) ×ˢ Finset.range q) ×ˢ Finset.range q).filter
        fun r => IsCoprime (⟨(r.1.1.1 : ℤ), (r.1.1.2 : ℤ), (r.1.2 : ℤ), (r.2 : ℤ)⟩ : Cyc5)
          (q : Cyc5)) := by
      rw [Finset.mem_filter]
      refine ⟨?_, hcop⟩
      simp only [Finset.mem_product, Finset.mem_range, p]
      exact ⟨⟨⟨ZMod.val_lt a.c0, ZMod.val_lt a.c1⟩, ZMod.val_lt a.c2⟩, ZMod.val_lt a.c3⟩
    refine ⟨p, hmem, ?_⟩
    apply Units.ext
    simpa only [IsUnit.unit_spec] using hmod

lemma hecke_cTotientNat_pos {q : ℕ} (hq : 1 ≤ q) : 0 < cTotientNat q := by
  haveI : NeZero q := ⟨by omega⟩
  rw [← hecke_card_units q]
  exact Fintype.card_pos

lemma hecke_cTotientNat_le (q : ℕ) : cTotientNat q ≤ q ^ 4 := by
  classical
  unfold cTotientNat
  calc ((((Finset.range q ×ˢ Finset.range q) ×ˢ Finset.range q) ×ˢ Finset.range q).filter _).card
      ≤ (((Finset.range q ×ˢ Finset.range q) ×ˢ Finset.range q) ×ˢ Finset.range q).card :=
        Finset.card_filter_le _ _
    _ = q ^ 4 := by simp only [Finset.card_product, Finset.card_range]; ring

/-! ### Section 2: Finite Dirichlet Characters `hecke_Char q` and Orthogonality -/

/-- Finite Dirichlet characters on `Cyc5 / (q)` valued in `ℂ`. -/
abbrev hecke_Char (q : ℕ) := MulChar (hecke_Mod q) ℂ

noncomputable instance hecke_fintypeChar (q : ℕ) [NeZero q] : Fintype (hecke_Char q) :=
  Fintype.ofFinite _

/-- Evaluation of a finite Dirichlet character `χ : hecke_Char q` on `Cyc5`. -/
def hecke_charEval {q : ℕ} (χ : hecke_Char q) (x : Cyc5) : ℂ :=
  χ (hecke_toMod q x)

/-- Complex-conjugate character `hecke_charConj χ = star χ`. -/
noncomputable def hecke_charConj {q : ℕ} (χ : hecke_Char q) : hecke_Char q :=
  star χ

lemma hecke_hasEnoughRootsOfUnity_complex (n : ℕ) (hn : n ≠ 0) :
    HasEnoughRootsOfUnity ℂ n :=
  haveI : NeZero n := ⟨hn⟩
  { prim := ⟨Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)), Complex.isPrimitiveRoot_exp n hn⟩
    cyc := rootsOfUnity.isCyclic ℂ n }

lemma hecke_hasEnoughRootsOfUnity (q : ℕ) [NeZero q] :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent (hecke_Mod q)ˣ) :=
  hecke_hasEnoughRootsOfUnity_complex _ Monoid.exponent_ne_zero_of_finite

lemma hecke_card_char (q : ℕ) [NeZero q] : Fintype.card (hecke_Char q) = cTotientNat q := by
  haveI := hecke_hasEnoughRootsOfUnity q
  rw [← hecke_card_units q, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (hecke_Mod q) ℂ

@[simp] lemma hecke_charEval_one {q : ℕ} (χ : hecke_Char q) :
    hecke_charEval χ 1 = 1 := by
  simp [hecke_charEval]

lemma hecke_charEval_mul {q : ℕ} (χ : hecke_Char q) (x y : Cyc5) :
    hecke_charEval χ (x * y) = hecke_charEval χ x * hecke_charEval χ y := by
  simp [hecke_charEval, map_mul]

lemma hecke_charEval_pow {q : ℕ} (χ : hecke_Char q) (x : Cyc5) (n : ℕ) :
    hecke_charEval χ (x ^ n) = hecke_charEval χ x ^ n := by
  simp [hecke_charEval, map_pow]

lemma hecke_charEval_eq_zero_iff {q : ℕ} (χ : hecke_Char q) (x : Cyc5) :
    hecke_charEval χ x = 0 ↔ ¬ IsCoprime x (q : Cyc5) := by
  rw [hecke_charEval, MulChar.apply_eq_zero_iff, hecke_isUnit_toMod_iff]

lemma hecke_charEval_ne_zero_iff {q : ℕ} (χ : hecke_Char q) (x : Cyc5) :
    hecke_charEval χ x ≠ 0 ↔ IsCoprime x (q : Cyc5) := by
  rw [hecke_charEval, MulChar.apply_ne_zero_iff, hecke_isUnit_toMod_iff]

lemma hecke_charEval_principal {q : ℕ} (x : Cyc5) :
    hecke_charEval (1 : hecke_Char q) x = by
      classical exact if IsCoprime x (q : Cyc5) then 1 else 0 := by
  classical
  unfold hecke_charEval
  by_cases h : IsCoprime x (q : Cyc5)
  · rw [if_pos h]
    exact MulChar.one_apply ((hecke_isUnit_toMod_iff q x).mpr h)
  · rw [if_neg h]
    exact MulChar.map_nonunit (1 : hecke_Char q) (mt (hecke_isUnit_toMod_iff q x).mp h)

lemma hecke_charEval_mul_char {q : ℕ} (χ₁ χ₂ : hecke_Char q) (x : Cyc5) :
    hecke_charEval (χ₁ * χ₂) x = hecke_charEval χ₁ x * hecke_charEval χ₂ x :=
  MulChar.mul_apply χ₁ χ₂ (hecke_toMod q x)

lemma hecke_charEval_sq_char {q : ℕ} (χ : hecke_Char q) (x : Cyc5) :
    hecke_charEval (χ ^ 2) x = (hecke_charEval χ x) ^ 2 := by
  rw [sq, sq, hecke_charEval_mul_char]

lemma hecke_charEval_conj {q : ℕ} (χ : hecke_Char q) (x : Cyc5) :
    hecke_charEval (hecke_charConj χ) x = starRingEnd ℂ (hecke_charEval χ x) :=
  rfl

lemma hecke_charConj_eq_inv {q : ℕ} [NeZero q] (χ : hecke_Char q) :
    hecke_charConj χ = χ⁻¹ :=
  MulChar.star_eq_inv χ

lemma hecke_mul_charConj {q : ℕ} [NeZero q] (χ : hecke_Char q) :
    χ * hecke_charConj χ = 1 := by
  rw [hecke_charConj_eq_inv, mul_inv_cancel]

lemma hecke_charEval_eq_of_dvd {q : ℕ} (χ : hecke_Char q) {x y : Cyc5}
    (h : (q : Cyc5) ∣ (x - y)) :
    hecke_charEval χ x = hecke_charEval χ y := by
  unfold hecke_charEval
  rw [(hecke_toMod_eq_iff q x y).mpr h]

lemma hecke_norm_char_unit {q : ℕ} [NeZero q] (χ : hecke_Char q) (u : (hecke_Mod q)ˣ) :
    ‖χ (u : hecke_Mod q)‖ = 1 := by
  have hmem := χ.apply_mem_rootsOfUnity u
  have h1 := Complex.norm_eq_one_of_mem_rootsOfUnity hmem
  simpa only [MulChar.coe_equivToUnitHom] using h1

lemma hecke_norm_charEval_eq_one_iff {q : ℕ} [NeZero q] (χ : hecke_Char q) (x : Cyc5) :
    ‖hecke_charEval χ x‖ = 1 ↔ IsCoprime x (q : Cyc5) := by
  constructor
  · intro h
    have hne : hecke_charEval χ x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h; norm_num at h
    exact (hecke_charEval_ne_zero_iff χ x).mp hne
  · intro h
    have hu := (hecke_isUnit_toMod_iff q x).mpr h
    simpa only [hecke_charEval, hu.unit_spec] using hecke_norm_char_unit χ hu.unit

lemma hecke_norm_charEval_le_one {q : ℕ} [NeZero q] (χ : hecke_Char q) (x : Cyc5) :
    ‖hecke_charEval χ x‖ ≤ 1 := by
  by_cases h : IsCoprime x (q : Cyc5)
  · rw [(hecke_norm_charEval_eq_one_iff χ x).mpr h]
  · rw [(hecke_charEval_eq_zero_iff χ x).mpr h, norm_zero]; norm_num

private lemma hecke_isCoprime_of_isUnit {u : Cyc5} (hu : IsUnit u) (y : Cyc5) :
    IsCoprime u y := by
  rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
  exact ⟨v, 0, by rw [mul_comm, hv, zero_mul, add_zero]⟩

lemma hecke_norm_charEval_of_isUnit {q : ℕ} [NeZero q] (χ : hecke_Char q)
    {u : Cyc5} (hu : IsUnit u) :
    ‖hecke_charEval χ u‖ = 1 :=
  (hecke_norm_charEval_eq_one_iff χ u).mpr (hecke_isCoprime_of_isUnit hu (q : Cyc5))

lemma hecke_sum_mod_eq (q : ℕ) [NeZero q] (χ : hecke_Char q) :
    ∑ a : hecke_Mod q, χ a = if χ = 1 then (cTotientNat q : ℂ) else 0 := by
  split_ifs with h
  · subst h
    rw [MulChar.sum_one_eq_card_units, hecke_card_units q]
  · exact MulChar.sum_eq_zero_of_ne_one h

lemma hecke_sum_units_eq (q : ℕ) [NeZero q] (χ : hecke_Char q) :
    ∑ u : (hecke_Mod q)ˣ, χ (u : hecke_Mod q) =
      if χ = 1 then (cTotientNat q : ℂ) else 0 := by
  classical
  have hsum : ∑ u : (hecke_Mod q)ˣ, χ (u : hecke_Mod q) = ∑ a : hecke_Mod q, χ a := by
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image (fun u : (hecke_Mod q)ˣ => (u : hecke_Mod q))))]
    · rw [Finset.sum_image (fun u _ v _ h => Units.ext h)]
    · intro a _ ha
      apply MulChar.map_nonunit
      intro hu
      apply ha
      exact Finset.mem_image.mpr ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩
  rw [hsum, hecke_sum_mod_eq]

lemma hecke_sum_completeRep_charEval (q : ℕ) [NeZero q] (χ : hecke_Char q) :
    ∑ x ∈ hecke_completeRep q, hecke_charEval χ x =
      if χ = 1 then (cTotientNat q : ℂ) else 0 := by
  unfold hecke_charEval
  rw [hecke_sum_completeRep, hecke_sum_mod_eq]

lemma hecke_sum_char_eq (q : ℕ) [NeZero q] (a : hecke_Mod q) :
    ∑ χ : hecke_Char q, χ a = if a = 1 then (cTotientNat q : ℂ) else 0 := by
  haveI := hecke_hasEnoughRootsOfUnity q
  split_ifs with ha
  · subst ha
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hecke_card_char q]
  · obtain ⟨χ₀, hχ₀⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (hecke_Mod q) ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ₀ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ₀) _ _ fun _ => rfl

open scoped Classical in
lemma hecke_char_orthogonality (q : ℕ) [NeZero q] {r : Cyc5} (hr : IsCoprime r (q : Cyc5))
    (x : Cyc5) :
    ∑ χ : hecke_Char q, starRingEnd ℂ (hecke_charEval χ r) * hecke_charEval χ x =
      if (q : Cyc5) ∣ (x - r) then (cTotientNat q : ℂ) else 0 := by
  have hur : IsUnit (hecke_toMod q r) := (hecke_isUnit_toMod_iff q r).mpr hr
  let u : (hecke_Mod q)ˣ := hur.unit
  have hu_val : (u : hecke_Mod q) = hecke_toMod q r := hur.unit_spec
  have hterm : ∀ χ : hecke_Char q,
      starRingEnd ℂ (hecke_charEval χ r) * hecke_charEval χ x =
        χ ((u⁻¹ : (hecke_Mod q)ˣ) * hecke_toMod q x) := by
    intro χ
    have hconj : starRingEnd ℂ (hecke_charEval χ r) = χ (u⁻¹ : (hecke_Mod q)ˣ) := by
      unfold hecke_charEval
      rw [← hu_val]
      have hmul1 : starRingEnd ℂ (χ (u : hecke_Mod q)) * χ (u : hecke_Mod q) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hecke_norm_char_unit χ u]
        simp
      have hmul2 : χ (u⁻¹ : (hecke_Mod q)ˣ) * χ (u : hecke_Mod q) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      have hne : χ (u : hecke_Mod q) ≠ 0 := by
        rw [MulChar.apply_ne_zero_iff]; exact u.isUnit
      exact mul_right_cancel₀ hne (hmul1.trans hmul2.symm)
    rw [hconj, hecke_charEval, ← map_mul]
  simp_rw [hterm]
  rw [hecke_sum_char_eq q]
  have hiff : ((u⁻¹ : (hecke_Mod q)ˣ) : hecke_Mod q) * hecke_toMod q x = 1 ↔
      (q : Cyc5) ∣ (x - r) := by
    rw [← hecke_toMod_eq_iff, ← hu_val]
    constructor
    · intro h
      calc hecke_toMod q x = (u : hecke_Mod q) * (((u⁻¹ : (hecke_Mod q)ˣ) : hecke_Mod q) * hecke_toMod q x) := by
              rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        _ = (u : hecke_Mod q) * 1 := by rw [h]
        _ = (u : hecke_Mod q) := mul_one _
    · intro h
      rw [h, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  by_cases hd : (q : Cyc5) ∣ (x - r)
  · rw [if_pos (hiff.mpr hd), if_pos hd]
  · rw [if_neg (mt hiff.mp hd), if_neg hd]

lemma hecke_charEval_sq_eq_one_cases {q : ℕ} {χ : hecke_Char q} (hχ : χ ^ 2 = 1) (x : Cyc5) :
    hecke_charEval χ x = 0 ∨ hecke_charEval χ x = 1 ∨ hecke_charEval χ x = -1 :=
  (MulChar.isQuadratic_iff_sq_eq_one.mpr hχ) (hecke_toMod q x)

lemma hecke_charEval_im_eq_zero_of_sq_eq_one {q : ℕ} {χ : hecke_Char q} (hχ : χ ^ 2 = 1)
    (x : Cyc5) :
    (hecke_charEval χ x).im = 0 := by
  rcases hecke_charEval_sq_eq_one_cases hχ x with h | h | h <;> simp [h]

lemma hecke_charEval_re_mem_of_sq_eq_one {q : ℕ} {χ : hecke_Char q} (hχ : χ ^ 2 = 1)
    (x : Cyc5) :
    (hecke_charEval χ x).re ∈ ({-1, 0, 1} : Set ℝ) := by
  rcases hecke_charEval_sq_eq_one_cases hχ x with h | h | h <;> simp [h]

/-! ### Section 3: Fundamental-Domain Coordinates and Unit Phases -/

/-- Logarithmic archimedean ratio `v(x) = log (‖emb1 x‖ / ‖emb2 x‖)`. -/
noncomputable def hecke_logRatio (x : Cyc5) : ℝ :=
  Real.log (‖emb1 x‖ / ‖emb2 x‖)

/-- First archimedean angle `θ₁(x) = arg2Pi (emb1 x) ∈ [0, 2π)`. -/
noncomputable def hecke_arg1 (x : Cyc5) : ℝ :=
  arg2Pi (emb1 x)

/-- Second archimedean angle `θ₂(x) = arg2Pi (emb2 x) ∈ [0, 2π)`. -/
noncomputable def hecke_arg2 (x : Cyc5) : ℝ :=
  arg2Pi (emb2 x)

/-- Normalized first embedding `emb1 x / ‖emb1 x‖`. -/
noncomputable def hecke_unit1 (x : Cyc5) : ℂ :=
  emb1 x / (‖emb1 x‖ : ℂ)

/-- Normalized second embedding `emb2 x / ‖emb2 x‖`. -/
noncomputable def hecke_unit2 (x : Cyc5) : ℂ :=
  emb2 x / (‖emb2 x‖ : ℂ)

lemma hecke_logRatio_one : hecke_logRatio 1 = 0 := by
  simp [hecke_logRatio]

lemma hecke_logRatio_mul {x y : Cyc5} (hx : x ≠ 0) (hy : y ≠ 0) :
    hecke_logRatio (x * y) = hecke_logRatio x + hecke_logRatio y := by
  unfold hecke_logRatio
  have h1x : ‖emb1 x‖ ≠ 0 := norm_ne_zero_iff.mpr (emb1_ne_zero hx)
  have h2x : ‖emb2 x‖ ≠ 0 := norm_ne_zero_iff.mpr (emb2_ne_zero hx)
  have h1y : ‖emb1 y‖ ≠ 0 := norm_ne_zero_iff.mpr (emb1_ne_zero hy)
  have h2y : ‖emb2 y‖ ≠ 0 := norm_ne_zero_iff.mpr (emb2_ne_zero hy)
  rw [map_mul, map_mul, norm_mul, norm_mul, mul_div_mul_comm]
  exact Real.log_mul (div_ne_zero h1x h2x) (div_ne_zero h1y h2y)

lemma hecke_logRatio_negZeta : hecke_logRatio negZeta = 0 := by
  simp [hecke_logRatio, norm_emb1_negZeta, norm_emb2_negZeta]

lemma hecke_logRatio_phiZpow (k : ℤ) :
    hecke_logRatio (phiZpow k) = 2 * (k : ℝ) * Real.log phi := by
  unfold hecke_logRatio
  rw [norm_emb1_phiZpow, norm_emb2_phiZpow, ← zpow_sub₀ phi_pos.ne']
  have hsub : k - -k = 2 * k := by ring
  rw [hsub, Real.log_zpow]
  push_cast; ring

lemma hecke_logRatio_bounds_of_isPrimary {x : Cyc5} (hx : IsPrimary x) :
    0 ≤ hecke_logRatio x ∧ hecke_logRatio x < 2 * Real.log phi := by
  unfold hecke_logRatio
  have h2pos : 0 < ‖emb2 x‖ := norm_pos_iff.mpr (emb2_ne_zero hx.1)
  have hr1 : 1 ≤ ‖emb1 x‖ / ‖emb2 x‖ := (one_le_div h2pos).mpr hx.2.1
  have hr2 : ‖emb1 x‖ / ‖emb2 x‖ < phi ^ 2 := (div_lt_iff₀ h2pos).mpr hx.2.2.1
  constructor
  · exact Real.log_nonneg hr1
  · calc Real.log (‖emb1 x‖ / ‖emb2 x‖) < Real.log (phi ^ 2) :=
          Real.log_lt_log (by linarith) hr2
      _ = 2 * Real.log phi := by rw [Real.log_pow]; ring

lemma hecke_unit1_one : hecke_unit1 1 = 1 := by
  simp [hecke_unit1]

lemma hecke_unit2_one : hecke_unit2 1 = 1 := by
  simp [hecke_unit2]

lemma hecke_unit1_mul (x y : Cyc5) :
    hecke_unit1 (x * y) = hecke_unit1 x * hecke_unit1 y := by
  unfold hecke_unit1
  rw [map_mul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

lemma hecke_unit2_mul (x y : Cyc5) :
    hecke_unit2 (x * y) = hecke_unit2 x * hecke_unit2 y := by
  unfold hecke_unit2
  rw [map_mul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

lemma hecke_unit1_eq_exp {x : Cyc5} (hx : x ≠ 0) :
    hecke_unit1 x = Complex.exp (↑(hecke_arg1 x) * Complex.I) := by
  unfold hecke_unit1 hecke_arg1
  have hne : (‖emb1 x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (emb1_ne_zero hx)
  rw [div_eq_iff hne, mul_comm]
  exact (exp_arg2Pi_mul_I (emb1 x) (emb1_ne_zero hx)).symm

lemma hecke_unit2_eq_exp {x : Cyc5} (hx : x ≠ 0) :
    hecke_unit2 x = Complex.exp (↑(hecke_arg2 x) * Complex.I) := by
  unfold hecke_unit2 hecke_arg2
  have hne : (‖emb2 x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (emb2_ne_zero hx)
  rw [div_eq_iff hne, mul_comm]
  exact (exp_arg2Pi_mul_I (emb2 x) (emb2_ne_zero hx)).symm

lemma hecke_norm_unit1 {x : Cyc5} (hx : x ≠ 0) : ‖hecke_unit1 x‖ = 1 := by
  rw [hecke_unit1_eq_exp hx, Complex.norm_exp_ofReal_mul_I]

lemma hecke_norm_unit2 {x : Cyc5} (hx : x ≠ 0) : ‖hecke_unit2 x‖ = 1 := by
  rw [hecke_unit2_eq_exp hx, Complex.norm_exp_ofReal_mul_I]

lemma hecke_emb2_negZeta :
    emb2 negZeta = Complex.exp (9 * Real.pi * Complex.I / 5) := by
  unfold negZeta
  rw [map_neg, emb2_zeta]
  unfold z2
  have hneg : (-1 : ℂ) = Complex.exp (Real.pi * Complex.I) := Complex.exp_pi_mul_I.symm
  calc -Complex.exp (4 * ↑Real.pi * Complex.I / 5)
      = (-1 : ℂ) * Complex.exp (4 * ↑Real.pi * Complex.I / 5) := by ring
    _ = Complex.exp (↑Real.pi * Complex.I) * Complex.exp (4 * ↑Real.pi * Complex.I / 5) := by
        rw [hneg]
    _ = Complex.exp (↑Real.pi * Complex.I + 4 * ↑Real.pi * Complex.I / 5) :=
        (Complex.exp_add _ _).symm
    _ = Complex.exp (9 * ↑Real.pi * Complex.I / 5) := by congr 1; ring

lemma hecke_unit1_negZeta :
    hecke_unit1 negZeta = Complex.exp (↑(2 * Real.pi * 7 / 10) * Complex.I) := by
  unfold hecke_unit1
  rw [norm_emb1_negZeta, Complex.ofReal_one, div_one, emb1_negZeta]
  congr 1; push_cast; ring

lemma hecke_unit2_negZeta :
    hecke_unit2 negZeta = Complex.exp (↑(2 * Real.pi * 9 / 10) * Complex.I) := by
  unfold hecke_unit2
  rw [norm_emb2_negZeta, Complex.ofReal_one, div_one, hecke_emb2_negZeta]
  congr 1; push_cast; ring

lemma hecke_unit1_phiUnit : hecke_unit1 (phiZpow 1) = 1 := by
  unfold hecke_unit1
  rw [phiZpow_one, norm_emb1_phiUnit, emb1_phiUnit]
  exact div_self (by exact_mod_cast phi_pos.ne')

lemma hecke_unit2_phiUnit : hecke_unit2 (phiZpow 1) = -1 := by
  unfold hecke_unit2
  rw [phiZpow_one, norm_emb2_phiUnit, emb2_phiUnit]
  have hmul : phi * (-phiBar) = 1 := by linarith [phi_mul_phiBar]
  have hinv : phi⁻¹ = -phiBar := (eq_inv_of_mul_eq_one_right hmul).symm
  rw [hinv, Complex.ofReal_neg]
  have hne : (phiBar : ℂ) ≠ 0 := by
    have : phiBar < 0 := phiBar_bounds.2.trans (by norm_num)
    exact_mod_cast this.ne
  rw [div_neg, div_self hne]

/-- Normalized phase in `[0, 1)` such that `w = exp(-2πi * hecke_phaseOfUnit w)` whenever `‖w‖ = 1`. -/
noncomputable def hecke_phaseOfUnit (w : ℂ) : ℝ :=
  arg2Pi (starRingEnd ℂ w) / (2 * Real.pi)

lemma hecke_phaseOfUnit_nonneg (w : ℂ) : 0 ≤ hecke_phaseOfUnit w :=
  div_nonneg (arg2Pi_nonneg _) (by positivity)

lemma hecke_phaseOfUnit_lt_one (w : ℂ) : hecke_phaseOfUnit w < 1 :=
  (div_lt_one (by positivity : 0 < 2 * Real.pi)).mpr (arg2Pi_lt_two_pi _)

lemma hecke_phaseOfUnit_one : hecke_phaseOfUnit 1 = 0 := by
  unfold hecke_phaseOfUnit arg2Pi
  simp [Complex.arg_one]

lemma hecke_exp_phaseOfUnit {w : ℂ} (hw : ‖w‖ = 1) :
    w = Complex.exp (↑(-(2 * Real.pi * hecke_phaseOfUnit w)) * Complex.I) := by
  have hstar_norm : ‖starRingEnd ℂ w‖ = 1 := by rw [Complex.norm_conj, hw]
  have hstar_ne : starRingEnd ℂ w ≠ 0 := norm_ne_zero_iff.mp (by rw [hstar_norm]; norm_num)
  have hexp := exp_arg2Pi_mul_I (starRingEnd ℂ w) hstar_ne
  rw [hstar_norm, Complex.ofReal_one, one_mul] at hexp
  have hconj := congrArg (starRingEnd ℂ) hexp
  rw [Complex.conj_conj, ← Complex.exp_conj] at hconj
  conv_lhs => rw [← hconj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, hecke_phaseOfUnit]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmul : 2 * Real.pi * (arg2Pi (starRingEnd ℂ w) / (2 * Real.pi)) =
      arg2Pi (starRingEnd ℂ w) := mul_div_cancel₀ _ h2pi
  rw [hmul, Complex.ofReal_neg]
  ring

/-- Unit phase `hecke_phiPhase χ ∈ [0, 1)` with `χ(φ) = exp(-2πi * hecke_phiPhase χ)`. -/
noncomputable def hecke_phiPhase {q : ℕ} (χ : hecke_Char q) : ℝ :=
  hecke_phaseOfUnit (hecke_charEval χ (phiZpow 1))

lemma hecke_phiPhase_nonneg {q : ℕ} (χ : hecke_Char q) : 0 ≤ hecke_phiPhase χ :=
  hecke_phaseOfUnit_nonneg _

lemma hecke_phiPhase_lt_one {q : ℕ} (χ : hecke_Char q) : hecke_phiPhase χ < 1 :=
  hecke_phaseOfUnit_lt_one _

lemma hecke_phiPhase_principal (q : ℕ) : hecke_phiPhase (1 : hecke_Char q) = 0 := by
  unfold hecke_phiPhase
  rw [hecke_charEval_principal, ite_eq_left (hecke_isCoprime_of_isUnit (isUnit_phiZpow 1) (q : Cyc5))]
  exact hecke_phaseOfUnit_one

lemma hecke_charEval_phiUnit_eq_exp {q : ℕ} [NeZero q] (χ : hecke_Char q) :
    hecke_charEval χ (phiZpow 1) =
      Complex.exp (↑(-(2 * Real.pi * hecke_phiPhase χ)) * Complex.I) :=
  hecke_exp_phaseOfUnit (hecke_norm_charEval_of_isUnit χ (isUnit_phiZpow 1))

lemma hecke_exists_unique_fin10_of_pow_ten {w : ℂ} (hw : w ^ 10 = 1) :
    ∃! s : Fin 10, w = Complex.exp (↑(-(2 * Real.pi * (s.val : ℝ) / 10)) * Complex.I) := by
  have hnorm : ‖w‖ = 1 := by
    have hpow : ‖w‖ ^ 10 = (1 : ℝ) ^ 10 := by rw [← norm_pow, hw, norm_one, one_pow]
    exact (pow_left_inj₀ (norm_nonneg w) (by norm_num) (by decide : 10 ≠ 0)).mp hpow
  have hphase := hecke_exp_phaseOfUnit hnorm
  set α := hecke_phaseOfUnit w
  have hα0 : 0 ≤ α := hecke_phaseOfUnit_nonneg w
  have hα1 : α < 1 := hecke_phaseOfUnit_lt_one w
  have hpow1 : Complex.exp (↑(-(2 * Real.pi * (10 * α))) * Complex.I) = 1 := by
    calc Complex.exp (↑(-(2 * Real.pi * (10 * α))) * Complex.I)
        = Complex.exp ((10 : ℕ) * (↑(-(2 * Real.pi * α)) * Complex.I)) := by
            congr 1; push_cast; ring
      _ = (Complex.exp (↑(-(2 * Real.pi * α)) * Complex.I)) ^ 10 :=
            Complex.exp_nat_mul _ 10
      _ = w ^ 10 := by rw [← hphase]
      _ = 1 := hw
  rcases Complex.exp_eq_one_iff.mp hpow1 with ⟨k, hk⟩
  have him := congrArg Complex.im hk
  simp [Complex.mul_im, Complex.mul_re] at him
  have h10α : 10 * α = (-k : ℤ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hαk : 10 * α = -(k : ℝ) := mul_left_cancel₀ h2pi (by linarith)
    push_cast; exact hαk
  have hk_lo : 0 ≤ -k := by
    have : (0 : ℝ) ≤ ((-k : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have hk_hi : -k < 10 := by
    have : ((-k : ℤ) : ℝ) < 10 := by linarith
    exact_mod_cast this
  let s0 : Fin 10 := ⟨(-k).toNat, by omega⟩
  have hs0_cast : (s0.val : ℝ) = 10 * α := by
    have hs0z : (s0.val : ℤ) = -k := Int.toNat_of_nonneg hk_lo
    calc (s0.val : ℝ) = ((s0.val : ℤ) : ℝ) := by norm_cast
      _ = ((-k : ℤ) : ℝ) := by rw [hs0z]
      _ = 10 * α := h10α.symm
  refine ⟨s0, ?_, ?_⟩
  · rw [hphase]
    congr 1; rw [hs0_cast]; push_cast; ring
  · intro s hs
    have heq : Complex.exp (↑(-(2 * Real.pi * (s.val : ℝ) / 10)) * Complex.I) =
        Complex.exp (↑(-(2 * Real.pi * (s0.val : ℝ) / 10)) * Complex.I) := by
      rw [← hs, hphase]; congr 1; rw [hs0_cast]; push_cast; ring
    rcases Complex.exp_eq_exp_iff_exists_int.mp heq with ⟨m, hm⟩
    have him' := congrArg Complex.im hm
    simp [Complex.add_im, Complex.mul_im, Complex.mul_re] at him'
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdiff : (s0.val : ℝ) - (s.val : ℝ) = 10 * (m : ℝ) := by
      have : (2 * Real.pi) * ((s0.val : ℝ) - (s.val : ℝ)) = (2 * Real.pi) * (10 * (m : ℝ)) := by
        linarith
      exact mul_left_cancel₀ h2pi this
    have hdiffz : (s0.val : ℤ) - (s.val : ℤ) = 10 * m := by exact_mod_cast hdiff
    ext; omega

lemma hecke_charEval_negZeta_pow_ten {q : ℕ} (χ : hecke_Char q) :
    (hecke_charEval χ negZeta) ^ 10 = 1 := by
  rw [← hecke_charEval_pow, negZeta_pow_ten, hecke_charEval_one]

/-- Torsion exponent `hecke_torsionShift χ ∈ {0, ..., 9}` such that
`χ(-ζ) = exp(-2πi * hecke_torsionShift χ / 10)`. -/
noncomputable def hecke_torsionShift {q : ℕ} (χ : hecke_Char q) : ℤ :=
  (Classical.choose (hecke_exists_unique_fin10_of_pow_ten (hecke_charEval_negZeta_pow_ten χ))).val

lemma hecke_torsionShift_nonneg {q : ℕ} (χ : hecke_Char q) : 0 ≤ hecke_torsionShift χ :=
  Nat.cast_nonneg _

lemma hecke_torsionShift_lt_ten {q : ℕ} (χ : hecke_Char q) : hecke_torsionShift χ < 10 := by
  unfold hecke_torsionShift
  exact_mod_cast
    (Classical.choose (hecke_exists_unique_fin10_of_pow_ten (hecke_charEval_negZeta_pow_ten χ))).isLt

lemma hecke_charEval_negZeta_eq_exp {q : ℕ} (χ : hecke_Char q) :
    hecke_charEval χ negZeta =
      Complex.exp (↑(-(2 * Real.pi * (hecke_torsionShift χ : ℝ) / 10)) * Complex.I) := by
  have hspec :=
    (Classical.choose_spec (hecke_exists_unique_fin10_of_pow_ten (hecke_charEval_negZeta_pow_ten χ))).1
  simpa only [hecke_torsionShift, Int.cast_natCast] using hspec

lemma hecke_torsionShift_principal (q : ℕ) : hecke_torsionShift (1 : hecke_Char q) = 0 := by
  have huniq :=
    (Classical.choose_spec
      (hecke_exists_unique_fin10_of_pow_ten (hecke_charEval_negZeta_pow_ten (1 : hecke_Char q)))).2
  have h0 : hecke_charEval (1 : hecke_Char q) negZeta =
      Complex.exp (↑(-(2 * Real.pi * ((⟨0, by decide⟩ : Fin 10).val : ℝ) / 10)) * Complex.I) := by
    rw [hecke_charEval_principal, ite_eq_left (hecke_isCoprime_of_isUnit isUnit_negZeta (q : Cyc5))]
    simp
  have heq := huniq ⟨0, by decide⟩ h0
  unfold hecke_torsionShift
  rw [← heq]
  rfl

/-- Combined sign-adjusted unit phase `α(χ, k2) ∈ [0, 1)` satisfying
`χ(φ) * (-1)^k2 = exp(-2πi * α(χ, k2))`. -/
noncomputable def hecke_alpha {q : ℕ} (χ : hecke_Char q) (k2 : ℤ) : ℝ :=
  hecke_phaseOfUnit (hecke_charEval χ (phiZpow 1) * (-1 : ℂ) ^ k2)

lemma hecke_alpha_nonneg {q : ℕ} (χ : hecke_Char q) (k2 : ℤ) : 0 ≤ hecke_alpha χ k2 :=
  hecke_phaseOfUnit_nonneg _

lemma hecke_alpha_lt_one {q : ℕ} (χ : hecke_Char q) (k2 : ℤ) : hecke_alpha χ k2 < 1 :=
  hecke_phaseOfUnit_lt_one _

lemma hecke_alpha_principal_zero (q : ℕ) : hecke_alpha (1 : hecke_Char q) 0 = 0 := by
  unfold hecke_alpha
  rw [hecke_charEval_principal, ite_eq_left (hecke_isCoprime_of_isUnit (isUnit_phiZpow 1) (q : Cyc5)),
    zpow_zero, mul_one]
  exact hecke_phaseOfUnit_one

lemma hecke_charEval_phiUnit_mul_sign_eq_exp {q : ℕ} [NeZero q] (χ : hecke_Char q) (k2 : ℤ) :
    hecke_charEval χ (phiZpow 1) * (-1 : ℂ) ^ k2 =
      Complex.exp (↑(-(2 * Real.pi * hecke_alpha χ k2)) * Complex.I) := by
  apply hecke_exp_phaseOfUnit
  rw [norm_mul, hecke_norm_charEval_of_isUnit χ (isUnit_phiZpow 1), norm_zpow, norm_neg,
    norm_one, one_zpow, mul_one]

/-- Residue offset `c(χ, k2) ∈ {0, ..., 9}` ensuring `7 * c(χ, k2) + 9 * k2 ≡ shift(χ) (mod 10)`. -/
noncomputable def hecke_c {q : ℕ} (χ : hecke_Char q) (k2 : ℤ) : ℤ :=
  (3 * (hecke_torsionShift χ - 9 * k2)) % 10

lemma hecke_c_nonneg {q : ℕ} (χ : hecke_Char q) (k2 : ℤ) : 0 ≤ hecke_c χ k2 :=
  Int.emod_nonneg _ (by norm_num)

lemma hecke_c_le_nine {q : ℕ} (χ : hecke_Char q) (k2 : ℤ) : hecke_c χ k2 ≤ 9 := by
  have hlt : hecke_c χ k2 < 10 := Int.emod_lt_of_pos _ (by norm_num)
  omega

lemma hecke_c_principal_zero (q : ℕ) : hecke_c (1 : hecke_Char q) 0 = 0 := by
  simp [hecke_c, hecke_torsionShift_principal]

lemma hecke_ten_dvd_torsion_balance {q : ℕ} (χ : hecke_Char q) (k2 : ℤ) :
    (10 : ℤ) ∣ (7 * hecke_c χ k2 + 9 * k2 - hecke_torsionShift χ) := by
  unfold hecke_c
  set s := hecke_torsionShift χ
  have hmod : (7 * ((3 * (s - 9 * k2)) % 10) + 9 * k2 - s) % 10 = 0 := by omega
  exact Int.dvd_of_emod_eq_zero hmod

/-- Compatible first angular exponent `a₁(χ, k1, k2) = 10 * k1 + c(χ, k2)`. -/
noncomputable def hecke_a1 {q : ℕ} (χ : hecke_Char q) (k1 k2 : ℤ) : ℤ :=
  10 * k1 + hecke_c χ k2

lemma hecke_a1_principal_zero (q : ℕ) : hecke_a1 (1 : hecke_Char q) 0 0 = 0 := by
  simp [hecke_a1, hecke_c_principal_zero]

lemma hecke_abs_a1_le {q : ℕ} (χ : hecke_Char q) (k1 k2 : ℤ) :
    |hecke_a1 χ k1 k2| ≤ 10 * |k1| + 9 := by
  unfold hecke_a1
  have hc0 := hecke_c_nonneg χ k2
  have hc9 := hecke_c_le_nine χ k2
  have habs : |hecke_c χ k2| ≤ 9 := abs_le.mpr ⟨by omega, hc9⟩
  calc |10 * k1 + hecke_c χ k2| ≤ |10 * k1| + |hecke_c χ k2| := abs_add_le _ _
    _ = 10 * |k1| + |hecke_c χ k2| := by rw [abs_mul]; norm_num
    _ ≤ 10 * |k1| + 9 := by linarith

/-- Compatible logarithmic frequency `τ(χ, m, k2) = (m + α(χ, k2)) * π / log φ`. -/
noncomputable def hecke_tau {q : ℕ} (χ : hecke_Char q) (m k2 : ℤ) : ℝ :=
  ((m : ℝ) + hecke_alpha χ k2) * Real.pi / Real.log phi

lemma hecke_tau_principal_zero (q : ℕ) : hecke_tau (1 : hecke_Char q) 0 0 = 0 := by
  simp [hecke_tau, hecke_alpha_principal_zero]

lemma hecke_abs_tau_le {q : ℕ} (χ : hecke_Char q) (m k2 : ℤ) :
    |hecke_tau χ m k2| ≤ (|(m : ℝ)| + 1) * Real.pi / Real.log phi := by
  unfold hecke_tau
  have hlog : 0 < Real.log phi := Real.log_pos phi_gt_one
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα0 := hecke_alpha_nonneg χ k2
  have hα1 := hecke_alpha_lt_one χ k2
  rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hlog]
  gcongr
  calc |(m : ℝ) + hecke_alpha χ k2| ≤ |(m : ℝ)| + |hecke_alpha χ k2| := abs_add_le _ _
    _ = |(m : ℝ)| + hecke_alpha χ k2 := by rw [abs_of_nonneg hα0]
    _ ≤ |(m : ℝ)| + 1 := by linarith

/-! ### Section 4: 3-Parameter Associate-Invariant Hecke Grossencharaktere -/

/-- 3-parameter associate-invariant Hecke Grossencharakter compatible with `χ : hecke_Char q`
on the full unit group `⟨-ζ, φ⟩`. -/
noncomputable def hecke_grossen (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (x : Cyc5) : ℂ :=
  if x = 0 then 0
  else
    hecke_charEval χ x *
    (hecke_unit1 x) ^ (hecke_a1 χ k1 k2) *
    (hecke_unit2 x) ^ k2 *
    Complex.exp (↑(hecke_tau χ m k2 * hecke_logRatio x) * Complex.I)

@[simp] lemma hecke_grossen_zero (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) :
    hecke_grossen q χ m k1 k2 0 = 0 := by
  simp [hecke_grossen]

@[simp] lemma hecke_grossen_one (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) :
    hecke_grossen q χ m k1 k2 1 = 1 := by
  simp [hecke_grossen, hecke_unit1_one, hecke_unit2_one, hecke_logRatio_one]

lemma hecke_grossen_principal_zero (q : ℕ) {x : Cyc5} (hx : x ≠ 0) :
    hecke_grossen q (1 : hecke_Char q) 0 0 0 x = hecke_charEval (1 : hecke_Char q) x := by
  simp [hecke_grossen, hx, hecke_a1_principal_zero, hecke_tau_principal_zero]

lemma hecke_grossen_mul (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (x y : Cyc5) :
    hecke_grossen q χ m k1 k2 (x * y) =
      hecke_grossen q χ m k1 k2 x * hecke_grossen q χ m k1 k2 y := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [hecke_grossen, if_neg hx, if_neg hy, if_neg hxy, hecke_charEval_mul,
    hecke_unit1_mul, hecke_unit2_mul, mul_zpow, hecke_logRatio_mul hx hy, mul_add,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

lemma hecke_grossen_pow (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (x : Cyc5) (n : ℕ) :
    hecke_grossen q χ m k1 k2 (x ^ n) = (hecke_grossen q χ m k1 k2 x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, hecke_grossen_mul, ih, pow_succ]

lemma hecke_grossen_eq_zero_of_not_coprime (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ)
    {x : Cyc5} (h : ¬ IsCoprime x (q : Cyc5)) :
    hecke_grossen q χ m k1 k2 x = 0 := by
  unfold hecke_grossen
  split_ifs with hx
  · rfl
  · rw [(hecke_charEval_eq_zero_iff χ x).mpr h]; ring

lemma hecke_grossen_eq_exp (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ)
    {x : Cyc5} (hx : x ≠ 0) :
    hecke_grossen q χ m k1 k2 x =
      hecke_charEval χ x *
        Complex.exp (↑((hecke_a1 χ k1 k2 : ℝ) * hecke_arg1 x +
          (k2 : ℝ) * hecke_arg2 x + hecke_tau χ m k2 * hecke_logRatio x) * Complex.I) := by
  simp only [hecke_grossen, if_neg hx, hecke_unit1_eq_exp hx, hecke_unit2_eq_exp hx,
    ← Complex.exp_int_mul]
  rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma hecke_grossen_eq_fourier (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ)
    {x : Cyc5} (hx : x ≠ 0) :
    hecke_grossen q χ m k1 k2 x =
      hecke_charEval χ x *
        Complex.exp (↑((hecke_c χ k2 : ℝ) * hecke_arg1 x +
          hecke_alpha χ k2 * (Real.pi / Real.log phi) * hecke_logRatio x) * Complex.I) *
        Complex.exp (↑((10 * (k1 : ℝ)) * hecke_arg1 x + (k2 : ℝ) * hecke_arg2 x +
          (m : ℝ) * (Real.pi / Real.log phi) * hecke_logRatio x) * Complex.I) := by
  rw [hecke_grossen_eq_exp q χ m k1 k2 hx, mul_assoc, ← Complex.exp_add]
  congr 2
  unfold hecke_a1 hecke_tau
  push_cast; ring

lemma hecke_grossen_norm (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (x : Cyc5) :
    ‖hecke_grossen q χ m k1 k2 x‖ = if x = 0 then 0 else ‖hecke_charEval χ x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [if_neg hx, hecke_grossen_eq_exp q χ m k1 k2 hx, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]

lemma hecke_grossen_norm_le_one (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (x : Cyc5) :
    ‖hecke_grossen q χ m k1 k2 x‖ ≤ 1 := by
  rw [hecke_grossen_norm]
  split_ifs
  · norm_num
  · exact hecke_norm_charEval_le_one χ x

lemma hecke_grossen_norm_eq_one_iff (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    (x : Cyc5) :
    ‖hecke_grossen q χ m k1 k2 x‖ = 1 ↔ x ≠ 0 ∧ IsCoprime x (q : Cyc5) := by
  rw [hecke_grossen_norm]
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx, hecke_norm_charEval_eq_one_iff]

lemma hecke_grossen_negZeta (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) :
    hecke_grossen q χ m k1 k2 negZeta = 1 := by
  have hne : negZeta ≠ 0 := isUnit_negZeta.ne_zero
  simp only [hecke_grossen, if_neg hne, hecke_logRatio_negZeta, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one, hecke_charEval_negZeta_eq_exp,
    hecke_unit1_negZeta, hecke_unit2_negZeta, ← Complex.exp_int_mul]
  rw [← Complex.exp_add, ← Complex.exp_add]
  obtain ⟨t, ht⟩ := hecke_ten_dvd_torsion_balance χ k2
  have hexp :
      ↑(-(2 * Real.pi * (hecke_torsionShift χ : ℝ) / 10)) * Complex.I +
      (hecke_a1 χ k1 k2 : ℂ) * (↑(2 * Real.pi * 7 / 10) * Complex.I) +
      (k2 : ℂ) * (↑(2 * Real.pi * 9 / 10) * Complex.I) =
      ((7 * k1 + t : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    have htz : 7 * hecke_a1 χ k1 k2 + 9 * k2 - hecke_torsionShift χ = 10 * (7 * k1 + t) := by
      unfold hecke_a1; linarith
    have htC : (7 : ℂ) * (hecke_a1 χ k1 k2 : ℂ) + 9 * (k2 : ℂ) - (hecke_torsionShift χ : ℂ) =
        10 * ((7 * k1 + t : ℤ) : ℂ) := by exact_mod_cast htz
    push_cast at htC ⊢
    linear_combination (↑Real.pi * Complex.I / 5) * htC
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

lemma hecke_grossen_phiUnit (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) :
    hecke_grossen q χ m k1 k2 (phiZpow 1) = 1 := by
  have hne : phiZpow 1 ≠ 0 := (isUnit_phiZpow 1).ne_zero
  simp only [hecke_grossen, if_neg hne, hecke_unit1_phiUnit, one_zpow, mul_one,
    hecke_unit2_phiUnit, hecke_logRatio_phiZpow, Int.cast_one, mul_one]
  rw [hecke_charEval_phiUnit_mul_sign_eq_exp χ k2, ← Complex.exp_add]
  have hlog : Real.log phi ≠ 0 := (Real.log_pos phi_gt_one).ne'
  have hexp :
      ↑(-(2 * Real.pi * hecke_alpha χ k2)) * Complex.I +
      ↑(hecke_tau χ m k2 * (2 * Real.log phi)) * Complex.I =
      (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    unfold hecke_tau
    have hreal : -(2 * Real.pi * hecke_alpha χ k2) +
        ((m : ℝ) + hecke_alpha χ k2) * Real.pi / Real.log phi * (2 * Real.log phi) =
        (m : ℝ) * (2 * Real.pi) := by
      field_simp [hlog]; ring
    rw [← add_mul, ← Complex.ofReal_add, hreal]
    push_cast; ring
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

lemma hecke_grossen_phiZpow (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (k : ℤ) :
    hecke_grossen q χ m k1 k2 (phiZpow k) = 1 := by
  have hneg1 : hecke_grossen q χ m k1 k2 (phiZpow (-1)) = 1 := by
    have hmul : hecke_grossen q χ m k1 k2 (phiZpow 1 * phiZpow (-1)) = 1 := by
      rw [← phiZpow_add, add_neg_cancel, phiZpow_zero, hecke_grossen_one]
    rw [hecke_grossen_mul, hecke_grossen_phiUnit, one_mul] at hmul
    exact hmul
  cases k with
  | ofNat n =>
    have hpow : phiZpow (Int.ofNat n) = (phiZpow 1) ^ n := by
      rw [phiZpow_one]; rfl
    rw [hpow, hecke_grossen_pow, hecke_grossen_phiUnit, one_pow]
  | negSucc n =>
    have hpow : phiZpow (Int.negSucc n) = (phiZpow (-1)) ^ (n + 1) := by
      rw [phiZpow_neg_one]; rfl
    rw [hpow, hecke_grossen_pow, hneg1, one_pow]

lemma hecke_grossen_of_isUnit (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {u : Cyc5} (hu : IsUnit u) :
    hecke_grossen q χ m k1 k2 u = 1 := by
  obtain ⟨r, k, rfl⟩ := unit_classification hu
  rw [hecke_grossen_mul, hecke_grossen_pow, hecke_grossen_negZeta, one_pow,
    hecke_grossen_phiZpow, one_mul]

lemma hecke_grossen_of_associated (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {x y : Cyc5} (h : Associated x y) :
    hecke_grossen q χ m k1 k2 x = hecke_grossen q χ m k1 k2 y := by
  rcases h with ⟨u, rfl⟩
  rw [hecke_grossen_mul, hecke_grossen_of_isUnit q χ m k1 k2 u.isUnit, mul_one]

/-! ### Section 5: Closure under Pointwise Product, Conjugation, and Squaring -/

private lemma hecke_ten_dvd_of_exp_eq {a b : ℤ}
    (h : Complex.exp (↑(-(2 * Real.pi * (a : ℝ) / 10)) * Complex.I) =
         Complex.exp (↑(-(2 * Real.pi * (b : ℝ) / 10)) * Complex.I)) :
    (10 : ℤ) ∣ (a - b) := by
  rcases Complex.exp_eq_exp_iff_exists_int.mp h with ⟨m, hm⟩
  have him := congrArg Complex.im hm
  simp [Complex.add_im, Complex.mul_im, Complex.mul_re] at him
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hreal : (b : ℝ) - (a : ℝ) = 10 * (m : ℝ) := by
    have : (2 * Real.pi) * ((b : ℝ) - (a : ℝ)) = (2 * Real.pi) * (10 * (m : ℝ)) := by linarith
    exact mul_left_cancel₀ h2pi this
  have hz : b - a = 10 * m := by exact_mod_cast hreal
  exact ⟨-m, by linarith⟩

private lemma hecke_exists_int_of_exp_phase_eq {α β : ℝ}
    (h : Complex.exp (↑(-(2 * Real.pi * α)) * Complex.I) =
         Complex.exp (↑(-(2 * Real.pi * β)) * Complex.I)) :
    ∃ d : ℤ, α - β = (d : ℝ) := by
  rcases Complex.exp_eq_exp_iff_exists_int.mp h with ⟨d, hd⟩
  have him := congrArg Complex.im hd
  simp [Complex.add_im, Complex.mul_im, Complex.mul_re] at him
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨-d, ?_⟩
  have : (2 * Real.pi) * (α - β) = (2 * Real.pi) * ((-d : ℤ) : ℝ) := by push_cast; linarith
  exact mul_left_cancel₀ h2pi this

lemma hecke_torsionShift_mul_dvd {q : ℕ} (χ₁ χ₂ : hecke_Char q) :
    (10 : ℤ) ∣ (hecke_torsionShift (χ₁ * χ₂) - (hecke_torsionShift χ₁ + hecke_torsionShift χ₂)) := by
  apply hecke_ten_dvd_of_exp_eq
  rw [← hecke_charEval_negZeta_eq_exp (χ₁ * χ₂), hecke_charEval_mul_char,
    hecke_charEval_negZeta_eq_exp χ₁, hecke_charEval_negZeta_eq_exp χ₂, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma hecke_torsionShift_conj_dvd {q : ℕ} (χ : hecke_Char q) :
    (10 : ℤ) ∣ (hecke_torsionShift (hecke_charConj χ) + hecke_torsionShift χ) := by
  have h := hecke_ten_dvd_of_exp_eq (a := hecke_torsionShift (hecke_charConj χ))
    (b := -hecke_torsionShift χ) ?_
  · simpa only [sub_neg_eq_add] using h
  · rw [← hecke_charEval_negZeta_eq_exp (hecke_charConj χ), hecke_charEval_conj,
      hecke_charEval_negZeta_eq_exp χ, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring

lemma hecke_alpha_mul_int {q : ℕ} [NeZero q] (χ₁ χ₂ : hecke_Char q) (k2₁ k2₂ : ℤ) :
    ∃ d : ℤ, (0 ≤ d ∧ d ≤ 1) ∧
      hecke_alpha χ₁ k2₁ + hecke_alpha χ₂ k2₂ - hecke_alpha (χ₁ * χ₂) (k2₁ + k2₂) = (d : ℝ) := by
  have hexp :
      Complex.exp (↑(-(2 * Real.pi * (hecke_alpha χ₁ k2₁ + hecke_alpha χ₂ k2₂))) * Complex.I) =
      Complex.exp (↑(-(2 * Real.pi * hecke_alpha (χ₁ * χ₂) (k2₁ + k2₂))) * Complex.I) := by
    rw [← hecke_charEval_phiUnit_mul_sign_eq_exp (χ₁ * χ₂) (k2₁ + k2₂),
      hecke_charEval_mul_char, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have h1 := hecke_charEval_phiUnit_mul_sign_eq_exp χ₁ k2₁
    have h2 := hecke_charEval_phiUnit_mul_sign_eq_exp χ₂ k2₂
    have hmul : hecke_charEval χ₁ (phiZpow 1) * hecke_charEval χ₂ (phiZpow 1) *
        ((-1 : ℂ) ^ k2₁ * (-1 : ℂ) ^ k2₂) =
        (hecke_charEval χ₁ (phiZpow 1) * (-1 : ℂ) ^ k2₁) *
        (hecke_charEval χ₂ (phiZpow 1) * (-1 : ℂ) ^ k2₂) := by ring
    rw [hmul, h1, h2, ← Complex.exp_add]
    congr 1; push_cast; ring
  obtain ⟨d, hd⟩ := hecke_exists_int_of_exp_phase_eq hexp
  have hlo : (-1 : ℝ) < (d : ℝ) := by
    linarith [hecke_alpha_nonneg χ₁ k2₁, hecke_alpha_nonneg χ₂ k2₂,
      hecke_alpha_lt_one (χ₁ * χ₂) (k2₁ + k2₂)]
  have hhi : (d : ℝ) < 2 := by
    linarith [hecke_alpha_lt_one χ₁ k2₁, hecke_alpha_lt_one χ₂ k2₂,
      hecke_alpha_nonneg (χ₁ * χ₂) (k2₁ + k2₂)]
  have hd_lo : -1 < d := by exact_mod_cast hlo
  have hd_hi : d < 2 := by exact_mod_cast hhi
  exact ⟨d, ⟨by omega, by omega⟩, hd⟩

lemma hecke_alpha_conj_int {q : ℕ} [NeZero q] (χ : hecke_Char q) (k2 : ℤ) :
    ∃ d : ℤ, (-1 ≤ d ∧ d ≤ 0) ∧
      -hecke_alpha χ k2 - hecke_alpha (hecke_charConj χ) (-k2) = (d : ℝ) := by
  have hexp :
      Complex.exp (↑(-(2 * Real.pi * (-hecke_alpha χ k2))) * Complex.I) =
      Complex.exp (↑(-(2 * Real.pi * hecke_alpha (hecke_charConj χ) (-k2))) * Complex.I) := by
    rw [← hecke_charEval_phiUnit_mul_sign_eq_exp (hecke_charConj χ) (-k2),
      hecke_charEval_conj]
    have hsign : ((-1 : ℂ) ^ (-k2)) = starRingEnd ℂ ((-1 : ℂ) ^ k2) := by
      have h1 : (-1 : ℂ) ^ (-k2) = ((-1 : ℂ) ^ k2)⁻¹ := zpow_neg _ _
      have hinv : ((-1 : ℂ) ^ k2) * ((-1 : ℂ) ^ k2) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        have : k2 + k2 = 2 * k2 := by ring
        rw [this, zpow_mul]
        norm_num
      have hself : ((-1 : ℂ) ^ k2)⁻¹ = (-1 : ℂ) ^ k2 :=
        eq_inv_of_mul_eq_one_right hinv |>.symm
      rw [h1, hself, map_zpow₀]
      simp
    rw [hsign, ← map_mul, hecke_charEval_phiUnit_mul_sign_eq_exp χ k2, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  obtain ⟨d, hd⟩ := hecke_exists_int_of_exp_phase_eq hexp
  have hlo : (-2 : ℝ) < (d : ℝ) := by
    linarith [hecke_alpha_lt_one χ k2, hecke_alpha_lt_one (hecke_charConj χ) (-k2)]
  have hhi : (d : ℝ) < 1 := by
    linarith [hecke_alpha_nonneg χ k2, hecke_alpha_nonneg (hecke_charConj χ) (-k2)]
  have hd_lo : -2 < d := by exact_mod_cast hlo
  have hd_hi : d < 1 := by exact_mod_cast hhi
  exact ⟨d, ⟨by omega, by omega⟩, hd⟩

/-- Pointwise product parameters for `hecke_grossen`. -/
noncomputable def hecke_mulK2 (k2₁ k2₂ : ℤ) : ℤ := k2₁ + k2₂

noncomputable def hecke_mulK1 {q : ℕ} (χ₁ χ₂ : hecke_Char q) (k1₁ k2₁ k1₂ k2₂ : ℤ) : ℤ :=
  (hecke_a1 χ₁ k1₁ k2₁ + hecke_a1 χ₂ k1₂ k2₂ - hecke_c (χ₁ * χ₂) (k2₁ + k2₂)) / 10

noncomputable def hecke_mulM {q : ℕ} [NeZero q] (χ₁ χ₂ : hecke_Char q)
    (m₁ k2₁ m₂ k2₂ : ℤ) : ℤ :=
  m₁ + m₂ + Classical.choose (hecke_alpha_mul_int χ₁ χ₂ k2₁ k2₂)

lemma hecke_a1_mul_param {q : ℕ} (χ₁ χ₂ : hecke_Char q) (k1₁ k2₁ k1₂ k2₂ : ℤ) :
    hecke_a1 (χ₁ * χ₂) (hecke_mulK1 χ₁ χ₂ k1₁ k2₁ k1₂ k2₂) (hecke_mulK2 k2₁ k2₂) =
      hecke_a1 χ₁ k1₁ k2₁ + hecke_a1 χ₂ k1₂ k2₂ := by
  unfold hecke_mulK1 hecke_mulK2 hecke_a1
  have hdvd : (10 : ℤ) ∣ (10 * k1₁ + hecke_c χ₁ k2₁ + (10 * k1₂ + hecke_c χ₂ k2₂) -
      hecke_c (χ₁ * χ₂) (k2₁ + k2₂)) := by
    obtain ⟨t1, ht1⟩ := hecke_ten_dvd_torsion_balance χ₁ k2₁
    obtain ⟨t2, ht2⟩ := hecke_ten_dvd_torsion_balance χ₂ k2₂
    obtain ⟨t12, ht12⟩ := hecke_ten_dvd_torsion_balance (χ₁ * χ₂) (k2₁ + k2₂)
    obtain ⟨ts, hts⟩ := hecke_torsionShift_mul_dvd χ₁ χ₂
    have h7 : (10 : ℤ) ∣ 7 * (hecke_c χ₁ k2₁ + hecke_c χ₂ k2₂ - hecke_c (χ₁ * χ₂) (k2₁ + k2₂)) := by
      refine ⟨t1 + t2 - t12 - ts, ?_⟩
      linarith
    rcases h7 with ⟨u, hu⟩
    have : (hecke_c χ₁ k2₁ + hecke_c χ₂ k2₂ - hecke_c (χ₁ * χ₂) (k2₁ + k2₂)) % 10 = 0 := by omega
    obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero this
    exact ⟨k1₁ + k1₂ + v, by linarith⟩
  have hmul := Int.mul_ediv_cancel' hdvd
  linarith

lemma hecke_tau_mul_param {q : ℕ} [NeZero q] (χ₁ χ₂ : hecke_Char q) (m₁ k2₁ m₂ k2₂ : ℤ) :
    hecke_tau (χ₁ * χ₂) (hecke_mulM χ₁ χ₂ m₁ k2₁ m₂ k2₂) (hecke_mulK2 k2₁ k2₂) =
      hecke_tau χ₁ m₁ k2₁ + hecke_tau χ₂ m₂ k2₂ := by
  unfold hecke_tau hecke_mulM hecke_mulK2
  set d : ℤ := Classical.choose (hecke_alpha_mul_int χ₁ χ₂ k2₁ k2₂)
  have hspec : hecke_alpha χ₁ k2₁ + hecke_alpha χ₂ k2₂ - hecke_alpha (χ₁ * χ₂) (k2₁ + k2₂) = (d : ℝ) :=
    (Classical.choose_spec (hecke_alpha_mul_int χ₁ χ₂ k2₁ k2₂)).2
  push_cast
  have hsum : (m₁ : ℝ) + (m₂ : ℝ) + (d : ℝ) + hecke_alpha (χ₁ * χ₂) (k2₁ + k2₂) =
      ((m₁ : ℝ) + hecke_alpha χ₁ k2₁) + ((m₂ : ℝ) + hecke_alpha χ₂ k2₂) := by linarith
  rw [hsum]
  ring

lemma hecke_grossen_mul_param (q : ℕ) [NeZero q] (χ₁ χ₂ : hecke_Char q)
    (m₁ k1₁ k2₁ m₂ k1₂ k2₂ : ℤ) (x : Cyc5) :
    hecke_grossen q χ₁ m₁ k1₁ k2₁ x * hecke_grossen q χ₂ m₂ k1₂ k2₂ x =
      hecke_grossen q (χ₁ * χ₂)
        (hecke_mulM χ₁ χ₂ m₁ k2₁ m₂ k2₂)
        (hecke_mulK1 χ₁ χ₂ k1₁ k2₁ k1₂ k2₂)
        (hecke_mulK2 k2₁ k2₂) x := by
  by_cases hx : x = 0
  · subst hx; simp
  rw [hecke_grossen_eq_exp q χ₁ m₁ k1₁ k2₁ hx,
    hecke_grossen_eq_exp q χ₂ m₂ k1₂ k2₂ hx,
    hecke_grossen_eq_exp q (χ₁ * χ₂) _ _ _ hx,
    hecke_a1_mul_param, hecke_tau_mul_param, hecke_charEval_mul_char]
  unfold hecke_mulK2
  have hmul :
      (hecke_charEval χ₁ x * Complex.exp (↑((hecke_a1 χ₁ k1₁ k2₁ : ℝ) * hecke_arg1 x +
        (k2₁ : ℝ) * hecke_arg2 x + hecke_tau χ₁ m₁ k2₁ * hecke_logRatio x) * Complex.I)) *
      (hecke_charEval χ₂ x * Complex.exp (↑((hecke_a1 χ₂ k1₂ k2₂ : ℝ) * hecke_arg1 x +
        (k2₂ : ℝ) * hecke_arg2 x + hecke_tau χ₂ m₂ k2₂ * hecke_logRatio x) * Complex.I)) =
      (hecke_charEval χ₁ x * hecke_charEval χ₂ x) *
      (Complex.exp (↑((hecke_a1 χ₁ k1₁ k2₁ : ℝ) * hecke_arg1 x +
        (k2₁ : ℝ) * hecke_arg2 x + hecke_tau χ₁ m₁ k2₁ * hecke_logRatio x) * Complex.I) *
       Complex.exp (↑((hecke_a1 χ₂ k1₂ k2₂ : ℝ) * hecke_arg1 x +
        (k2₂ : ℝ) * hecke_arg2 x + hecke_tau χ₂ m₂ k2₂ * hecke_logRatio x) * Complex.I)) := by ring
  rw [hmul, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- Conjugation parameters for `hecke_grossen`. -/
noncomputable def hecke_conjK2 (k2 : ℤ) : ℤ := -k2

noncomputable def hecke_conjK1 {q : ℕ} (χ : hecke_Char q) (k1 k2 : ℤ) : ℤ :=
  (-hecke_a1 χ k1 k2 - hecke_c (hecke_charConj χ) (-k2)) / 10

noncomputable def hecke_conjM {q : ℕ} [NeZero q] (χ : hecke_Char q) (m k2 : ℤ) : ℤ :=
  -m + Classical.choose (hecke_alpha_conj_int χ k2)

lemma hecke_a1_conj_param {q : ℕ} (χ : hecke_Char q) (k1 k2 : ℤ) :
    hecke_a1 (hecke_charConj χ) (hecke_conjK1 χ k1 k2) (hecke_conjK2 k2) =
      -hecke_a1 χ k1 k2 := by
  unfold hecke_conjK1 hecke_conjK2 hecke_a1
  have hdvd : (10 : ℤ) ∣ (-(10 * k1 + hecke_c χ k2) - hecke_c (hecke_charConj χ) (-k2)) := by
    obtain ⟨t1, ht1⟩ := hecke_ten_dvd_torsion_balance χ k2
    obtain ⟨t2, ht2⟩ := hecke_ten_dvd_torsion_balance (hecke_charConj χ) (-k2)
    obtain ⟨ts, hts⟩ := hecke_torsionShift_conj_dvd χ
    have h7 : (10 : ℤ) ∣ 7 * (-hecke_c χ k2 - hecke_c (hecke_charConj χ) (-k2)) := by
      refine ⟨-t1 - t2 - ts, ?_⟩
      linarith
    rcases h7 with ⟨u, hu⟩
    have : (-hecke_c χ k2 - hecke_c (hecke_charConj χ) (-k2)) % 10 = 0 := by omega
    obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero this
    exact ⟨-k1 + v, by linarith⟩
  have hmul := Int.mul_ediv_cancel' hdvd
  linarith

lemma hecke_tau_conj_param {q : ℕ} [NeZero q] (χ : hecke_Char q) (m k2 : ℤ) :
    hecke_tau (hecke_charConj χ) (hecke_conjM χ m k2) (hecke_conjK2 k2) =
      -hecke_tau χ m k2 := by
  unfold hecke_tau hecke_conjM hecke_conjK2
  set d : ℤ := Classical.choose (hecke_alpha_conj_int χ k2)
  have hspec : -hecke_alpha χ k2 - hecke_alpha (hecke_charConj χ) (-k2) = (d : ℝ) :=
    (Classical.choose_spec (hecke_alpha_conj_int χ k2)).2
  push_cast
  have hsum : -(m : ℝ) + (d : ℝ) + hecke_alpha (hecke_charConj χ) (-k2) =
      -((m : ℝ) + hecke_alpha χ k2) := by linarith
  rw [hsum]
  ring

lemma hecke_grossen_conj (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (x : Cyc5) :
    starRingEnd ℂ (hecke_grossen q χ m k1 k2 x) =
      hecke_grossen q (hecke_charConj χ)
        (hecke_conjM χ m k2) (hecke_conjK1 χ k1 k2) (hecke_conjK2 k2) x := by
  by_cases hx : x = 0
  · subst hx; simp
  rw [hecke_grossen_eq_exp q χ m k1 k2 hx,
    hecke_grossen_eq_exp q (hecke_charConj χ) _ _ _ hx,
    hecke_a1_conj_param, hecke_tau_conj_param, map_mul, ← Complex.exp_conj,
    hecke_charEval_conj]
  unfold hecke_conjK2
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma hecke_abs_conjM_le {q : ℕ} [NeZero q] (χ : hecke_Char q) (m k2 : ℤ) :
    |hecke_conjM χ m k2| ≤ |m| + 1 := by
  unfold hecke_conjM
  have ⟨h1, h2⟩ := (Classical.choose_spec (hecke_alpha_conj_int χ k2)).1
  set d := Classical.choose (hecke_alpha_conj_int χ k2)
  have hd : |d| ≤ 1 := abs_le.mpr ⟨h1, by omega⟩
  calc |-m + d| ≤ |-m| + |d| := abs_add_le _ _
    _ = |m| + |d| := by rw [abs_neg]
    _ ≤ |m| + 1 := by linarith

lemma hecke_abs_conjK1_le {q : ℕ} (χ : hecke_Char q) (k1 k2 : ℤ) :
    |hecke_conjK1 χ k1 k2| ≤ |k1| + 1 := by
  have ha := hecke_a1_conj_param χ k1 k2
  unfold hecke_a1 hecke_conjK2 at ha
  have hc1 := hecke_c_nonneg χ k2
  have hc2 := hecke_c_le_nine χ k2
  have hc3 := hecke_c_nonneg (hecke_charConj χ) (-k2)
  have hc4 := hecke_c_le_nine (hecke_charConj χ) (-k2)
  have hdiff : 10 * hecke_conjK1 χ k1 k2 + 10 * k1 =
      -(hecke_c χ k2 + hecke_c (hecke_charConj χ) (-k2)) := by linarith
  have h10 : hecke_conjK1 χ k1 k2 + k1 = 0 ∨ hecke_conjK1 χ k1 k2 + k1 = -1 := by omega
  rcases h10 with h | h
  · have : hecke_conjK1 χ k1 k2 = -k1 := by omega
    rw [this, abs_neg]; omega
  · have : hecke_conjK1 χ k1 k2 = -k1 - 1 := by omega
    rw [this]
    calc |-k1 - 1| = |-(k1 + 1)| := by ring_nf
      _ = |k1 + 1| := abs_neg _
      _ ≤ |k1| + |1| := abs_add_le _ _
      _ = |k1| + 1 := by norm_num

/-- Squaring parameters for `hecke_grossen`, matching `ψ²` for the 3-4-1 zero-free region. -/
noncomputable def hecke_sqK2 (k2 : ℤ) : ℤ := hecke_mulK2 k2 k2
noncomputable def hecke_sqK1 {q : ℕ} (χ : hecke_Char q) (k1 k2 : ℤ) : ℤ :=
  hecke_mulK1 χ χ k1 k2 k1 k2
noncomputable def hecke_sqM {q : ℕ} [NeZero q] (χ : hecke_Char q) (m k2 : ℤ) : ℤ :=
  hecke_mulM χ χ m k2 m k2

lemma hecke_a1_sq_param {q : ℕ} (χ : hecke_Char q) (k1 k2 : ℤ) :
    hecke_a1 (χ ^ 2) (hecke_sqK1 χ k1 k2) (hecke_sqK2 k2) = 2 * hecke_a1 χ k1 k2 := by
  rw [sq, hecke_sqK1, hecke_sqK2, hecke_a1_mul_param]; ring

lemma hecke_tau_sq_param {q : ℕ} [NeZero q] (χ : hecke_Char q) (m k2 : ℤ) :
    hecke_tau (χ ^ 2) (hecke_sqM χ m k2) (hecke_sqK2 k2) = 2 * hecke_tau χ m k2 := by
  rw [sq, hecke_sqM, hecke_sqK2, hecke_tau_mul_param]; ring

lemma hecke_grossen_sq (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (x : Cyc5) :
    (hecke_grossen q χ m k1 k2 x) ^ 2 =
      hecke_grossen q (χ ^ 2)
        (hecke_sqM χ m k2) (hecke_sqK1 χ k1 k2) (hecke_sqK2 k2) x := by
  rw [sq, sq, hecke_grossen_mul_param]
  rfl

lemma hecke_abs_sqM_le {q : ℕ} [NeZero q] (χ : hecke_Char q) (m k2 : ℤ) :
    |hecke_sqM χ m k2| ≤ 2 * |m| + 1 := by
  unfold hecke_sqM hecke_mulM
  have ⟨h1, h2⟩ := (Classical.choose_spec (hecke_alpha_mul_int χ χ k2 k2)).1
  set d := Classical.choose (hecke_alpha_mul_int χ χ k2 k2)
  have hd : |d| ≤ 1 := abs_le.mpr ⟨by omega, h2⟩
  calc |m + m + d| = |2 * m + d| := by ring_nf
    _ ≤ |2 * m| + |d| := abs_add_le _ _
    _ = 2 * |m| + |d| := by rw [abs_mul]; norm_num
    _ ≤ 2 * |m| + 1 := by linarith

lemma hecke_abs_sqK1_le {q : ℕ} (χ : hecke_Char q) (k1 k2 : ℤ) :
    |hecke_sqK1 χ k1 k2| ≤ 2 * |k1| + 2 := by
  have ha := hecke_a1_sq_param χ k1 k2
  unfold hecke_a1 hecke_sqK2 hecke_mulK2 at ha
  have hc1 := hecke_c_nonneg χ k2
  have hc2 := hecke_c_le_nine χ k2
  have hc3 := hecke_c_nonneg (χ ^ 2) (k2 + k2)
  have hc4 := hecke_c_le_nine (χ ^ 2) (k2 + k2)
  have hdiff : 10 * (hecke_sqK1 χ k1 k2 - 2 * k1) =
      2 * hecke_c χ k2 - hecke_c (χ ^ 2) (k2 + k2) := by linarith
  have hd : |hecke_sqK1 χ k1 k2 - 2 * k1| ≤ 2 := abs_le.mpr ⟨by omega, by omega⟩
  calc |hecke_sqK1 χ k1 k2| = |2 * k1 + (hecke_sqK1 χ k1 k2 - 2 * k1)| := by ring_nf
    _ ≤ |2 * k1| + |hecke_sqK1 χ k1 k2 - 2 * k1| := abs_add_le _ _
    _ = 2 * |k1| + |hecke_sqK1 χ k1 k2 - 2 * k1| := by rw [abs_mul]; norm_num
    _ ≤ 2 * |k1| + 2 := by linarith

lemma hecke_abs_sqK2_eq (k2 : ℤ) : |hecke_sqK2 k2| = 2 * |k2| := by
  unfold hecke_sqK2 hecke_mulK2
  have : k2 + k2 = 2 * k2 := by ring
  rw [this, abs_mul]; norm_num

/-! ### Section 6: Exact Triviality Characterization of `hecke_grossen` -/

private lemma hecke_arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg z = Real.arctan (z.im / z.re) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hcos : Real.cos (Complex.arg z) = z.re / ‖z‖ := Complex.cos_arg hz0
  have hsin : Real.sin (Complex.arg z) = z.im / ‖z‖ := Complex.sin_arg z
  have hcos_pos : 0 < Real.cos (Complex.arg z) := by rw [hcos]; exact div_pos hz hnorm_pos
  have htan : Real.tan (Complex.arg z) = z.im / z.re := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos, div_div_div_cancel_right₀ hnorm_pos.ne']
  have hlo : -(Real.pi / 2) < Complex.arg z := by
    by_contra h
    push_neg at h
    have hneg_pi : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
    have hcos_nonpos : Real.cos (Complex.arg z) ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    linarith
  have hhi : Complex.arg z < Real.pi / 2 := by
    by_contra h
    push_neg at h
    have hpi : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
    have hcos_nonpos : Real.cos (Complex.arg z) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos])
    linarith
  rw [← htan, Real.arctan_tan hlo hhi]

private lemma hecke_hasDerivAt_arctan_div (w : ℂ) :
    HasDerivAt (fun t : ℝ => Real.arctan ((t * w.im) / (1 + t * w.re))) w.im 0 := by
  have hnum : HasDerivAt (fun t : ℝ => t * w.im) w.im 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const w.im
  have hden : HasDerivAt (fun t : ℝ => 1 + t * w.re) w.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.re).const_add (1 : ℝ)
  have hq : HasDerivAt (fun t : ℝ => (t * w.im) / (1 + t * w.re)) w.im 0 := by
    have h := hnum.fun_div hden (by norm_num : (1 + (0 : ℝ) * w.re) ≠ 0)
    simpa using h
  have harc : HasDerivAt Real.arctan 1 ((0 : ℝ) * w.im / (1 + 0 * w.re)) := by
    simpa using Real.hasDerivAt_arctan (0 : ℝ)
  have hc := harc.comp (0 : ℝ) hq
  rw [one_mul] at hc
  exact hc

private lemma hecke_hasDerivAt_log_norm (w : ℂ) :
    HasDerivAt (fun t : ℝ => Real.log ‖(1 : ℂ) + (t : ℂ) * w‖) w.re 0 := by
  have hsq : ∀ t : ℝ, ‖(1 : ℂ) + (t : ℂ) * w‖ ^ 2 = (1 + t * w.re) ^ 2 + (t * w.im) ^ 2 := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero, zero_add, add_zero]
    ring
  have heq : (fun t : ℝ => Real.log ‖(1 : ℂ) + (t : ℂ) * w‖) =
      (fun t : ℝ => (1 / 2 : ℝ) * Real.log ((1 + t * w.re) ^ 2 + (t * w.im) ^ 2)) := by
    ext t
    rw [← hsq t, Real.log_pow]
    ring
  rw [heq]
  have hf1 : HasDerivAt (fun t : ℝ => (1 + t * w.re) ^ 2) (2 * w.re) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => 1 + t * w.re) w.re 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.re).const_add (1 : ℝ)
    simpa using h0.fun_pow 2
  have hf2 : HasDerivAt (fun t : ℝ => (t * w.im) ^ 2) 0 0 := by
    have h0 : HasDerivAt (fun t : ℝ => t * w.im) w.im 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const w.im
    simpa using h0.fun_pow 2
  have hf : HasDerivAt (fun t : ℝ => (1 + t * w.re) ^ 2 + (t * w.im) ^ 2) (2 * w.re) 0 := by
    simpa using hf1.fun_add hf2
  have hlog : HasDerivAt (fun t : ℝ => Real.log ((1 + t * w.re) ^ 2 + (t * w.im) ^ 2))
      (2 * w.re) 0 := by
    have h := hf.log (by norm_num : (1 + (0 : ℝ) * w.re) ^ 2 + ((0 : ℝ) * w.im) ^ 2 ≠ 0)
    simpa using h
  have hhalf := hlog.const_mul (1 / 2 : ℝ)
  simpa [mul_assoc] using hhalf

private lemma hecke_linear_vanishing_of_trivial (q : ℕ) [NeZero q]
    (χ : hecke_Char q) (m k1 k2 : ℤ)
    (htriv : ∀ x : Cyc5, x ≠ 0 → IsCoprime x (q : Cyc5) →
      hecke_grossen q χ m k1 k2 x = 1) (y : Cyc5) :
    (hecke_a1 χ k1 k2 : ℝ) * (emb1 y).im + (k2 : ℝ) * (emb2 y).im +
      hecke_tau χ m k2 * ((emb1 y).re - (emb2 y).re) = 0 := by
  let a1 : ℝ := (hecke_a1 χ k1 k2 : ℝ)
  let a2 : ℝ := (k2 : ℝ)
  let τ : ℝ := hecke_tau χ m k2
  let w1 : ℂ := emb1 y
  let w2 : ℂ := emb2 y
  let f : ℝ → ℝ := fun t =>
    a1 * Real.arctan ((t * w1.im) / (1 + t * w1.re)) +
    a2 * Real.arctan ((t * w2.im) / (1 + t * w2.re)) +
    τ * (Real.log ‖(1 : ℂ) + (t : ℂ) * w1‖ - Real.log ‖(1 : ℂ) + (t : ℂ) * w2‖)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : HasDerivAt f (a1 * w1.im + a2 * w2.im + τ * (w1.re - w2.re)) 0 := by
    have h1 := (hecke_hasDerivAt_arctan_div w1).const_mul a1
    have h2 := (hecke_hasDerivAt_arctan_div w2).const_mul a2
    have h3 := ((hecke_hasDerivAt_log_norm w1).sub (hecke_hasDerivAt_log_norm w2)).const_mul τ
    exact (h1.add h2).add h3
  have hcont : ContinuousAt f 0 := hderiv.continuousAt
  -- Sequence ε_n = q / (1 + n * q) → 0⁺
  let ε : ℕ → ℝ := fun n => (q : ℝ) / ((1 + n * q : ℕ) : ℝ)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by
    unfold ε; positivity
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    refine ⟨Nat.ceil (1 / δ) + 1, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)]
    have hn1 : (1 / δ : ℝ) < (n : ℝ) := by
      have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (1 / δ) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hden_pos : (0 : ℝ) < ((1 + n * q : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hden_pos]
    have hnq : (1 : ℝ) < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn1
    have hcast : ((1 + n * q : ℕ) : ℝ) = 1 + (n : ℝ) * (q : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith
  -- For sufficiently large n, f(ε n) = 0
  have hf_zero_ev : ∀ᶠ n : ℕ in Filter.atTop, f (ε n) = 0 := by
    have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
        |f (ε n)| < 2 * Real.pi ∧
        0 < 1 + ε n * w1.re ∧
        0 < 1 + ε n * w2.re := by
      have h1 : ∀ᶠ n : ℕ in Filter.atTop, |f (ε n)| < 2 * Real.pi := by
        have ht : Filter.Tendsto (fun n => f (ε n)) Filter.atTop (nhds 0) := by
          have ht0 := hcont.tendsto.comp hε_tendsto
          rw [hf0] at ht0
          exact ht0
        rw [Metric.tendsto_atTop] at ht
        obtain ⟨N, hN⟩ := ht (2 * Real.pi) (by positivity)
        exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
          simpa [Real.dist_eq] using hN n hn⟩
      have h2 : ∀ᶠ n : ℕ in Filter.atTop, 0 < 1 + ε n * w1.re := by
        have ht : Filter.Tendsto (fun n => 1 + ε n * w1.re) Filter.atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            (hε_tendsto.mul tendsto_const_nhds)
        exact ht.eventually (Ioi_mem_nhds (by norm_num))
      have h3 : ∀ᶠ n : ℕ in Filter.atTop, 0 < 1 + ε n * w2.re := by
        have ht : Filter.Tendsto (fun n => 1 + ε n * w2.re) Filter.atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            (hε_tendsto.mul tendsto_const_nhds)
        exact ht.eventually (Ioi_mem_nhds (by norm_num))
      exact h1.and (h2.and h3)
    refine hsmall.mono fun n ⟨hf_lt, hre1, hre2⟩ => ?_
    let N : ℕ := 1 + n * q
    let x : Cyc5 := (N : Cyc5) + (q : Cyc5) * y
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1_eq : emb1 x = ((N : ℝ) : ℂ) * ((1 : ℂ) + (ε n : ℂ) * w1) := by
      simp only [x, w1, ε, N, map_add, map_mul, map_natCast]
      have hNne : ((1 + n * q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      push_cast at hNne ⊢
      field_simp [hNne]
    have h2_eq : emb2 x = ((N : ℝ) : ℂ) * ((1 : ℂ) + (ε n : ℂ) * w2) := by
      simp only [x, w2, ε, N, map_add, map_mul, map_natCast]
      have hNne : ((1 + n * q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      push_cast at hNne ⊢
      field_simp [hNne]
    have hz1_re : 0 < ((1 : ℂ) + (ε n : ℂ) * w1).re := by
      simpa [Complex.add_re, Complex.mul_re] using hre1
    have hz2_re : 0 < ((1 : ℂ) + (ε n : ℂ) * w2).re := by
      simpa [Complex.add_re, Complex.mul_re] using hre2
    have hz1_ne : (1 : ℂ) + (ε n : ℂ) * w1 ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at hz1_re; exact lt_irrefl 0 hz1_re
    have hz2_ne : (1 : ℂ) + (ε n : ℂ) * w2 ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at hz2_re; exact lt_irrefl 0 hz2_re
    have hx_ne : x ≠ 0 := by
      intro hx0
      have : emb1 x = 0 := by rw [hx0, map_zero]
      rw [h1_eq] at this
      have hNne : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      exact mul_ne_zero hNne hz1_ne this
    have hmod_one : hecke_toMod q x = 1 := by
      have hsub : (q : Cyc5) ∣ (x - 1) := by
        refine ⟨(n : Cyc5) + y, ?_⟩
        dsimp only [x, N]
        push_cast; ring
      have heq := (hecke_toMod_eq_iff q x 1).mpr hsub
      simpa only [map_one] using heq
    have hcop : IsCoprime x (q : Cyc5) := by
      rw [← hecke_isUnit_toMod_iff, hmod_one]; exact isUnit_one
    have hchar1 : hecke_charEval χ x = 1 := by
      rw [hecke_charEval, hmod_one, map_one]
    have hgr1 : hecke_grossen q χ m k1 k2 x = 1 := htriv x hx_ne hcop
    -- Rewrite hecke_unit1 x, hecke_unit2 x, hecke_logRatio x in terms of 1 + ε n * w_j
    have hu1 : hecke_unit1 x = Complex.exp (↑(Real.arctan ((ε n * w1.im) / (1 + ε n * w1.re))) * Complex.I) := by
      unfold hecke_unit1
      rw [h1_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hNpos.le, Complex.ofReal_mul]
      have hNne : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      rw [mul_div_mul_left _ _ hNne]
      have harg := hecke_arg_eq_arctan_of_re_pos hz1_re
      have hre_s : ((1 : ℂ) + (ε n : ℂ) * w1).re = 1 + ε n * w1.re := by simp
      have him_s : ((1 : ℂ) + (ε n : ℂ) * w1).im = ε n * w1.im := by simp
      rw [hre_s, him_s] at harg
      rw [← harg]
      have hne : (‖(1 : ℂ) + (ε n : ℂ) * w1‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hz1_ne
      rw [div_eq_iff hne]
      exact (Complex.norm_mul_exp_arg_mul_I _).symm.trans (mul_comm _ _)
    have hu2 : hecke_unit2 x = Complex.exp (↑(Real.arctan ((ε n * w2.im) / (1 + ε n * w2.re))) * Complex.I) := by
      unfold hecke_unit2
      rw [h2_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hNpos.le, Complex.ofReal_mul]
      have hNne : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      rw [mul_div_mul_left _ _ hNne]
      have harg := hecke_arg_eq_arctan_of_re_pos hz2_re
      have hre_s : ((1 : ℂ) + (ε n : ℂ) * w2).re = 1 + ε n * w2.re := by simp
      have him_s : ((1 : ℂ) + (ε n : ℂ) * w2).im = ε n * w2.im := by simp
      rw [hre_s, him_s] at harg
      rw [← harg]
      have hne : (‖(1 : ℂ) + (ε n : ℂ) * w2‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hz2_ne
      rw [div_eq_iff hne]
      exact (Complex.norm_mul_exp_arg_mul_I _).symm.trans (mul_comm _ _)
    have hlr : hecke_logRatio x =
        Real.log ‖(1 : ℂ) + (ε n : ℂ) * w1‖ - Real.log ‖(1 : ℂ) + (ε n : ℂ) * w2‖ := by
      unfold hecke_logRatio
      rw [h1_eq, h2_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hNpos.le,
        mul_div_mul_left _ _ hNpos.ne']
      exact Real.log_div (norm_ne_zero_iff.mpr hz1_ne) (norm_ne_zero_iff.mpr hz2_ne)
    have hexp1 : Complex.exp (↑(f (ε n)) * Complex.I) = 1 := by
      rw [← hgr1]
      simp only [hecke_grossen, ite_eq_right hx_ne, hchar1, one_mul, hu1, hu2, hlr,
        ← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1
      simp only [f, a1, a2, τ]
      push_cast; ring
    rcases Complex.exp_eq_one_iff.mp hexp1 with ⟨d, hd⟩
    have him := congrArg Complex.im hd
    simp [Complex.mul_im, Complex.mul_re] at him
    have hf_eq : f (ε n) = (d : ℝ) * (2 * Real.pi) := by linarith
    rw [hf_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hf_lt
    have hd_abs : |(d : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hd_absz : |d| < 1 := by exact_mod_cast hd_abs
    have hd0 : d = 0 := by
      rcases abs_lt.mp hd_absz with ⟨h1, h2⟩; omega
    rw [hf_eq, hd0]; simp
  -- Use slope limit at 0 to conclude f'(0) = 0
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hε_tendsto
      (Filter.Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (hε_pos n).ne'))
  have hslope_zero : Filter.Tendsto (fun n => slope f 0 (ε n)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' (hf_zero_ev.mono fun n hn => ?_)
    simp [slope, vsub_eq_sub, smul_eq_mul, hn, hf0]
  exact tendsto_nhds_unique hslope hslope_zero

/-- Exact triviality characterization: `hecke_grossen q χ m k1 k2` is identically `1` on all
nonzero elements coprime to `q` if and only if `χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0`. -/
theorem hecke_grossen_trivial_iff (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) :
    (∀ x : Cyc5, x ≠ 0 → IsCoprime x (q : Cyc5) → hecke_grossen q χ m k1 k2 x = 1) ↔
      χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 := by
  constructor
  · intro htriv
    -- Step 1: Test with y = phiUnit to get τ = 0
    have hphi := hecke_linear_vanishing_of_trivial q χ m k1 k2 htriv Cyc5.phiUnit
    rw [emb1_phiUnit, emb2_phiUnit] at hphi
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_add] at hphi
    have hdiff_ne : phi - phiBar ≠ 0 := by
      have : phi - phiBar = Real.sqrt 5 := by unfold phi phiBar; ring
      rw [this]; positivity
    have htau0 : hecke_tau χ m k2 = 0 := (mul_eq_zero.mp hphi).resolve_right hdiff_ne
    -- Step 2: Test with y = zeta and y = zeta^2 to get a1 = 0 and k2 = 0
    have hz1 := hecke_linear_vanishing_of_trivial q χ m k1 k2 htriv Cyc5.zeta
    have hz2 := hecke_linear_vanishing_of_trivial q χ m k1 k2 htriv (Cyc5.zeta ^ 2)
    rw [htau0, zero_mul, add_zero, emb1_zeta, emb2_zeta] at hz1
    rw [htau0, zero_mul, add_zero, map_pow, map_pow, emb1_zeta, emb2_zeta, ← z2_eq_z1_sq] at hz2
    have hz2_sq : z2 ^ 2 = starRingEnd ℂ z1 := by
      rw [z2_eq_z1_sq, conj_z1]; ring
    rw [hz2_sq, Complex.conj_im] at hz2
    have hs1 : z1.im = Real.sin (2 * Real.pi / 5) := by
      unfold z1
      have : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_im]
    have hs1_pos : 0 < z1.im := by
      rw [hs1]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hdet_pos : 0 < z1.im ^ 2 + z2.im ^ 2 := by positivity
    have ha1_eq0 : (hecke_a1 χ k1 k2 : ℝ) = 0 := by
      have hcomb : (hecke_a1 χ k1 k2 : ℝ) * (z1.im ^ 2 + z2.im ^ 2) = 0 := by
        linear_combination z1.im * hz1 + z2.im * hz2
      exact (mul_eq_zero.mp hcomb).resolve_right hdet_pos.ne'
    have hk2_eq0 : (k2 : ℝ) = 0 := by
      have hcomb : (k2 : ℝ) * (z1.im ^ 2 + z2.im ^ 2) = 0 := by
        linear_combination z2.im * hz1 - z1.im * hz2
      exact (mul_eq_zero.mp hcomb).resolve_right hdet_pos.ne'
    have ha1_zero : hecke_a1 χ k1 k2 = 0 := by exact_mod_cast ha1_eq0
    have hk2_zero : k2 = 0 := by exact_mod_cast hk2_eq0
    -- Step 3: Deduce χ = 1
    have hχ1 : χ = 1 := by
      ext u
      rw [MulChar.one_apply_coe]
      obtain ⟨x0, hx0⟩ := hecke_toMod_surjective q (u : hecke_Mod q)
      -- Pick a nonzero lift x ≡ x0 (mod q)
      let x : Cyc5 := if x0 = 0 then (q : Cyc5) else x0
      have hx_ne : x ≠ 0 := by
        dsimp only [x]
        split_ifs with h0
        · intro hq0
          have hc0 : (q : ℤ) = 0 := by simpa [Cyc5.natCast_c0] using congrArg Cyc5.c0 hq0
          exact NeZero.ne q (by exact_mod_cast hc0)
        · exact h0
      have hx_mod : hecke_toMod q x = (u : hecke_Mod q) := by
        dsimp only [x]
        split_ifs with h0
        · rw [hecke_toMod_natCast_self, ← hx0, h0, map_zero]
        · exact hx0
      have hcop : IsCoprime x (q : Cyc5) := by
        rw [← hecke_isUnit_toMod_iff, hx_mod]; exact u.isUnit
      have hgr := htriv x hx_ne hcop
      rw [hecke_grossen, ite_eq_right hx_ne, ha1_zero, htau0, hk2_zero] at hgr
      simp only [zpow_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
        hecke_charEval, hx_mod] at hgr
      exact hgr
    -- Step 4: Deduce k1 = 0 and m = 0
    subst hχ1
    subst hk2_zero
    have hk1_zero : k1 = 0 := by
      unfold hecke_a1 at ha1_zero
      rw [hecke_c_principal_zero, add_zero] at ha1_zero
      omega
    have hm_zero : m = 0 := by
      unfold hecke_tau at htau0
      rw [hecke_alpha_principal_zero, add_zero] at htau0
      have hpi_log : Real.pi / Real.log phi ≠ 0 :=
        div_ne_zero Real.pi_pos.ne' (Real.log_pos phi_gt_one).ne'
      have hmR : (m : ℝ) = 0 := by
        have : (m : ℝ) * (Real.pi / Real.log phi) = 0 := by
          rw [← mul_div_assoc]; exact htau0
        exact (mul_eq_zero.mp this).resolve_right hpi_log
      exact_mod_cast hmR
    exact ⟨rfl, hm_zero, hk1_zero, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ x hx hcop
    rw [hecke_grossen_principal_zero q hx, hecke_charEval_principal, if_pos hcop]

end Cyc5Mitsui
