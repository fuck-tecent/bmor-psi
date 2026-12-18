import Mathlib
import Conjectures.BenGreen.PyjamaPower.Defs

/-!
# Section 4 of Korsky (2026): Distribution of Finite Circles (`lem_local`)

Proves `PyjamaUpper.lem_local`: for every prime `ℓ ≡ 11 (mod 12)` and every `m ≥ 1`
whose prime factors are at least `max p₀ (2 * ℓ + 1)`, and every surjective additive
homomorphism `Λ : CycloGaussMod ℓ m →+ ZMod m` satisfying the split-prime vanishing
condition on `ℤ[i]`, the pushforward of the uniform distribution on `circleGroup ℓ m`
dominates a difference distribution `X - X'` up to `∏_{p ∣ m} (1 - C_loc * p^(-1/4))`.
-/

namespace PyjamaUpper

open scoped BigOperators
open Polynomial

/-! ## Part 1: Gaussian Extensions `F[i]` and Finite Circle Subgroups -/

/-- Elements `a + b i` over a commutative ring `F`. -/
structure GaussField (F : Type*) where
  re : F
  im : F
  deriving DecidableEq

namespace GaussField

lemma ext {F : Type*} {a b : GaussField F} (hre : a.re = b.re) (him : a.im = b.im) :
    a = b := by
  cases a; cases b; congr

def equivProd (F : Type*) : GaussField F ≃ F × F where
  toFun a := (a.re, a.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (F : Type*) [Fintype F] : Fintype (GaussField F) :=
  Fintype.ofEquiv (F × F) (equivProd F).symm

lemma card_eq (F : Type*) [Fintype F] :
    Fintype.card (GaussField F) = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr (equivProd F), Fintype.card_prod, sq]

section Ring

variable {F : Type*} [CommRing F]

instance : Zero (GaussField F) := ⟨⟨0, 0⟩⟩
instance : One (GaussField F) := ⟨⟨1, 0⟩⟩
instance : Add (GaussField F) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (GaussField F) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (GaussField F) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (GaussField F) :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast (GaussField F) := ⟨fun n => ⟨(n : F), 0⟩⟩
instance : IntCast (GaussField F) := ⟨fun n => ⟨(n : F), 0⟩⟩

@[simp] lemma zero_re : (0 : GaussField F).re = 0 := rfl
@[simp] lemma zero_im : (0 : GaussField F).im = 0 := rfl
@[simp] lemma one_re : (1 : GaussField F).re = 1 := rfl
@[simp] lemma one_im : (1 : GaussField F).im = 0 := rfl
@[simp] lemma add_re (a b : GaussField F) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : GaussField F) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : GaussField F) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : GaussField F) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : GaussField F) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : GaussField F) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : GaussField F) :
    (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] lemma mul_im (a b : GaussField F) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : GaussField F).re = (n : F) := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : GaussField F).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : GaussField F).re = (n : F) := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : GaussField F).im = 0 := rfl

instance : CommRing (GaussField F) :=
  { zero_add := fun a => by apply GaussField.ext <;> simp, add_assoc := fun a b c => by apply GaussField.ext <;> simp [add_assoc], add_zero := fun a => by apply GaussField.ext <;> simp, add_comm := fun a b => by apply GaussField.ext <;> simp [add_comm],
    nsmul := nsmulRec, zsmul := zsmulRec,
    neg_add_cancel := fun a => by apply GaussField.ext <;> simp,
    sub_eq_add_neg := fun a b => by apply GaussField.ext <;> simp [sub_eq_add_neg],
    mul_assoc := fun a b c => by apply GaussField.ext <;> simp <;> ring,
    one_mul := fun a => by apply GaussField.ext <;> simp,
    mul_one := fun a => by apply GaussField.ext <;> simp,
    left_distrib := fun a b c => by apply GaussField.ext <;> simp <;> ring,
    right_distrib := fun a b c => by apply GaussField.ext <;> simp <;> ring,
    zero_mul := fun a => by apply GaussField.ext <;> simp,
    mul_zero := fun a => by apply GaussField.ext <;> simp,
    mul_comm := fun a b => by apply GaussField.ext <;> simp <;> ring,
    natCast_zero := by apply GaussField.ext <;> simp,
    natCast_succ := fun n => by apply GaussField.ext <;> simp,
    intCast_ofNat := fun n => by apply GaussField.ext <;> simp,
    intCast_negSucc := fun n => by apply GaussField.ext <;> simp }

/-- Conjugation `a + b i ↦ a - b i` on `GaussField F`. -/
def conj (F : Type*) [CommRing F] : GaussField F →+* GaussField F where
  toFun a := ⟨a.re, -a.im⟩
  map_one' := by apply GaussField.ext <;> simp
  map_mul' a b := by
    apply GaussField.ext
    · simp
    · simp; ring
  map_zero' := by apply GaussField.ext <;> simp
  map_add' a b := by apply GaussField.ext <;> simp [add_comm]

@[simp] lemma conj_re (a : GaussField F) : (conj F a).re = a.re := rfl
@[simp] lemma conj_im (a : GaussField F) : (conj F a).im = -a.im := rfl

/-- Multiplication by `t * i` in `GaussField F`. -/
def iMul (t : F) (a : GaussField F) : GaussField F := ⟨0, t⟩ * a

@[simp] lemma iMul_re (t : F) (a : GaussField F) : (iMul t a).re = -(t * a.im) := by
  simp [iMul]

@[simp] lemma iMul_im (t : F) (a : GaussField F) : (iMul t a).im = t * a.re := by
  simp [iMul]

/-- Norm `a^2 + b^2` on `GaussField F`. -/
def normSq (a : GaussField F) : F := a.re ^ 2 + a.im ^ 2

lemma mul_conj_eq (a : GaussField F) : a * conj F a = ⟨normSq a, 0⟩ := by
  apply GaussField.ext <;> simp [normSq] <;> ring

lemma normSq_mul (a b : GaussField F) : normSq (a * b) = normSq a * normSq b := by
  simp only [normSq, mul_re, mul_im]; ring

lemma normSq_one : normSq (1 : GaussField F) = 1 := by
  simp [normSq]

lemma normSq_conj (a : GaussField F) : normSq (conj F a) = normSq a := by
  simp [normSq]

/-- The ratio homomorphism `u ↦ u / conj(u)` on `(GaussField F)ˣ`. -/
def ratioHom (F : Type*) [CommRing F] : (GaussField F)ˣ →* (GaussField F)ˣ where
  toFun u := u * (Units.map (conj F).toMonoidHom u)⁻¹
  map_one' := by simp
  map_mul' u v := by rw [map_mul, mul_inv]; ac_rfl

/-- The norm-1 subgroup `{u ∈ (GaussField F)ˣ | normSq u = 1}`. -/
def circleSubgroup (F : Type*) [CommRing F] : Subgroup (GaussField F)ˣ where
  carrier := {u | normSq (u : GaussField F) = 1}
  mul_mem' {u v} hu hv := by
    change normSq ((u : GaussField F) * (v : GaussField F)) = 1
    rw [normSq_mul, hu, hv, mul_one]
  one_mem' := normSq_one
  inv_mem' {u} hu := by
    change normSq ((u⁻¹ : (GaussField F)ˣ) : GaussField F) = 1
    have hmul : normSq ((u⁻¹ : (GaussField F)ˣ) : GaussField F) *
        normSq (u : GaussField F) = 1 := by
      rw [← normSq_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, normSq_one]
    rwa [hu, mul_one] at hmul

instance [DecidableEq F] : DecidablePred (· ∈ circleSubgroup F) :=
  fun u => inferInstanceAs (Decidable (normSq (u : GaussField F) = 1))

instance [Fintype F] [DecidableEq F] : Fintype (circleSubgroup F) :=
  Subtype.fintype (· ∈ circleSubgroup F)

private lemma circleSubgroup_val_inv (v : circleSubgroup F) :
    ((v⁻¹ : circleSubgroup F).1 : GaussField F) = conj F (v.1 : GaussField F) := by
  have h1 : (v.1 : GaussField F) * conj F (v.1 : GaussField F) = 1 := by
    rw [mul_conj_eq, v.2]; rfl
  have h2 : ((v⁻¹ : circleSubgroup F).1 : GaussField F) * (v.1 : GaussField F) = 1 := by
    change ((v.1⁻¹ : (GaussField F)ˣ) : GaussField F) * (v.1 : GaussField F) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc ((v⁻¹ : circleSubgroup F).1 : GaussField F)
      = ((v⁻¹ : circleSubgroup F).1 : GaussField F) *
          ((v.1 : GaussField F) * conj F (v.1 : GaussField F)) := by rw [h1, mul_one]
    _ = (((v⁻¹ : circleSubgroup F).1 : GaussField F) * (v.1 : GaussField F)) *
          conj F (v.1 : GaussField F) := by ring
    _ = conj F (v.1 : GaussField F) := by rw [h2, one_mul]

end Ring

section Field

variable {F : Type*} [Field F]

private lemma isUnit_iff_normSq_ne_zero (a : GaussField F) :
    IsUnit a ↔ normSq a ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have hmul : normSq (u : GaussField F) *
        normSq ((u⁻¹ : (GaussField F)ˣ) : GaussField F) = 1 := by
      rw [← normSq_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, normSq_one]
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  · intro hne
    refine ⟨⟨a, ⟨(normSq a)⁻¹ * a.re, -((normSq a)⁻¹ * a.im)⟩, ?_, ?_⟩, rfl⟩
    · apply GaussField.ext
      · simp only [mul_re, one_re]
        have : a.re * ((normSq a)⁻¹ * a.re) - a.im * -((normSq a)⁻¹ * a.im) =
            (normSq a)⁻¹ * normSq a := by simp only [normSq]; ring
        rw [this, inv_mul_cancel₀ hne]
      · simp only [mul_im, one_im]; ring
    · apply GaussField.ext
      · simp only [mul_re, one_re]
        have : (normSq a)⁻¹ * a.re * a.re - -((normSq a)⁻¹ * a.im) * a.im =
            (normSq a)⁻¹ * normSq a := by simp only [normSq]; ring
        rw [this, inv_mul_cancel₀ hne]
      · simp only [mul_im, one_im]; ring

lemma ratioHom_range_eq_circleSubgroup (h2 : (2 : F) ≠ 0) :
    (ratioHom F).range = circleSubgroup F := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    change normSq ((ratioHom F u : (GaussField F)ˣ) : GaussField F) = 1
    have hcu : (ratioHom F u : GaussField F) * conj F (u : GaussField F) = (u : GaussField F) := by
      have h : (ratioHom F u) * Units.map (conj F).toMonoidHom u = u := by
        simp [ratioHom, mul_assoc]
      exact congr_arg Units.val h
    have hns : normSq (ratioHom F u : GaussField F) * normSq (conj F (u : GaussField F)) =
        normSq (u : GaussField F) := by
      rw [← normSq_mul, hcu]
    rw [normSq_conj] at hns
    have hu_ne : normSq (u : GaussField F) ≠ 0 :=
      (isUnit_iff_normSq_ne_zero _).mp u.isUnit
    exact mul_right_cancel₀ hu_ne (hns.trans (one_mul _).symm)
  · intro hv
    change normSq (v : GaussField F) = 1 at hv
    by_cases hneg : (v : GaussField F) = -1
    · let w : (GaussField F)ˣ :=
        ⟨⟨0, 1⟩, ⟨0, -1⟩, by apply GaussField.ext <;> simp, by apply GaussField.ext <;> simp⟩
      refine ⟨w, Units.ext ?_⟩
      have hcw : ((Units.map (conj F).toMonoidHom w)⁻¹ : (GaussField F)ˣ) = w := by
        apply inv_eq_of_mul_eq_one_right
        apply Units.ext
        change (⟨0, -1⟩ : GaussField F) * ⟨0, 1⟩ = 1
        apply GaussField.ext <;> simp
      change ((w * (Units.map (conj F).toMonoidHom w)⁻¹ : (GaussField F)ˣ) : GaussField F) =
        (v : GaussField F)
      rw [hcw, hneg]
      change (⟨0, 1⟩ : GaussField F) * ⟨0, 1⟩ = -1
      apply GaussField.ext <;> simp
    · let a : GaussField F := (v : GaussField F) + 1
      have ha_ne : normSq a ≠ 0 := by
        have hns : normSq a = 2 * ((v : GaussField F).re + 1) := by
          have : normSq a = normSq (v : GaussField F) + 2 * (v : GaussField F).re + 1 := by
            simp only [a, normSq, add_re, add_im, one_re, one_im]; ring
          rw [this, hv]; ring
        rw [hns]
        refine mul_ne_zero h2 fun hre => hneg ?_
        have hre' : (v : GaussField F).re = -1 := eq_neg_of_add_eq_zero_left hre
        have him2 : (v : GaussField F).im ^ 2 = 0 := by
          have := hv; simp only [normSq, hre'] at this; linear_combination this
        have him : (v : GaussField F).im = 0 := sq_eq_zero_iff.mp him2
        apply GaussField.ext <;> simp [hre', him]
      obtain ⟨w, hw⟩ := (isUnit_iff_normSq_ne_zero a).mpr ha_ne
      refine ⟨w, ?_⟩
      apply mul_right_cancel (b := Units.map (conj F).toMonoidHom w)
      rw [show ratioHom F w * Units.map (conj F).toMonoidHom w = w by simp [ratioHom, mul_assoc]]
      apply Units.ext
      change (w : GaussField F) = (v : GaussField F) * conj F (w : GaussField F)
      rw [hw]
      have hvc : (v : GaussField F) * conj F (v : GaussField F) = 1 := by
        rw [mul_conj_eq, hv]; rfl
      simp only [a, map_add, map_one, mul_add, hvc, mul_one, add_comm]

lemma card_circleSubgroup_bounds [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0) :
    Fintype.card F - 1 ≤ Fintype.card (circleSubgroup F) ∧
      Fintype.card (circleSubgroup F) ≤ Fintype.card F + 1 := by
  let S := circleSubgroup F
  let T := {t : F // t ^ 2 + 1 ≠ 0}
  let m1 : S := ⟨-1, by
    change normSq (-1 : GaussField F) = 1
    simp [normSq]⟩
  let S' := {v : S // v ≠ m1}
  let toS' : T → S' := fun ⟨t, ht⟩ => by
    let d : F := 1 + t ^ 2
    have hd : d ≠ 0 := by dsimp [d]; rwa [add_comm]
    let g : GaussField F := ⟨(1 - t ^ 2) / d, (2 * t) / d⟩
    have hns : normSq g = 1 := by
      simp only [g, normSq]; field_simp [hd]; dsimp [d]; ring
    have hu : IsUnit g := (isUnit_iff_normSq_ne_zero g).mpr (by rw [hns]; exact one_ne_zero)
    let v : S := ⟨hu.unit, by change normSq g = 1; exact hns⟩
    refine ⟨v, fun heq => ?_⟩
    have hre : ((v.1 : GaussField F)).re = (-1 : F) := by
      have := congr_arg (fun z : S => (z.1 : GaussField F).re) heq
      simpa [m1] using this
    change (1 - t ^ 2) / d = -1 at hre
    have h0 : (1 - t ^ 2) = -1 * d := (div_eq_iff hd).mp hre
    have h20 : (2 : F) = 0 := by dsimp [d] at h0; linear_combination h0
    exact h2 h20
  let fromS' : S' → T := fun ⟨v, hv⟩ => by
    have hre_ne : 1 + (v.1 : GaussField F).re ≠ 0 := by
      intro h0
      apply hv
      have hre : (v.1 : GaussField F).re = -1 := eq_neg_of_add_eq_zero_right h0
      have him2 : (v.1 : GaussField F).im ^ 2 = 0 := by
        have hns : normSq (v.1 : GaussField F) = 1 := v.2
        simp only [normSq, hre] at hns; linear_combination hns
      have him : (v.1 : GaussField F).im = 0 := sq_eq_zero_iff.mp him2
      apply Subtype.ext; apply Units.ext
      apply GaussField.ext <;> simp [m1, hre, him]
    let t : F := (v.1 : GaussField F).im / (1 + (v.1 : GaussField F).re)
    refine ⟨t, ?_⟩
    have hcalc : t ^ 2 + 1 = 2 / (1 + (v.1 : GaussField F).re) := by
      have hns : (v.1 : GaussField F).re ^ 2 + (v.1 : GaussField F).im ^ 2 = 1 := v.2
      dsimp [t]; field_simp [hre_ne]; linear_combination hns
    rw [hcalc]
    exact div_ne_zero h2 hre_ne
  have hbij : Function.Bijective toS' := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fromS', ?_, ?_⟩
    · rintro ⟨t, ht⟩
      apply Subtype.ext
      change (2 * t / (1 + t ^ 2)) / (1 + (1 - t ^ 2) / (1 + t ^ 2)) = t
      have hd : 1 + t ^ 2 ≠ 0 := by rwa [add_comm]
      have hden : 1 + (1 - t ^ 2) / (1 + t ^ 2) = 2 / (1 + t ^ 2) := by
        field_simp [hd]; ring
      rw [hden]; field_simp [hd, h2]
    · rintro ⟨v, hv⟩
      apply Subtype.ext; apply Subtype.ext; apply Units.ext
      have hre_ne : 1 + (v.1 : GaussField F).re ≠ 0 := by
        intro h0; apply hv
        have hre : (v.1 : GaussField F).re = -1 := eq_neg_of_add_eq_zero_right h0
        have him : (v.1 : GaussField F).im = 0 := by
          have hns : (v.1 : GaussField F).re ^ 2 + (v.1 : GaussField F).im ^ 2 = 1 := v.2
          rw [hre] at hns; exact sq_eq_zero_iff.mp (by linear_combination hns)
        apply Subtype.ext; apply Units.ext; apply GaussField.ext <;> simp [m1, hre, him]
      have hns : (v.1 : GaussField F).re ^ 2 + (v.1 : GaussField F).im ^ 2 = 1 := v.2
      set x := (v.1 : GaussField F).re
      set y := (v.1 : GaussField F).im
      have hd : 1 + (y / (1 + x)) ^ 2 = 2 / (1 + x) := by
        field_simp [hre_ne]; linear_combination hns
      apply GaussField.ext
      · change (1 - (y / (1 + x)) ^ 2) / (1 + (y / (1 + x)) ^ 2) = x
        rw [hd]; field_simp [hre_ne, h2]; linear_combination -hns
      · change (2 * (y / (1 + x))) / (1 + (y / (1 + x)) ^ 2) = y
        rw [hd]; field_simp [hre_ne, h2]
  have hcard_S' : Fintype.card S' = Fintype.card T :=
    (Fintype.card_of_bijective hbij).symm
  have hcard_S : Fintype.card S = Fintype.card S' + 1 := by
    have := Fintype.card_subtype_compl (fun v : S => v = m1)
    have h1 : Fintype.card {v : S // v = m1} = 1 := Fintype.card_unique
    change Fintype.card S' = Fintype.card S - Fintype.card {v : S // v = m1} at this
    rw [h1] at this
    have hpos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨m1⟩
    omega
  have hbad : Fintype.card {t : F // t ^ 2 + 1 = 0} ≤ 2 := by
    let P : F[X] := X ^ 2 + 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc : P.coeff 2 = 1 := by
        simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      rw [h0, Polynomial.coeff_zero] at hc
      exact zero_ne_one hc
    have hdeg : P.natDegree ≤ 2 := by
      exact le_trans (Polynomial.natDegree_add_le _ _) (by simp)
    have hsub : (Finset.univ.filter fun t : F => t ^ 2 + 1 = 0) ⊆ P.roots.toFinset := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simpa [P] using ht.2
    calc Fintype.card {t : F // t ^ 2 + 1 = 0}
        = (Finset.univ.filter fun t : F => t ^ 2 + 1 = 0).card := Fintype.card_subtype _
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 2 := hdeg
  have hT : Fintype.card T + Fintype.card {t : F // t ^ 2 + 1 = 0} = Fintype.card F := by
    have := Fintype.card_subtype_compl (fun t : F => t ^ 2 + 1 = 0)
    have hle : Fintype.card {t : F // t ^ 2 + 1 = 0} ≤ Fintype.card F :=
      Fintype.card_subtype_le _
    change Fintype.card T = Fintype.card F - Fintype.card {t : F // t ^ 2 + 1 = 0} at this
    omega
  change Fintype.card F - 1 ≤ Fintype.card S ∧ Fintype.card S ≤ Fintype.card F + 1
  omega

private lemma card_line_inter_circle_le_two_aux [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (a b c : F) (ha : a ≠ 0) :
    (Finset.univ.filter fun v : circleSubgroup F =>
      a * (v.1 : GaussField F).re + b * (v.1 : GaussField F).im = c).card ≤ 2 := by
  let L := Finset.univ.filter fun v : circleSubgroup F =>
    a * (v.1 : GaussField F).re + b * (v.1 : GaussField F).im = c
  let A : F := a ^ 2 + b ^ 2
  let B : F := 2 * b * c
  let D : F := c ^ 2 - a ^ 2
  let Q : F[X] := C A * X ^ 2 - C B * X + C D
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc0 : D = 0 := by
      have := congr_arg (fun P : F[X] => P.coeff 0) h0
      simpa [Q] using this
    have hc_ne : c ≠ 0 := fun hc => ha (sq_eq_zero_iff.mp (by dsimp [D] at hc0; rw [hc] at hc0; linear_combination -hc0))
    have hc1 : -B = 0 := by
      have := congr_arg (fun P : F[X] => P.coeff 1) h0
      simpa [Q, Polynomial.coeff_X_pow] using this
    have hb0 : b = 0 := by
      have hmul0 : 2 * b * c = 0 := neg_eq_zero.mp hc1
      rcases mul_eq_zero.mp hmul0 with h2b | hc0'
      · exact (mul_eq_zero.mp h2b).resolve_left h2
      · exact absurd hc0' hc_ne
    have hc2 : A = 0 := by
      have := congr_arg (fun P : F[X] => P.coeff 2) h0
      simpa [Q, Polynomial.coeff_X_pow] using this
    dsimp [A] at hc2
    rw [hb0] at hc2
    exact ha (sq_eq_zero_iff.mp (by linear_combination hc2))
  have hQ_deg : Q.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])
    · exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; norm_num)
  have him_inj : Set.InjOn (fun v : circleSubgroup F => (v.1 : GaussField F).im) (L : Set _) := by
    intro v₁ hv₁ v₂ hv₂ him
    simp only [Finset.mem_coe, L, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    dsimp only at him
    have hre : (v₁.1 : GaussField F).re = (v₂.1 : GaussField F).re := by
      apply mul_left_cancel₀ ha
      rw [him] at hv₁
      linear_combination hv₁ - hv₂
    apply Subtype.ext; apply Units.ext; apply GaussField.ext
    · exact hre
    · exact him
  have him_root : Finset.image (fun v : circleSubgroup F => (v.1 : GaussField F).im) L ⊆
      Q.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
    have hns : (v.1 : GaussField F).re ^ 2 + (v.1 : GaussField F).im ^ 2 = 1 := v.2
    have hax : a * (v.1 : GaussField F).re = c - b * (v.1 : GaussField F).im := by
      linear_combination hv
    simp only [Q, A, B, D, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination a ^ 2 * hns - (a * (v.1 : GaussField F).re + (c - b * (v.1 : GaussField F).im)) * hax
  calc L.card
      = (Finset.image (fun v : circleSubgroup F => (v.1 : GaussField F).im) L).card :=
          (Finset.card_image_of_injOn him_inj).symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card him_root
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ 2 := hQ_deg

private lemma card_line_inter_circle_le_two [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (a b c : F) (hab : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter fun v : circleSubgroup F =>
      a * (v.1 : GaussField F).re + b * (v.1 : GaussField F).im = c).card ≤ 2 := by
  rcases hab with ha | hb
  · exact card_line_inter_circle_le_two_aux h2 a b c ha
  · let iu : circleSubgroup F :=
      ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by apply GaussField.ext <;> simp, by apply GaussField.ext <;> simp⟩, by
        change (0 : F) ^ 2 + 1 ^ 2 = 1; ring⟩
    have hcard :
        (Finset.univ.filter fun v : circleSubgroup F =>
          a * (v.1 : GaussField F).re + b * (v.1 : GaussField F).im = c).card =
        (Finset.univ.filter fun w : circleSubgroup F =>
          (-b) * (w.1 : GaussField F).re + a * (w.1 : GaussField F).im = c).card := by
      refine Finset.card_bij (fun v _ => iu * v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have hre : ((iu * v : circleSubgroup F).1 : GaussField F).re = -(v.1 : GaussField F).im := by
          change (0 : F) * (v.1 : GaussField F).re - 1 * (v.1 : GaussField F).im = _; ring
        have him : ((iu * v : circleSubgroup F).1 : GaussField F).im = (v.1 : GaussField F).re := by
          change (0 : F) * (v.1 : GaussField F).im + 1 * (v.1 : GaussField F).re = _; ring
        rw [hre, him]; linear_combination hv
      · intro v₁ _ v₂ _ h; exact mul_left_cancel h
      · intro w hw
        refine ⟨iu⁻¹ * w, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hre : ((iu⁻¹ * w : circleSubgroup F).1 : GaussField F).re = (w.1 : GaussField F).im := by
          change (0 : F) * (w.1 : GaussField F).re - (-1) * (w.1 : GaussField F).im = _; ring
        have him : ((iu⁻¹ * w : circleSubgroup F).1 : GaussField F).im = -(w.1 : GaussField F).re := by
          change (0 : F) * (w.1 : GaussField F).im + (-1) * (w.1 : GaussField F).re = _; ring
        rw [hre, him]; linear_combination hw
    rw [hcard]
    exact card_line_inter_circle_le_two_aux h2 (-b) a c (neg_ne_zero.mpr hb)

private lemma card_irregular_le_two [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    {A : Type*} [AddCommGroup A] [DecidableEq A]
    (lam : GaussField F →+ A) (hlam : lam ≠ 0) :
    (Finset.univ.filter fun v : circleSubgroup F =>
      ∀ t : F, lam (iMul t (v.1 : GaussField F)) = 0).card ≤ 2 := by
  let Bad := Finset.univ.filter fun v : circleSubgroup F =>
    ∀ t : F, lam (iMul t (v.1 : GaussField F)) = 0
  change Bad.card ≤ 2
  by_cases hempty : Bad = ∅
  · rw [hempty]; simp
  · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hv₀_bad : ∀ t : F, lam (iMul t (v₀.1 : GaussField F)) = 0 :=
      (Finset.mem_filter.mp hv₀).2
    have hw_ex : ∃ w : GaussField F, lam w ≠ 0 := by
      by_contra h
      push Not at h
      exact hlam (AddMonoidHom.ext h)
    obtain ⟨w, hw⟩ := hw_ex
    have hsub : Bad ⊆ Finset.univ.filter fun v : circleSubgroup F =>
        (-(v₀.1 : GaussField F).im) * (v.1 : GaussField F).re +
          (v₀.1 : GaussField F).re * (v.1 : GaussField F).im = 0 := by
      intro v hv
      have hv_bad : ∀ t : F, lam (iMul t (v.1 : GaussField F)) = 0 :=
        (Finset.mem_filter.mp hv).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hD
      set D := -(v₀.1 : GaussField F).im * (v.1 : GaussField F).re +
        (v₀.1 : GaussField F).re * (v.1 : GaussField F).im
      let t : F := (w.re * (v.1 : GaussField F).re + w.im * (v.1 : GaussField F).im) * D⁻¹
      let s : F := -((w.re * (v₀.1 : GaussField F).re + w.im * (v₀.1 : GaussField F).im) * D⁻¹)
      have hdecomp : w = iMul t (v₀.1 : GaussField F) + iMul s (v.1 : GaussField F) := by
        apply GaussField.ext
        · simp only [add_re, iMul_re, t, s]
          have hlhs : -((w.re * (v.1 : GaussField F).re + w.im * (v.1 : GaussField F).im) * D⁻¹ *
                (v₀.1 : GaussField F).im) +
              -(-((w.re * (v₀.1 : GaussField F).re + w.im * (v₀.1 : GaussField F).im) * D⁻¹) *
                (v.1 : GaussField F).im) = w.re * (D * D⁻¹) := by dsimp [D]; ring
          rw [hlhs, mul_inv_cancel₀ hD, mul_one]
        · simp only [add_im, iMul_im, t, s]
          have hlhs : (w.re * (v.1 : GaussField F).re + w.im * (v.1 : GaussField F).im) * D⁻¹ *
                (v₀.1 : GaussField F).re +
              -((w.re * (v₀.1 : GaussField F).re + w.im * (v₀.1 : GaussField F).im) * D⁻¹) *
                (v.1 : GaussField F).re = w.im * (D * D⁻¹) := by dsimp [D]; ring
          rw [hlhs, mul_inv_cancel₀ hD, mul_one]
      have h0 : lam w = 0 := by rw [hdecomp, map_add, hv₀_bad t, hv_bad s, add_zero]
      exact hw h0
    have hne : -(v₀.1 : GaussField F).im ≠ 0 ∨ (v₀.1 : GaussField F).re ≠ 0 := by
      by_contra h
      have him : (v₀.1 : GaussField F).im = 0 := by
        by_contra hne'; exact h (Or.inl (neg_ne_zero.mpr hne'))
      have hre : (v₀.1 : GaussField F).re = 0 := by
        by_contra hne'; exact h (Or.inr hne')
      have hns : normSq (v₀.1 : GaussField F) = 1 := v₀.2
      simp [normSq, hre, him] at hns
    exact le_trans (Finset.card_le_card hsub)
      (card_line_inter_circle_le_two h2 _ _ 0 hne)

end Field

end GaussField

/-! ## Part 2: Discrete Fourier Analysis and Fourth-Moment Character Sum Bound -/

/-- Additive character `x ↦ exp(2π i x / p)` on `ZMod p`. -/
private noncomputable def ep (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))

private lemma ep_zero (p : ℕ) : ep p 0 = 1 := by
  simp [ep]

private lemma ep_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    ep p (x + y) = ep p x * ep p y := by
  simp only [ep, ← Complex.exp_add, ZMod.val_add]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hdiv : (x.val + y.val) % p + p * ((x.val + y.val) / p) = x.val + y.val := by
    rw [add_comm]; exact Nat.div_add_mod (x.val + y.val) p
  let q : ℕ := (x.val + y.val) / p
  have hC : (((x.val + y.val) % p : ℕ) : ℂ) = (x.val : ℂ) + (y.val : ℂ) - (p : ℂ) * (q : ℂ) := by
    have : (((x.val + y.val) % p : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) = (x.val : ℂ) + (y.val : ℂ) := by
      exact_mod_cast hdiv
    linear_combination this
  have harg : 2 * Real.pi * Complex.I * (((x.val + y.val) % p : ℕ) : ℂ) / (p : ℂ) =
      (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) +
        2 * Real.pi * Complex.I * (y.val : ℂ) / (p : ℂ)) +
      (-((q : ℂ) * (2 * Real.pi * Complex.I))) := by
    rw [hC]; field_simp [hp]; ring
  rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I, one_pow, inv_one, mul_one]

private lemma ep_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    ep p (-x) = starRingEnd ℂ (ep p x) := by
  have h1 : ep p (-x) * ep p x = 1 := by rw [← ep_add, neg_add_cancel, ep_zero]
  have h2 : starRingEnd ℂ (ep p x) * ep p x = 1 := by
    simp only [ep, ← Complex.exp_conj, ← Complex.exp_add]
    have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ)) =
        -(2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ)) := by
      have harg : 2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) =
          ((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, neg_add_cancel, Complex.exp_zero]
  have hne : ep p x ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma norm_ep (p : ℕ) (x : ZMod p) : ‖ep p x‖ = 1 := by
  simp only [ep]
  have harg : 2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma sum_ep_univ {p : ℕ} [Fact p.Prime] (r : ZMod p) :
    ∑ x : ZMod p, ep p (r * x) = if r = 0 then (p : ℂ) else 0 := by
  have hp : p.Prime := Fact.out
  by_cases hr : r = 0
  · subst hr; simp [ep_zero, ZMod.card]
  · simp only [hr, ↓reduceIte]
    let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ r hr
    have hperm : ∑ x : ZMod p, ep p (r * x) = ∑ x : ZMod p, ep p x :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hperm]
    let ζ : ℂ := ep p 1
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have harg : 2 * Real.pi * Complex.I * ((1 : ZMod p).val : ℂ) / (p : ℂ) =
          ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
        have hv1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        rw [hv1]; push_cast; ring
      have hcos : Real.cos (2 * Real.pi / (p : ℝ)) = 1 := by
        have hre := congr_arg Complex.re h1
        dsimp [ζ, ep] at hre
        rw [harg, Complex.exp_ofReal_mul_I_re] at hre
        exact hre
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have h2p : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le
      have hθ_pos : 0 < 2 * Real.pi / (p : ℝ) := by positivity
      have hθ_le : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hp_pos]; nlinarith [Real.pi_pos]
      have hlt : Real.cos (2 * Real.pi / (p : ℝ)) < 1 := by
        calc Real.cos (2 * Real.pi / (p : ℝ)) < Real.cos 0 :=
              Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
                ⟨hθ_pos.le, hθ_le⟩ hθ_pos
          _ = 1 := Real.cos_zero
      linarith
    have hpow : ∀ n : ℕ, ep p (n : ZMod p) = ζ ^ n := by
      intro n
      induction n with
      | zero => simp [ep_zero]
      | succ k ih => rw [Nat.cast_succ, ep_add, ih, pow_succ]
    have hsum : ∑ x : ZMod p, ep p x = ∑ n ∈ Finset.range p, ζ ^ n := by
      refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
      · intro x _ y _ h; exact ZMod.val_injective p h
      · intro n hn
        refine ⟨(n : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩
      · intro x _; rw [← hpow x.val, ZMod.natCast_zmod_val]
    rw [hsum, geom_sum_eq hζ_ne, ← hpow p, ZMod.natCast_self, ep_zero, sub_self, zero_div]

private lemma fourier_inversion_zmod {p : ℕ} [Fact p.Prime] (f : ZMod p → ℂ) (y : ZMod p) :
    f y = (p : ℂ)⁻¹ * ∑ r : ZMod p, (∑ x : ZMod p, f x * ep p (r * x)) * ep p (-(r * y)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  symm
  calc (p : ℂ)⁻¹ * ∑ r : ZMod p, (∑ x : ZMod p, f x * ep p (r * x)) * ep p (-(r * y))
      = (p : ℂ)⁻¹ * ∑ x : ZMod p, f x * ∑ r : ZMod p, ep p ((x - y) * r) := by
          congr 1
          simp_rw [Finset.sum_mul, mul_assoc, ← ep_add]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 2; ring
    _ = (p : ℂ)⁻¹ * ∑ x : ZMod p, f x * (if x - y = 0 then (p : ℂ) else 0) := by
          simp_rw [sum_ep_univ]
    _ = (p : ℂ)⁻¹ * (f y * (p : ℂ)) := by
          congr 1
          rw [Finset.sum_eq_single y]
          · simp
          · intro x _ hxy; simp [sub_ne_zero.mpr hxy]
          · intro h; exact absurd (Finset.mem_univ y) h
    _ = f y := by field_simp [hp]

private lemma parseval_zmod {p : ℕ} [Fact p.Prime] (f : ZMod p → ℂ) :
    ∑ r : ZMod p, ‖∑ x : ZMod p, f x * ep p (r * x)‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, ‖f x‖ ^ 2 := by
  have hC : ((∑ r : ZMod p, ‖∑ x : ZMod p, f x * ep p (r * x)‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnormSq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp_rw [hnormSq, map_sum, map_mul, ← ep_neg, Finset.sum_mul, Finset.mul_sum]
    have hcalc : ∑ r : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
            f x * ep p (r * x) * (starRingEnd ℂ (f y) * ep p (-(r * y))) =
        (p : ℂ) * ∑ x : ZMod p, f x * starRingEnd ℂ (f x) := by
      calc ∑ r : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
              f x * ep p (r * x) * (starRingEnd ℂ (f y) * ep p (-(r * y)))
          = ∑ x : ZMod p, ∑ y : ZMod p,
              f x * starRingEnd ℂ (f y) * ∑ r : ZMod p, ep p ((x - y) * r) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              have : ep p (r * x) * ep p (-(r * y)) = ep p ((x - y) * r) := by
                rw [← ep_add]; congr 1; ring
              rw [← this]; ring
        _ = ∑ x : ZMod p, ∑ y : ZMod p,
              f x * starRingEnd ℂ (f y) * (if x - y = 0 then (p : ℂ) else 0) := by
              simp_rw [sum_ep_univ]
        _ = (p : ℂ) * ∑ x : ZMod p, f x * starRingEnd ℂ (f x) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single x]
              · simp [mul_comm]
              · intro y _ hyx; simp [sub_ne_zero.mpr (Ne.symm hyx)]
              · intro h; exact absurd (Finset.mem_univ x) h
    simpa [Finset.mul_sum] using hcalc
  exact Complex.ofReal_injective hC

/-- Fourth-moment character sum bound on `GaussField.circleSubgroup F`:
    `‖∑_{v ∈ S_F} ep(ψ(v))‖ ≤ 2 * |S_F| * |F|^(-1/4)`. -/
private lemma circle_char_sum_bound {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (psi : GaussField F →+ ZMod p) (hpsi : psi ≠ 0) :
    ‖∑ v : GaussField.circleSubgroup F, ep p (psi (v.1 : GaussField F))‖ ≤
      2 * (Fintype.card (GaussField.circleSubgroup F) : ℝ) *
        (Fintype.card F : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hp : p.Prime := Fact.out
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have h2F : (2 : F) ≠ 0 := by
    intro h0
    have hmap : algebraMap (ZMod p) F 2 = 0 := by rw [map_ofNat]; exact h0
    exact h2p ((algebraMap (ZMod p) F).injective (hmap.trans (map_zero _).symm))
  let _ : SMul (ZMod p) (GaussField F) :=
    ⟨fun c a => ⟨algebraMap (ZMod p) F c * a.re, algebraMap (ZMod p) F c * a.im⟩⟩
  let _ : Module (ZMod p) (GaussField F) :=
    { smul := (· • ·)
      one_smul := fun a => by apply GaussField.ext <;> change algebraMap (ZMod p) F 1 * _ = _ <;> simp
      mul_smul := fun c d a => by
        apply GaussField.ext <;> change algebraMap (ZMod p) F (c * d) * _ =
          algebraMap (ZMod p) F c * (algebraMap (ZMod p) F d * _) <;> simp [map_mul, mul_assoc]
      smul_zero := fun c => by apply GaussField.ext <;> change algebraMap (ZMod p) F c * 0 = 0 <;> simp
      smul_add := fun c a b => by apply GaussField.ext <;> change algebraMap (ZMod p) F c * (_ + _) = algebraMap (ZMod p) F c * _ + algebraMap (ZMod p) F c * _ <;> simp [mul_add], add_smul := fun c d a => by
        apply GaussField.ext <;> change algebraMap (ZMod p) F (c + d) * _ =
          algebraMap (ZMod p) F c * _ + algebraMap (ZMod p) F d * _ <;> simp [map_add, add_mul]
      zero_smul := fun a => by apply GaussField.ext <;> change algebraMap (ZMod p) F 0 * _ = 0 <;> simp }
  have hsmul_val : ∀ (c : ZMod p) (a : GaussField F), c • a = c.val • a := by
    intro c a
    have hnat : ∀ n : ℕ, (n : ℕ) • a = ⟨(n : F) * a.re, (n : F) * a.im⟩ := by
      intro n
      induction n with
      | zero => apply GaussField.ext <;> simp
      | succ k ih =>
        rw [succ_nsmul, ih]; apply GaussField.ext <;> simp [add_mul]
    rw [hnat c.val]
    have hc : algebraMap (ZMod p) F c = (c.val : F) := by
      rw [← ZMod.natCast_zmod_val c, map_natCast, ZMod.natCast_zmod_val]
    apply GaussField.ext <;> change algebraMap (ZMod p) F c * _ = _ <;> rw [hc]
  let psiL : GaussField F →ₗ[ZMod p] ZMod p :=
    { toFun := psi
      map_add' := psi.map_add
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [hsmul_val c a, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]; rfl }
  let S := GaussField.circleSubgroup F
  let Dual := GaussField F →ₗ[ZMod p] ZMod p
  let b := Module.Free.chooseBasis (ZMod p) (GaussField F)
  let eDual : Dual ≃ (Module.Free.ChooseBasisIndex (ZMod p) (GaussField F) → ZMod p) :=
    { toFun := fun φ i => φ (b i)
      invFun := fun g => b.constr (ZMod p) g
      left_inv := fun φ => b.ext fun i => b.constr_basis (ZMod p) _ i
      right_inv := fun g => funext fun i => b.constr_basis (ZMod p) g i }
  let _ : Fintype Dual := Fintype.ofEquiv _ eDual.symm
  have hcard_Dual : Fintype.card Dual = Fintype.card (GaussField F) := by
    rw [Fintype.card_congr eDual, Fintype.card_congr b.equivFun.toEquiv]
  let T : Dual → ℂ := fun φ => ∑ v : S, ep p (φ (v.1 : GaussField F))
  have hortho : ∀ w : GaussField F,
      ∑ φ : Dual, ep p (φ w) = if w = 0 then (Fintype.card Dual : ℂ) else 0 := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [ep_zero]
    · simp only [hw, ↓reduceIte]
      have hne : b.repr w ≠ 0 := fun h0 => hw (b.repr.injective (by simp [h0]))
      obtain ⟨i₀, hi₀⟩ : ∃ i, b.repr w i ≠ 0 := by
        by_contra h; push Not at h; exact hne (Finsupp.ext h)
      let φ₀ : Dual := b.constr (ZMod p) fun j => if j = i₀ then (b.repr w i₀)⁻¹ else 0
      have hφ₀w : φ₀ w = 1 := by
        conv_lhs => rw [← b.sum_repr w]
        rw [map_sum]
        rw [Finset.sum_eq_single i₀]
        · rw [map_smul, smul_eq_mul, b.constr_basis]
          simp [mul_inv_cancel₀ hi₀]
        · intro j _ hji
          rw [map_smul, smul_eq_mul, b.constr_basis]
          simp [hji]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hshift : ∑ φ : Dual, ep p (φ w) = ep p 1 * ∑ φ : Dual, ep p (φ w) := by
        rw [Finset.mul_sum]
        refine (Fintype.sum_equiv (Equiv.addLeft φ₀) _ _ fun φ => ?_).symm
        change ep p 1 * ep p (φ w) = ep p ((φ₀ + φ) w)
        rw [LinearMap.add_apply, ep_add, hφ₀w]
      have hζ_ne : ep p 1 ≠ 1 := by
        intro h1
        have hsum := sum_ep_univ (p := p) (1 : ZMod p)
        have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
        simp only [h10, ↓reduceIte] at hsum
        have hpow : ∀ n : ℕ, ep p (n : ZMod p) = 1 := by
          intro n
          induction n with
          | zero => rw [Nat.cast_zero, ep_zero]
          | succ k ih => rw [Nat.cast_succ, ep_add, ih, h1, mul_one]
        have hall : ∑ x : ZMod p, ep p (1 * x) = (p : ℂ) := by
          have : ∀ x : ZMod p, ep p (1 * x) = 1 := fun x => by
            rw [one_mul, ← ZMod.natCast_zmod_val x, hpow]
          calc ∑ x : ZMod p, ep p (1 * x) = ∑ _x : ZMod p, (1 : ℂ) :=
                Finset.sum_congr rfl fun x _ => this x
            _ = (p : ℂ) := by simp [ZMod.card]
        rw [hall] at hsum
        exact Nat.cast_ne_zero.mpr hp.ne_zero hsum
      have h0 : (1 - ep p 1) * ∑ φ : Dual, ep p (φ w) = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hζ_ne.symm)
  -- Rotation invariance and injectivity on S
  let rot : S → Dual → Dual := fun u φ =>
    { toFun := fun a => φ ((u.1 : GaussField F) * a)
      map_add' := fun a b => by rw [mul_add, map_add]
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        have hmul : (u.1 : GaussField F) * (c • a) = c • ((u.1 : GaussField F) * a) := by
          apply GaussField.ext
          · change (u.1 : GaussField F).re * (algebraMap (ZMod p) F c * a.re) -
              (u.1 : GaussField F).im * (algebraMap (ZMod p) F c * a.im) =
              algebraMap (ZMod p) F c * ((u.1 : GaussField F).re * a.re -
              (u.1 : GaussField F).im * a.im)
            ring
          · change (u.1 : GaussField F).re * (algebraMap (ZMod p) F c * a.im) +
              (u.1 : GaussField F).im * (algebraMap (ZMod p) F c * a.re) =
              algebraMap (ZMod p) F c * ((u.1 : GaussField F).re * a.im +
              (u.1 : GaussField F).im * a.re)
            ring
        rw [hmul, map_smul] }
  -- Clean proof of `rot` without ugly disjunction:
  have hrot_T : ∀ u : S, T (rot u psiL) = T psiL := fun u => by
    dsimp [T, rot]
    exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun v => rfl
  have hrot_inj : Function.Injective (fun u : S => rot u psiL) := by
    intro u₁ u₂ heq
    by_contra hne
    let u : S := u₁ * u₂⁻¹
    have hu_ne : (u.1 : GaussField F) ≠ 1 := fun h1 => hne (by
      have : u = 1 := Subtype.ext (Units.ext h1)
      exact mul_inv_eq_one.mp this)
    have hns : GaussField.normSq ((u.1 : GaussField F) - 1) ≠ 0 := by
      have hcalc : GaussField.normSq ((u.1 : GaussField F) - 1) =
          2 * (1 - (u.1 : GaussField F).re) := by
        have h1 : (u.1 : GaussField F).re ^ 2 + (u.1 : GaussField F).im ^ 2 = 1 := u.2
        simp only [GaussField.normSq, GaussField.sub_re, GaussField.sub_im,
          GaussField.one_re, GaussField.one_im]
        linear_combination h1
      rw [hcalc]
      refine mul_ne_zero h2F fun hre => hu_ne ?_
      have hre1 : (u.1 : GaussField F).re = 1 := (sub_eq_zero.mp hre).symm
      have him : (u.1 : GaussField F).im = 0 := by
        have h1 : (u.1 : GaussField F).re ^ 2 + (u.1 : GaussField F).im ^ 2 = 1 := u.2
        rw [hre1] at h1; exact sq_eq_zero_iff.mp (by linear_combination h1)
      apply GaussField.ext <;> simp [hre1, him]
    obtain ⟨w, hw⟩ := (GaussField.isUnit_iff_normSq_ne_zero _).mpr hns
    apply hpsi
    ext a
    have ha : ((u₁.1 : GaussField F) - (u₂.1 : GaussField F)) *
        ((u₂⁻¹ : S).1 : GaussField F) * ((w⁻¹ : (GaussField F)ˣ) : GaussField F) * a = a := by
      have hdiff : ((u₁.1 : GaussField F) - (u₂.1 : GaussField F)) *
          ((u₂⁻¹ : S).1 : GaussField F) = (w : GaussField F) := by
        rw [hw, sub_mul]
        have h1 : (u₁.1 : GaussField F) * ((u₂⁻¹ : S).1 : GaussField F) =
            (u.1 : GaussField F) := rfl
        have h2 : (u₂.1 : GaussField F) * ((u₂⁻¹ : S).1 : GaussField F) = 1 := by
          change (u₂.1 : GaussField F) * ((u₂.1⁻¹ : (GaussField F)ˣ) : GaussField F) = 1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [h1, h2]
      rw [hdiff, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    set b' := ((u₂⁻¹ : S).1 : GaussField F) * ((w⁻¹ : (GaussField F)ˣ) : GaussField F) * a
    have h0 := congr_arg (fun φ : Dual => φ b') heq
    change psi ((u₁.1 : GaussField F) * b') = psi ((u₂.1 : GaussField F) * b') at h0
    have hsub : psi (((u₁.1 : GaussField F) - (u₂.1 : GaussField F)) * b') = 0 := by
      rw [sub_mul, map_sub, h0, sub_self]
    have heq' : ((u₁.1 : GaussField F) - (u₂.1 : GaussField F)) * b' = a := by
      dsimp [b']; rw [← mul_assoc, ← mul_assoc]; exact ha
    rw [heq'] at hsub
    exact hsub
  have hlower : (Fintype.card S : ℝ) * ‖T psiL‖ ^ 4 ≤ ∑ φ : Dual, ‖T φ‖ ^ 4 := by
    have hsub : Finset.image (fun u : S => rot u psiL) Finset.univ ⊆ Finset.univ :=
      Finset.subset_univ _
    calc (Fintype.card S : ℝ) * ‖T psiL‖ ^ 4
        = ∑ u : S, ‖T (rot u psiL)‖ ^ 4 := by
            simp_rw [hrot_T]; simp
      _ = ∑ φ ∈ Finset.image (fun u : S => rot u psiL) Finset.univ, ‖T φ‖ ^ 4 := by
            rw [Finset.sum_image (fun u₁ _ u₂ _ h => hrot_inj h)]
      _ ≤ ∑ φ : Dual, ‖T φ‖ ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  -- Expand 4th moment into additive quadruples
  let Q4 := Finset.univ.filter fun t : (S × S) × (S × S) =>
    (t.1.1.1 : GaussField F) + (t.1.2.1 : GaussField F) =
      (t.2.1.1 : GaussField F) + (t.2.2.1 : GaussField F)
  have h4th : ∑ φ : Dual, ‖T φ‖ ^ 4 = (Fintype.card Dual : ℝ) * (Q4.card : ℝ) := by
    have hC : ((∑ φ : Dual, ‖T φ‖ ^ 4 : ℝ) : ℂ) =
        (((Fintype.card Dual : ℝ) * (Q4.card : ℝ) : ℝ) : ℂ) := by
      push_cast
      have hnorm4 : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 4) = z * z * (starRingEnd ℂ z * starRingEnd ℂ z) := by
        intro z
        have h2 : ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        calc ((‖z‖ : ℂ) ^ 4) = ((‖z‖ : ℂ) ^ 2) * ((‖z‖ : ℂ) ^ 2) := by ring
          _ = (z * starRingEnd ℂ z) * (z * starRingEnd ℂ z) := by rw [h2]
          _ = z * z * (starRingEnd ℂ z * starRingEnd ℂ z) := by ring
      simp_rw [hnorm4]
      have hterm : ∀ φ : Dual, T φ * T φ * (starRingEnd ℂ (T φ) * starRingEnd ℂ (T φ)) =
          ∑ t : (S × S) × (S × S), ep p (φ ((t.1.1.1 : GaussField F) + (t.1.2.1 : GaussField F) -
            (t.2.1.1 : GaussField F) - (t.2.2.1 : GaussField F))) := fun φ => by
        symm
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, map_sub, map_add, sub_eq_add_neg, ep_add, ep_neg,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum, ← Finset.sum_mul]
        simp only [T, map_sum]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp_rw [hortho, sub_eq_zero, sub_eq_iff_eq_add]
      have : ∀ t : (S × S) × (S × S),
          ((t.1.1.1 : GaussField F) + (t.1.2.1 : GaussField F) =
            (t.2.2.1 : GaussField F) + (t.2.1.1 : GaussField F)) ↔
          ((t.1.1.1 : GaussField F) + (t.1.2.1 : GaussField F) =
            (t.2.1.1 : GaussField F) + (t.2.2.1 : GaussField F)) := fun _ =>
        ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      simp_rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_comm]
      rfl
    exact Complex.ofReal_injective hC
  -- Bound Q4 ≤ 3 * |S|^2
  have hQ4 : Q4.card ≤ 3 * Fintype.card S ^ 2 := by
    have hfiber : ∀ p12 : S × S,
        (Finset.univ.filter fun p34 : S × S =>
          (p12.1.1 : GaussField F) + (p12.2.1 : GaussField F) =
            (p34.1.1 : GaussField F) + (p34.2.1 : GaussField F)).card ≤
          if (p12.1.1 : GaussField F) + (p12.2.1 : GaussField F) = 0
          then Fintype.card S else 2 := by
      intro p12
      set w : GaussField F := (p12.1.1 : GaussField F) + (p12.2.1 : GaussField F)
      split_ifs with hw0
      · exact le_trans (Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb hfst => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have h2 : (a.2.1 : GaussField F) = (b.2.1 : GaussField F) := by
              have h1 : (a.1.1 : GaussField F) = (b.1.1 : GaussField F) := by rw [hfst]
              linear_combination -ha + hb - h1
            exact Prod.ext hfst (Subtype.ext (Units.ext h2)))) (by simp)
      · have hinj : Set.InjOn Prod.fst
            ((Finset.univ.filter fun p34 : S × S =>
              w = (p34.1.1 : GaussField F) + (p34.2.1 : GaussField F)) : Set (S × S)) := by
          intro a ha b hb hfst
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have h2 : (a.2.1 : GaussField F) = (b.2.1 : GaussField F) := by
            have h1 : (a.1.1 : GaussField F) = (b.1.1 : GaussField F) := by rw [hfst]
            linear_combination -ha + hb - h1
          exact Prod.ext hfst (Subtype.ext (Units.ext h2))
        have him : Finset.image Prod.fst (Finset.univ.filter fun p34 : S × S =>
              w = (p34.1.1 : GaussField F) + (p34.2.1 : GaussField F)) ⊆
            Finset.univ.filter fun v : S =>
              (2 * w.re) * (v.1 : GaussField F).re + (2 * w.im) * (v.1 : GaussField F).im =
                GaussField.normSq w := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨⟨v₃, v₄⟩, hmem, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
          have hv4 : (v₄.1 : GaussField F) = w - (v₃.1 : GaussField F) := by
            linear_combination -hmem
          have hns4 : GaussField.normSq (w - (v₃.1 : GaussField F)) = 1 := by
            rw [← hv4]; exact v₄.2
          have hns3 : GaussField.normSq (v₃.1 : GaussField F) = 1 := v₃.2
          simp only [GaussField.normSq, GaussField.sub_re, GaussField.sub_im] at hns4 hns3 ⊢
          linear_combination hns3 - hns4
        have hne : 2 * w.re ≠ 0 ∨ 2 * w.im ≠ 0 := by
          by_contra h
          have hre : w.re = 0 := by
            by_contra h1; exact h (Or.inl (mul_ne_zero h2F h1))
          have him' : w.im = 0 := by
            by_contra h1; exact h (Or.inr (mul_ne_zero h2F h1))
          exact hw0 (by apply GaussField.ext <;> simp [hre, him'])
        calc (Finset.univ.filter fun p34 : S × S =>
                w = (p34.1.1 : GaussField F) + (p34.2.1 : GaussField F)).card
            = (Finset.image Prod.fst _).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ.filter fun v : S =>
                (2 * w.re) * (v.1 : GaussField F).re + (2 * w.im) * (v.1 : GaussField F).im =
                  GaussField.normSq w).card := Finset.card_le_card him
          _ ≤ 2 := GaussField.card_line_inter_circle_le_two h2F _ _ _ hne
    have hsplit : Q4.card = ∑ p12 : S × S,
        (Finset.univ.filter fun p34 : S × S =>
          (p12.1.1 : GaussField F) + (p12.2.1 : GaussField F) =
            (p34.1.1 : GaussField F) + (p34.2.1 : GaussField F)).card := by
      simp only [Q4, Finset.card_filter, Fintype.sum_prod_type]
    have hzero_cnt : (Finset.univ.filter fun p12 : S × S =>
        (p12.1.1 : GaussField F) + (p12.2.1 : GaussField F) = 0).card ≤ Fintype.card S := by
      refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hfst => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have h2 : (a.2.1 : GaussField F) = (b.2.1 : GaussField F) := by
            have h1 : (a.1.1 : GaussField F) = (b.1.1 : GaussField F) := by rw [hfst]
            linear_combination ha - hb - h1
          exact Prod.ext hfst (Subtype.ext (Units.ext h2)))) (by simp)
    calc Q4.card
        ≤ ∑ p12 : S × S,
            (if (p12.1.1 : GaussField F) + (p12.2.1 : GaussField F) = 0
             then Fintype.card S else 2) := by
            rw [hsplit]; exact Finset.sum_le_sum fun p12 _ => hfiber p12
      _ ≤ ∑ p12 : S × S,
            ((if (p12.1.1 : GaussField F) + (p12.2.1 : GaussField F) = 0
              then Fintype.card S else 0) + 2) := by
            refine Finset.sum_le_sum fun p12 _ => by split_ifs <;> omega
      _ = (Finset.univ.filter fun p12 : S × S =>
            (p12.1.1 : GaussField F) + (p12.2.1 : GaussField F) = 0).card * Fintype.card S +
            2 * Fintype.card S ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
              Finset.card_univ, Fintype.card_prod, sq]; ring
      _ ≤ Fintype.card S * Fintype.card S + 2 * Fintype.card S ^ 2 := by
            gcongr
      _ = 3 * Fintype.card S ^ 2 := by ring
  -- Combine into ‖T psiL‖^4 ≤ (2 * |S| * q^(-1/4))^4
  set q : ℝ := (Fintype.card F : ℝ)
  set N : ℝ := (Fintype.card S : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by
    have hinj : Function.Injective (algebraMap (ZMod p) F) := (algebraMap (ZMod p) F).injective
    have hle : p ≤ Fintype.card F := by
      simpa [ZMod.card] using Fintype.card_le_of_injective _ hinj
    dsimp only [q]
    exact_mod_cast le_trans (by omega : 3 ≤ p) hle
  have hN_lo : q - 1 ≤ N := by
    have h : Fintype.card F - 1 ≤ Fintype.card S := (GaussField.card_circleSubgroup_bounds h2F).1
    have h1 : 3 ≤ Fintype.card F := by dsimp only [q] at hq3; exact_mod_cast hq3
    have hnat : Fintype.card F ≤ Fintype.card S + 1 := by omega
    have hcast : (Fintype.card F : ℝ) ≤ (Fintype.card S : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hq_pos : 0 < q := by linarith
  have hN_pos : 0 < N := by linarith
  have h2q : 2 * q ≤ 3 * N := by linarith
  have hpow4 : ‖T psiL‖ ^ 4 ≤ (2 * N * q ^ (-(1 / 4 : ℝ))) ^ 4 := by
    have hstep1 : N * ‖T psiL‖ ^ 4 ≤ 3 * q ^ 2 * N ^ 2 := by
      have hDual_eq : (Fintype.card Dual : ℝ) = q ^ 2 := by
        rw [hcard_Dual, GaussField.card_eq]; push_cast; rfl
      have hQ4R : (Q4.card : ℝ) ≤ 3 * N ^ 2 := by dsimp only [N]; exact_mod_cast hQ4
      calc N * ‖T psiL‖ ^ 4 ≤ ∑ φ : Dual, ‖T φ‖ ^ 4 := hlower
        _ = (Fintype.card Dual : ℝ) * (Q4.card : ℝ) := h4th
        _ ≤ q ^ 2 * (3 * N ^ 2) := by rw [hDual_eq]; gcongr
        _ = 3 * q ^ 2 * N ^ 2 := by ring
    have hstep2 : ‖T psiL‖ ^ 4 ≤ 3 * q ^ 2 * N := by
      nlinarith
    have hstep3 : 3 * q ^ 3 ≤ 16 * N ^ 3 := by
      have h8 : 8 * q ^ 3 ≤ 27 * N ^ 3 := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * q) h2q 3
        linarith
      nlinarith
    have hrhs : (2 * N * q ^ (-(1 / 4 : ℝ))) ^ 4 = 16 * N ^ 4 * q⁻¹ := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (q ^ (-(1 / 4 : ℝ))) 4,
        ← Real.rpow_mul hq_pos.le]
      norm_num [Real.rpow_neg_one]
    rw [hrhs, le_mul_inv_iff₀ hq_pos]
    nlinarith
  have hnn : 0 ≤ 2 * N * q ^ (-(1 / 4 : ℝ)) := by positivity
  change ‖∑ v : S, ep p (psi (v.1 : GaussField F))‖ ^ 4 ≤ (2 * N * q ^ (-(1 / 4 : ℝ))) ^ 4 at hpow4
  by_contra hgt
  push Not at hgt
  have := pow_lt_pow_left₀ hgt hnn (by norm_num : 4 ≠ 0)
  linarith

/-! ## Part 3: Abstract Mod-`p` Regular Distribution Estimates -/

/-- Exact cardinality of `{(a, b) ∈ (ZMod p)^2 | a - b = y}`. -/
lemma card_zmod_sub_eq {p : ℕ} [NeZero p] (y : ZMod p) :
    (Finset.univ.filter fun ab : ZMod p × ZMod p => ab.1 - ab.2 = y).card = p := by
  have h : (Finset.univ.filter fun ab : ZMod p × ZMod p => ab.1 - ab.2 = y).card =
      Fintype.card (ZMod p) := by
    refine Finset.card_bij (fun ab _ => ab.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hfst
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      ext
      · exact hfst
      · linear_combination -ha + hb + hfst
    · intro x _
      exact ⟨(x, x - y), by simp, rfl⟩
  rw [h, ZMod.card]

/-- Case `f ≥ 5`: each finite field component has `|F i| ≥ p ^ 5`. -/
lemma local_mod_p_case_large_f {p : ℕ} [Fact p.Prime] (hp0 : 60 ^ 4 ≤ p)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [∀ i, Algebra (ZMod p) (F i)]
    (hFq : ∀ i, p ^ 5 ≤ Fintype.card (F i))
    (lam : ∀ i, GaussField (F i) →+ ZMod p) (hne : ∃ i, lam i ≠ 0) :
    ∀ y : ZMod p,
      (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) *
          (((Finset.univ.filter fun ab : ZMod p × ZMod p => ab.1 - ab.2 = y).card : ℝ) /
            ((Fintype.card (ZMod p) : ℝ) ^ 2)) ≤
        ((Finset.univ.filter fun v : ∀ i, GaussField.circleSubgroup (F i) =>
            (∃ i, ∃ t : F i, lam i (GaussField.iMul t ((v i).1 : GaussField (F i))) ≠ 0) ∧
            ∑ i, lam i ((v i).1 : GaussField (F i)) = y).card : ℝ) /
          (Fintype.card (∀ i, GaussField.circleSubgroup (F i)) : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 < p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  obtain ⟨i₀, hi₀⟩ := hne
  have h2F0 : (2 : F i₀) ≠ 0 := by
    intro h0
    have hmap : algebraMap (ZMod p) (F i₀) 2 = 0 := by rw [map_ofNat]; exact h0
    exact h2p ((algebraMap (ZMod p) (F i₀)).injective (hmap.trans (map_zero _).symm))
  -- Single-coordinate lower bound at `i₀`
  let S0 := GaussField.circleSubgroup (F i₀)
  let reg0 : S0 → Prop := fun v =>
    ∃ t : F i₀, lam i₀ (GaussField.iMul t (v.1 : GaussField (F i₀))) ≠ 0
  have hsingle : ∀ z : ZMod p,
      (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) / (p : ℝ) ≤
        ((Finset.univ.filter fun v : S0 =>
          reg0 v ∧ lam i₀ (v.1 : GaussField (F i₀)) = z).card : ℝ) /
        (Fintype.card S0 : ℝ) := by
    intro z
    set q : ℝ := (Fintype.card (F i₀) : ℝ)
    set N : ℝ := (Fintype.card S0 : ℝ)
    have hq5 : (p : ℝ) ^ 5 ≤ q := by
      have : ((p ^ 5 : ℕ) : ℝ) ≤ (Fintype.card (F i₀) : ℝ) := Nat.cast_le.mpr (hFq i₀)
      simpa [q] using this
    have hq_pos : 0 < q := by positivity
    have hN_lo : q - 1 ≤ N := by
      have h : Fintype.card (F i₀) - 1 ≤ Fintype.card S0 :=
        (GaussField.card_circleSubgroup_bounds h2F0).1
      have h1 : 1 ≤ Fintype.card (F i₀) := by
        have := hFq i₀; have : 1 ≤ p ^ 5 := one_le_pow₀ hp.one_le; omega
      have hnat : Fintype.card (F i₀) ≤ Fintype.card S0 + 1 := by omega
      have hcast : (Fintype.card (F i₀) : ℝ) ≤ (Fintype.card S0 : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hN_pos : 0 < N := by
      have : (2 : ℝ) ≤ q := le_trans (by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        calc (2 : ℝ) ≤ p := this
          _ = (p : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by omega)) hq5
      linarith
    -- Fourier inversion on the pushforward of uniform measure on S0
    let f : ZMod p → ℂ := fun x =>
      ((Finset.univ.filter fun v : S0 => lam i₀ (v.1 : GaussField (F i₀)) = x).card : ℂ)
    have hf_hat : ∀ r : ZMod p,
        ∑ x : ZMod p, f x * ep p (r * x) =
          ∑ v : S0, ep p (r * lam i₀ (v.1 : GaussField (F i₀))) := fun r => by
      simp only [f, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by simp
    have hinv := fourier_inversion_zmod f z
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))] at hinv
    have h0term : (∑ x : ZMod p, f x * ep p (0 * x)) * ep p (-(0 * z)) = (N : ℂ) := by
      rw [hf_hat 0]; simp [ep_zero, N]
    rw [h0term] at hinv
    have hdiff : f z - (N : ℂ) / (p : ℂ) =
        (p : ℂ)⁻¹ * ∑ r ∈ Finset.univ.erase 0,
          (∑ v : S0, ep p (r * lam i₀ (v.1 : GaussField (F i₀)))) * ep p (-(r * z)) := by
      rw [hinv]; simp_rw [hf_hat]; ring
    have herr_norm : ‖f z - (N : ℂ) / (p : ℂ)‖ ≤ 2 * N * q ^ (-(1 / 4 : ℝ)) := by
      rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum : ‖∑ r ∈ Finset.univ.erase 0,
          (∑ v : S0, ep p (r * lam i₀ (v.1 : GaussField (F i₀)))) * ep p (-(r * z))‖ ≤
          (p : ℝ) * (2 * N * q ^ (-(1 / 4 : ℝ))) := by
        calc _ ≤ ∑ r ∈ Finset.univ.erase (0 : ZMod p),
                ‖(∑ v : S0, ep p (r * lam i₀ (v.1 : GaussField (F i₀)))) * ep p (-(r * z))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _r ∈ Finset.univ.erase (0 : ZMod p), (2 * N * q ^ (-(1 / 4 : ℝ))) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
              rw [norm_mul, norm_ep, mul_one]
              let psi : GaussField (F i₀) →+ ZMod p :=
                (AddMonoidHom.mulLeft r).comp (lam i₀)
              have hpsi : psi ≠ 0 := fun h0 => hi₀ (AddMonoidHom.ext fun a => by
                have := congr_arg (fun g : GaussField (F i₀) →+ ZMod p => g a) h0
                exact (mul_eq_zero.mp this).resolve_left hr0)
              exact circle_char_sum_bound hp2 psi hpsi
          _ ≤ (p : ℝ) * (2 * N * q ^ (-(1 / 4 : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : (Finset.univ.erase (0 : ZMod p)).card ≤ p := by
                have : (Finset.univ.erase (0 : ZMod p)).card ≤ Fintype.card (ZMod p) :=
                  Finset.card_le_univ _
                rwa [ZMod.card] at this
              gcongr
      calc (p : ℝ)⁻¹ * _ ≤ (p : ℝ)⁻¹ * ((p : ℝ) * (2 * N * q ^ (-(1 / 4 : ℝ)))) := by gcongr
        _ = 2 * N * q ^ (-(1 / 4 : ℝ)) := by field_simp [hp_pos.ne']
    have hfz_lo : N / (p : ℝ) - 2 * N * q ^ (-(1 / 4 : ℝ)) ≤
        ((Finset.univ.filter fun v : S0 => lam i₀ (v.1 : GaussField (F i₀)) = z).card : ℝ) := by
      have hre : |(Finset.univ.filter fun v : S0 => lam i₀ (v.1 : GaussField (F i₀)) = z).card -
          N / (p : ℝ)| ≤ ‖f z - (N : ℂ) / (p : ℂ)‖ := by
        have : ((Finset.univ.filter fun v : S0 => lam i₀ (v.1 : GaussField (F i₀)) = z).card -
            N / (p : ℝ) : ℝ) = (f z - (N : ℂ) / (p : ℂ)).re := by
          simp [f]
        rw [this]
        exact Complex.abs_re_le_norm _
      linarith [(abs_le.mp (le_trans hre herr_norm)).1]
    -- Subtract at most 2 irregular points
    have hirr : (Finset.univ.filter fun v : S0 => ¬ reg0 v).card ≤ 2 := by
      have heq : (Finset.univ.filter fun v : S0 => ¬ reg0 v) =
          Finset.univ.filter fun v : S0 =>
            ∀ t : F i₀, lam i₀ (GaussField.iMul t (v.1 : GaussField (F i₀))) = 0 := by
        ext v; simp [reg0]
      rw [heq]
      exact GaussField.card_irregular_le_two h2F0 (lam i₀) hi₀
    have hsplit_card :
        (Finset.univ.filter fun v : S0 => lam i₀ (v.1 : GaussField (F i₀)) = z).card ≤
          (Finset.univ.filter fun v : S0 =>
            reg0 v ∧ lam i₀ (v.1 : GaussField (F i₀)) = z).card +
          (Finset.univ.filter fun v : S0 => ¬ reg0 v).card := by
      calc _ ≤ ((Finset.univ.filter fun v : S0 =>
                reg0 v ∧ lam i₀ (v.1 : GaussField (F i₀)) = z) ∪
              (Finset.univ.filter fun v : S0 => ¬ reg0 v)).card := by
            refine Finset.card_le_card fun v hv => ?_
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            by_cases hr : reg0 v
            · exact Or.inl ⟨hr, hv⟩
            · exact Or.inr hr
        _ ≤ _ := Finset.card_union_le _ _
    have hreg_lo : N / (p : ℝ) - 2 * N * q ^ (-(1 / 4 : ℝ)) - 2 ≤
        ((Finset.univ.filter fun v : S0 =>
          reg0 v ∧ lam i₀ (v.1 : GaussField (F i₀)) = z).card : ℝ) := by
      have h1 : ((Finset.univ.filter fun v : S0 => lam i₀ (v.1 : GaussField (F i₀)) = z).card : ℝ) ≤
          ((Finset.univ.filter fun v : S0 =>
            reg0 v ∧ lam i₀ (v.1 : GaussField (F i₀)) = z).card : ℝ) + 2 := by
        have h2 : ((Finset.univ.filter fun v : S0 => ¬ reg0 v).card : ℝ) ≤ 2 := by
          exact_mod_cast hirr
        have h3 : ((Finset.univ.filter fun v : S0 => lam i₀ (v.1 : GaussField (F i₀)) = z).card : ℝ) ≤
            ((Finset.univ.filter fun v : S0 =>
              reg0 v ∧ lam i₀ (v.1 : GaussField (F i₀)) = z).card : ℝ) +
            ((Finset.univ.filter fun v : S0 => ¬ reg0 v).card : ℝ) := by exact_mod_cast hsplit_card
        linarith
      linarith
    -- Numeric comparison: 2 * p * q^(-1/4) + 2 * p / N ≤ 30 * p^(-1/4)
    have hq_rpow : q ^ (-(1 / 4 : ℝ)) ≤ (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
      calc q ^ (-(1 / 4 : ℝ)) ≤ ((p : ℝ) ^ (5 : ℕ)) ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hq5 (by norm_num)
        _ = (p : ℝ) ^ (((5 : ℕ) : ℝ) * -(1 / 4 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        _ = (p : ℝ) ^ (-(5 / 4 : ℝ)) := by norm_num
    have hp_mul : (p : ℝ) * (p : ℝ) ^ (-(5 / 4 : ℝ)) = (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
      calc (p : ℝ) * (p : ℝ) ^ (-(5 / 4 : ℝ))
          = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = (p : ℝ) ^ ((1 : ℝ) + -(5 / 4 : ℝ)) := (Real.rpow_add hp_pos _ _).symm
        _ = (p : ℝ) ^ (-(1 / 4 : ℝ)) := by norm_num
    have hterm1 : 2 * (p : ℝ) * q ^ (-(1 / 4 : ℝ)) ≤ 2 * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
      calc 2 * (p : ℝ) * q ^ (-(1 / 4 : ℝ))
          ≤ 2 * (p : ℝ) * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by gcongr
        _ = 2 * ((p : ℝ) * (p : ℝ) ^ (-(5 / 4 : ℝ))) := by ring
        _ = 2 * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hp_mul]
    have hterm2 : 2 * (p : ℝ) / N ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hp10 : (10 : ℝ) ≤ p := by exact_mod_cast (by omega : 10 ≤ p)
      have hp_pow4 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) := by
        calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (p : ℝ) := Real.rpow_one _
      have hN_big : 2 * (p : ℝ) ^ 2 ≤ N := by
        have h1 : (p : ℝ) ^ 2 * (p : ℝ) ^ 3 = (p : ℝ) ^ 5 := by ring
        have h2 : (10 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp10 3
        have h3 : (10 : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hp10 2
        nlinarith only [hq5, hN_lo, h1, h2, h3]
      rw [div_le_iff₀ hN_pos]
      calc 2 * (p : ℝ) = (p : ℝ) ^ (-(1 / 4 : ℝ)) * (2 * (p : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) := by
            have : (p : ℝ) ^ (-(1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) = 1 := by
              rw [← Real.rpow_add hp_pos]; norm_num
            linear_combination (2 * (p : ℝ)) * this.symm
        _ ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) * (2 * (p : ℝ) ^ 2) := by
            have hle : 2 * (p : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (p : ℝ) ^ 2 := by
              nlinarith only [hp_pow4, hp_pos]
            gcongr
        _ ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) * N := by
            gcongr
    rw [div_le_div_iff₀ hp_pos hN_pos]
    have hmul : (p : ℝ) * (N / (p : ℝ) - 2 * N * q ^ (-(1 / 4 : ℝ)) - 2) =
        N * (1 - 2 * (p : ℝ) * q ^ (-(1 / 4 : ℝ)) - 2 * (p : ℝ) / N) := by
      field_simp [hp_pos.ne', hN_pos.ne']
    have h28 : 0 ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    nlinarith only [hreg_lo, hmul, hterm1, hterm2, hN_pos, hp_pos, h28]
  -- Average over all other coordinates `j ≠ i₀`
  intro y
  rw [card_zmod_sub_eq, ZMod.card]
  have hfrac : ((p : ℝ) / ((p : ℝ) ^ 2)) = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
  rw [hfrac, mul_one_div]
  let e := Equiv.piSplitAt i₀ (fun i => GaussField.circleSubgroup (F i))
  let Rest := ∀ j : {j : ι // j ≠ i₀}, GaussField.circleSubgroup (F j.1)
  have hcard_all : (Fintype.card (∀ i, GaussField.circleSubgroup (F i)) : ℝ) =
      (Fintype.card S0 : ℝ) * (Fintype.card Rest : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod]; push_cast; rfl
  have hRest_pos : (0 : ℝ) < Fintype.card Rest :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 1⟩)
  have hS0_pos : (0 : ℝ) < Fintype.card S0 :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hbij :
      (Finset.univ.filter fun p0 : S0 × Rest =>
        reg0 p0.1 ∧
        lam i₀ (p0.1.1 : GaussField (F i₀)) =
          y - ∑ j : {j : ι // j ≠ i₀}, lam j.1 ((p0.2 j).1 : GaussField (F j.1))).card ≤
      (Finset.univ.filter fun v : ∀ i, GaussField.circleSubgroup (F i) =>
        (∃ i, ∃ t : F i, lam i (GaussField.iMul t ((v i).1 : GaussField (F i))) ≠ 0) ∧
        ∑ i, lam i ((v i).1 : GaussField (F i)) = y).card := by
    refine Finset.card_le_card_of_injOn e.symm ?_ (e.symm.injective.injOn)
    intro p0 hp0
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp0 ⊢
    constructor
    · refine ⟨i₀, ?_⟩
      simpa [e, Equiv.piSplitAt_symm_apply, reg0] using hp0.1
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ x ∈ Finset.univ.erase i₀, lam x (((e.symm p0) x).1 : GaussField (F x)) =
          ∑ j : {j : ι // j ≠ i₀}, lam j.1 ((p0.2 j).1 : GaussField (F j.1)) := by
        refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          fun x hx => by
            have hne' : x ≠ i₀ := (Finset.mem_erase.mp hx).1
            simp [e, Equiv.piSplitAt_symm_apply, hne']
      have h0 : lam i₀ (((e.symm p0) i₀).1 : GaussField (F i₀)) =
          lam i₀ (p0.1.1 : GaussField (F i₀)) := by simp [e, Equiv.piSplitAt_symm_apply]
      rw [h0, hrest, hp0.2, sub_add_cancel]
  have hsum_card :
      ((Finset.univ.filter fun p0 : S0 × Rest =>
        reg0 p0.1 ∧
        lam i₀ (p0.1.1 : GaussField (F i₀)) =
          y - ∑ j : {j : ι // j ≠ i₀}, lam j.1 ((p0.2 j).1 : GaussField (F j.1))).card : ℝ) =
      ∑ r : Rest, ((Finset.univ.filter fun v : S0 =>
        reg0 v ∧
        lam i₀ (v.1 : GaussField (F i₀)) =
          y - ∑ j : {j : ι // j ≠ i₀}, lam j.1 ((r j).1 : GaussField (F j.1))).card : ℝ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_filter]; push_cast; rfl
  have havg : (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) / (p : ℝ) *
      ((Fintype.card S0 : ℝ) * (Fintype.card Rest : ℝ)) ≤
      ((Finset.univ.filter fun p0 : S0 × Rest =>
        reg0 p0.1 ∧
        lam i₀ (p0.1.1 : GaussField (F i₀)) =
          y - ∑ j : {j : ι // j ≠ i₀}, lam j.1 ((p0.2 j).1 : GaussField (F j.1))).card : ℝ) := by
    rw [hsum_card]
    calc (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) / (p : ℝ) *
          ((Fintype.card S0 : ℝ) * (Fintype.card Rest : ℝ))
        = ∑ _r : Rest, ((1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) / (p : ℝ) *
            (Fintype.card S0 : ℝ)) := by simp; ring
      _ ≤ ∑ r : Rest, ((Finset.univ.filter fun v : S0 =>
            reg0 v ∧
            lam i₀ (v.1 : GaussField (F i₀)) =
              y - ∑ j : {j : ι // j ≠ i₀}, lam j.1 ((r j).1 : GaussField (F j.1))).card : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact (le_div_iff₀ hS0_pos).mp (hsingle _)
  rw [hcard_all, le_div_iff₀ (mul_pos hS0_pos hRest_pos)]
  exact le_trans havg (by exact_mod_cast hbij)

/-- Case `f = 1`: all components are `ZMod p`, and `∑ i, lam i z = 0` for all `z`. -/
lemma local_mod_p_case_f_eq_1 {p : ℕ} [Fact p.Prime] (hp0 : 60 ^ 4 ≤ p)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → (GaussField (ZMod p) →+ ZMod p))
    (hne : ∃ i, lam i ≠ 0)
    (hdiag : ∀ z : GaussField (ZMod p), ∑ i, lam i z = 0) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (X : Ω → ZMod p),
      ∀ y : ZMod p,
        (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) *
            (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
              ((Fintype.card Ω : ℝ) ^ 2)) ≤
          ((Finset.univ.filter fun v : ι → GaussField.circleSubgroup (ZMod p) =>
              (∃ i, ∃ t : ZMod p, lam i (GaussField.iMul t ((v i).1 : GaussField (ZMod p))) ≠ 0) ∧
              ∑ i, lam i ((v i).1 : GaussField (ZMod p)) = y).card : ℝ) /
            (Fintype.card (ι → GaussField.circleSubgroup (ZMod p)) : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 < p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  let S := GaussField.circleSubgroup (ZMod p)
  set N : ℝ := (Fintype.card S : ℝ)
  have hN_lo : (p : ℝ) - 1 ≤ N := by
    have h : Fintype.card (ZMod p) - 1 ≤ Fintype.card S :=
      (GaussField.card_circleSubgroup_bounds h2p).1
    rw [ZMod.card] at h
    have hnat : p ≤ Fintype.card S + 1 := by omega
    have hcast : (p : ℝ) ≤ (Fintype.card S : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hN_pos : 0 < N := by
    have : (10 : ℝ) ≤ p := by exact_mod_cast (by omega : 10 ≤ p)
    linarith
  let Active : Finset ι := Finset.univ.filter fun i => lam i ≠ 0
  have hAct_ge2 : 2 ≤ Active.card := by
    obtain ⟨i₁, hi₁⟩ := hne
    have h1 : i₁ ∈ Active := by simp [Active, hi₁]
    by_contra hlt
    have hcard1 : Active.card = 1 := by
      have : 1 ≤ Active.card := Finset.card_pos.mpr ⟨i₁, h1⟩
      omega
    have hAct_eq : Active = {i₁} := by
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
      rw [hj] at h1
      rw [hj, Finset.mem_singleton.mp h1]
    apply hi₁
    ext z
    have hsum := hdiag z
    rw [← Finset.sum_subset (Finset.subset_univ Active)] at hsum
    · rw [hAct_eq, Finset.sum_singleton] at hsum; exact hsum
    · intro j _ hj; simp only [Active, Finset.mem_filter, Finset.mem_univ, true_and,
        not_not] at hj; rw [hj]; rfl
  by_cases hAct2 : Active.card = 2
  · -- Subcase `|Active| = 2`: `lam i₂ = -lam i₁`
    obtain ⟨i₁, i₂, hi12, hAct_eq⟩ := Finset.card_eq_two.mp hAct2
    have hi₁ : lam i₁ ≠ 0 := by
      have : i₁ ∈ Active := by rw [hAct_eq]; simp
      simpa [Active] using this
    have hlam2 : ∀ z, lam i₂ z = -lam i₁ z := fun z => by
      have hsum := hdiag z
      rw [← Finset.sum_subset (Finset.subset_univ Active)] at hsum
      · rw [hAct_eq, Finset.sum_pair hi12] at hsum
        exact eq_neg_of_add_eq_zero_right hsum
      · intro j _ hj
        simp only [Active, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        rw [hj]; rfl
    let R1 := {u : S // ∃ t : ZMod p, lam i₁ (GaussField.iMul t (u.1 : GaussField (ZMod p))) ≠ 0}
    have hR1_lo : N - 2 ≤ (Fintype.card R1 : ℝ) := by
      have hirr : (Finset.univ.filter fun u : S =>
          ∀ t : ZMod p, lam i₁ (GaussField.iMul t (u.1 : GaussField (ZMod p))) = 0).card ≤ 2 :=
        GaussField.card_irregular_le_two h2p (lam i₁) hi₁
      have hcompl : Fintype.card R1 +
          (Finset.univ.filter fun u : S =>
            ∀ t : ZMod p, lam i₁ (GaussField.iMul t (u.1 : GaussField (ZMod p))) = 0).card =
          Fintype.card S := by
        rw [Fintype.card_subtype]
        have hdisj : Disjoint
            (Finset.univ.filter fun u : S =>
              ∃ t : ZMod p, lam i₁ (GaussField.iMul t (u.1 : GaussField (ZMod p))) ≠ 0)
            (Finset.univ.filter fun u : S =>
              ∀ t : ZMod p, lam i₁ (GaussField.iMul t (u.1 : GaussField (ZMod p))) = 0) :=
          Finset.disjoint_filter.mpr fun _ _ ⟨t, ht⟩ hall => ht (hall t)
        rw [← Finset.card_union_of_disjoint hdisj]
        convert Finset.card_univ (α := S)
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h : ∀ t : ZMod p, lam i₁ (GaussField.iMul t (u.1 : GaussField (ZMod p))) = 0
        · exact Or.inr h
        · push Not at h; exact Or.inl h
      have h1 : (Fintype.card R1 : ℝ) +
          ((Finset.univ.filter fun u : S =>
            ∀ t : ZMod p, lam i₁ (GaussField.iMul t (u.1 : GaussField (ZMod p))) = 0).card : ℝ) =
          N := by dsimp only [N]; exact_mod_cast hcompl
      have h2 : ((Finset.univ.filter fun u : S =>
          ∀ t : ZMod p, lam i₁ (GaussField.iMul t (u.1 : GaussField (ZMod p))) = 0).card : ℝ) ≤ 2 := by
        exact_mod_cast hirr
      linarith
    have hR1_pos : (0 : ℝ) < Fintype.card R1 := by
      have : (10 : ℝ) ≤ p := by exact_mod_cast (by omega : 10 ≤ p)
      linarith
    have hR1_ne : Nonempty R1 := Fintype.card_pos_iff.mp (by exact_mod_cast hR1_pos)
    refine ⟨R1, inferInstance, hR1_ne, fun u => lam i₁ (u.1.1 : GaussField (ZMod p)), fun y => ?_⟩
    -- Inject `{(u₁, u₂) ∈ R1^2 | X u₁ - X u₂ = y} × Rest` into regular `v` with sum `y`
    let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ Active) (fun _ => S)
    let Rest := {i : ι // i ∉ Active} → S
    have hcard_all : (Fintype.card (ι → S) : ℝ) = N ^ 2 * (Fintype.card Rest : ℝ) := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_coe, hAct2]
      push_cast; rfl
    have hRest_pos : (0 : ℝ) < Fintype.card Rest :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 1⟩)
    let GoodPairs := Finset.univ.filter fun pq : R1 × R1 =>
      lam i₁ (pq.1.1.1 : GaussField (ZMod p)) - lam i₁ (pq.2.1.1 : GaussField (ZMod p)) = y
    let mkV : (R1 × R1) × Rest → (ι → S) := fun ⟨⟨u₁, u₂⟩, r⟩ =>
      e.symm (fun k => if k.1 = i₁ then u₁.1 else u₂.1, r)
    have hmkV_inj : Function.Injective mkV := by
      intro ⟨⟨u₁, u₂⟩, r⟩ ⟨⟨u₁', u₂'⟩, r'⟩ h
      have hpair := e.symm.injective h
      have h1 := congr_fun (congr_arg Prod.fst hpair) ⟨i₁, by rw [hAct_eq]; simp⟩
      have h2 := congr_fun (congr_arg Prod.fst hpair) ⟨i₂, by rw [hAct_eq]; simp⟩
      simp only [↓reduceIte, Ne.symm hi12] at h1 h2
      have hr : r = r' := congr_arg Prod.snd hpair
      rw [hr]
      exact Prod.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2)) rfl
    have hcard_le : (GoodPairs.card : ℝ) * (Fintype.card Rest : ℝ) ≤
        ((Finset.univ.filter fun v : ι → S =>
          (∃ i, ∃ t : ZMod p, lam i (GaussField.iMul t ((v i).1 : GaussField (ZMod p))) ≠ 0) ∧
          ∑ i, lam i ((v i).1 : GaussField (ZMod p)) = y).card : ℝ) := by
      have hnat : (GoodPairs ×ˢ (Finset.univ : Finset Rest)).card ≤
          (Finset.univ.filter fun v : ι → S =>
            (∃ i, ∃ t : ZMod p, lam i (GaussField.iMul t ((v i).1 : GaussField (ZMod p))) ≠ 0) ∧
            ∑ i, lam i ((v i).1 : GaussField (ZMod p)) = y).card := by
        refine Finset.card_le_card_of_injOn mkV ?_ hmkV_inj.injOn
        intro ⟨⟨u₁, u₂⟩, r⟩ hmem
        simp only [Finset.mem_coe, Finset.mem_product, GoodPairs, Finset.mem_filter,
          Finset.mem_univ, true_and] at hmem ⊢
        have hi₁_mem : i₁ ∈ Active := by rw [hAct_eq]; simp
        have hi₂_mem : i₂ ∈ Active := by rw [hAct_eq]; simp
        have hv1 : mkV ((u₁, u₂), r) i₁ = u₁.1 := by
          simp [mkV, e, Equiv.piEquivPiSubtypeProd_symm_apply, hi₁_mem]
        have hv2 : mkV ((u₁, u₂), r) i₂ = u₂.1 := by
          simp [mkV, e, Equiv.piEquivPiSubtypeProd_symm_apply, hi₂_mem, Ne.symm hi12]
        constructor
        · refine ⟨i₁, ?_⟩; rw [hv1]; exact u₁.2
        · rw [← Finset.sum_subset (Finset.subset_univ Active)]
          · rw [hAct_eq, Finset.sum_pair hi12, hv1, hv2, hlam2, ← sub_eq_add_neg]
            exact hmem.1
          · intro j _ hj
            simp only [Active, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
            rw [hj]; rfl
      rw [Finset.card_product, Finset.card_univ] at hnat
      exact_mod_cast hnat
    -- Ratio bound: (|R1| / N)^2 ≥ 1 - 30 * p^(-1/4)
    have hratio : 1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((Fintype.card R1 : ℝ) / N) ^ 2 := by
      have hp10 : (10 : ℝ) ≤ p := by exact_mod_cast (by omega : 10 ≤ p)
      have h4N : 4 / N ≤ 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [div_le_iff₀ hN_pos]
        have hp_rpow : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) := by
          calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = (p : ℝ) := Real.rpow_one _
        have hprod : (p : ℝ) ^ (-(1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) = 1 := by
          rw [← Real.rpow_add hp_pos]; norm_num
        have hN_half : (p : ℝ) / 2 ≤ N := by linarith
        have hpos_r : 0 ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
        nlinarith only [hp_rpow, hprod, hN_half, hpos_r]
      have h1 : 1 - 2 / N ≤ (Fintype.card R1 : ℝ) / N := by
        rw [sub_div' hN_pos.ne', one_mul]; exact div_le_div_of_nonneg_right hR1_lo hN_pos.le
      have h1_nn : 0 ≤ 1 - 2 / N := by
        have : (2 : ℝ) ≤ N := by linarith
        rw [sub_nonneg, div_le_one hN_pos]; exact this
      have hsq : (1 - 2 / N) ^ 2 ≤ ((Fintype.card R1 : ℝ) / N) ^ 2 :=
        pow_le_pow_left₀ h1_nn h1 2
      have hquad : 1 - 4 / N ≤ (1 - 2 / N) ^ 2 := by
        have : (1 - 2 / N) ^ 2 - (1 - 4 / N) = (2 / N) ^ 2 := by ring
        nlinarith [sq_nonneg (2 / N)]
      linarith
    rw [hcard_all]
    calc (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) *
          ((GoodPairs.card : ℝ) / (Fintype.card R1 : ℝ) ^ 2)
        ≤ ((Fintype.card R1 : ℝ) / N) ^ 2 *
          ((GoodPairs.card : ℝ) / (Fintype.card R1 : ℝ) ^ 2) := by gcongr
      _ = (GoodPairs.card : ℝ) * (Fintype.card Rest : ℝ) / (N ^ 2 * (Fintype.card Rest : ℝ)) := by
          field_simp [hR1_pos.ne', hN_pos.ne', hRest_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hcard_le (by positivity)
  · -- Subcase `|Active| ≥ 3`: pick `i₁, i₂, i₃ ∈ Active`, use Parseval + Cauchy–Schwarz + 4th-moment
    have hAct_ge3 : 3 ≤ Active.card := by omega
    obtain ⟨i₁, hi₁, hcard2⟩ : ∃ i₁ ∈ Active, 2 ≤ (Active.erase i₁).card := by
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < Active.card)
      exact ⟨i₁, hi₁, by rw [Finset.card_erase_of_mem hi₁]; omega⟩
    obtain ⟨i₂, hi₂', hcard1⟩ : ∃ i₂ ∈ Active.erase i₁, 1 ≤ ((Active.erase i₁).erase i₂).card := by
      obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by omega : 0 < (Active.erase i₁).card)
      exact ⟨i₂, hi₂, by rw [Finset.card_erase_of_mem hi₂]; omega⟩
    obtain ⟨i₃, hi₃''⟩ := Finset.card_pos.mp (by omega : 0 < ((Active.erase i₁).erase i₂).card)
    have hi₁_ne : lam i₁ ≠ 0 := (Finset.mem_filter.mp hi₁).2
    have hi₂_ne : lam i₂ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi₂')).2
    have hi₃_ne : lam i₃ ≠ 0 :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃''))).2
    have h12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂').1.symm
    have h13 : i₁ ≠ i₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi₃'')).1.symm
    have h23 : i₂ ≠ i₃ := (Finset.mem_erase.mp hi₃'').1.symm
    -- Fiber bound `≤ 2` for any nonzero `φ : GaussField (ZMod p) →+ ZMod p`
    have hfib_le_two : ∀ (φ : GaussField (ZMod p) →+ ZMod p), φ ≠ 0 → ∀ x : ZMod p,
        (Finset.univ.filter fun v : S => φ (v.1 : GaussField (ZMod p)) = x).card ≤ 2 := by
      intro φ hφ x
      have hlin : ∀ g : GaussField (ZMod p),
          φ g = φ ⟨1, 0⟩ * g.re + φ ⟨0, 1⟩ * g.im := fun g => by
        have hdecomp : g = g.re.val • (⟨1, 0⟩ : GaussField (ZMod p)) +
            g.im.val • (⟨0, 1⟩ : GaussField (ZMod p)) := by
          have h1 : ∀ (n : ℕ) (a : GaussField (ZMod p)),
              n • a = ⟨(n : ZMod p) * a.re, (n : ZMod p) * a.im⟩ := fun n a => by
            induction n with
            | zero => apply GaussField.ext <;> simp
            | succ k ih => rw [succ_nsmul, ih]; apply GaussField.ext <;> simp [add_mul]
          rw [h1, h1]; apply GaussField.ext <;> simp
        conv_lhs => rw [hdecomp]
        rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm _ (φ ⟨1, 0⟩),
          mul_comm _ (φ ⟨0, 1⟩)]
      have hne_ab : φ ⟨1, 0⟩ ≠ 0 ∨ φ ⟨0, 1⟩ ≠ 0 := by
        by_contra h
        push Not at h
        apply hφ
        ext g
        rw [hlin g, h.1, h.2]; simp
      have hset : (Finset.univ.filter fun v : S => φ (v.1 : GaussField (ZMod p)) = x) =
          Finset.univ.filter fun v : S =>
            φ ⟨1, 0⟩ * (v.1 : GaussField (ZMod p)).re +
              φ ⟨0, 1⟩ * (v.1 : GaussField (ZMod p)).im = x := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hlin]
      rw [hset]
      exact GaussField.card_line_inter_circle_le_two h2p _ _ x hne_ab
    -- 3-coordinate estimate on `S × S × S`
    let reg1 : S → Prop := fun v =>
      ∃ t : ZMod p, lam i₁ (GaussField.iMul t (v.1 : GaussField (ZMod p))) ≠ 0
    let reg2 : S → Prop := fun v =>
      ∃ t : ZMod p, lam i₂ (GaussField.iMul t (v.1 : GaussField (ZMod p))) ≠ 0
    have htriple : ∀ z : ZMod p,
        (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) / (p : ℝ) * N ^ 3 ≤
          ((Finset.univ.filter fun t : S × S × S =>
            (reg1 t.1 ∨ reg2 t.2.1) ∧
            lam i₁ (t.1.1 : GaussField (ZMod p)) +
              lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
              lam i₃ (t.2.2.1 : GaussField (ZMod p)) = z).card : ℝ) := by
      intro z
      let f : ZMod p → ℂ := fun x =>
        ((Finset.univ.filter fun t : S × S × S =>
          lam i₁ (t.1.1 : GaussField (ZMod p)) +
            lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
            lam i₃ (t.2.2.1 : GaussField (ZMod p)) = x).card : ℂ)
      let g : ι → ZMod p → ℂ := fun j r =>
        ∑ v : S, ep p (r * lam j (v.1 : GaussField (ZMod p)))
      have hf_hat : ∀ r : ZMod p,
          ∑ x : ZMod p, f x * ep p (r * x) = g i₁ r * g i₂ r * g i₃ r := fun r => by
        simp only [f, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hstep : ∑ t : S × S × S, ∑ x : ZMod p,
            (if lam i₁ (t.1.1 : GaussField (ZMod p)) +
                lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
                lam i₃ (t.2.2.1 : GaussField (ZMod p)) = x then (1 : ℂ) else 0) *
              ep p (r * x) =
            ∑ t : S × S × S,
              ep p (r * lam i₁ (t.1.1 : GaussField (ZMod p))) *
              ep p (r * lam i₂ (t.2.1.1 : GaussField (ZMod p))) *
              ep p (r * lam i₃ (t.2.2.1 : GaussField (ZMod p))) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single (lam i₁ (t.1.1 : GaussField (ZMod p)) +
            lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
            lam i₃ (t.2.2.1 : GaussField (ZMod p)))]
          · simp [mul_add, ep_add]
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hstep, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
          ← Finset.sum_mul]
        rfl
      have hinv := fourier_inversion_zmod f z
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))] at hinv
      have h0 : (∑ x : ZMod p, f x * ep p (0 * x)) * ep p (-(0 * z)) = (N : ℂ) ^ 3 := by
        rw [hf_hat 0]; simp [g, ep_zero, N]; ring
      rw [h0] at hinv
      have hdiff : f z - (N : ℂ) ^ 3 / (p : ℂ) =
          (p : ℂ)⁻¹ * ∑ r ∈ Finset.univ.erase 0,
            (g i₁ r * g i₂ r * g i₃ r) * ep p (-(r * z)) := by
        rw [hinv]; simp_rw [hf_hat]; ring
      -- Parseval L2 bound on `g i₁` and `g i₂`
      have hL2 : ∀ j, lam j ≠ 0 → ∑ r : ZMod p, ‖g j r‖ ^ 2 ≤ 2 * (p : ℝ) * N := by
        intro j hj
        let c : ZMod p → ℂ := fun x =>
          ((Finset.univ.filter fun v : S => lam j (v.1 : GaussField (ZMod p)) = x).card : ℂ)
        have hcg : ∀ r, ∑ x : ZMod p, c x * ep p (r * x) = g j r := fun r => by
          simp only [c, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => by simp
        have hp_eq := parseval_zmod c
        simp_rw [hcg] at hp_eq
        rw [hp_eq]
        have hsum_c : ∑ x : ZMod p, ‖c x‖ ^ 2 ≤ 2 * N := by
          have hsq : ∀ x : ZMod p, ‖c x‖ ^ 2 ≤
              2 * ((Finset.univ.filter fun v : S => lam j (v.1 : GaussField (ZMod p)) = x).card : ℝ) := by
            intro x
            have hle : ((Finset.univ.filter fun v : S =>
                lam j (v.1 : GaussField (ZMod p)) = x).card : ℝ) ≤ 2 := by
              exact_mod_cast hfib_le_two (lam j) hj x
            simp only [c, Complex.norm_natCast]
            nlinarith
          calc ∑ x : ZMod p, ‖c x‖ ^ 2
              ≤ ∑ x : ZMod p, 2 * ((Finset.univ.filter fun v : S =>
                  lam j (v.1 : GaussField (ZMod p)) = x).card : ℝ) :=
                Finset.sum_le_sum fun x _ => hsq x
            _ = 2 * ∑ x : ZMod p, ((Finset.univ.filter fun v : S =>
                  lam j (v.1 : GaussField (ZMod p)) = x).card : ℝ) := (Finset.mul_sum _ _ _).symm
            _ = 2 * N := by
                congr 1
                have hpart : ∑ x : ZMod p, (Finset.univ.filter fun v : S =>
                    lam j (v.1 : GaussField (ZMod p)) = x).card = Fintype.card S := by
                  simp_rw [Finset.card_filter]
                  rw [Finset.sum_comm]
                  simp
                dsimp only [N]
                exact_mod_cast hpart
        calc (p : ℝ) * ∑ x : ZMod p, ‖c x‖ ^ 2 ≤ (p : ℝ) * (2 * N) := by gcongr
          _ = 2 * (p : ℝ) * N := by ring
      have hCS : ∑ r : ZMod p, ‖g i₁ r‖ * ‖g i₂ r‖ ≤ 2 * (p : ℝ) * N := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun r : ZMod p => ‖g i₁ r‖) (fun r : ZMod p => ‖g i₂ r‖)
        have h1 := hL2 i₁ hi₁_ne
        have h2 := hL2 i₂ hi₂_ne
        have hsq2 : (∑ r : ZMod p, ‖g i₁ r‖ * ‖g i₂ r‖) ^ 2 ≤ (2 * (p : ℝ) * N) ^ 2 := by
          calc (∑ r : ZMod p, ‖g i₁ r‖ * ‖g i₂ r‖) ^ 2
              ≤ (∑ r : ZMod p, ‖g i₁ r‖ ^ 2) * (∑ r : ZMod p, ‖g i₂ r‖ ^ 2) := hsq
            _ ≤ (2 * (p : ℝ) * N) * (2 * (p : ℝ) * N) := by gcongr
            _ = (2 * (p : ℝ) * N) ^ 2 := by ring
        have hnn : 0 ≤ 2 * (p : ℝ) * N := by positivity
        nlinarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun r : ZMod p => ‖g i₁ r‖ * ‖g i₂ r‖) (fun _ _ => by positivity)]
      have hg3 : ∀ r ∈ Finset.univ.erase (0 : ZMod p),
          ‖g i₃ r‖ ≤ 2 * N * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
        intro r hr
        have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
        let psi : GaussField (ZMod p) →+ ZMod p := (AddMonoidHom.mulLeft r).comp (lam i₃)
        have hpsi : psi ≠ 0 := fun h0 => hi₃_ne (AddMonoidHom.ext fun a => by
          have := congr_arg (fun h' : GaussField (ZMod p) →+ ZMod p => h' a) h0
          exact (mul_eq_zero.mp this).resolve_left hr0)
        simpa [g, ZMod.card, N, S, psi] using circle_char_sum_bound hp2 psi hpsi
      have herr : ‖f z - (N : ℂ) ^ 3 / (p : ℂ)‖ ≤ 4 * N ^ 2 * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
        have hsum : ‖∑ r ∈ Finset.univ.erase 0,
            (g i₁ r * g i₂ r * g i₃ r) * ep p (-(r * z))‖ ≤
            (2 * N * (p : ℝ) ^ (-(1 / 4 : ℝ))) * (2 * (p : ℝ) * N) := by
          calc _ ≤ ∑ r ∈ Finset.univ.erase 0,
                  ‖(g i₁ r * g i₂ r * g i₃ r) * ep p (-(r * z))‖ := norm_sum_le _ _
            _ ≤ ∑ r ∈ Finset.univ.erase 0,
                  (2 * N * (p : ℝ) ^ (-(1 / 4 : ℝ))) * (‖g i₁ r‖ * ‖g i₂ r‖) := by
                refine Finset.sum_le_sum fun r hr => ?_
                rw [norm_mul, norm_ep, mul_one, norm_mul, norm_mul]
                have h3 := hg3 r hr
                have hnn : 0 ≤ ‖g i₁ r‖ * ‖g i₂ r‖ := by positivity
                calc ‖g i₁ r‖ * ‖g i₂ r‖ * ‖g i₃ r‖
                    ≤ ‖g i₁ r‖ * ‖g i₂ r‖ * (2 * N * (p : ℝ) ^ (-(1 / 4 : ℝ))) :=
                      mul_le_mul_of_nonneg_left h3 hnn
                  _ = _ := by ring
            _ = (2 * N * (p : ℝ) ^ (-(1 / 4 : ℝ))) *
                  ∑ r ∈ Finset.univ.erase 0, ‖g i₁ r‖ * ‖g i₂ r‖ := (Finset.mul_sum _ _ _).symm
            _ ≤ (2 * N * (p : ℝ) ^ (-(1 / 4 : ℝ))) * ∑ r : ZMod p, ‖g i₁ r‖ * ‖g i₂ r‖ := by
                gcongr
                exact Finset.erase_subset 0 Finset.univ
            _ ≤ (2 * N * (p : ℝ) ^ (-(1 / 4 : ℝ))) * (2 * (p : ℝ) * N) := by gcongr
        calc (p : ℝ)⁻¹ * _ ≤ (p : ℝ)⁻¹ * ((2 * N * (p : ℝ) ^ (-(1 / 4 : ℝ))) * (2 * (p : ℝ) * N)) := by
              gcongr
          _ = 4 * N ^ 2 * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by field_simp [hp_pos.ne']; ring
      have hfz_lo : N ^ 3 / (p : ℝ) - 4 * N ^ 2 * (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          ((Finset.univ.filter fun t : S × S × S =>
            lam i₁ (t.1.1 : GaussField (ZMod p)) +
              lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
              lam i₃ (t.2.2.1 : GaussField (ZMod p)) = z).card : ℝ) := by
        have hre : |(Finset.univ.filter fun t : S × S × S =>
            lam i₁ (t.1.1 : GaussField (ZMod p)) +
              lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
              lam i₃ (t.2.2.1 : GaussField (ZMod p)) = z).card - N ^ 3 / (p : ℝ)| ≤
            ‖f z - (N : ℂ) ^ 3 / (p : ℂ)‖ := by
          have : ((Finset.univ.filter fun t : S × S × S =>
              lam i₁ (t.1.1 : GaussField (ZMod p)) +
                lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
                lam i₃ (t.2.2.1 : GaussField (ZMod p)) = z).card - N ^ 3 / (p : ℝ) : ℝ) =
              (f z - (N : ℂ) ^ 3 / (p : ℂ)).re := by
            have hdiv : ((N : ℂ) ^ 3 / (p : ℂ)).re = N ^ 3 / (p : ℝ) := by
              rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
                Complex.ofReal_re]
            simp only [f, Complex.sub_re, Complex.natCast_re, hdiv]
          rw [this]; exact Complex.abs_re_le_norm _
        linarith [(abs_le.mp (le_trans hre herr)).1]
      -- Count tuples where BOTH `t.1` and `t.2.1` are irregular: `≤ 4 * N`
      have hbad3 : (Finset.univ.filter fun t : S × S × S => ¬ reg1 t.1 ∧ ¬ reg2 t.2.1).card ≤
          4 * Fintype.card S := by
        let B1 := Finset.univ.filter fun v : S => ¬ reg1 v
        let B2 := Finset.univ.filter fun v : S => ¬ reg2 v
        have hB1 : B1.card ≤ 2 := by
          have : B1 = Finset.univ.filter fun v : S =>
              ∀ t : ZMod p, lam i₁ (GaussField.iMul t (v.1 : GaussField (ZMod p))) = 0 := by
            ext v; simp [B1, reg1]
          rw [this]; exact GaussField.card_irregular_le_two h2p (lam i₁) hi₁_ne
        have hB2 : B2.card ≤ 2 := by
          have : B2 = Finset.univ.filter fun v : S =>
              ∀ t : ZMod p, lam i₂ (GaussField.iMul t (v.1 : GaussField (ZMod p))) = 0 := by
            ext v; simp [B2, reg2]
          rw [this]; exact GaussField.card_irregular_le_two h2p (lam i₂) hi₂_ne
        have hsub : (Finset.univ.filter fun t : S × S × S => ¬ reg1 t.1 ∧ ¬ reg2 t.2.1) ⊆
            B1 ×ˢ (B2 ×ˢ (Finset.univ : Finset S)) := by
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, B1, B2] at ht ⊢
          exact ⟨ht.1, ht.2, trivial⟩
        calc _ ≤ (B1 ×ˢ (B2 ×ˢ (Finset.univ : Finset S))).card := Finset.card_le_card hsub
          _ = B1.card * (B2.card * Fintype.card S) := by simp [Finset.card_product]
          _ ≤ 2 * (2 * Fintype.card S) := by gcongr
          _ = 4 * Fintype.card S := by ring
      have hsplit3 :
          ((Finset.univ.filter fun t : S × S × S =>
            lam i₁ (t.1.1 : GaussField (ZMod p)) +
              lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
              lam i₃ (t.2.2.1 : GaussField (ZMod p)) = z).card : ℝ) ≤
          ((Finset.univ.filter fun t : S × S × S =>
            (reg1 t.1 ∨ reg2 t.2.1) ∧
            lam i₁ (t.1.1 : GaussField (ZMod p)) +
              lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
              lam i₃ (t.2.2.1 : GaussField (ZMod p)) = z).card : ℝ) + 4 * N := by
        have hnat : (Finset.univ.filter fun t : S × S × S =>
              lam i₁ (t.1.1 : GaussField (ZMod p)) +
                lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
                lam i₃ (t.2.2.1 : GaussField (ZMod p)) = z).card ≤
            (Finset.univ.filter fun t : S × S × S =>
              (reg1 t.1 ∨ reg2 t.2.1) ∧
              lam i₁ (t.1.1 : GaussField (ZMod p)) +
                lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
                lam i₃ (t.2.2.1 : GaussField (ZMod p)) = z).card +
            (Finset.univ.filter fun t : S × S × S => ¬ reg1 t.1 ∧ ¬ reg2 t.2.1).card := by
          calc _ ≤ ((Finset.univ.filter fun t : S × S × S =>
                    (reg1 t.1 ∨ reg2 t.2.1) ∧
                    lam i₁ (t.1.1 : GaussField (ZMod p)) +
                      lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
                      lam i₃ (t.2.2.1 : GaussField (ZMod p)) = z) ∪
                  (Finset.univ.filter fun t : S × S × S => ¬ reg1 t.1 ∧ ¬ reg2 t.2.1)).card := by
                refine Finset.card_le_card fun t ht => ?_
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                by_cases h : reg1 t.1 ∨ reg2 t.2.1
                · exact Or.inl ⟨h, ht⟩
                · exact Or.inr (not_or.mp h)
            _ ≤ _ := Finset.card_union_le _ _
        have hnat' : _ ≤ _ + 4 * Fintype.card S := le_trans hnat (Nat.add_le_add_left hbad3 _)
        dsimp only [N]
        exact_mod_cast hnat'
      -- Numeric bound: 4 * N^2 * p^(-1/4) + 4 * N ≤ 30 * p^(-1/4) / p * N^3
      have hnum : 4 * N ^ 2 * (p : ℝ) ^ (-(1 / 4 : ℝ)) + 4 * N ≤
          30 * (p : ℝ) ^ (-(1 / 4 : ℝ)) / (p : ℝ) * N ^ 3 := by
        have hp10 : (10 : ℝ) ≤ p := by exact_mod_cast (by omega : 10 ≤ p)
        have h2pN : (p : ℝ) ≤ 2 * N := by linarith
        have hr_pos : 0 < (p : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
        have htermA : 4 * (p : ℝ) * N ^ 2 * (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤
            8 * (p : ℝ) ^ (-(1 / 4 : ℝ)) * N ^ 3 := by
          have h1 : 4 * (p : ℝ) * N ^ 2 ≤ 8 * N ^ 3 := by nlinarith only [h2pN, hN_pos]
          calc 4 * (p : ℝ) * N ^ 2 * (p : ℝ) ^ (-(1 / 4 : ℝ))
              ≤ (8 * N ^ 3) * (p : ℝ) ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right h1 hr_pos.le
            _ = 8 * (p : ℝ) ^ (-(1 / 4 : ℝ)) * N ^ 3 := by ring
        have htermB : 4 * (p : ℝ) * N ≤ 22 * (p : ℝ) ^ (-(1 / 4 : ℝ)) * N ^ 3 := by
          have hp_rpow : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) := by
            calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ = (p : ℝ) := Real.rpow_one _
          have hprod : (p : ℝ) ^ (-(1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) = 1 := by
            rw [← Real.rpow_add hp_pos]; norm_num
          have h4p2 : 4 * (p : ℝ) ^ 2 ≤ 22 * N ^ 2 := by
            have := sq_nonneg (2 * N - (p : ℝ))
            nlinarith only [h2pN, hN_pos, hp_pos]
          have hmul1 : 4 * (p : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) ≤ 22 * N ^ 2 := by
            nlinarith only [hp_rpow, h4p2, hp_pos]
          calc 4 * (p : ℝ) * N
              = (p : ℝ) ^ (-(1 / 4 : ℝ)) * (4 * (p : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) * N := by
                linear_combination (4 * (p : ℝ) * N) * hprod.symm
            _ ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) * (22 * N ^ 2) * N := by
                have := mul_le_mul_of_nonneg_left hmul1 hr_pos.le
                exact mul_le_mul_of_nonneg_right this hN_pos.le
            _ = 22 * (p : ℝ) ^ (-(1 / 4 : ℝ)) * N ^ 3 := by ring
        rw [div_mul_eq_mul_div, le_div_iff₀ hp_pos]
        nlinarith only [htermA, htermB]
      have hgoal : (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) / (p : ℝ) * N ^ 3 =
          N ^ 3 / (p : ℝ) - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)) / (p : ℝ) * N ^ 3 := by ring
      linarith
    -- Lift 3-coordinate estimate to all `ι` with `Ω = ZMod p`, `X = id`
    refine ⟨ZMod p, inferInstance, ⟨0⟩, id, fun y => ?_⟩
    dsimp only [id]
    rw [card_zmod_sub_eq, ZMod.card]
    have hfrac : ((p : ℝ) / ((p : ℝ) ^ 2)) = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
    rw [hfrac, mul_one_div]
    let K : Finset ι := {i₁, i₂, i₃}
    have hK_card : K.card = 3 := by
      simp [K, h12, h13, h23]
    let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ K) (fun _ => S)
    let Rest := {i : ι // i ∉ K} → S
    have hcard_all : (Fintype.card (ι → S) : ℝ) = N ^ 3 * (Fintype.card Rest : ℝ) := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, hK_card]
      push_cast; rfl
    have hRest_pos : (0 : ℝ) < Fintype.card Rest :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 1⟩)
    let mkV : (S × S × S) × Rest → (ι → S) := fun ⟨⟨v₁, v₂, v₃⟩, r⟩ =>
      e.symm (fun k => if k.1 = i₁ then v₁ else if k.1 = i₂ then v₂ else v₃, r)
    have hmkV_inj : Function.Injective mkV := by
      intro ⟨⟨v₁, v₂, v₃⟩, r⟩ ⟨⟨v₁', v₂', v₃'⟩, r'⟩ h
      have hp' := e.symm.injective h
      have h1 := congr_fun (congr_arg Prod.fst hp') ⟨i₁, by simp [K]⟩
      have h2 := congr_fun (congr_arg Prod.fst hp') ⟨i₂, by simp [K]⟩
      have h3 := congr_fun (congr_arg Prod.fst hp') ⟨i₃, by simp [K]⟩
      simp only [↓reduceIte, Ne.symm h12, Ne.symm h13, Ne.symm h23] at h1 h2 h3
      have hr : r = r' := congr_arg Prod.snd hp'
      rw [h1, h2, h3, hr]
    have hbij :
        (Finset.univ.filter fun p0 : (S × S × S) × Rest =>
          (reg1 p0.1.1 ∨ reg2 p0.1.2.1) ∧
          lam i₁ (p0.1.1.1 : GaussField (ZMod p)) +
            lam i₂ (p0.1.2.1.1 : GaussField (ZMod p)) +
            lam i₃ (p0.1.2.2.1 : GaussField (ZMod p)) =
            y - ∑ j : {j : ι // j ∉ K}, lam j.1 ((p0.2 j).1 : GaussField (ZMod p))).card ≤
        (Finset.univ.filter fun v : ι → S =>
          (∃ i, ∃ t : ZMod p, lam i (GaussField.iMul t ((v i).1 : GaussField (ZMod p))) ≠ 0) ∧
          ∑ i, lam i ((v i).1 : GaussField (ZMod p)) = y).card := by
      refine Finset.card_le_card_of_injOn mkV ?_ hmkV_inj.injOn
      intro ⟨⟨v₁, v₂, v₃⟩, r⟩ hmem
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
      have hv1 : mkV ((v₁, v₂, v₃), r) i₁ = v₁ := by
        simp [mkV, e, Equiv.piEquivPiSubtypeProd_symm_apply, K]
      have hv2 : mkV ((v₁, v₂, v₃), r) i₂ = v₂ := by
        simp [mkV, e, Equiv.piEquivPiSubtypeProd_symm_apply, K, Ne.symm h12]
      have hv3 : mkV ((v₁, v₂, v₃), r) i₃ = v₃ := by
        simp [mkV, e, Equiv.piEquivPiSubtypeProd_symm_apply, K, Ne.symm h13, Ne.symm h23]
      constructor
      · rcases hmem.1 with hreg1 | hreg2
        · refine ⟨i₁, ?_⟩; rw [hv1]; exact hreg1
        · refine ⟨i₂, ?_⟩; rw [hv2]; exact hreg2
      · rw [← Finset.sum_add_sum_compl K]
        have hKsum : ∑ i ∈ K, lam i ((mkV ((v₁, v₂, v₃), r) i).1 : GaussField (ZMod p)) =
            lam i₁ (v₁.1 : GaussField (ZMod p)) + lam i₂ (v₂.1 : GaussField (ZMod p)) +
              lam i₃ (v₃.1 : GaussField (ZMod p)) := by
          have h1 : i₁ ∉ ({i₂, i₃} : Finset ι) := by simp [h12, h13]
          have h2 : i₂ ∉ ({i₃} : Finset ι) := by simp [h23]
          simp only [K]
          rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
            hv1, hv2, hv3, add_assoc]
        have hCsum : ∑ i ∈ Kᶜ, lam i ((mkV ((v₁, v₂, v₃), r) i).1 : GaussField (ZMod p)) =
            ∑ j : {j : ι // j ∉ K}, lam j.1 ((r j).1 : GaussField (ZMod p)) := by
          refine Finset.sum_bij (fun x hx => ⟨x, Finset.mem_compl.mp hx⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congr_arg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_compl.mpr j.2, Subtype.ext rfl⟩)
            fun x hx => by
              have hnot : x ∉ K := Finset.mem_compl.mp hx
              simp [mkV, e, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]
        rw [hKsum, hCsum, hmem.2, sub_add_cancel]
    have hsum_card :
        ((Finset.univ.filter fun p0 : (S × S × S) × Rest =>
          (reg1 p0.1.1 ∨ reg2 p0.1.2.1) ∧
          lam i₁ (p0.1.1.1 : GaussField (ZMod p)) +
            lam i₂ (p0.1.2.1.1 : GaussField (ZMod p)) +
            lam i₃ (p0.1.2.2.1 : GaussField (ZMod p)) =
            y - ∑ j : {j : ι // j ∉ K}, lam j.1 ((p0.2 j).1 : GaussField (ZMod p))).card : ℝ) =
        ∑ r : Rest, ((Finset.univ.filter fun t : S × S × S =>
          (reg1 t.1 ∨ reg2 t.2.1) ∧
          lam i₁ (t.1.1 : GaussField (ZMod p)) +
            lam i₂ (t.2.1.1 : GaussField (ZMod p)) +
            lam i₃ (t.2.2.1 : GaussField (ZMod p)) =
            y - ∑ j : {j : ι // j ∉ K}, lam j.1 ((r j).1 : GaussField (ZMod p))).card : ℝ) := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_filter]; push_cast; rfl
    have havg : (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) / (p : ℝ) *
        (N ^ 3 * (Fintype.card Rest : ℝ)) ≤
        ((Finset.univ.filter fun p0 : (S × S × S) × Rest =>
          (reg1 p0.1.1 ∨ reg2 p0.1.2.1) ∧
          lam i₁ (p0.1.1.1 : GaussField (ZMod p)) +
            lam i₂ (p0.1.2.1.1 : GaussField (ZMod p)) +
            lam i₃ (p0.1.2.2.1 : GaussField (ZMod p)) =
            y - ∑ j : {j : ι // j ∉ K}, lam j.1 ((p0.2 j).1 : GaussField (ZMod p))).card : ℝ) := by
      rw [hsum_card]
      calc (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) / (p : ℝ) * (N ^ 3 * (Fintype.card Rest : ℝ))
          = ∑ _r : Rest, ((1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) / (p : ℝ) * N ^ 3) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun r _ => htriple _
    rw [hcard_all, le_div_iff₀ (by positivity)]
    exact le_trans havg (by exact_mod_cast hbij)

end PyjamaUpper
