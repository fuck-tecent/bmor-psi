import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Polynomial
open scoped BigOperators

namespace Conjectures.Goldbach.F2tExp2

private theorem kernel_transport {K : Type*} [Field K] (P : Polynomial K)
    (hm : P.Monic) (hi : Irreducible P) (hX : P ≠ X) (γ : K) (hγ : γ ≠ 0)
    (A B : Polynomial K) :
    (P ∣ B ^ 2 + X * A ^ 2 ↔ P ∣ (C γ * X * B) ^ 2 + X * (C γ * X * A) ^ 2) ∧
    (P ∣ B ^ 2 + X * A ^ 2 ↔ P ∣ (C γ * X * A) ^ 2 + X * (C γ * B) ^ 2) := by
  have hp : Prime P := hi.prime
  have hnX : ¬P ∣ X := fun hd =>
    hX (eq_of_monic_of_associated hm monic_X (hi.associated_of_dvd irreducible_X hd))
  have hnC : ¬P ∣ C γ := fun hd =>
    hi.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.mpr hγ.isUnit))
  have hnCX : ¬P ∣ C γ * X := fun hd => (hp.dvd_mul.mp hd).elim hnC hnX
  have cancel {c S : Polynomial K} (hc : ¬P ∣ c) : (P ∣ S ↔ P ∣ c * S) :=
    ⟨fun h => dvd_mul_of_dvd_right h c, fun h => (hp.dvd_mul.mp h).resolve_left hc⟩
  constructor
  · rw [show (C γ * X * B) ^ 2 + X * (C γ * X * A) ^ 2 =
      (C γ * X) ^ 2 * (B ^ 2 + X * A ^ 2) by ring]
    apply cancel
    simpa only [pow_two, hp.dvd_mul, or_self] using hnCX
  · rw [show (C γ * X * A) ^ 2 + X * (C γ * B) ^ 2 =
      (C γ ^ 2 * X) * (B ^ 2 + X * A ^ 2) by ring]
    apply cancel
    simp only [pow_two, hp.dvd_mul, or_self]
    tauto

private theorem cube_sum {K : Type*} [Field K] [CharP K 2] (u x y z : K) :
    (∑ ε : Fin 3 → Bool,
      (u + (if ε 0 then x else 0) + (if ε 1 then y else 0) +
        (if ε 2 then z else 0)) ^ 3) = 0 := by
  let e : (Fin 3 → Bool) ≃ (Bool × Bool × Bool) :=
    ⟨fun f => (f 0, f 1, f 2), fun t => ![t.1, t.2.1, t.2.2],
      by intro f; funext i; fin_cases i <;> rfl,
      by intro t; exact Prod.eta t⟩
  have htwo : (2 : K) = 0 := by exact CharP.cast_eq_zero K 2
  have hthree : (3 : K) = 1 := by
    linear_combination htwo
  have hsq (a b : K) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    linear_combination (a * b) * htwo
  have hstep (a b : K) : a ^ 3 + (a + b) ^ 3 = b ^ 3 + b * a ^ 2 + b ^ 2 * a := by
    calc
      _ = 2 * a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by ring
      _ = _ := by rw [htwo, hthree]; ring
  have hface (a : K) :
      (a ^ 3 + (a + z) ^ 3) + ((a + y) ^ 3 + (a + y + z) ^ 3) =
        z * y ^ 2 + z ^ 2 * y := by
    rw [hstep a z, hstep (a + y) z, hsq]
    linear_combination (z ^ 3 + z * a ^ 2 + z ^ 2 * a) * htwo
  let term : (Fin 3 → Bool) → K := fun ε =>
    (u + (if ε 0 then x else 0) + (if ε 1 then y else 0) + (if ε 2 then z else 0)) ^ 3
  change ∑ ε, term ε = 0
  rw [← e.symm.sum_comp term]
  have hterm (t : Bool × Bool × Bool) : term (e.symm t) =
      (u + (if t.1 then x else 0) + (if t.2.1 then y else 0) +
        (if t.2.2 then z else 0)) ^ 3 := rfl
  simp_rw [hterm]
  simp [Fintype.sum_prod_type, Fintype.univ_bool]
  linear_combination hface u + hface (u + x) + (z * y ^ 2 + z ^ 2 * y) * htwo

private theorem walsh_transport {A : Type*} [AddGroup A] [Fintype A] (e : A ≃+ A)
    (F G : A → ℤ) (hFG : ∀ y, G (e y) = F y) (χ : A →+ ZMod 2) :
    ∃ χ' : A →+ ZMod 2,
      |∑ y, (G y : ℝ) * (if χ' y = 0 then (1 : ℝ) else -1)| =
      |∑ y, (F y : ℝ) * (if χ y = 0 then (1 : ℝ) else -1)| := by
  refine ⟨χ.comp e.symm.toAddMonoidHom, ?_⟩
  congr 1
  rw [← e.toEquiv.sum_comp (fun y => (G y : ℝ) *
    (if (χ.comp e.symm.toAddMonoidHom) y = 0 then (1 : ℝ) else -1))]
  simp [hFG]

private theorem subgroup_vdc {A : Type*} [AddGroup A] [Fintype A]
    (H : AddSubgroup A) (f : A → ℝ) :
    letI : Fintype H := Fintype.ofFinite H
    (|∑ x : A, f x| / (Fintype.card A : ℝ)) ^ 2 ≤
      (1 / ((Fintype.card A : ℝ) * (Fintype.card H : ℝ))) *
        ∑ y : A, ∑ h : H, f y * f (y + h.1) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let B : A → ℝ := fun y => ∑ h : H, f (y + h.1)
  let a : ℝ := Fintype.card A
  let m : ℝ := Fintype.card H
  let R : ℝ := ∑ y : A, ∑ h : H, f y * f (y + h.1)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card H)
  have hshift (y : A) (h : H) : B (y + h.1) = B y := by
    have hperm := Equiv.sum_comp (Equiv.addLeft h) (fun k : H => f (y + k.1))
    change (∑ k : H, f (y + (h + k).1)) = ∑ k : H, f (y + k.1) at hperm
    simpa only [B, AddSubgroup.coe_add, add_assoc] using hperm
  have hsum : ∑ y : A, B y = m * ∑ y : A, f y := by
    change (∑ y : A, ∑ h : H, f (y + h.1)) = _
    rw [Finset.sum_comm]
    simp_rw [show ∀ h : H, (∑ y : A, f (y + h.1)) = ∑ y : A, f y from
      fun h => Equiv.sum_comp (Equiv.addRight h.1) f]
    simp [m]
  have hsquare : ∑ y : A, B y ^ 2 = m * R := by
    calc
      _ = ∑ y : A, ∑ h : H, f (y + h.1) * B (y + h.1) := by
        apply Finset.sum_congr rfl
        intro y _
        simp_rw [hshift]
        rw [pow_two, ← Finset.sum_mul]
      _ = ∑ h : H, ∑ y : A, f (y + h.1) * B (y + h.1) := Finset.sum_comm
      _ = ∑ h : H, ∑ y : A, f y * B y := by
        apply Finset.sum_congr rfl
        intro h _
        exact Equiv.sum_comp (Equiv.addRight h.1) (fun y => f y * B y)
      _ = _ := by simp [R, m, B, Finset.mul_sum]
  have hc : (∑ y : A, B y) ^ 2 ≤ a * (∑ y : A, B y ^ 2) := by
    simpa [a, mul_comm] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ B (fun _ => (1 : ℝ)))
  rw [hsum, hsquare] at hc
  change (|∑ y : A, f y| / a) ^ 2 ≤ 1 / (a * m) * R
  rw [div_pow, sq_abs, one_div_mul_eq_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos ha) (mul_pos ha hm)).2
  apply le_of_mul_le_mul_left _ (mul_pos ha hm)
  calc
    (a * m) * ((∑ y : A, f y) ^ 2 * (a * m)) =
      a ^ 2 * (m * ∑ y : A, f y) ^ 2 := by ring
    _ ≤ a ^ 2 * (a * (m * R)) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = (a * m) * (R * a ^ 2) := by ring

end Conjectures.Goldbach.F2tExp2

open Conjectures.Goldbach.F2tExp2 in
theorem Conjectures.Goldbach.F2tExp2TdualMultifibreVdc : (∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (P : Polynomial K), P.Monic → Irreducible P → P ≠ Polynomial.X → ∀ (γ : K), γ ≠ 0 → ∀ (δA δB : Polynomial K), ((P ∣ (δB ^ 2 + Polynomial.X * δA ^ 2) ↔ P ∣ ((Polynomial.C γ * Polynomial.X * δB) ^ 2 + Polynomial.X * (Polynomial.C γ * Polynomial.X * δA) ^ 2)) ∧ (P ∣ (δB ^ 2 + Polynomial.X * δA ^ 2) ↔ P ∣ ((Polynomial.C γ * Polynomial.X * δA) ^ 2 + Polynomial.X * (Polynomial.C γ * δB) ^ 2))) ∧ (∀ (u x1 x2 x3 : K), ∑ ε : Fin 3 → Bool, (u + (if ε 0 then x1 else 0) + (if ε 1 then x2 else 0) + (if ε 2 then x3 else 0)) ^ 3 = 0) ∧ (∀ (α β : ℕ) (e : ((Fin α → K) × (Fin β → K)) ≃+ ((Fin α → K) × (Fin β → K))) (F G : ((Fin α → K) × (Fin β → K)) → ℤ), (∀ y, G (e y) = F y) → (∀ χ : ((Fin α → K) × (Fin β → K)) →+ ZMod 2, ∃ χ' : ((Fin α → K) × (Fin β → K)) →+ ZMod 2, |∑ y, (G y : ℝ) * (if χ' y = 0 then (1 : ℝ) else (-1 : ℝ))| = |∑ y, (F y : ℝ) * (if χ y = 0 then (1 : ℝ) else (-1 : ℝ))|) ∧ (∀ χ' : ((Fin α → K) × (Fin β → K)) →+ ZMod 2, ∃ χ : ((Fin α → K) × (Fin β → K)) →+ ZMod 2, |∑ y, (F y : ℝ) * (if χ y = 0 then (1 : ℝ) else (-1 : ℝ))| = |∑ y, (G y : ℝ) * (if χ' y = 0 then (1 : ℝ) else (-1 : ℝ))|)) ∧ (∀ (α β : ℕ) (H : AddSubgroup ((Fin α → K) × (Fin β → K))) (f : ((Fin α → K) × (Fin β → K)) → ℝ), letI : Fintype H := Fintype.ofFinite H; (|∑ x : (Fin α → K) × (Fin β → K), f x| / (Fintype.card ((Fin α → K) × (Fin β → K)) : ℝ)) ^ 2 ≤ (1 / ((Fintype.card ((Fin α → K) × (Fin β → K)) : ℝ) * (Fintype.card H : ℝ))) * ∑ y : (Fin α → K) × (Fin β → K), ∑ h : H, f y * f (y + h.1))) := by
  classical
  intro K _ _ _ P hm hi hX γ hγ A B
  refine ⟨kernel_transport P hm hi hX γ hγ A B, cube_sum, ?_, ?_⟩
  · intro α β e F G hFG
    refine ⟨fun χ => walsh_transport e F G hFG χ, ?_⟩
    intro χ'
    exact walsh_transport e.symm G F (fun y => by simpa using (hFG (e.symm y)).symm) χ'
  · intro α β H f
    exact subgroup_vdc H f
