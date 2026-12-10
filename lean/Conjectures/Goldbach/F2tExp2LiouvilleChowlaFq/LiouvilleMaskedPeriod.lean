import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleTDualGauge

namespace LiouvilleMaskedPeriod

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a3A Char2Chowla.Part27b2C
open Char2Chowla.Part29a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Invariance under coordinatewise translations by multiples of a polynomial. -/
def periodic {S : Type*} (R : K[X]) (f : K[X] × K[X] → S) : Prop :=
  ∀ x t₁ t₂, f (x.1 + R * t₁, x.2 + R * t₂) = f x

omit [Fintype K] [CharP K 2] in
theorem periodic_tdual {S : Type*} {R : K[X]} {f : K[X] × K[X] → S} (hf : periodic R f)
    (γ : K) (b : Bool) (c : K[X] × K[X]) :
    periodic R (fun x => f (tdualAffineK γ b c x)) := by
  intro x z w
  dsimp only
  rw [tdualAffineK_add_smul γ b c x R z w, hf]

theorem splitPair_square_mul (R V : K[X]) :
    splitPairK (R ^ 2 * V) = (R * (splitPairK V).1, R * (splitPairK V).2) := by
  apply frobNormMapK_injective
  rw [frobNormMapK_splitPairK, ← frobNormMapK_splitPairK V]
  simp only [splitPairK_frobNormMapK]
  unfold frobNormMapK
  ring

/-- A square divides a Frobenius norm precisely when its root divides both coordinates. -/
theorem square_dvd_frobNorm_iff (d : K[X]) (x : K[X] × K[X]) :
    d^2 ∣ frobNormMapK x ↔ d ∣ x.1 ∧ d ∣ x.2 := by
  constructor
  · rintro ⟨V,hV⟩
    have hp := congrArg splitPairK hV
    rw [splitPairK_frobNormMapK, splitPair_square_mul] at hp
    exact ⟨⟨_, congrArg Prod.fst hp⟩, ⟨_, congrArg Prod.snd hp⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨frobNormMapK (a,b), ?_⟩
    simp [frobNormMapK,ha,hb]
    ring

theorem quotient_frobNorm {d : K[X]} (hd : d.Monic) (x : K[X] × K[X])
    (ha : d ∣ x.1) (hb : d ∣ x.2) :
    frobNormMapK x /ₘ (d^2) = (x.1 /ₘ d)^2 + X*(x.2 /ₘ d)^2 := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  simp only [frobNormMapK, ha, hb, mul_divByMonic_cancel_left _ hd]
  rw [show (d*a)^2+X*(d*b)^2 = d^2*(a^2+X*b^2) by ring,
    mul_divByMonic_cancel_left _ (hd.pow 2)]

/-- The mask is zero off the chosen residue class. -/
noncomputable def quotientMask (d u : K[X]) (f : K[X] × K[X] → ℤ) (x : K[X] × K[X]) : ℤ :=
  if d ∣ frobNormMapK x + u then f (splitPairK ((frobNormMapK x + u) /ₘ d)) else 0

/-- Clearing every short divisor by one common factor gives a periodic function on the original box. -/
theorem quotientMask_periodic {D d R : K[X]} (hd : d.Monic) (hdD : d ∣ D)
    (u : K[X]) {f : K[X] × K[X] → ℤ} (hf : periodic R f) :
    periodic (D * R) (quotientMask d u f) := by
  obtain ⟨e, rfl⟩ := hdD
  intro x t₁ t₂
  let A := frobNormMapK x + u
  let V := d * e ^ 2 * frobNormMapK (t₁,t₂)
  have hinc : frobNormMapK (x.1 + d * e * R * t₁, x.2 + d * e * R * t₂) + u =
      A + d * (R^2 * V) := by
    change frobNormMapK (x + (d * e * R * t₁, d * e * R * t₂)) + u = _
    rw [frobNormMapK_add]
    dsimp [A, V, frobNormMapK]
    ring
  have he : d ∣ A + d * (R^2 * V) ↔ d ∣ A := dvd_add_left (dvd_mul_right _ _)
  have hquot : (A + d * (R^2 * V)) /ₘ d = A /ₘ d + R^2 * V := by
    rw [Polynomial.add_divByMonic, Polynomial.mul_divByMonic_cancel_left _ hd]
  unfold quotientMask
  rw [hinc, he]
  by_cases hp : d ∣ A
  · rw [ite_eq_left hp, ite_eq_left hp, hquot, splitPairK_add, splitPair_square_mul]
    exact hf _ _ _
  · rw [ite_eq_right hp, ite_eq_right hp]

theorem quotientMask_abs_le_one {d u : K[X]} {f : K[X] × K[X] → ℤ}
    (hf : ∀ x, |f x| ≤ 1) (x : K[X] × K[X]) : |quotientMask d u f x| ≤ 1 := by
  unfold quotientMask
  split_ifs
  · exact hf _
  · simp

theorem chiSingleHcan_periodic {M R : K[X]} (hR : sqfullPartK M ∣ R) (u : K[X]) :
    periodic R (chiSingleHcanK M u) := by
  intro x t₁ t₂
  exact chiSingleHcanK_periodic hR x (R*t₁,R*t₂) (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem chiMultiP_periodic {P R : K[X]} (hP : P.Monic) (hPR : P ∣ R)
    (M : K[X]) (U : Finset K[X]) : periodic R (chiMultiPK M U P) := by
  intro x t₁ t₂
  rw [chiMultiPK_modByMonic _ _ hP (x.1+R*t₁,x.2+R*t₂), chiMultiPK_modByMonic _ _ hP x]
  have hp (t : K[X]) : (R*t) %ₘ P = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hP).mpr (dvd_mul_of_dvd_left hPR _)
  simp [add_modByMonic, hp]

omit [Fintype K] [CharP K 2] in
/-- A polynomial of degree greater than the truncation bound is coprime to each short divisor if irreducible. -/
theorem not_dvd_short {P d : K[X]} {B : ℕ} (hd : d.Monic) (hs : d.natDegree ≤ B)
    (hP : B < P.natDegree) : ¬P ∣ d := by
  intro H
  exact (not_le_of_gt hP) ((Polynomial.natDegree_le_of_dvd H hd.ne_zero).trans hs)

end LiouvilleMaskedPeriod
