import Conjectures.Goldbach.FnsTwistsAtTwo.AdditiveMismatch
import Conjectures.Goldbach.FnsTwistsAtTwo.ReferenceModels
import Conjectures.Goldbach.FnsTwistsAtTwo.ReferenceSeparation

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open AdditiveCertificates RadicalBase AdditiveRootCases
open scoped Classical

noncomputable section

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

def TwistParity (b d : ℤ) : Prop :=
  (b % 4 = 1 ∧ (d = 1 ∨ d = -1 ∨ d = 3 ∨ d = -3)) ∨
  (b % 4 = 3 ∧ (d = 2 ∨ d = -2 ∨ d = 6 ∨ d = -6))

def AdditiveRow (a b d : ℤ) (i : Fin 7) : Prop :=
  (a % 4 = 0 ∧ TwistParity b d ∧ (i = 3 ∨ i = 4 ∨ i = 5)) ∨
  (a % 4 = 2 ∧ TwistParity b d ∧ (i = 2 ∨ i = 6)) ∨
  (a % 2 = 1 ∧ b % 8 = 2 ∧ (d = 2 ∨ d = -2 ∨ d = 6 ∨ d = -6) ∧ (i = 2 ∨ i = 6)) ∨
  (a % 2 = 1 ∧ b % 8 = 6 ∧ (d = 2 ∨ d = -2 ∨ d = 6 ∨ d = -6) ∧ (i = 3 ∨ i = 4 ∨ i = 5))

theorem odd_delta_bound (v : Valuation L Γ₀) (h2 : v 2 < 1) {a b : ℤ}
    (h : Odd (a ^ 2 + b ^ 3)) : v (2 : L) ^ 3 ≤ v ((a : L) ^ 2 + (b : L) ^ 3) := by
  have hu : v ((a ^ 2 + b ^ 3 : ℤ) : L) = 1 := by
    refine (intCast_valuation_le_one v _).antisymm (not_lt.mp fun hv => ?_)
    have hd := (intCast_valuation_lt_one_iff v h2 _).mp hv
    have h₂ := Int.odd_iff.mp h
    omega
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow] at hu
  rw [hu]
  exact pow_le_one₀ zero_le h2.le

def referenceAdditiveModel (v : Valuation L Γ₀) (h2 : v 2 < 1) (B : RadicalBasis L)
    (i : Fin 7) (hi : i ≠ 0 ∧ i ≠ 1) : AdditiveFreyModel v B where
  a := (parameters (additiveReferenceParameter i)).1
  b := (parameters (additiveReferenceParameter i)).2
  d := additiveReferenceTwist i
  s := 1
  index := additiveReferenceParameter i
  twist_dvd := additive_reference_twist_dvd_six i
  sign := Or.inl rfl
  parity := additive_reference_local_parity i hi
  disc_bound := additive_reference_disc_bound v h2 i hi
  selected := by simpa only [Int.cast_one, one_mul] using (model_root (B := B) h2 (additiveReferenceParameter i)).some

theorem referenceAdditiveModel_class (v : Valuation L Γ₀) (h2 : v 2 < 1) (B : RadicalBasis L)
    (i : Fin 7) (hi : i ≠ 0 ∧ i ≠ 1) :
    (referenceAdditiveModel v h2 B i hi).classIndex = if i = 2 ∨ i = 6 then 1 else 0 := by
  by_cases hd : additiveReferenceTwist i % 2 = 0 <;> by_cases hj : i = 2 ∨ i = 6 <;>
    simpa [referenceAdditiveModel, AdditiveFreyModel.classIndex, twistClass, switchClass, hd, hj]
      using additive_reference_class_data i hi

private theorem additive_row_of_class {a b d s : ℤ} {i : Fin 7} {j : Fin 13}
    (hd : d ∣ 6) (hi : i ≠ 0 ∧ i ≠ 1) (hs : s = 1 ∨ s = -1)
    (hpar : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ (b % 8 = 2 ∨ b % 8 = 6)))
    (hrow : Row (s * a) b j) (hclass : twistClass j d = if i = 2 ∨ i = 6 then 1 else 0) :
    AdditiveRow a b d i := by
  have hC := hrow.class_eq
  have hid : (i = 2 ∨ i = 6) ∨ (i = 3 ∨ i = 4 ∨ i = 5) := by
    fin_cases i <;> simp_all
  rcases hpar with ⟨ha₂, hb₂⟩ | ⟨ha₂, hb₈⟩
  · have ha₄ : a % 4 = 0 ∨ a % 4 = 2 := by omega
    have hb₄ : b % 4 = 1 ∨ b % 4 = 3 := by omega
    have has : (s * a) % 4 = a % 4 := by
      rcases hs with rfl | rfl
      · simp
      · simp only [neg_one_mul]
        omega
    rw [has, ite_eq_left hb₂] at hC
    rw [twistClass, hC] at hclass
    rcases hid with hI | hI
    · rcases ha₄ with ha | ha <;> rcases hb₄ with hb | hb <;>
        rcases twist_divisors hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [ha, hb, hI, switchClass] at hclass <;>
        simp [AdditiveRow, TwistParity, ha, hb, hI]
    · have hI' : ¬ (i = 2 ∨ i = 6) := by rcases hI with rfl | rfl | rfl <;> decide
      rcases ha₄ with ha | ha <;> rcases hb₄ with hb | hb <;>
        rcases twist_divisors hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [ha, hb, hI', switchClass] at hclass <;>
        simp [AdditiveRow, TwistParity, ha, hb, hI]
  · have hb₂ : b % 2 ≠ 1 := by omega
    rw [ite_eq_right hb₂] at hC
    rw [twistClass, hC] at hclass
    rcases hid with hI | hI
    · rcases hb₈ with hb | hb <;> rcases twist_divisors hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [hb, hI, switchClass] at hclass <;>
        simp [AdditiveRow, ha₂, hb, hI]
    · have hI' : ¬ (i = 2 ∨ i = 6) := by rcases hI with rfl | rfl | rfl <;> decide
      rcases hb₈ with hb | hb <;> rcases twist_divisors hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [hb, hI', switchClass] at hclass <;>
        simp [AdditiveRow, ha₂, hb, hI]

theorem additive_row_of_congruence (v : Valuation L Γ₀) (h2 : v 2 < 1) {p : ℕ} (hp : p.Prime)
    (hp₃ : 3 < p) {a b d : ℤ} {i : Fin 7} (hd : d ∣ 6) (hi : i ≠ 0 ∧ i ≠ 1)
    (hodd : Odd (a ^ 2 + b ^ 3))
    (hpar : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ (b % 8 = 2 ∨ b % 8 = 6)))
    (hfit : TorsionCongruent p (freyCurve a b d) (referenceCurve i)) : AdditiveRow a b d i := by
  obtain ⟨B⟩ := exists_realization (K := L)
  obtain ⟨s, hs, j, hrow, ⟨P⟩⟩ := root_case (B := B.basis) h2 hodd hpar
  let M : AdditiveFreyModel v B.basis := ⟨a, b, d, s, j, hd, hs,
    Or.inl hodd, odd_delta_bound v h2 hodd, P⟩
  let N := referenceAdditiveModel v h2 B.basis i hi
  have hfit' : TorsionCongruent p M.curve N.curve :=
    hfit.trans (reference_torsion_congruent_additive_frey p i hi)
  have hh := additive_models_class_eq v h2 B hp hp₃ M N hfit'
  exact additive_row_of_class hd hi hs hpar hrow (hh.trans (referenceAdditiveModel_class v h2 B.basis i hi))

theorem additive_row_of_any_congruence (v : Valuation L Γ₀) (h2 : v 2 < 1) {p : ℕ} (hp : p.Prime)
    (hp₃ : 3 < p) {a b d : ℤ} {i : Fin 7} (hd : d ∣ 6)
    (hodd : Odd (a ^ 2 + b ^ 3))
    (hpar : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ (b % 8 = 2 ∨ b % 8 = 6)))
    (hfit : TorsionCongruent p (freyCurve a b d) (referenceCurve i)) : AdditiveRow a b d i := by
  have hid : i ≠ 0 ∧ i ≠ 1 := by
    by_contra hn
    have hi : i = 0 ∨ i = 1 := by tauto
    obtain ⟨B⟩ := exists_realization (K := L)
    obtain ⟨s, hs, j, hrow, ⟨P⟩⟩ := root_case (B := B.basis) h2 hodd hpar
    have hdne : d ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : (6 : ℤ) ≠ 0) hd
    obtain ⟨hpot, hΔ⟩ := frey_supersingular_of_disc_bound v h2 hdne (odd_delta_bound v h2 hodd)
    obtain ⟨g, hg, Q, hQ, hQmove⟩ := exists_frey_inertia_square_moves_three v h2 P hodd hpar hdne hΔ
    apply not_nonzero_fixed_square_of_moved_three v h2 hp hp₃ hpot g hg Q hQ hQmove
    exact (hfit.nonzero_fixed_iff (g * g)).mpr
      (semistable_reference_has_nonzero_fixed v h2 hp (hp.odd_of_ne_two (by omega)) hi g hg)
  exact additive_row_of_congruence v h2 hp hp₃ hd hid hodd hpar hfit

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux
