import Mathlib

namespace F2QuadHelper

private lemma poly_zmod2_deg_le_two (p : Polynomial (ZMod 2)) (hp : p.natDegree ≤ 2) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
        Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | n + 3 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private lemma not_isUnit_X_zmod2 : ¬ IsUnit (Polynomial.X : Polynomial (ZMod 2)) := by
  intro hu
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  simp at h0

private lemma not_isUnit_X_add_one_zmod2 : ¬ IsUnit (Polynomial.X + 1 : Polynomial (ZMod 2)) := by
  intro hu
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C 1
  omega

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma irreducible_deg_le_two_zmod2 (p : Polynomial (ZMod 2))
    (hp : Irreducible p) (hdeg : p.natDegree ≤ 2) :
    p = Polynomial.X ∨ p = Polynomial.X + 1 ∨ p = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  have heq := poly_zmod2_deg_le_two p hdeg
  rcases zmod2_cases (p.coeff 0) with h0 | h0 <;>
  rcases zmod2_cases (p.coeff 1) with h1 | h1 <;>
  rcases zmod2_cases (p.coeff 2) with h2 | h2 <;>
  rw [h0, h1, h2] at heq
  · exfalso
    have hp0 : p = 0 := by simpa using heq
    rw [hp0] at hp; exact not_irreducible_zero hp
  · exfalso
    have hp1 : p = Polynomial.X * Polynomial.X := by simpa [sq] using heq
    rcases hp.isUnit_or_isUnit hp1 with h | h <;> exact not_isUnit_X_zmod2 h
  · left; simpa using heq
  · exfalso
    have hpf : p = Polynomial.X * (Polynomial.X + 1) := by
      rw [heq]; simp; ring
    rcases hp.isUnit_or_isUnit hpf with h | h
    · exact not_isUnit_X_zmod2 h
    · exact not_isUnit_X_add_one_zmod2 h
  · exfalso
    have hp1 : p = 1 := by simpa using heq
    rw [hp1] at hp; exact not_irreducible_one hp
  · exfalso
    have hpf : p = (Polynomial.X + 1) * (Polynomial.X + 1) := by
      rw [heq]
      have h2z : (2 : Polynomial (ZMod 2)) = 0 := by
        rw [← Polynomial.C_ofNat]
        have h20 : (2 : ZMod 2) = 0 := by decide
        rw [h20, map_zero]
      calc Polynomial.C (1 : ZMod 2) + Polynomial.C (0 : ZMod 2) * Polynomial.X +
            Polynomial.C (1 : ZMod 2) * Polynomial.X ^ 2
          = 1 + Polynomial.X ^ 2 := by simp
        _ = 1 + 2 * Polynomial.X + Polynomial.X ^ 2 := by rw [h2z]; simp
        _ = (Polynomial.X + 1) * (Polynomial.X + 1) := by ring
    rcases hp.isUnit_or_isUnit hpf with h | h <;> exact not_isUnit_X_add_one_zmod2 h
  · right; left; rw [heq]; simp [add_comm]
  · right; right; rw [heq]; simp; ring

end F2QuadHelper

theorem Conjectures.Goldbach.F2QuadraticNotTwoIrreducibles : (by
    classical
    exact ¬ ∃ g h : Polynomial (ZMod 2), Irreducible g ∧ Irreducible h ∧
      g.natDegree ≤ 2 ∧ h.natDegree ≤ 2 ∧
      (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) = g + h) := by
  rintro ⟨g, h, hg, hh, hdg, hdh, hsum⟩
  rcases F2QuadHelper.irreducible_deg_le_two_zmod2 g hg hdg with rfl | rfl | rfl <;>
  rcases F2QuadHelper.irreducible_deg_le_two_zmod2 h hh hdh with rfl | rfl | rfl
  all_goals
    first
    | (have hc := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 2) hsum
       simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
       revert hc; decide)
    | (have hc := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 1) hsum
       simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
       revert hc; decide)


