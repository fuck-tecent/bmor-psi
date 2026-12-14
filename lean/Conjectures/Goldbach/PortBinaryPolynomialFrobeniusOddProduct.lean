import Mathlib

open Polynomial

namespace SplitParity

private theorem atIndex (F : Polynomial (ZMod 2)) (r n : ℕ) :
    (∑ i ∈ Finset.range (F.natDegree + 1), monomial i (F.coeff (2*i+r))).coeff n =
      F.coeff (2*n+r) := by
  rw [finsetSum_coeff, Finset.sum_eq_single n]
  · simp
  · intro i _ h
    rw [coeff_monomial_apply,ite_eq_right h]
  · intro h
    have hn : F.natDegree + 1 ≤ n := Nat.le_of_not_gt (fun he => h (Finset.mem_range.mpr he))
    rw [coeff_eq_zero_of_natDegree_lt (show F.natDegree < 2*n+r by omega)]
    simp

private theorem odd_extract (U V : Polynomial (ZMod 2)) (i : ℕ) :
    (expand (ZMod 2) 2 U + X * expand (ZMod 2) 2 V).coeff (2*i+1) = V.coeff i := by
  rw [coeff_add,coeff_X_mul,coeff_expand_mul' (by decide : 0 < 2),
    coeff_expand (by decide : 0 < 2),ite_eq_right (show ¬ 2 ∣ 2*i+1 by omega),zero_add]

end SplitParity

set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.PortBinaryPolynomialFrobeniusOddProduct : (by
  classical
  exact
    let evenPart := fun F : Polynomial (ZMod 2) =>
      ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i))
    let oddPart := fun F : Polynomial (ZMod 2) =>
      ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i + 1))
    ∀ A B : Polynomial (ZMod 2),
      oddPart (A * B) = evenPart A * oddPart B + oddPart A * evenPart B) := by
  classical
  intro evenPart oddPart A B
  have ev (F : Polynomial (ZMod 2)) (n : ℕ) :
      (evenPart F).coeff n = F.coeff (2*n) := by
    exact SplitParity.atIndex F 0 n
  have od (F : Polynomial (ZMod 2)) (n : ℕ) :
      (oddPart F).coeff n = F.coeff (2*n+1) := SplitParity.atIndex F 1 n
  let E := expand (ZMod 2) 2
  have dec (F : Polynomial (ZMod 2)) : F = E (evenPart F) + X * E (oddPart F) := by
    ext n
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨i,rfl⟩ := h
      rw [← two_mul,coeff_add]
      unfold E
      rw [coeff_expand_mul' (by decide : 0 < 2), ev]
      cases i with
      | zero => simp
      | succ k =>
        rw [show 2*(k+1) = (2*k+1)+1 by omega,coeff_X_mul,coeff_expand (by decide : 0<2),
          ite_eq_right (show ¬ 2 ∣ 2*k+1 by omega),add_zero]
    · obtain ⟨i,rfl⟩ := h
      exact (od F i).symm.trans (SplitParity.odd_extract _ _ i).symm
  let U := evenPart A * evenPart B + X * (oddPart A * oddPart B)
  let V := evenPart A * oddPart B + oddPart A * evenPart B
  have prod : A*B = E U + X * E V := by
    calc
      A*B = (E (evenPart A) + X * E (oddPart A)) * (E (evenPart B) + X * E (oddPart B)) :=
        congrArg₂ (· * ·) (dec A) (dec B)
      _ = E U + X * E V := by
        unfold U V E
        simp only [map_add,map_mul,expand_X]
        ring
  ext i
  rw [od,prod]
  exact SplitParity.odd_extract U V i
