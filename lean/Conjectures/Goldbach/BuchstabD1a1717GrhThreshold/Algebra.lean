import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Score
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Entries

open Finset OC
namespace Wedge717

theorem poly_eq (a b c d : ℕ) :
    poly a b c d = 8 + ((a:ℝ)+b)*((a:ℝ)+b-1) + c*(a:ℝ) -
      (5*((a:ℝ)+b) + 4*c + 3*d) := by
  have h (n : ℕ) : 2 * (n.choose 2:ℝ) = (n:ℝ)*(n-1:ℝ) := by
    rw [← Nat.cast_descFactorial_two, Nat.descFactorial_eq_factorial_mul_choose]
    norm_num [Nat.factorial]
  rw [poly,h,h]
  ring

theorem poly_cost (a b c d e : ℕ) :
    poly a b c d ≤ (Pack.coeff [a,b,c,d,e]:ℝ) := by
  have h (n : ℕ) : (n:ℝ)*((n:ℝ)-1) = ((n*(n-1):ℕ):ℝ) := by
    cases n <;> simp <;> ring
  rw [poly_eq,← Nat.cast_add,h]
  simp only [Pack.coeff,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  apply sub_le_iff_le_add.mpr
  have hr (x y : ℕ) : x ≤ x-y+y := by omega
  exact_mod_cast hr (8+(a+b)*(a+b-1)+c*a) (5*(a+b)+4*c+3*d)

theorem poly_low {a b c d : ℕ} (h : a+b+c+d ≤ 2) :
    poly a b c d ≤ 8 := by
  rw [poly_eq]
  have ha : (a:ℝ) ≤ 2 := by exact_mod_cast (show a ≤ 2 by omega)
  have hab : (a:ℝ)+b ≤ 2 := by exact_mod_cast (show a+b ≤ 2 by omega)
  nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg c),
    mul_le_mul_of_nonneg_left hab (by positivity : (0:ℝ) ≤ a+b)]

theorem poly_high {a b c d : ℕ} (h : a+b ≤ 11) (hc : c ≤ 11) :
    poly a b c d ≤ 300 := by
  rw [poly_eq]
  have ha : (a:ℝ) ≤ 11 := by exact_mod_cast (show a ≤ 11 by omega)
  have hab : (a:ℝ)+b ≤ 11 := by exact_mod_cast h
  have hc' : (c:ℝ) ≤ 11 := by exact_mod_cast hc
  nlinarith [mul_le_mul hc' ha (Nat.cast_nonneg _) (by norm_num),
    mul_self_le_mul_self (by positivity) hab]

theorem sum_counts (l : List (Fin 5)) :
    l.count 0 + l.count 1 + l.count 2 + l.count 3 + l.count 4 = l.length := by
  induction l with
  | nil => simp
  | cons i l ih => fin_cases i <;> simp [List.count_cons] <;> omega

theorem occ_sum (N m : ℕ) : (occupation N m).sum = m.primeFactorsList.length := by
  simpa [occupation,add_assoc] using sum_counts (m.primeFactorsList.map (factorClass N))

end Wedge717
