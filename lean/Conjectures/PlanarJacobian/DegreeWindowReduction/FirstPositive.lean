import Conjectures.PlanarJacobian.DegreeWindowReduction.FirstSlope
import Conjectures.PlanarJacobian.DegreeWindowReduction.Rectangle

namespace DegreeWindow
open MvPolynomial
variable {k : Type*} [Field k]

/-- A vertex which is the sole term of greatest total degree. -/
structure Peak (P : MvPolynomial (Fin 2) k) (a b : ℕ) : Prop where
  degree : P.totalDegree = a+b
  corner : ∃ e ∈ P.support, e 0 = a ∧ e 1 = b
  sole : ∀ e ∈ P.support, e 0 + e 1 = P.totalDegree → e 0 = a ∧ e 1 = b

theorem support_total {P : MvPolynomial (Fin 2) k} {e : Fin 2 →₀ ℕ}
    (he : e ∈ P.support) : e 0 + e 1 ≤ P.totalDegree := by
  have h := MvPolynomial.le_totalDegree (p := P) he
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  exact h

variable {P : MvPolynomial (Fin 2) k} {a b : ℕ}

/-- First supporting line to the right. Both weights are positive,
and the normal has been divided by its gcd. -/
theorem Peak.first_right (s : Peak P a b) (bad : ∃ e ∈ P.support, a < e 0) :
    ∃ r t : ℕ, 0 < t ∧ t < r ∧ Nat.Coprime r t ∧
      (∀ e ∈ P.support, r*e 0+t*e 1 ≤ r*a+t*b) ∧
      (∃ e ∈ P.support, r*e 0+t*e 1 = r*a+t*b ∧ e 1 < b) := by
  classical
  let S := P.support.filter (fun e => a < e 0)
  have hn : S.Nonempty := by
    obtain ⟨e,he,h⟩ := bad
    exact ⟨e, Finset.mem_filter.mpr ⟨he,h⟩⟩
  have small (e) (he : e ∈ S) : a < e 0 ∧ e 0 + e 1 < a+b := by
    obtain ⟨hm,lt⟩ := Finset.mem_filter.mp he
    have le := support_total hm
    have eq := s.degree
    have := s.sole e hm
    omega
  obtain ⟨e,he,least⟩ := Finset.exists_min_image S
    (fun z => ((b-z 1 : ℕ) : ℚ) / ((z 0-a : ℕ) : ℚ)) hn
  obtain ⟨ex,et⟩ := small e he
  let m := b-e 1
  let n := e 0-a
  have mn : n < m := by dsimp [m,n]; omega
  have np : 0 < n := by dsimp [n]; omega
  let g := Nat.gcd m n
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ np
  let r := m/g
  let t := n/g
  have rm : g*r=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have tn : g*t=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have tr : t < r := Nat.lt_of_mul_lt_mul_left (by rw [tn,rm]; exact mn : g*t < g*r)
  have tp : 0 < t := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at tn; omega)
  refine ⟨r,t,tp,tr,Nat.coprime_div_gcd_div_gcd gp,?_,?_⟩
  · intro u hu
    by_cases lt : a < u 0
    · have mem : u ∈ S := Finset.mem_filter.mpr ⟨hu,lt⟩
      have ud := small u mem
      have frac : (m:ℚ)/n ≤ ((b-u 1 : ℕ):ℚ)/((u 0-a : ℕ):ℚ) := least u mem
      have rel : m*(u 0-a) ≤ (b-u 1)*n := by
        have hpos : 0 < u 0-a := by omega
        exact_mod_cast (div_le_div_iff₀ (by exact_mod_cast np : (0:ℚ) < n)
          (by exact_mod_cast hpos : (0:ℚ) < ((u 0-a:ℕ):ℚ))).mp frac
      have div : r*(u 0-a) ≤ t*(b-u 1) := by
        apply Nat.le_of_mul_le_mul_left _ gp
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, rm, tn, Nat.mul_comm n]
        exact rel
      have hx := Nat.mul_le_mul_left r lt.le
      have hy := Nat.mul_le_mul_left t (show u 1 ≤ b by omega)
      rw [Nat.mul_sub, Nat.mul_sub] at div
      omega
    · have le := support_total hu
      have deg := s.degree
      have hx := Nat.mul_le_mul_right (u 0) tr.le
      have sum := Nat.mul_le_mul_left t (show u 0+u 1 ≤ a+b by omega)
      have sh := Nat.mul_le_mul_left (r-t) (show u 0 ≤ a by omega)
      have ha := Nat.mul_le_mul_right a tr.le
      rw [Nat.mul_add,Nat.mul_add] at sum
      rw [Nat.sub_mul,Nat.sub_mul] at sh
      omega
  · refine ⟨e,(Finset.mem_filter.mp he).1,?_,by omega⟩
    have eq : r*(e 0-a) = t*(b-e 1) := by
      change r*n = t*m
      rw [← tn, ← rm]
      ring
    have hx := Nat.mul_le_mul_left r ex.le
    have hy := Nat.mul_le_mul_left t (show e 1 ≤ b by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at eq
    omega

end DegreeWindow
