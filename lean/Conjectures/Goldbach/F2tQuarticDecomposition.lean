import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

namespace Conjectures.Goldbach

lemma coeff_range4 (a : ℕ → ZMod 2) (c N m : ℕ) :
    (∑ j ∈ Finset.range N, Polynomial.C (a (4 * j + c)) * Polynomial.X ^ (4 * j + c)).coeff m
      = if c ≤ m ∧ (m - c) % 4 = 0 ∧ (m - c) / 4 < N then a m else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : c ≤ m ∧ (m - c) % 4 = 0 ∧ (m - c) / 4 < N
  · rw [if_pos h]
    obtain ⟨hc, hmod, hlt⟩ := h
    refine (Finset.sum_eq_single ((m - c) / 4) ?_ ?_).trans ?_
    · intro j _ hj
      have hne : m ≠ 4 * j + c := by omega
      rw [if_neg hne]
    · intro habs
      exact absurd (Finset.mem_range.mpr hlt) habs
    · have heq : 4 * ((m - c) / 4) + c = m := by omega
      rw [if_pos heq.symm, heq]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlt : j < N := Finset.mem_range.mp hj
    have hne : m ≠ 4 * j + c := by omega
    rw [if_neg hne]

lemma coeff_range2 (a : ℕ → ZMod 2) (c N m : ℕ) :
    (∑ j ∈ Finset.range N, Polynomial.C (a (2 * j + c)) * Polynomial.X ^ (2 * j + c)).coeff m
      = if c ≤ m ∧ (m - c) % 2 = 0 ∧ (m - c) / 2 < N then a m else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : c ≤ m ∧ (m - c) % 2 = 0 ∧ (m - c) / 2 < N
  · rw [if_pos h]
    obtain ⟨hc, hmod, hlt⟩ := h
    refine (Finset.sum_eq_single ((m - c) / 2) ?_ ?_).trans ?_
    · intro j _ hj
      have hne : m ≠ 2 * j + c := by omega
      rw [if_neg hne]
    · intro habs
      exact absurd (Finset.mem_range.mpr hlt) habs
    · have heq : 2 * ((m - c) / 2) + c = m := by omega
      rw [if_pos heq.symm, heq]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlt : j < N := Finset.mem_range.mp hj
    have hne : m ≠ 2 * j + c := by omega
    rw [if_neg hne]

lemma coeff_range1 (a : ℕ → ZMod 2) (c N m : ℕ) :
    (∑ j ∈ Finset.range N, Polynomial.C (a (j + c)) * Polynomial.X ^ (j + c)).coeff m
      = if c ≤ m ∧ m - c < N then a m else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : c ≤ m ∧ m - c < N
  · rw [if_pos h]
    obtain ⟨hc, hlt⟩ := h
    refine (Finset.sum_eq_single (m - c) ?_ ?_).trans ?_
    · intro j _ hj
      have hne : m ≠ j + c := by omega
      rw [if_neg hne]
    · intro habs
      exact absurd (Finset.mem_range.mpr hlt) habs
    · have heq : (m - c) + c = m := by omega
      rw [if_pos heq.symm, heq]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlt : j < N := Finset.mem_range.mp hj
    have hne : m ≠ j + c := by omega
    rw [if_neg hne]

lemma zmod2_pow4 : ∀ x : ZMod 2, x ^ 4 = x := by decide
lemma zmod2_pow2 : ∀ x : ZMod 2, x ^ 2 = x := by decide

lemma sum_sq (s : Finset ℕ) (f : ℕ → Polynomial (ZMod 2)) :
    (∑ j ∈ s, f j) ^ 2 = ∑ j ∈ s, f j ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, CharTwo.add_sq, ih]

lemma quartic_pow_shift (a : ℕ → ZMod 2) (c N : ℕ) :
    (∑ j ∈ Finset.range N, Polynomial.C (a (4 * j + c)) * Polynomial.X ^ j) ^ 4
      = ∑ j ∈ Finset.range N, Polynomial.C (a (4 * j + c)) * Polynomial.X ^ (4 * j) := by
  have h4 : ∀ p : Polynomial (ZMod 2), p ^ 4 = (p ^ 2) ^ 2 := fun p => by ring
  rw [h4, sum_sq, sum_sq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← Polynomial.C_pow, zmod2_pow4]
  have he : j * (2 * 2) = 4 * j := by omega
  rw [he]

lemma quad_pow_shift (a : ℕ → ZMod 2) (c N : ℕ) :
    (∑ j ∈ Finset.range N, Polynomial.C (a (2 * j + c)) * Polynomial.X ^ j) ^ 2
      = ∑ j ∈ Finset.range N, Polynomial.C (a (2 * j + c)) * Polynomial.X ^ (2 * j) := by
  rw [sum_sq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, zmod2_pow2]
  have he : j * 2 = 2 * j := by omega
  rw [he]

lemma ite_sum_three {α : Type} [AddCommMonoid α] (x : α) (P Q R : Prop)
    [Decidable P] [Decidable Q] [Decidable R]
    (hPQ : ¬(P ∧ Q)) (hPR : ¬(P ∧ R)) (hQR : ¬(Q ∧ R)) :
    (if P then x else 0) + (if Q then x else 0) + (if R then x else 0)
      = if P ∨ Q ∨ R then x else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R
  · exact absurd ⟨hP, hQ⟩ hPQ
  · exact absurd ⟨hP, hQ⟩ hPQ
  · exact absurd ⟨hP, hR⟩ hPR
  · simp [hP, hQ, hR]
  · exact absurd ⟨hQ, hR⟩ hQR
  · simp [hP, hQ, hR]
  · simp [hP, hQ, hR]
  · simp [hP, hQ, hR]

lemma C_nat_eq_zero (n : ℕ) (h : 2 ∣ n) : Polynomial.C (n : ZMod 2) = 0 := by
  have hn : (n : ZMod 2) = 0 := (CharP.cast_eq_zero_iff (ZMod 2) 2 n).mpr h
  rw [hn, map_zero]

lemma add_eq_zero_iff_eq {a b : Polynomial (ZMod 2)} (h : a + b = 0) : a = b := by
  ext n
  have hn := congrArg (fun p => p.coeff n) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hn
  have hz : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
  exact (hz _ _).mp hn

lemma sq_inj_char2 {a b : Polynomial (ZMod 2)} (h : a ^ 2 = b ^ 2) : a = b := by
  have h2 : (a + b) * (a + b) = 0 := by
    have h3 : (a + b) ^ 2 = 0 := by rw [CharTwo.add_sq, h, CharTwo.add_self_eq_zero]
    rwa [sq] at h3
  exact add_eq_zero_iff_eq (eq_zero_of_mul_self_eq_zero h2)

lemma derivative_quartic (u : Polynomial (ZMod 2)) :
    Polynomial.derivative (u ^ 4) = 0 := by
  rw [Polynomial.derivative_pow, C_nat_eq_zero 4 (by decide), zero_mul, zero_mul]

lemma derivative_sq (u : Polynomial (ZMod 2)) :
    Polynomial.derivative (u ^ 2) = 0 := by
  rw [Polynomial.derivative_pow, C_nat_eq_zero 2 (by decide), zero_mul, zero_mul]

lemma derivative_X_mul_sq (w : Polynomial (ZMod 2)) :
    Polynomial.derivative (Polynomial.X * w ^ 2) = w ^ 2 := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, derivative_sq, mul_zero, add_zero]

lemma derivative_X2_mul_quartic (w : Polynomial (ZMod 2)) :
    Polynomial.derivative (Polynomial.X ^ 2 * w ^ 4) = 0 := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, C_nat_eq_zero 2 (by decide),
      derivative_quartic]
  simp

lemma derivative_decomp (s v u : Polynomial (ZMod 2)) :
    Polynomial.derivative (s ^ 4 + Polynomial.X * v ^ 2 + Polynomial.X ^ 2 * u ^ 4) = v ^ 2 := by
  rw [Polynomial.derivative_add, Polynomial.derivative_add, derivative_quartic,
      derivative_X_mul_sq, derivative_X2_mul_quartic]
  simp only [zero_add, add_zero]

lemma derivative_sqX (s u : Polynomial (ZMod 2)) :
    Polynomial.derivative (s ^ 2 + Polynomial.X * u ^ 2) = u ^ 2 := by
  rw [Polynomial.derivative_add, derivative_sq, derivative_X_mul_sq, zero_add]

lemma sq_split (s u : Polynomial (ZMod 2)) :
    (s ^ 2 + Polynomial.X * u ^ 2) ^ 2 = s ^ 4 + Polynomial.X ^ 2 * u ^ 4 := by
  rw [CharTwo.add_sq, mul_pow, ← pow_mul, ← pow_mul]

lemma cancel_dup (A w : Polynomial (ZMod 2)) :
    A + Polynomial.X * w ^ 2 + Polynomial.X * w ^ 2 = A := by
  have h : Polynomial.X * w ^ 2 + Polynomial.X * w ^ 2 = 0 := CharTwo.add_self_eq_zero _
  calc A + Polynomial.X * w ^ 2 + Polynomial.X * w ^ 2
      = A + (Polynomial.X * w ^ 2 + Polynomial.X * w ^ 2) := by ring
    _ = A := by rw [h, add_zero]

theorem F2tQuarticDecomposition :
    ∀ (d : ℕ) (a : ℕ → ZMod 2), a d = 1 →
      let F : Polynomial (ZMod 2) := ∑ i ∈ Finset.range (d + 1), Polynomial.C (a i) * Polynomial.X ^ i
      let s : Polynomial (ZMod 2) := ∑ j ∈ Finset.range (d / 4 + 1), Polynomial.C (a (4 * j)) * Polynomial.X ^ j
      let u : Polynomial (ZMod 2) := ∑ j ∈ Finset.range ((d + 2) / 4), Polynomial.C (a (4 * j + 2)) * Polynomial.X ^ j
      let v : Polynomial (ZMod 2) := ∑ j ∈ Finset.range ((d + 1) / 2), Polynomial.C (a (2 * j + 1)) * Polynomial.X ^ j
      F.Monic ∧ F.natDegree = d ∧
      F = s ^ 4 + Polynomial.X * v ^ 2 + Polynomial.X ^ 2 * u ^ 4 ∧
      F.derivative = v ^ 2 ∧
      s.natDegree ≤ d / 4 ∧ u.natDegree ≤ (d - 2) / 4 ∧ v.natDegree ≤ (d - 1) / 2 ∧
      (∀ (s' v' u' : Polynomial (ZMod 2)),
        F = s' ^ 4 + Polynomial.X * v' ^ 2 + Polynomial.X ^ 2 * u' ^ 4 → s' = s ∧ v' = v ∧ u' = u) := by
  intro d a had F s u v
  have hcoeff : ∀ m : ℕ, F.coeff m = if m < d + 1 then a m else 0 := by
    intro m
    have h1 : F.coeff m =
        (∑ j ∈ Finset.range (d + 1), Polynomial.C (a (j + 0)) * Polynomial.X ^ (j + 0)).coeff m := rfl
    rw [h1, coeff_range1]
    simp
  have hdeg_le : F.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hil : i ≤ d := by have := Finset.mem_range.mp hi; omega
    exact (Polynomial.natDegree_C_mul_X_pow_le (a i) i).trans hil
  have hcoeff_d : F.coeff d = 1 := by rw [hcoeff, if_pos (by omega), had]
  have hdeg : F.natDegree = d :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; decide))
  have hmonic : F.Monic := by
    show F.leadingCoeff = 1
    rw [Polynomial.leadingCoeff, hdeg, hcoeff_d]
  have hdecomp : F = s ^ 4 + Polynomial.X * v ^ 2 + Polynomial.X ^ 2 * u ^ 4 := by
    ext m
    rw [hcoeff, Polynomial.coeff_add, Polynomial.coeff_add]
    have hs4 : (s ^ 4).coeff m = if 0 ≤ m ∧ m % 4 = 0 ∧ m / 4 < d / 4 + 1 then a m else 0 := by
      have e : s ^ 4 = ∑ j ∈ Finset.range (d / 4 + 1),
          Polynomial.C (a (4 * j + 0)) * Polynomial.X ^ (4 * j + 0) :=
        quartic_pow_shift a 0 (d / 4 + 1)
      rw [e, coeff_range4]
      simp
    have hv2 : (Polynomial.X * v ^ 2).coeff m =
        if 1 ≤ m ∧ (m - 1) % 2 = 0 ∧ (m - 1) / 2 < (d + 1) / 2 then a m else 0 := by
      have e : Polynomial.X * v ^ 2 = ∑ j ∈ Finset.range ((d + 1) / 2),
          Polynomial.C (a (2 * j + 1)) * Polynomial.X ^ (2 * j + 1) := by
        rw [quad_pow_shift a 1 ((d + 1) / 2), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add, pow_one]; ring
      rw [e, coeff_range2]
    have hu4 : (Polynomial.X ^ 2 * u ^ 4).coeff m =
        if 2 ≤ m ∧ (m - 2) % 4 = 0 ∧ (m - 2) / 4 < (d + 2) / 4 then a m else 0 := by
      have e : Polynomial.X ^ 2 * u ^ 4 = ∑ j ∈ Finset.range ((d + 2) / 4),
          Polynomial.C (a (4 * j + 2)) * Polynomial.X ^ (4 * j + 2) := by
        rw [quartic_pow_shift a 2 ((d + 2) / 4), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]; ring
      rw [e, coeff_range4]
    rw [hs4, hv2, hu4]
    have hPQ : ¬((0 ≤ m ∧ m % 4 = 0 ∧ m / 4 < d / 4 + 1) ∧
        (1 ≤ m ∧ (m - 1) % 2 = 0 ∧ (m - 1) / 2 < (d + 1) / 2)) := by omega
    have hPR : ¬((0 ≤ m ∧ m % 4 = 0 ∧ m / 4 < d / 4 + 1) ∧
        (2 ≤ m ∧ (m - 2) % 4 = 0 ∧ (m - 2) / 4 < (d + 2) / 4)) := by omega
    have hQR : ¬((1 ≤ m ∧ (m - 1) % 2 = 0 ∧ (m - 1) / 2 < (d + 1) / 2) ∧
        (2 ≤ m ∧ (m - 2) % 4 = 0 ∧ (m - 2) / 4 < (d + 2) / 4)) := by omega
    have hiff : m < d + 1 ↔ (0 ≤ m ∧ m % 4 = 0 ∧ m / 4 < d / 4 + 1) ∨
        (1 ≤ m ∧ (m - 1) % 2 = 0 ∧ (m - 1) / 2 < (d + 1) / 2) ∨
        (2 ≤ m ∧ (m - 2) % 4 = 0 ∧ (m - 2) / 4 < (d + 2) / 4) := by omega
    rw [ite_sum_three (a m) _ _ _ hPQ hPR hQR]
    by_cases hS : m < d + 1
    · rw [if_pos hS, if_pos (hiff.mp hS)]
    · rw [if_neg hS, if_neg (mt hiff.mpr hS)]
  have hderiv : F.derivative = v ^ 2 := by rw [hdecomp, derivative_decomp]
  have hsdeg : s.natDegree ≤ d / 4 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have : j ≤ d / 4 := by have := Finset.mem_range.mp hj; omega
    exact (Polynomial.natDegree_C_mul_X_pow_le (a (4 * j)) j).trans this
  have hudeg : u.natDegree ≤ (d - 2) / 4 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have : j ≤ (d - 2) / 4 := by have := Finset.mem_range.mp hj; omega
    exact (Polynomial.natDegree_C_mul_X_pow_le (a (4 * j + 2)) j).trans this
  have hvdeg : v.natDegree ≤ (d - 1) / 2 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have : j ≤ (d - 1) / 2 := by have := Finset.mem_range.mp hj; omega
    exact (Polynomial.natDegree_C_mul_X_pow_le (a (2 * j + 1)) j).trans this
  refine ⟨hmonic, hdeg, hdecomp, hderiv, hsdeg, hudeg, hvdeg, ?_⟩
  intro s' v' u' h'
  have hv2eq : v ^ 2 = v' ^ 2 := by
    have d1 : F.derivative = v ^ 2 := hderiv
    have d2 : F.derivative = v' ^ 2 := by rw [h', derivative_decomp]
    exact d1.symm.trans d2
  have hveq : v = v' := sq_inj_char2 hv2eq
  have hcore : s ^ 4 + Polynomial.X ^ 2 * u ^ 4 = s' ^ 4 + Polynomial.X ^ 2 * u' ^ 4 := by
    have hA : F + Polynomial.X * v ^ 2 = s ^ 4 + Polynomial.X ^ 2 * u ^ 4 := by
      rw [hdecomp]
      calc s ^ 4 + Polynomial.X * v ^ 2 + Polynomial.X ^ 2 * u ^ 4 + Polynomial.X * v ^ 2
          = (s ^ 4 + Polynomial.X ^ 2 * u ^ 4) + Polynomial.X * v ^ 2 + Polynomial.X * v ^ 2 := by ring
        _ = s ^ 4 + Polynomial.X ^ 2 * u ^ 4 := cancel_dup _ v
    have hB : F + Polynomial.X * v' ^ 2 = s' ^ 4 + Polynomial.X ^ 2 * u' ^ 4 := by
      rw [h']
      calc s' ^ 4 + Polynomial.X * v' ^ 2 + Polynomial.X ^ 2 * u' ^ 4 + Polynomial.X * v' ^ 2
          = (s' ^ 4 + Polynomial.X ^ 2 * u' ^ 4) + Polynomial.X * v' ^ 2 + Polynomial.X * v' ^ 2 := by ring
        _ = s' ^ 4 + Polynomial.X ^ 2 * u' ^ 4 := cancel_dup _ v'
    rw [← hveq] at hB
    exact hA.symm.trans hB
  have hG : (s ^ 2 + Polynomial.X * u ^ 2) ^ 2 = (s' ^ 2 + Polynomial.X * u' ^ 2) ^ 2 := by
    rw [sq_split, sq_split, hcore]
  have hGeq : s ^ 2 + Polynomial.X * u ^ 2 = s' ^ 2 + Polynomial.X * u' ^ 2 := sq_inj_char2 hG
  have hu2 : u ^ 2 = u' ^ 2 := by
    have dd := congrArg Polynomial.derivative hGeq
    rw [derivative_sqX, derivative_sqX] at dd
    exact dd
  have hueq : u = u' := sq_inj_char2 hu2
  have hs2 : s ^ 2 = s' ^ 2 := by
    calc s ^ 2 = (s ^ 2 + Polynomial.X * u ^ 2) + Polynomial.X * u ^ 2 := (cancel_dup (s ^ 2) u).symm
      _ = (s' ^ 2 + Polynomial.X * u' ^ 2) + Polynomial.X * u ^ 2 := by rw [hGeq]
      _ = (s' ^ 2 + Polynomial.X * u ^ 2) + Polynomial.X * u ^ 2 := by rw [hueq]
      _ = s' ^ 2 := cancel_dup (s' ^ 2) u
  exact ⟨(sq_inj_char2 hs2).symm, hveq.symm, hueq.symm⟩

end Conjectures.Goldbach
