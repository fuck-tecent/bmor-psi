import Mathlib

namespace GbR20Quartic

open Polynomial

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma two_zero : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

lemma sq_eq : ((X : (ZMod 2)[X]) ^ 2 + X + 1) ^ 2 = X ^ 4 + X ^ 2 + 1 := by
  linear_combination (X ^ 3 + X ^ 2 + X) * two_zero

lemma quad_eq (q : (ZMod 2)[X]) (hq : q.Monic) (hd : q.natDegree = 2)
    (h0 : q.eval 0 ≠ 0) (h1 : q.eval 1 ≠ 0) : q = X ^ 2 + X + 1 := by
  have hs := hq.as_sum
  rw [hd] at hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    mul_one] at hs
  generalize q.coeff 0 = a at hs
  generalize q.coeff 1 = b at hs
  subst hs
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp at h0
  · simp at h0
  · simp at h1
    exact absurd (by decide) h1
  · simp
    ring


lemma root_of_dvd {q P : (ZMod 2)[X]} (h : q ∣ P) (x : ZMod 2) (hx : q.eval x = 0) :
    P.eval x = 0 := by
  have := eval_dvd (x := x) h
  rw [hx] at this
  exact zero_dvd_iff.mp this

lemma irr_of (P : (ZMod 2)[X]) (hP : P.Monic) (hd : P.natDegree = 4)
    (h0 : P.eval 0 ≠ 0) (h1 : P.eval 1 ≠ 0) (hne : P ≠ (X ^ 2 + X + 1) ^ 2) :
    Irreducible P := by
  have hroot : ∀ q : (ZMod 2)[X], q ∣ P → q.eval 0 ≠ 0 ∧ q.eval 1 ≠ 0 := fun q hq =>
    ⟨fun h => h0 (root_of_dvd hq 0 h), fun h => h1 (root_of_dvd hq 1 h)⟩
  have hP1 : P ≠ 1 := by
    intro h
    rw [h] at hd
    simp at hd
  rw [hP.irreducible_iff_lt_natDegree_lt hP1, hd]
  intro q hq hqd hdvd
  have hqd' : q.natDegree = 1 ∨ q.natDegree = 2 := by
    simp only [Finset.mem_Ioc] at hqd
    omega
  obtain ⟨hq0, hq1⟩ := hroot q hdvd
  rcases hqd' with h | h
  · have hs := hq.as_sum
    rw [h] at hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      mul_one] at hs
    generalize q.coeff 0 = a at hs
    subst hs
    rcases zmod2_cases a with rfl | rfl
    · simp at hq0
    · simp at hq1
      exact absurd (by decide) hq1
  · have hq2 := quad_eq q hq h hq0 hq1
    obtain ⟨r, hr⟩ := hdvd
    have hrm : r.Monic := Monic.of_mul_monic_left hq (hr ▸ hP)
    have hrd : r.natDegree = 2 := by
      have := congrArg natDegree hr
      rw [Monic.natDegree_mul hq hrm, hd, h] at this
      omega
    obtain ⟨hr0, hr1⟩ := hroot r (Dvd.intro_left q hr.symm)
    have := quad_eq r hrm hrd hr0 hr1
    apply hne
    rw [hr, hq2, this]
    ring


noncomputable def Pc (c : Fin 4 → ZMod 2) : (ZMod 2)[X] :=
  (∑ i : Fin 4, C (c i) * (X : (ZMod 2)[X]) ^ (i : ℕ)) + (X : (ZMod 2)[X]) ^ 4

lemma Pc_monic (c : Fin 4 → ZMod 2) : (Pc c).Monic := by
  unfold Pc
  rw [add_comm]
  exact monic_X_pow_add (degree_sum_fin_lt c)

lemma Pc_natDegree (c : Fin 4 → ZMod 2) : (Pc c).natDegree = 4 := by
  unfold Pc
  rw [natDegree_add_eq_right_of_degree_lt]
  · simp
  · rw [degree_X_pow]
    exact degree_sum_fin_lt c

lemma Pc_expand (c : Fin 4 → ZMod 2) :
    Pc c = C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + C (c 3) * X ^ 3 + X ^ 4 := by
  unfold Pc
  simp [Fin.sum_univ_four]

lemma Pc_eval0 (c : Fin 4 → ZMod 2) : (Pc c).eval 0 = c 0 := by
  rw [Pc_expand]; simp

lemma Pc_eval1 (c : Fin 4 → ZMod 2) : (Pc c).eval 1 = c 0 + c 1 + c 2 + c 3 + 1 := by
  rw [Pc_expand]; simp

lemma Pc_coeff (c : Fin 4 → ZMod 2) (i : Fin 4) : (Pc c).coeff i = c i := by
  rw [Pc_expand]
  fin_cases i <;> simp [coeff_X, coeff_C, coeff_X_pow]

lemma not_irr_of_root (P : (ZMod 2)[X]) (hd : P.natDegree = 4) (x : ZMod 2)
    (hx : P.eval x = 0) : ¬ Irreducible P := by
  intro hi
  have := degree_eq_one_of_irreducible_of_root hi hx
  rw [degree_eq_natDegree (hi.ne_zero), hd] at this
  exact absurd this (by decide)

lemma charact (c : Fin 4 → ZMod 2) :
    Irreducible (Pc c) ↔ (c 0 ≠ 0 ∧ c 0 + c 1 + c 2 + c 3 + 1 ≠ 0 ∧
      ¬ (c 0 = 1 ∧ c 1 = 0 ∧ c 2 = 1 ∧ c 3 = 0)) := by
  constructor
  · intro hi
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact not_irr_of_root _ (Pc_natDegree c) 0 (by rw [Pc_eval0]; exact h) hi
    · exact not_irr_of_root _ (Pc_natDegree c) 1 (by rw [Pc_eval1]; exact h) hi
    · obtain ⟨h0, h1, h2, h3⟩ := h
      have : Pc c = (X ^ 2 + X + 1) ^ 2 := by
        rw [sq_eq, Pc_expand, h0, h1, h2, h3]
        simp
        ring
      rw [this] at hi
      exact not_irreducible_pow (by decide) hi
  · rintro ⟨h0, h1, h2⟩
    apply irr_of _ (Pc_monic c) (Pc_natDegree c)
    · rw [Pc_eval0]; exact h0
    · rw [Pc_eval1]; exact h1
    · intro h
      rw [sq_eq] at h
      apply h2
      have e0 := Pc_coeff c 0
      have e1 := Pc_coeff c 1
      have e2 := Pc_coeff c 2
      have e3 := Pc_coeff c 3
      rw [h] at e0 e1 e2 e3
      simp [coeff_one, coeff_X_pow] at e0 e1 e2 e3
      exact ⟨e0.symm, e1.symm, e2.symm, e3.symm⟩

lemma count : (Finset.univ.filter (fun c : Fin 4 → ZMod 2 => c 0 ≠ 0 ∧
    c 0 + c 1 + c 2 + c 3 + 1 ≠ 0 ∧ ¬ (c 0 = 1 ∧ c 1 = 0 ∧ c 2 = 1 ∧ c 3 = 0))).card = 3 := by
  decide

end GbR20Quartic

theorem Conjectures.Goldbach.R20Fq2MonicIrreducibleDegree4Count : (by
    classical
    exact (Finset.univ.filter (fun c : Fin 4 → ZMod 2 =>
      let P := (∑ i : Fin 4, Polynomial.C (c i) *
        (Polynomial.X : Polynomial (ZMod 2)) ^ (i : ℕ)) +
      (Polynomial.X : Polynomial (ZMod 2)) ^ 4
      Irreducible P)).card = 3) := by
  classical
  have key : ∀ c : Fin 4 → ZMod 2,
      Irreducible ((∑ i : Fin 4, Polynomial.C (c i) *
        (Polynomial.X : Polynomial (ZMod 2)) ^ (i : ℕ)) +
        (Polynomial.X : Polynomial (ZMod 2)) ^ 4) ↔
      (c 0 ≠ 0 ∧ c 0 + c 1 + c 2 + c 3 + 1 ≠ 0 ∧
        ¬ (c 0 = 1 ∧ c 1 = 0 ∧ c 2 = 1 ∧ c 3 = 0)) := fun c => GbR20Quartic.charact c
  rw [Finset.filter_congr (fun c _ => key c)]
  convert GbR20Quartic.count
