import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Primitive
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Data.Finsupp.MonomialOrder

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/TopForm.lean
-/

open MvPolynomial
open scoped MonomialOrder

namespace RationalFibre

variable {K : Type*} [Field K]

 
noncomputable def topForm (P : Poly2 K) : Poly2 K := homogeneousComponent P.totalDegree P

lemma topForm_isHomogeneous (P : Poly2 K) : (topForm P).IsHomogeneous P.totalDegree :=
  homogeneousComponent_isHomogeneous _ _

lemma topForm_ne_zero {P : Poly2 K} (hP : P ≠ 0) : topForm P ≠ 0 := by
  have hs : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  obtain ⟨μ, hμ, hsup⟩ := Finset.exists_mem_eq_sup P.support hs (fun s => s.sum fun _ e => e)
  have hd : μ.degree = P.totalDegree := hsup.symm
  intro h0
  have h1 := congrArg (fun q : Poly2 K => q.coeff μ) h0
  simp only [topForm, coeff_homogeneousComponent] at h1
  split_ifs at h1
  exact (mem_support_iff.mp hμ) (h1.trans (by simp))

 

lemma homogeneousComponent_pderiv (i : Fin 2) (d : ℕ) (P : Poly2 K) :
    homogeneousComponent d (pderiv i P) = pderiv i (homogeneousComponent (d + 1) P) := by
  ext μ
  rw [coeff_homogeneousComponent, coeff_pderiv, coeff_pderiv, coeff_homogeneousComponent]
  have hdeg : (μ + Finsupp.single i 1).degree = μ.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  rw [hdeg]
  by_cases h : μ.degree = d
  · simp [h]
  · have h' : ¬ μ.degree + 1 = d + 1 := by omega
    simp [h]

lemma coeff_eq_zero_of_totalDegree_lt_degree {P : Poly2 K} {μ : Fin 2 →₀ ℕ}
    (h : P.totalDegree < μ.degree) : P.coeff μ = 0 :=
  coeff_eq_zero_of_totalDegree_lt (by rwa [Finsupp.degree_apply] at h)

 
lemma homogeneousComponent_mul_of_le {A B : Poly2 K} {a b : ℕ}
    (hA : A.totalDegree ≤ a) (hB : B.totalDegree ≤ b) :
    homogeneousComponent (a + b) (A * B) = homogeneousComponent a A * homogeneousComponent b B := by
  classical
  ext μ
  rw [coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with h
  · apply Finset.sum_congr rfl
    rintro ⟨x, y⟩ hxy
    rw [Finset.mem_antidiagonal] at hxy
    simp only at hxy ⊢
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    have hdeg : x.degree + y.degree = a + b := by rw [← map_add, hxy, h]
    by_cases hx : x.degree = a
    · have hy : y.degree = b := by omega
      simp [hx, hy]
    · rcases Nat.lt_or_gt_of_ne hx with hlt | hgt
      · have h0 : B.coeff y = 0 := coeff_eq_zero_of_totalDegree_lt_degree (by omega)
        simp [hx, h0]
      · have h0 : A.coeff x = 0 := coeff_eq_zero_of_totalDegree_lt_degree (by omega)
        simp [hx, h0]
  · symm
    apply Finset.sum_eq_zero
    rintro ⟨x, y⟩ hxy
    rw [Finset.mem_antidiagonal] at hxy
    simp only at hxy ⊢
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases hx : x.degree = a
    · have hy : ¬ y.degree = b := by
        intro hy; apply h; rw [← hxy, map_add, hx, hy]
      simp [hy]
    · simp [hx]

lemma homogeneousComponent_pow {P : Poly2 K} {a : ℕ} (hP : P.totalDegree ≤ a) (k : ℕ) :
    homogeneousComponent (k * a) (P ^ k) = homogeneousComponent a P ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← ih, Nat.succ_mul]
    exact homogeneousComponent_mul_of_le
      ((totalDegree_pow P j).trans (Nat.mul_le_mul_left j hP)) hP

lemma totalDegree_pderiv_le (i : Fin 2) {P : Poly2 K} {a : ℕ} (h : P.totalDegree ≤ a + 1) :
    (pderiv i P).totalDegree ≤ a := by
  by_cases h0 : P.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0, pderiv_C, totalDegree_zero]; exact Nat.zero_le _
  · have := totalDegree_pderiv_lt i (Nat.pos_of_ne_zero h0); omega

lemma totalDegree_lt_of_homogeneousComponent_eq_zero {P : Poly2 K} {n : ℕ} (hn : 0 < n)
    (hle : P.totalDegree ≤ n) (h0 : homogeneousComponent n P = 0) : P.totalDegree < n := by
  rw [totalDegree, Finset.sup_lt_iff hn]
  intro μ hμ
  have h1 : (μ.sum fun _ e => e) ≤ n := (le_totalDegree hμ).trans hle
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · exact h
  · exfalso
    have hd : μ.degree = n := h
    have h2 := congrArg (fun q : Poly2 K => q.coeff μ) h0
    simp only [coeff_homogeneousComponent] at h2
    split_ifs at h2
    exact (mem_support_iff.mp hμ) (h2.trans (by simp))

 
theorem homogeneousComponent_jac {F G : Poly2 K} {a b : ℕ}
    (hF : F.totalDegree ≤ a + 1) (hG : G.totalDegree ≤ b + 1) :
    homogeneousComponent (a + b) (jac F G) =
      jac (homogeneousComponent (a + 1) F) (homogeneousComponent (b + 1) G) := by
  unfold jac
  rw [map_sub,
    homogeneousComponent_mul_of_le (totalDegree_pderiv_le 0 hF) (totalDegree_pderiv_le 1 hG),
    homogeneousComponent_mul_of_le (totalDegree_pderiv_le 1 hF) (totalDegree_pderiv_le 0 hG)]
  simp only [homogeneousComponent_pderiv]

 
theorem jac_topForm_eq_zero {F G : Poly2 K} (hK : IsKeller F G)
    (hbig : 2 < F.totalDegree + G.totalDegree) : jac (topForm F) (topForm G) = 0 := by
  obtain ⟨c, -, hc⟩ := (isKeller_iff F G).mp hK
  have hFpos := totalDegree_pos_left_of_isKeller hK
  have hGpos := totalDegree_pos_right_of_isKeller hK
  obtain ⟨a, ha⟩ : ∃ a, F.totalDegree = a + 1 := ⟨F.totalDegree - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, G.totalDegree = b + 1 := ⟨G.totalDegree - 1, by omega⟩
  have h := homogeneousComponent_jac (F := F) (G := G) (a := a) (b := b) ha.le hb.le
  have hz : homogeneousComponent (a + b) (C c : Poly2 K) = 0 :=
    homogeneousComponent_eq_zero _ _ (by rw [totalDegree_C]; omega)
  rw [hc, hz] at h
  unfold topForm
  rw [ha, hb]
  exact h.symm

 

lemma euler_two {P : Poly2 K} {n : ℕ} (h : P.IsHomogeneous n) :
    X 0 * pderiv 0 P + X 1 * pderiv 1 P = (n : Poly2 K) * P := by
  have := h.sum_X_mul_pderiv
  rw [Fin.sum_univ_two, nsmul_eq_mul] at this
  exact this


 
lemma euler_cross {P Q : Poly2 K} {m n : ℕ} (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous n)
    (hJ : jac P Q = 0) (i : Fin 2) :
    (n : Poly2 K) * Q * pderiv i P = (m : Poly2 K) * P * pderiv i Q := by
  have eP := euler_two hP
  have eQ := euler_two hQ
  unfold jac at hJ
  fin_cases i
  · show (n : Poly2 K) * Q * pderiv 0 P = (m : Poly2 K) * P * pderiv 0 Q
    linear_combination (pderiv 0 Q) * eP - (pderiv 0 P) * eQ + (X 1) * hJ
  · show (n : Poly2 K) * Q * pderiv 1 P = (m : Poly2 K) * P * pderiv 1 Q
    linear_combination (pderiv 1 Q) * eP - (pderiv 1 P) * eQ - (X 0) * hJ

 

lemma coeff_X_mul_pderiv (i : Fin 2) (P : Poly2 K) (μ : Fin 2 →₀ ℕ) :
    (X i * pderiv i P).coeff μ = (μ i : K) * P.coeff μ := by
  classical
  rw [MvPolynomial.coeff_X_mul', coeff_pderiv]
  split_ifs with h
  · have hi : μ i ≠ 0 := Finsupp.mem_support_iff.mp h
    have e : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have e2 : (μ - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = μ i := by simp; omega
    rw [e, mul_comm]
    congr 1
    rw [← e2]
    exact (Nat.cast_add_one _).symm
  · have h0 : μ i = 0 := by simpa using h
    simp [h0]

lemma degree_X_mul_pderiv_le (m : MonomialOrder (Fin 2)) (i : Fin 2) (P : Poly2 K) :
    m.degree (X i * pderiv i P) ≼[m] m.degree P := by
  rw [m.degree_le_iff]
  intro c hc
  apply m.le_degree
  rw [mem_support_iff, coeff_X_mul_pderiv] at hc
  exact mem_support_iff.mpr (right_ne_zero_of_mul hc)

lemma degree_eq_of_wronskian [CharZero K] (m : MonomialOrder (Fin 2)) {A B : Poly2 K}
    (hA : A ≠ 0) (hB : B ≠ 0) (h : ∀ i, A * pderiv i B = B * pderiv i A) :
    m.degree B = m.degree A := by
  ext i
  have h1 : A * (X i * pderiv i B) = B * (X i * pderiv i A) := by
    linear_combination (X i) * h i
  have hc := congrArg (fun p : Poly2 K => p.coeff (m.degree A + m.degree B)) h1
  rw [m.coeff_mul_of_add_of_degree_le le_rfl (degree_X_mul_pderiv_le m i B),
    (add_comm) (m.degree A), m.coeff_mul_of_add_of_degree_le le_rfl (degree_X_mul_pderiv_le m i A),
    coeff_X_mul_pderiv, coeff_X_mul_pderiv] at hc
  have ha : A.coeff (m.degree A) ≠ 0 := m.coeff_degree_ne_zero_iff.mpr hA
  have hb : B.coeff (m.degree B) ≠ 0 := m.coeff_degree_ne_zero_iff.mpr hB
  have hK : ((m.degree B i : ℕ) : K) = ((m.degree A i : ℕ) : K) := by
    have h2 : (A.coeff (m.degree A) * B.coeff (m.degree B)) *
        (((m.degree B i : ℕ) : K) - ((m.degree A i : ℕ) : K)) = 0 := by
      linear_combination hc
    rcases mul_eq_zero.mp h2 with h0 | h0
    · exact absurd h0 (mul_ne_zero ha hb)
    · exact sub_eq_zero.mp h0
  exact_mod_cast hK


 
theorem eq_C_mul_of_wronskian [CharZero K] {A B : Poly2 K} (hA : A ≠ 0)
    (h : ∀ i, A * pderiv i B = B * pderiv i A) : ∃ c : K, B = C c * A := by
  classical
  let m : MonomialOrder (Fin 2) := MonomialOrder.lex
  have ha : A.coeff (m.degree A) ≠ 0 := m.coeff_degree_ne_zero_iff.mpr hA
  refine ⟨B.coeff (m.degree A) / A.coeff (m.degree A), ?_⟩
  by_contra hne
  have hB'0 : B - C (B.coeff (m.degree A) / A.coeff (m.degree A)) * A ≠ 0 :=
    fun h0 => hne (sub_eq_zero.mp h0)
  have hrel : ∀ i, A * pderiv i (B - C (B.coeff (m.degree A) / A.coeff (m.degree A)) * A)
      = (B - C (B.coeff (m.degree A) / A.coeff (m.degree A)) * A) * pderiv i A := by
    intro i
    simp only [map_sub, pderiv_C_mul]
    linear_combination h i
  have hdeg := degree_eq_of_wronskian m hA hB'0 hrel
  have hlead := m.coeff_degree_ne_zero_iff.mpr hB'0
  apply hlead
  rw [hdeg, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, div_mul_cancel₀ _ ha, sub_self]

 



 
theorem topForm_eq_C_mul_pow [CharZero K] {F G : Poly2 K} (hK : IsKeller F G) {k : ℕ}
    (hdeg : G.totalDegree = k * F.totalDegree) (hbig : 2 < F.totalDegree + G.totalDegree) :
    ∃ c : K, topForm G = C c * topForm F ^ k := by
  have hFpos := totalDegree_pos_left_of_isKeller hK
  have hGpos := totalDegree_pos_right_of_isKeller hK
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; rw [zero_mul] at hdeg; omega
    · exact h
  have hF0 : F ≠ 0 := by rintro rfl; simp at hFpos
  have hJ := jac_topForm_eq_zero hK hbig
  apply eq_C_mul_of_wronskian (pow_ne_zero k (topForm_ne_zero hF0))
  intro i
  have hE := euler_cross (topForm_isHomogeneous F) (topForm_isHomogeneous G) hJ i
  rw [hdeg] at hE
  have hm : ((F.totalDegree : ℕ) : Poly2 K) ≠ 0 := by
    intro h
    rw [← map_natCast (C : K →+* Poly2 K), C_eq_zero] at h
    exact hFpos.ne' (by exact_mod_cast h)
  have hE' : (k : Poly2 K) * topForm G * pderiv i (topForm F)
      = topForm F * pderiv i (topForm G) := by
    apply mul_left_cancel₀ hm
    push_cast at hE ⊢
    linear_combination hE
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pderiv_pow]
  simp only [Nat.add_sub_cancel]
  linear_combination (-(topForm F ^ j)) * hE'



 
theorem exists_shear_lowering_degree [CharZero K] {F G : Poly2 K} (hK : IsKeller F G) {k : ℕ}
    (hdeg : G.totalDegree = k * F.totalDegree) (hbig : 2 < F.totalDegree + G.totalDegree) :
    ∃ c : K, (G - C c * F ^ k).totalDegree < G.totalDegree := by
  obtain ⟨c, hc⟩ := topForm_eq_C_mul_pow hK hdeg hbig
  refine ⟨c, ?_⟩
  have hGpos := totalDegree_pos_right_of_isKeller hK
  have hle : (C c * F ^ k).totalDegree ≤ G.totalDegree := by
    calc (C c * F ^ k).totalDegree ≤ (C c).totalDegree + (F ^ k).totalDegree :=
          totalDegree_mul _ _
      _ ≤ 0 + k * F.totalDegree := by
          rw [totalDegree_C]; exact Nat.add_le_add_left (totalDegree_pow F k) 0
      _ = G.totalDegree := by rw [hdeg, zero_add]
  apply totalDegree_lt_of_homogeneousComponent_eq_zero hGpos
  · exact (totalDegree_sub _ _).trans (max_le le_rfl hle)
  · rw [map_sub, homogeneousComponent_C_mul]
    have h1 : homogeneousComponent G.totalDegree (F ^ k) = topForm F ^ k := by
      rw [hdeg]; exact homogeneousComponent_pow le_rfl k
    rw [h1, ← hc]
    exact sub_self _

end RationalFibre
