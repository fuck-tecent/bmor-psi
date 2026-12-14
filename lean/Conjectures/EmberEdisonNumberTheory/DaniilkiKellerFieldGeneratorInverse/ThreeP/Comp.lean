import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/ThreeP/Comp.lean
-/

open Polynomial

namespace RationalFibre.ThreeP

variable {k : Type*} [Field k]

 
noncomputable def hom {R : Type*} [CommRing R] [Algebra k R] (A : k[X]) (n : ℕ) (a b : R) : R :=
  ∑ i ∈ Finset.range (n + 1), algebraMap k R (A.coeff i) * a ^ i * b ^ (n - i)

lemma hom_map {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (φ : R →ₐ[k] S) (A : k[X]) (n : ℕ) (a b : R) :
    φ (hom A n a b) = hom A n (φ a) (φ b) := by
  simp only [hom, map_sum, map_mul, map_pow, AlgHom.commutes]

lemma hom_smul {R : Type*} [CommRing R] [Algebra k R] (A : k[X]) (n : ℕ) (l a b : R) :
    hom A n (l * a) (l * b) = l ^ n * hom A n a b := by
  simp only [hom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, mul_pow,
    show l ^ n = l ^ i * l ^ (n - i) by rw [← pow_add, Nat.add_sub_cancel' hin]]
  ring

lemma hom_one {R : Type*} [CommRing R] [Algebra k R] (A : k[X]) {n : ℕ} (hn : A.natDegree ≤ n)
    (a : R) : hom A n a 1 = aeval a A := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hn), hom]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, Algebra.smul_def]

lemma hom_zero_deg {R : Type*} [CommRing R] [Algebra k R] (A : k[X]) (a b : R) :
    hom A 0 a b = algebraMap k R (A.coeff 0) := by
  simp [hom]

lemma hom_one_zero (A : k[X]) (n : ℕ) : hom A n (1 : k) 0 = A.coeff n := by
  rw [hom, Finset.sum_eq_single n]
  · simp
  · intro i hi hin
    have : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hin
    rw [zero_pow (Nat.sub_ne_zero_of_lt this), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma hom_eval (A : k[X]) (n : ℕ) (N D : k[X]) (z : k) :
    (hom A n N D).eval z = hom A n (N.eval z) (D.eval z) := by
  have := hom_map (Polynomial.aeval z : k[X] →ₐ[k] k) A n N D
  simpa only [coe_aeval_eq_eval] using this


 
lemma hom_coeff_top (A : k[X]) (n : ℕ) {N D : k[X]} {δ : ℕ} (hN : N.natDegree ≤ δ)
    (hD : D.natDegree ≤ δ) :
    (hom A n N D).natDegree ≤ n * δ ∧
      (hom A n N D).coeff (n * δ) = hom A n (N.coeff δ) (D.coeff δ) := by
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (algebraMap k k[X] (A.coeff i) * N ^ i * D ^ (n - i)).natDegree ≤ n * δ ∧
      (algebraMap k k[X] (A.coeff i) * N ^ i * D ^ (n - i)).coeff (n * δ) =
        algebraMap k k (A.coeff i) * N.coeff δ ^ i * D.coeff δ ^ (n - i) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hNi : (N ^ i).natDegree ≤ i * δ := natDegree_pow_le_of_le i hN
    have hDi : (D ^ (n - i)).natDegree ≤ (n - i) * δ := natDegree_pow_le_of_le _ hD
    have hsplit : n * δ = i * δ + (n - i) * δ := by rw [← add_mul, Nat.add_sub_cancel' hin]
    rw [Polynomial.algebraMap_eq, mul_assoc]
    constructor
    · calc _ ≤ (C (A.coeff i)).natDegree + (N ^ i * D ^ (n - i)).natDegree := natDegree_mul_le
        _ ≤ 0 + (i * δ + (n - i) * δ) :=
          (add_le_add) (by simp) (natDegree_mul_le.trans (add_le_add hNi hDi))
        _ = n * δ := by rw [zero_add, hsplit]
    · rw [coeff_C_mul, hsplit, coeff_mul_add_eq_of_natDegree_le hNi hDi,
        coeff_pow_of_natDegree_le hN, coeff_pow_of_natDegree_le hD]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      ring
  constructor
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi => (hterm i hi).1
  · rw [hom, Polynomial.finsetSum_coeff, hom]
    exact Finset.sum_congr rfl fun i hi => (hterm i hi).2

 
lemma prop_of {r0 r1 a b : k} (hr : r0 ≠ 0 ∨ r1 ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0)
    (h : r1 * a - r0 * b = 0) : ∃ l : k, l ≠ 0 ∧ a = l * r0 ∧ b = l * r1 := by
  by_cases hr1 : r1 = 0
  · have hr0 : r0 ≠ 0 := hr.resolve_right (not_not.mpr hr1)
    subst hr1
    have hb : b = 0 := by
      have : r0 * b = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left hr0
    have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    refine ⟨a / r0, div_ne_zero ha hr0, by field_simp, by rw [hb]; ring⟩
  · have hb : b ≠ 0 := by
      intro hb; subst hb
      have : r1 * a = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hr1 h1
      · exact hab.elim (fun h' => h' h1) (fun h' => h' rfl)
    refine ⟨b / r1, div_ne_zero hb hr1, ?_, ?_⟩
    · field_simp; linear_combination h
    · field_simp

lemma coprime_eval {N D : k[X]} (hND : IsCoprime N D) (z : k) : N.eval z ≠ 0 ∨ D.eval z ≠ 0 := by
  obtain ⟨U, V, hUV⟩ := hND
  by_contra hc
  push Not at hc
  have := congrArg (eval z) hUV
  simp [hc.1, hc.2] at this

lemma deg_pos_of_nc {N D : k[X]} (hND : IsCoprime N D)
    (hnc : ∀ r0 r1 : k, (r0 ≠ 0 ∨ r1 ≠ 0) → C r1 * N - C r0 * D ≠ 0) :
    1 ≤ max N.natDegree D.natDegree := by
  by_contra h0
  push Not at h0
  have hN0 : N.natDegree = 0 := by omega
  have hD0 : D.natDegree = 0 := by omega
  obtain ⟨N0, rfl⟩ : ∃ N0, N = C N0 := ⟨_, eq_C_of_natDegree_eq_zero hN0⟩
  obtain ⟨D0, rfl⟩ : ∃ D0, D = C D0 := ⟨_, eq_C_of_natDegree_eq_zero hD0⟩
  have hcop := coprime_eval hND 0
  simp only [eval_C] at hcop
  exact hnc N0 D0 hcop (by rw [← C_mul, ← C_mul, mul_comm, sub_self])

variable [IsAlgClosed k]

 
theorem comp_pole {A B N D : k[X]} {n d : ℕ} {lam c : k} (hlam : lam ≠ 0) (hd : 1 ≤ d)
    (hAB : ∀ r0 r1 : k, (r0 ≠ 0 ∨ r1 ≠ 0) → hom A n r0 r1 = 0 → hom B n r0 r1 = 0 → False)
    (hND : IsCoprime N D)
    (hnc : ∀ r0 r1 : k, (r0 ≠ 0 ∨ r1 ≠ 0) → C r1 * N - C r0 * D ≠ 0)
    (heq : hom B n N D = (C lam * (X - C c)) ^ d * hom A n N D)
    {r0 r1 : k} (hr : r0 ≠ 0 ∨ r1 ≠ 0) (hB : hom B n r0 r1 = 0) :
    r1 * N.eval c - r0 * D.eval c = 0 := by
  have hA : hom A n r0 r1 ≠ 0 := fun h => hAB r0 r1 hr h hB
  set g := C r1 * N - C r0 * D with hg
  have hg0 : g ≠ 0 := hnc r0 r1 hr
  have hgev : ∀ z, g.eval z = r1 * N.eval z - r0 * D.eval z := by intro z; simp [hg]
  by_contra hgc
  rw [← hgev] at hgc
  by_cases hdeg : g.natDegree = 0
  · 
    set δ := max N.natDegree D.natDegree with hδ
    have hNδ : N.natDegree ≤ δ := le_max_left _ _
    have hDδ : D.natDegree ≤ δ := le_max_right _ _
    have hδ1 : 1 ≤ δ := deg_pos_of_nc hND hnc
    have hab : N.coeff δ ≠ 0 ∨ D.coeff δ ≠ 0 := by
      rcases le_total N.natDegree D.natDegree with h | h
      · right
        have e : δ = D.natDegree := max_eq_right h
        intro h0
        have hD : D = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← e]; exact h0)
        rw [hD, natDegree_zero] at e; omega
      · left
        have e : δ = N.natDegree := max_eq_left h
        intro h0
        have hN : N = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← e]; exact h0)
        rw [hN, natDegree_zero] at e; omega
    have hgδ : r1 * N.coeff δ - r0 * D.coeff δ = 0 := by
      have : g.coeff δ = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hg, coeff_sub, coeff_C_mul, coeff_C_mul] at this
      exact this
    obtain ⟨l, hl, hNl, hDl⟩ := prop_of hr hab hgδ
    obtain ⟨hBdeg, -⟩ := hom_coeff_top B n hNδ hDδ
    obtain ⟨hAdeg, hAtop⟩ := hom_coeff_top A n hNδ hDδ
    rw [hNl, hDl, hom_smul] at hAtop
    set p := C lam * (X - C c) with hp
    have hpdeg : p.natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C c).le
    have hp1 : p.coeff 1 = lam := by rw [hp, coeff_C_mul]; simp
    have hBz : (hom B n N D).coeff (d * 1 + n * δ) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hBdeg (by linarith))
    have h1 := congrArg (fun q => q.coeff (d * 1 + n * δ)) heq

    rw [hBz, coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le d hpdeg) hAdeg,
      coeff_pow_of_natDegree_le hpdeg, hp1, hAtop] at h1
    exact mul_ne_zero (pow_ne_zero _ hlam) (mul_ne_zero (pow_ne_zero _ hl) hA) h1.symm
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g (by
      rw [degree_eq_natDegree hg0]; exact_mod_cast hdeg)
    have hz' : r1 * N.eval z - r0 * D.eval z = 0 := by rw [← hgev]; exact hz
    have hzc : z ≠ c := by rintro rfl; exact hgc hz
    obtain ⟨l, hl, hNl, hDl⟩ := prop_of hr (coprime_eval hND z) hz'
    have h1 := congrArg (eval z) heq
    rw [hom_eval, eval_mul, eval_pow, hom_eval, hNl, hDl, hom_smul, hom_smul, hB] at h1
    simp only [eval_mul, eval_C, eval_sub, eval_X, mul_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hlam (sub_ne_zero.mpr hzc)))
      (mul_ne_zero (pow_ne_zero _ hl) hA) h1.symm

 
omit [IsAlgClosed k] in
lemma noCommon {A B : k[X]} (hAB : IsCoprime A B) :
    ∀ r0 r1 : k, (r0 ≠ 0 ∨ r1 ≠ 0) → hom A (max A.natDegree B.natDegree) r0 r1 = 0 →
      hom B (max A.natDegree B.natDegree) r0 r1 = 0 → False := by
  intro r0 r1 hr hA hB
  set n := max A.natDegree B.natDegree with hn
  by_cases hr1 : r1 = 0
  · subst hr1
    have hr0 : r0 ≠ 0 := hr.resolve_right (by simp)
    have e : ∀ P : k[X], hom P n r0 0 = r0 ^ n * P.coeff n := by
      intro P
      have := hom_smul P n r0 (1 : k) 0
      simp only [mul_one, mul_zero] at this
      rw [this, hom_one_zero]
    rw [e, mul_eq_zero] at hA hB
    have hAn : A.coeff n = 0 := hA.resolve_left (pow_ne_zero _ hr0)
    have hBn : B.coeff n = 0 := hB.resolve_left (pow_ne_zero _ hr0)
    rcases le_total A.natDegree B.natDegree with h | h
    · have e1 : n = B.natDegree := max_eq_right h
      have hB0 : B = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← e1]; exact hBn)
      rw [hB0] at hAB
      obtain ⟨a, ha, haA⟩ := Polynomial.isUnit_iff.mp (isCoprime_zero_right.mp hAB)
      have hn0 : n = 0 := by rw [hn, hB0, ← haA, natDegree_C, natDegree_zero, max_self]
      rw [hn0, ← haA, coeff_C_zero] at hAn
      exact (isUnit_iff_ne_zero.mp ha) hAn
    · have e1 : n = A.natDegree := max_eq_left h
      have hA0 : A = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← e1]; exact hAn)
      rw [hA0] at hAB
      obtain ⟨b, hb, hbB⟩ := Polynomial.isUnit_iff.mp (isCoprime_zero_left.mp hAB)
      have hn0 : n = 0 := by rw [hn, hA0, ← hbB, natDegree_C, natDegree_zero, max_self]
      rw [hn0, ← hbB, coeff_C_zero] at hBn
      exact (isUnit_iff_ne_zero.mp hb) hBn
  · have e : ∀ P : k[X], P.natDegree ≤ n → hom P n r0 r1 = r1 ^ n * P.eval (r0 / r1) := by
      intro P hP
      have := hom_smul P n r1 (r0 / r1) 1
      rw [mul_div_cancel₀ _ hr1, mul_one] at this
      rw [this, hom_one P hP, coe_aeval_eq_eval]
    rw [e A (le_max_left _ _), mul_eq_zero] at hA
    rw [e B (le_max_right _ _), mul_eq_zero] at hB
    have hA' := hA.resolve_left (pow_ne_zero _ hr1)
    have hB' := hB.resolve_left (pow_ne_zero _ hr1)
    obtain ⟨U, V, hUV⟩ := hAB
    have := congrArg (eval (r0 / r1)) hUV
    simp [hA', hB'] at this

 
lemma exists_proj_zero {B : k[X]} {n : ℕ} (hn : 1 ≤ n) (hB : B.natDegree ≤ n) (hB0 : B ≠ 0) :
    ∃ r0 r1 : k, (r0 ≠ 0 ∨ r1 ≠ 0) ∧ hom B n r0 r1 = 0 := by
  rcases lt_or_eq_of_le hB with h | h
  · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hom_one_zero]; exact coeff_eq_zero_of_natDegree_lt h⟩
  · obtain ⟨e, he⟩ := IsAlgClosed.exists_root B (by
      rw [degree_eq_natDegree hB0]; exact_mod_cast (by omega : B.natDegree ≠ 0))
    exact ⟨e, 1, Or.inr one_ne_zero, by rw [hom_one B hB, coe_aeval_eq_eval]; exact he⟩

 
def AtPt (N D : k[X]) (c : k) : Option k → Prop
  | none => D.eval c = 0
  | some e => N.eval c = e * D.eval c

omit [IsAlgClosed k] in
lemma pt_of {N D : k[X]} {c : k} (hND : IsCoprime N D) {a : Option k} (ha : AtPt N D c a)
    {r0 r1 : k} (hr : r0 ≠ 0 ∨ r1 ≠ 0) (h : r1 * N.eval c - r0 * D.eval c = 0) :
    (a = none ∧ r1 = 0) ∨ (∃ e, a = some e ∧ r1 ≠ 0 ∧ r0 = e * r1) := by
  have hnz := coprime_eval hND c
  cases a with
  | none =>
    simp only [AtPt] at ha
    left
    refine ⟨rfl, ?_⟩
    rw [ha, mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (hnz.resolve_right (by simp [ha]))
  | some e =>
    simp only [AtPt] at ha
    right
    have hD : D.eval c ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ha
      exact hnz.elim (fun h' => h' ha) (fun h' => h' h0)
    have hr0 : r0 = e * r1 := by
      rw [ha] at h
      have : (r1 * e - r0) * D.eval c = 0 := by linear_combination h
      have := (mul_eq_zero.mp this).resolve_right hD
      linear_combination -this
    refine ⟨e, rfl, ?_, hr0⟩
    intro h1
    rw [h1, mul_zero] at hr0
    exact hr.elim (fun h' => h' hr0) (fun h' => h' h1)

 
theorem comp_two {A B : k[X]} {d : ℕ} (hd : 1 ≤ d) (hA0 : A ≠ 0) (hAB : IsCoprime A B)
    {Na Da Nb Db : k[X]} {la lb ca cb : k} {a b : Option k} (hab : a ≠ b)
    (hla : la ≠ 0) (hlb : lb ≠ 0) (hNDa : IsCoprime Na Da) (hNDb : IsCoprime Nb Db)
    (hnca : ∀ r0 r1 : k, (r0 ≠ 0 ∨ r1 ≠ 0) → C r1 * Na - C r0 * Da ≠ 0)
    (hncb : ∀ r0 r1 : k, (r0 ≠ 0 ∨ r1 ≠ 0) → C r1 * Nb - C r0 * Db ≠ 0)
    (heqa : hom B (max A.natDegree B.natDegree) Na Da =
      (C la * (X - C ca)) ^ d * hom A (max A.natDegree B.natDegree) Na Da)
    (heqb : hom B (max A.natDegree B.natDegree) Nb Db =
      (C lb * (X - C cb)) ^ d * hom A (max A.natDegree B.natDegree) Nb Db)
    (hpa : AtPt Na Da ca a) (hpb : AtPt Nb Db cb b) : False := by
  set n := max A.natDegree B.natDegree with hn
  by_cases hn0 : n = 0
  · have hA : A.natDegree = 0 := by omega
    rw [hn0, hom_zero_deg, hom_zero_deg] at heqa
    set p := C la * (X - C ca) with hp
    have hpdeg : p.natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C ca).le
    have hp1 : p.coeff 1 = la := by rw [hp, coeff_C_mul]; simp
    have h1 := congrArg (fun q => q.coeff (d * 1 + 0)) heqa

    rw [coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le d hpdeg)
      (by rw [Polynomial.algebraMap_eq, natDegree_C]), coeff_pow_of_natDegree_le hpdeg, hp1,
      Polynomial.algebraMap_eq, coeff_C_zero, coeff_C,
      ite_eq_right (by omega)] at h1
    have hA00 : A.coeff 0 ≠ 0 := by
      intro h0; apply hA0; rw [eq_C_of_natDegree_eq_zero hA, h0, C_0]
    exact mul_ne_zero (pow_ne_zero _ hla) hA00 h1.symm
  · have hB0 : B ≠ 0 := by
      intro hB0; rw [hB0] at hAB
      obtain ⟨a', _, haA⟩ := Polynomial.isUnit_iff.mp (isCoprime_zero_right.mp hAB)
      apply hn0; rw [hn, hB0, ← haA, natDegree_C, natDegree_zero, max_self]
    obtain ⟨r0, r1, hr, hBr⟩ := exists_proj_zero (by rw [← hn]; omega) (le_max_right _ _) hB0
    have hca := pt_of hNDa hpa hr (comp_pole hla hd (noCommon hAB) hNDa hnca heqa hr hBr)
    have hcb := pt_of hNDb hpb hr (comp_pole hlb hd (noCommon hAB) hNDb hncb heqb hr hBr)
    rcases hca with ⟨rfl, h1⟩ | ⟨e, rfl, h1, h2⟩ <;>
      rcases hcb with ⟨rfl, h1'⟩ | ⟨e', rfl, h1', h2'⟩
    · exact hab rfl
    · exact h1' h1
    · exact h1 h1'
    · apply hab
      rw [h2] at h2'
      exact congrArg some (mul_right_cancel₀ h1 h2')

end RationalFibre.ThreeP
