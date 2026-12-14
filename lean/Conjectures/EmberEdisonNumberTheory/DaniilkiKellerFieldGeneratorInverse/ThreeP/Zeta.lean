import Mathlib.RingTheory.Valuation.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/ThreeP/Zeta.lean
-/

open Polynomial

namespace RationalFibre.ThreeP

variable (k : Type*) [Field k] {E : Type*} [Field E] [Algebra k E]

 
noncomputable def evT (t : E) : k[X] →+* E := eval₂RingHom (algebraMap k E) t

 
noncomputable def ev (u t : E) : k[X][X] →+* E := eval₂RingHom (evT k t) u

 
structure IsPureTwo (u t : E) : Prop where
  inj : Function.Injective (ev k u t)
  gen : ∀ z : E, ∃ P Q : k[X][X], Q ≠ 0 ∧ z * ev k u t Q = ev k u t P

variable {k}

@[simp] lemma evT_C (t : E) (c : k) : evT k t (C c) = algebraMap k E c := by simp [evT]
@[simp] lemma evT_X (t : E) : evT k t X = t := by simp [evT]
@[simp] lemma ev_C (u t : E) (b : k[X]) : ev k u t (C b) = evT k t b := by simp [ev]
@[simp] lemma ev_X (u t : E) : ev k u t X = u := by simp [ev]

lemma ev_C_C (u t : E) (c : k) : ev k u t (C (C c)) = algebraMap k E c := by simp

lemma ev_C_X (u t : E) : ev k u t (C X) = t := by simp

lemma ev_ne_zero {u t : E} (hinj : Function.Injective (ev k u t)) {Q : k[X][X]} (hQ : Q ≠ 0) :
    ev k u t Q ≠ 0 :=
  (map_ne_zero_iff _ hinj).mpr hQ

 

theorem gen_of_adjoin {u t : E} (hinj : Function.Injective (ev k u t))
    (htop : IntermediateField.adjoin k ({u, t} : Set E) = ⊤) :
    ∀ z : E, ∃ P Q : k[X][X], Q ≠ 0 ∧ z * ev k u t Q = ev k u t P := by
  intro z
  have hz : z ∈ IntermediateField.adjoin k ({u, t} : Set E) := by rw [htop]; trivial
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨X, 1, one_ne_zero, by simp⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨C X, 1, one_ne_zero, by simp⟩
  | algebraMap c => exact ⟨C (C c), 1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hx
    obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hy
    refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
    simp only [map_add, map_mul, ← h₁, ← h₂]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hx
    obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hy
    refine ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
    simp only [map_mul, ← h₁, ← h₂]; ring
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, h⟩ := hx
    by_cases hx0 : x = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hx0]⟩
    · have hP : P ≠ 0 := by
        rintro rfl
        rw [map_zero] at h
        exact mul_ne_zero hx0 (ev_ne_zero hinj hQ) h
      refine ⟨Q, P, hP, ?_⟩
      rw [← h, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]

 

 
noncomputable def zfun (u t : E) (z : E) : WithTop ℚ := by
  classical
  exact if z = 0 then ⊤ else
    if h : ∃ P Q : k[X][X], Q ≠ 0 ∧ z * ev k u t Q = ev k u t P then
      (((h.choose_spec.choose.natDegree : ℚ) - (h.choose.natDegree : ℚ) : ℚ) : WithTop ℚ)
    else ⊤

variable {u t : E}

lemma zfun_zero : zfun (k := k) u t 0 = ⊤ := by simp [zfun]

 
lemma zfun_eq (hinj : Function.Injective (ev k u t)) {z : E} (hz : z ≠ 0) {P Q : k[X][X]}
    (hQ : Q ≠ 0) (h : z * ev k u t Q = ev k u t P) :
    zfun (k := k) u t z = (((Q.natDegree : ℚ) - P.natDegree : ℚ) : WithTop ℚ) := by
  classical
  have hex : ∃ P Q : k[X][X], Q ≠ 0 ∧ z * ev k u t Q = ev k u t P := ⟨P, Q, hQ, h⟩
  simp only [zfun, hz, if_false, dif_pos hex]
  set P' := hex.choose
  set Q' := hex.choose_spec.choose
  have hQ' : Q' ≠ 0 := hex.choose_spec.choose_spec.1
  have h' : z * ev k u t Q' = ev k u t P' := hex.choose_spec.choose_spec.2
  have hP : P ≠ 0 := by
    rintro rfl; rw [map_zero] at h; exact mul_ne_zero hz (ev_ne_zero hinj hQ) h
  have hP' : P' ≠ 0 := by
    intro h0; rw [h0, map_zero] at h'; exact mul_ne_zero hz (ev_ne_zero hinj hQ') h'
  have hprod : P * Q' = P' * Q := by
    apply hinj
    rw [map_mul, map_mul, ← h, ← h']; ring
  have hdeg := congrArg natDegree hprod
  rw [natDegree_mul hP hQ', natDegree_mul hP' hQ] at hdeg
  have hdeg' : (P.natDegree : ℚ) + Q'.natDegree = P'.natDegree + Q.natDegree := by
    exact_mod_cast hdeg
  congr 1
  linarith

lemma zfun_one (hinj : Function.Injective (ev k u t)) : zfun (k := k) u t 1 = 0 := by
  rw [zfun_eq hinj one_ne_zero (P := 1) (Q := 1) one_ne_zero (by simp)]
  simp

lemma zfun_mul (h : IsPureTwo k u t) (x y : E) :
    zfun (k := k) u t (x * y) = zfun (k := k) u t x + zfun (k := k) u t y := by
  by_cases hx : x = 0
  · simp [hx, zfun_zero]
  by_cases hy : y = 0
  · simp [hy, zfun_zero]
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := h.gen x
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := h.gen y
  have hP₁ : P₁ ≠ 0 := by
    rintro rfl; rw [map_zero] at h₁; exact mul_ne_zero hx (ev_ne_zero h.inj hQ₁) h₁
  have hP₂ : P₂ ≠ 0 := by
    rintro rfl; rw [map_zero] at h₂; exact mul_ne_zero hy (ev_ne_zero h.inj hQ₂) h₂
  rw [zfun_eq h.inj hx hQ₁ h₁, zfun_eq h.inj hy hQ₂ h₂,
    zfun_eq h.inj (mul_ne_zero hx hy) (P := P₁ * P₂) (Q := Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂)
      (by simp only [map_mul, ← h₁, ← h₂]; ring),
    natDegree_mul hP₁ hP₂, natDegree_mul hQ₁ hQ₂, ← WithTop.coe_add]
  congr 1; push_cast; ring

lemma zfun_add (h : IsPureTwo k u t) (x y : E) :
    min (zfun (k := k) u t x) (zfun (k := k) u t y) ≤ zfun (k := k) u t (x + y) := by
  by_cases hx : x = 0
  · simp [hx, zfun_zero]
  by_cases hy : y = 0
  · simp [hy, zfun_zero]
  by_cases hxy : x + y = 0
  · simp [hxy, zfun_zero]
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := h.gen x
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := h.gen y
  rw [zfun_eq h.inj hx hQ₁ h₁, zfun_eq h.inj hy hQ₂ h₂,
    zfun_eq h.inj hxy (P := P₁ * Q₂ + P₂ * Q₁) (Q := Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂)
      (by simp only [map_add, map_mul, ← h₁, ← h₂]; ring),
    natDegree_mul hQ₁ hQ₂, ← WithTop.coe_min, WithTop.coe_le_coe]
  have hle := natDegree_add_le (P₁ * Q₂) (P₂ * Q₁)
  have h1 := natDegree_mul_le (p := P₁) (q := Q₂)
  have h2 := natDegree_mul_le (p := P₂) (q := Q₁)
  have hle' : ((P₁ * Q₂ + P₂ * Q₁).natDegree : ℚ) ≤
      max ((P₁ * Q₂).natDegree : ℚ) ((P₂ * Q₁).natDegree : ℚ) := by exact_mod_cast hle
  have h1' : ((P₁ * Q₂).natDegree : ℚ) ≤ P₁.natDegree + Q₂.natDegree := by exact_mod_cast h1
  have h2' : ((P₂ * Q₁).natDegree : ℚ) ≤ P₂.natDegree + Q₁.natDegree := by exact_mod_cast h2
  push_cast
  rcases le_max_iff.mp hle' with h3 | h3
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)


 
noncomputable def zeta (h : IsPureTwo k u t) : AddValuation E (WithTop ℚ) :=
  AddValuation.of (zfun (k := k) u t) zfun_zero (zfun_one h.inj) (zfun_add h) (zfun_mul h)

lemma zeta_apply (h : IsPureTwo k u t) (z : E) : zeta h z = zfun (k := k) u t z := rfl

 
lemma zeta_eq (h : IsPureTwo k u t) {z : E} (hz : z ≠ 0) {P Q : k[X][X]} (hQ : Q ≠ 0)
    (hzPQ : z * ev k u t Q = ev k u t P) :
    zeta h z = (((Q.natDegree : ℚ) - P.natDegree : ℚ) : WithTop ℚ) :=
  zfun_eq h.inj hz hQ hzPQ

 
theorem zeta_ev (h : IsPureTwo k u t) {P : k[X][X]} (hP : P ≠ 0) :
    zeta h (ev k u t P) = ((-(P.natDegree : ℚ) : ℚ) : WithTop ℚ) := by
  rw [zeta_eq h (ev_ne_zero h.inj hP) (P := P) (Q := 1) one_ne_zero (by simp)]
  simp

 
theorem zeta_int (h : IsPureTwo k u t) {z : E} (hz : z ≠ 0) : ∃ n : ℤ, zeta h z = ((n : ℚ) : WithTop ℚ) := by
  obtain ⟨P, Q, hQ, hzPQ⟩ := h.gen z
  refine ⟨(Q.natDegree : ℤ) - P.natDegree, ?_⟩
  rw [zeta_eq h hz hQ hzPQ]; push_cast; rfl

theorem zeta_u (h : IsPureTwo k u t) : zeta h u = ((-1 : ℚ) : WithTop ℚ) := by
  have := zeta_ev h (P := X) X_ne_zero
  rw [ev_X, natDegree_X] at this
  rw [this]; norm_num

 
theorem zeta_evT (h : IsPureTwo k u t) {b : k[X]} (hb : b ≠ 0) : zeta h (evT k t b) = 0 := by
  have := zeta_ev h (P := C b) (C_ne_zero.mpr hb)
  rw [ev_C, natDegree_C] at this
  rw [this]; simp

 
theorem zeta_const (h : IsPureTwo k u t) {c : k} (hc : c ≠ 0) : zeta h (algebraMap k E c) = 0 := by
  rw [← evT_C t c]; exact zeta_evT h (C_ne_zero.mpr hc)

theorem zeta_t_sub (h : IsPureTwo k u t) (e : k) : zeta h (t - algebraMap k E e) = 0 := by
  have : t - algebraMap k E e = evT k t (X - C e) := by simp
  rw [this]; exact zeta_evT h (X_sub_C_ne_zero e)

theorem zeta_t (h : IsPureTwo k u t) : zeta h t = 0 := by
  have := zeta_t_sub h 0
  simpa using this

 
theorem zeta_poly_u (h : IsPureTwo k u t) {p : k[X]} (hp : p ≠ 0) :
    zeta h (ev k u t (p.map C)) = ((-(p.natDegree : ℚ) : ℚ) : WithTop ℚ) := by
  rw [zeta_ev h (by simpa using hp), natDegree_map_eq_of_injective (C_injective) p]

end RationalFibre.ThreeP
