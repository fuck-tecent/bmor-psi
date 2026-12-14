import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.Classes
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.Grid

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/ThreeP/Meet.lean
-/

open Polynomial

namespace RationalFibre.ThreeP

 

 
def scf (A : ℚ) : WithTop ℚ → WithTop ℚ := WithTop.map (fun q => q / A)

@[simp] lemma scf_coe (A q : ℚ) : scf A (q : WithTop ℚ) = ((q / A : ℚ) : WithTop ℚ) := rfl
@[simp] lemma scf_top (A : ℚ) : scf A ⊤ = ⊤ := rfl
@[simp] lemma scf_zero (A : ℚ) : scf A 0 = 0 := by
  rw [← WithTop.coe_zero, scf_coe, zero_div]

lemma scf_add (A : ℚ) (a b : WithTop ℚ) : scf A (a + b) = scf A a + scf A b := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => simp
    | coe b => rw [← WithTop.coe_add, scf_coe, scf_coe, scf_coe, ← WithTop.coe_add, add_div]

lemma scf_mono {A : ℚ} (hA : 0 < A) : Monotone (scf A) := by
  intro a b hab
  induction b using WithTop.recTopCoe with
  | top => simp
  | coe b =>
    induction a using WithTop.recTopCoe with
    | top => exact absurd hab (by simp)
    | coe a =>
      rw [scf_coe, scf_coe, WithTop.coe_le_coe]
      exact div_le_div_of_nonneg_right (WithTop.coe_le_coe.mp hab) hA.le

variable {k : Type*} [Field k] {E : Type*} [Field E] [Algebra k E]

 
noncomputable def scaleVal (w : AddValuation E (WithTop ℚ)) (A : ℚ) (hA : 0 < A) :
    AddValuation E (WithTop ℚ) :=
  AddValuation.of (fun z => scf A (w z)) (by simp) (by simp)
    (fun x y => by
      show min (scf A (w x)) (scf A (w y)) ≤ scf A (w (x + y))
      rw [← (scf_mono hA).map_min]
      exact scf_mono hA (AddValuation.map_add w x y))
    (fun x y => by
      show scf A (w (x * y)) = scf A (w x) + scf A (w y)
      rw [AddValuation.map_mul]; exact scf_add A _ _)

lemma scaleVal_apply (w : AddValuation E (WithTop ℚ)) (A : ℚ) (hA : 0 < A) (z : E) :
    scaleVal w A hA z = scf A (w z) := rfl

 

 
structure VPath (k : Type*) [Field k] {E : Type*} [Field E] [Algebra k E] (u : E) where
  αE : ℚ
  val : ℚ → E → ℚ
  v : ℚ → AddValuation E (WithTop ℚ)
  v_eq : ∀ α z, z ≠ 0 → v α z = (val α z : WithTop ℚ)
  triv : ∀ α (c : k), c ≠ 0 → v α (algebraMap k E c) = 0
  upos : ∀ α, 0 ≤ α → α < αE → val α u < 0
  rightAff : ∀ z, z ≠ 0 → ∀ α, 0 ≤ α → α < αE →
    ∃ ε : ℚ, 0 < ε ∧ ∃ s : ℚ, ∀ δ, 0 ≤ δ → δ ≤ ε → val (α + δ) z = val α z + s * δ
  grid : ∀ z, z ≠ 0 → ∃ D : ℚ, ∃ r : ℕ, 0 < D ∧ (r : ℚ) / D = αE ∧
    GridAffine (fun α => val α z) D r

 
def cel (t : E) : Option k → E
  | none => t
  | some e => t - algebraMap k E e

 
def cfun {u : E} (P : VPath k u) (t : E) (a : Option k) (α : ℚ) : ℚ :=
  match a with
  | none => -P.val α t
  | some e => P.val α (t - algebraMap k E e)

lemma cel_ne_zero {u t : E} (h : IsPureTwo k u t) (a : Option k) : cel t a ≠ 0 := by
  cases a with
  | none =>
    have : t = ev k u t (C X) := by simp
    rw [cel, this]; exact ev_ne_zero h.inj (C_ne_zero.mpr X_ne_zero)
  | some e =>
    have : t - algebraMap k E e = ev k u t (C (X - C e)) := by simp
    rw [cel, this]; exact ev_ne_zero h.inj (C_ne_zero.mpr (X_sub_C_ne_zero e))

lemma inClass_iff_cfun {u t : E} (h : IsPureTwo k u t) (P : VPath k u) (a : Option k) (α : ℚ) :
    inClass t (P.v α) a ↔ 0 < cfun P t a α := by
  cases a with
  | none =>
    simp only [inClass, cfun]
    rw [P.v_eq α t (cel_ne_zero h none), ← WithTop.coe_zero, WithTop.coe_lt_coe]
    constructor <;> intro h' <;> linarith
  | some e =>
    simp only [inClass, cfun]
    have h1 := cel_ne_zero h (some e)
    simp only [cel] at h1
    rw [P.v_eq α _ h1, ← WithTop.coe_zero, WithTop.coe_lt_coe]

lemma cfun_grid {u t : E} (h : IsPureTwo k u t) (P : VPath k u) (a : Option k) :
    ∃ D : ℚ, ∃ r : ℕ, 0 < D ∧ (r : ℚ) / D = P.αE ∧ GridAffine (cfun P t a) D r := by
  obtain ⟨D, r, hD, hr, hg⟩ := P.grid (cel t a) (cel_ne_zero h a)
  refine ⟨D, r, hD, hr, ?_⟩
  cases a with
  | none => exact hg.neg
  | some e => exact hg

lemma cfun_rightAff {u t : E} (h : IsPureTwo k u t) (P : VPath k u) (a : Option k) {α : ℚ}
    (h0 : 0 ≤ α) (h1 : α < P.αE) :
    ∃ ε : ℚ, 0 < ε ∧ ∃ s : ℚ, ∀ δ, 0 ≤ δ → δ ≤ ε → cfun P t a (α + δ) = cfun P t a α + s * δ := by
  obtain ⟨ε, hε, s, hs⟩ := P.rightAff (cel t a) (cel_ne_zero h a) α h0 h1
  cases a with
  | none =>
    simp only [cel] at hs
    exact ⟨ε, hε, -s, fun δ h1 h2 => by simp only [cfun]; rw [hs δ h1 h2]; ring⟩
  | some e =>
    simp only [cel] at hs
    exact ⟨ε, hε, s, fun δ h1 h2 => by simp only [cfun]; exact hs δ h1 h2⟩

lemma small_pos {q ε : ℚ} (hq : 0 < q) (hε : 0 < ε) (s : ℚ) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ 0 < q + s * δ := by
  set δ := min ε (q / (2 * (|s| + 1))) with hδ
  have hpos : 0 < q / (2 * (|s| + 1)) := by positivity
  have hδpos : 0 < δ := lt_min hε hpos
  refine ⟨δ, hδpos, min_le_left _ _, ?_⟩
  have h1 : δ ≤ q / (2 * (|s| + 1)) := min_le_right _ _
  have h2 : |s| * δ ≤ |s| * (q / (2 * (|s| + 1))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
  have h3 : |s| * (q / (2 * (|s| + 1))) < q := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg s]
  have h4 : -(|s| * δ) ≤ s * δ := by
    have := neg_abs_le s
    nlinarith
  linarith

 
lemma inClass_scale {u t : E} (h : IsPureTwo k u t) (P : VPath k u) (α A : ℚ) (hA : 0 < A)
    (b : Option k) : inClass t (scaleVal (P.v α) A hA) b ↔ inClass t (P.v α) b := by
  have key : scaleVal (P.v α) A hA (cel t b) = ((P.val α (cel t b) / A : ℚ) : WithTop ℚ) := by
    rw [scaleVal_apply, P.v_eq α _ (cel_ne_zero h b), scf_coe]
  cases b with
  | none =>
    simp only [inClass]
    rw [show t = cel t (none : Option k) from rfl, key, P.v_eq α _ (cel_ne_zero h none),
      ← WithTop.coe_zero, WithTop.coe_lt_coe, WithTop.coe_lt_coe, div_lt_iff₀ hA, zero_mul]
  | some e =>
    simp only [inClass]
    rw [show t - algebraMap k E e = cel t (some e) from rfl, key, P.v_eq α _ (cel_ne_zero h _),
      ← WithTop.coe_zero, WithTop.coe_lt_coe, WithTop.coe_lt_coe, lt_div_iff₀ hA, zero_mul]

 
def Meets {u t : E} (h : IsPureTwo k u t) (P : VPath k u) (a : Option k) : Prop :=
  ∃ α₁ : ℚ, 0 ≤ α₁ ∧ α₁ < P.αE ∧
    (∀ z, z ≠ 0 → zeta h z = ((P.val α₁ z / (-P.val α₁ u) : ℚ) : WithTop ℚ)) ∧
    ∃ ε : ℚ, 0 < ε ∧ ∀ α, α₁ < α → α ≤ α₁ + ε → inClass t (P.v α) a

 
theorem meetZeta [IsAlgClosed k] {u t : E} (h : IsPureTwo k u t) (P : VPath k u) (a : Option k)
    (hstart : ¬ inClass t (P.v 0) a) (hend : inClass t (P.v P.αE) a) : Meets h P a := by
  obtain ⟨D, r, hD, hr, hg⟩ := cfun_grid h P a
  rw [inClass_iff_cfun h] at hstart hend
  rw [← hr] at hend
  obtain ⟨α₁, h0, h1, hz, ε, hε, hpos⟩ := lastZero hD hg (not_lt.mp hstart) hend
  rw [hr] at h1
  have hA : 0 < -P.val α₁ u := by linarith [P.upos α₁ h0 h1]
  set A := -P.val α₁ u with hAdef
  set w := scaleVal (P.v α₁) A hA with hw
  have hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0 := by
    intro c hc; rw [hw, scaleVal_apply, P.triv α₁ c hc, scf_zero]
  have hu0 : u ≠ 0 := by
    have : u = ev k u t X := by simp
    rw [this]; exact ev_ne_zero h.inj X_ne_zero
  have hwu : w u = ((-1 : ℚ) : WithTop ℚ) := by
    rw [hw, scaleVal_apply, P.v_eq α₁ u hu0, scf_coe, WithTop.coe_eq_coe, div_eq_iff hA.ne', hAdef]
    ring
  refine ⟨α₁, h0, h1, ?_, ε, hε, fun α ha1 ha2 => (inClass_iff_cfun h P a α).mpr (hpos α ha1 ha2)⟩
  rcases eq_zeta_or_inClass w h hk hwu with hζ | ⟨b, hb⟩
  · intro z hz0
    rw [← hζ, hw, scaleVal_apply, P.v_eq α₁ z hz0, scf_coe]
  · exfalso
    rw [hw, inClass_scale h P α₁ A hA b, inClass_iff_cfun h] at hb
    by_cases hab : b = a
    · subst hab; rw [hz] at hb; exact lt_irrefl _ hb
    · obtain ⟨ε', hε', s, hs⟩ := cfun_rightAff h P b h0 h1
      obtain ⟨δ, hδ, hδε, hδpos⟩ := small_pos hb (lt_min hε hε') s
      have hδ1 : δ ≤ ε := hδε.trans (min_le_left _ _)
      have hδ2 : δ ≤ ε' := hδε.trans (min_le_right _ _)
      have hcb : inClass t (P.v (α₁ + δ)) b := by
        rw [inClass_iff_cfun h, hs δ hδ.le hδ2]; exact hδpos
      have hca : inClass t (P.v (α₁ + δ)) a :=
        (inClass_iff_cfun h P a _).mpr (hpos _ (by linarith) (by linarith))
      exact hab (inClass_unique (P.v (α₁ + δ)) (P.triv _) hcb hca)

 
theorem twoMeet [IsAlgClosed k] {u t : E} (h : IsPureTwo k u t) {a b c : Option k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (Pa Pb Pc : VPath k u)
    (w₀ : AddValuation E (WithTop ℚ)) (hk₀ : ∀ c : k, c ≠ 0 → w₀ (algebraMap k E c) = 0)
    (ha0 : Pa.v 0 = w₀) (hb0 : Pb.v 0 = w₀) (hc0 : Pc.v 0 = w₀)
    (haE : inClass t (Pa.v Pa.αE) a) (hbE : inClass t (Pb.v Pb.αE) b)
    (hcE : inClass t (Pc.v Pc.αE) c) :
    (Meets h Pa a ∧ Meets h Pb b) ∨ (Meets h Pa a ∧ Meets h Pc c) ∨
      (Meets h Pb b ∧ Meets h Pc c) := by
  rcases two_not_inClass (t := t) w₀ hk₀ hab hac hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨meetZeta h Pa a (by rw [ha0]; exact h1) haE, meetZeta h Pb b (by rw [hb0]; exact h2) hbE⟩
  · right; left
    exact ⟨meetZeta h Pa a (by rw [ha0]; exact h1) haE, meetZeta h Pc c (by rw [hc0]; exact h2) hcE⟩
  · right; right
    exact ⟨meetZeta h Pb b (by rw [hb0]; exact h1) hbE, meetZeta h Pc c (by rw [hc0]; exact h2) hcE⟩

end RationalFibre.ThreeP
