import Conjectures.Goldbach.AlreadFourTerm.Geometry.MaximalDirection3

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

section
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w902381
namespace w770290
theorem w198465 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (g h k: F)
    (hh: h ≠ 0) (hk: k ≠ 0) (hhk: h+k ≠ 0) :
    w ((h+k)*jjImpl D δ (h+k) g - h*jjImpl D δ h g - k*jjImpl D δ k g) ≤
      max (w h) (w k)*w (subringIdentity D g) := by
  obtain ⟨hL18, -, -⟩ := hap
  simp only [Nat.cast_ofNat] at hL18
  by_cases hg: g = 0
  · subst hg
    simp [jjImpl, symbol, subringIdentity]
  have e: ((h+k)*jjImpl D δ (h+k) g - h*jjImpl D δ h g - k*jjImpl D δ k g)*2 =
      (δ (h+k) - δ h - δ k)*subringIdentity D g := by
    simp only [jjImpl, symbol, subringIdentity, Derivation.map_add]
    field_simp
    ring
  refine (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h2))).1 ?_
  rw [← map_mul, e, map_mul]
  calc w (δ (h+k) - δ h - δ k)*w (subringIdentity D g) ≤ w 2*max (w h) (w k)*w (subringIdentity D g) :=
        mul_le_mul' (hL18 h k) le_rfl
    _ = max (w h) (w k)*w (subringIdentity D g)*w 2 := by
        rw [mul_comm (w 2), mul_assoc, mul_assoc, mul_comm (w 2)]
theorem w387980 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) :
    (∀ h, h ≠ 0 → w (jjImpl D δ 1 h) ≤ w (subringIdentity D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w (jjImpl D δ g⁻¹ h+jjImpl D δ g h) ≤ w (subringIdentity D h)) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 →
      w (jjImpl D δ x y - jjImpl D δ (1 / y) (x / y)) ≤ max (w (subringIdentity D x)) (w (subringIdentity D y))) := by
  obtain ⟨hanti, w547274, hmul, -, -⟩ := w397394 D w δ hap h2
  obtain ⟨-, hmul', -⟩ := hap
  simp only [Nat.cast_ofNat] at hmul'
  have h1: w (δ 1) ≤ w 2 := by
    have := hmul' 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have c1: ∀ h, h ≠ 0 → w (jjImpl D δ 1 h) ≤ w (subringIdentity D h) := by
    intro h hh
    refine w205768 w _ _ 2 h2 ?_
    have e: jjImpl D δ 1 h*2 = δ 1*subringIdentity D h := by
      simp only [jjImpl, symbol, subringIdentity, Derivation.map_one_eq_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, mul_comm (w (subringIdentity D h))]
    exact mul_le_mul' h1 le_rfl
  have c2: ∀ g h, g ≠ 0 → h ≠ 0 → w (jjImpl D δ g⁻¹ h+jjImpl D δ g h) ≤ w (subringIdentity D h) := by
    intro g h hg hh
    have hm := hmul g g⁻¹ h hg (inv_ne_zero hg) hh
    rw [mul_inv_cancel₀ hg] at hm
    have e: jjImpl D δ g⁻¹ h+jjImpl D δ g h =
        jjImpl D δ 1 h - (jjImpl D δ 1 h - jjImpl D δ g h - jjImpl D δ g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le _ (c1 h hh) hm
  have hL291: ∀ y, y ≠ 0 → w (subringIdentity D y⁻¹) = w (subringIdentity D y) := by
    intro y hy
    have e := w423579 D (one_ne_zero: (1: F) ≠ 0) hy
    rw [one_div, Derivation.map_one_eq_zero, zero_div, zero_sub] at e
    rw [e, Valuation.map_neg]
    rfl
  refine ⟨c1, c2, fun x y hx hy => ?_⟩
  have hyi: y⁻¹ ≠ 0 := inv_ne_zero hy
  have hA := hmul x y⁻¹ y⁻¹ hx hyi hyi
  rw [hL291 y hy] at hA
  have hB := c2 y x hy hx
  have e: jjImpl D δ x y - jjImpl D δ (1 / y) (x / y) =
      (jjImpl D δ (x*y⁻¹) y⁻¹ - jjImpl D δ x y⁻¹ - jjImpl D δ y⁻¹ y⁻¹) - (jjImpl D δ y⁻¹ x+jjImpl D δ y x) := by
    rw [one_div, div_eq_mul_inv]
    linear_combination (-1: F)*hanti (x*y⁻¹) y⁻¹+hanti y⁻¹ x+hanti x y+w547274 y⁻¹
  rw [e]
  exact Valuation.map_sub_le _ (hA.trans (le_max_right _ _)) (hB.trans (le_max_left _ _))
theorem w816406 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g h: F): jjImpl D δ h g = -jjImpl D δ g h := by
  simp only [jjImpl, symbol]
  rw [mul_comm h g]
  ring
theorem w563800 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F) (hg: g ≠ 0): subringIdentity D g⁻¹ = -subringIdentity D g := by
  simp only [subringIdentity]
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp
theorem w248939 (K F: Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2: F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h
theorem w458031 {F: Type} [Field F] (w: Valuation F Γ) (δ q: F → F)
    (hfr: BoundMaxOfFnData w δ q) (g x: F) (hg: g ≠ 0): w (q g / g^2*x) ≤ w x := by
  rw [map_mul, map_div₀, map_pow]
  have hpos: (0: Γ) < w g^2 := pow_pos ((Valuation.pos_iff w).2 hg) 2
  have h1: w (q g) / w g^2 ≤ 1 := div_le_one_of_le₀ (hfr.bound g) (le_of_lt hpos)
  calc w (q g) / w g^2*w x ≤ 1*w x := mul_le_mul' h1 le_rfl
    _ = w x := one_mul _
theorem w965704: v602443 → Val fun {_ F} _ _ _ D _ w δ q =>
    (∀ g h: F, natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g) ∧
    (∀ g h: F, g ≠ 0 → h ≠ 0 → w (natDegreeIdentity D δ q g h) ≤ size D w δ g h^2) ∧
    (∀ h: F, h ≠ 0 → w (natDegreeIdentity D δ q 1 h) ≤ w 2*w (subringIdentity D h)^2) ∧
    (∀ g h: F, g ≠ 0 → h ≠ 0 →
      w (natDegreeIdentity D δ q g⁻¹ h+natDegreeIdentity D δ q g h) ≤ w 2*size D w δ g h^2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q w503105 hap hfr
  have h2: (2: F) ≠ 0 := w248939 K F
  obtain ⟨hA1, hA2, -⟩ := w387980 D w δ hap h2
  have hL237 := hL K F D u hu w δ q w503105 hap hfr
  have hom1: subringIdentity D (1: F) = 0 := by simp [subringIdentity]
  have hsq: ∀ a b: Γ, a ≤ b → a^2 ≤ b^2 := fun a b hab => by
    rw [sq, sq]
    exact mul_le_mul' hab hab
  have hL102: ∀ h: F, h ≠ 0 → w (natDegreeIdentity D δ q 1 h) ≤ w 2*w (subringIdentity D h)^2 := by
    intro h hh
    have hs: size D w δ 1 h ≤ w (subringIdentity D h) := by
      unfold size
      refine max_le (hA1 h hh) (max_le ?_ le_rfl)
      rw [hom1, map_zero]
      exact zero_le
    obtain ⟨hl, -⟩ := hL237 1 h 1 one_ne_zero hh one_ne_zero
    rw [mul_one, max_self] at hl
    have e: natDegreeIdentity D δ q 1 h - natDegreeIdentity D δ q 1 h - natDegreeIdentity D δ q 1 h = -natDegreeIdentity D δ q 1 h := by ring
    rw [e, Valuation.map_neg] at hl
    exact hl.trans (mul_le_mul' le_rfl (hsq _ _ hs))
  refine ⟨?_, ?_, hL102, ?_⟩
  · intro g h
    simp only [natDegreeIdentity]
    rw [w816406 D δ g h]
    ring
  · intro g h hg hh
    have hj: w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
    have hg' : w (subringIdentity D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
    have hh' : w (subringIdentity D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    unfold natDegreeIdentity
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      exact hsq _ _ hj
    · refine (w458031 w δ q hfr g _ hg).trans ?_
      rw [map_pow]
      exact hsq _ _ hh'
    · refine (w458031 w δ q hfr h _ hh).trans ?_
      rw [map_pow]
      exact hsq _ _ hg'
    · rw [map_mul, sq]
      exact mul_le_mul' hg' hh'
  · intro g h hg hh
    have hh' : w (subringIdentity D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    have hL30: size D w δ g⁻¹ h ≤ size D w δ g h := by
      unfold size
      refine max_le ?_ (max_le ?_ (le_max_right _ _ |>.trans (le_max_right _ _)))
      · have e: jjImpl D δ g⁻¹ h = (jjImpl D δ g⁻¹ h+jjImpl D δ g h) - jjImpl D δ g h := by ring
        rw [e]
        exact Valuation.map_sub_le w ((hA2 g h hg hh).trans
          ((le_max_right _ _).trans (le_max_right _ _))) (le_max_left _ _)
      · rw [w563800 D g hg, Valuation.map_neg]
        exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨hl, -⟩ := hL237 g h g⁻¹ hg hh (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg, max_eq_left hL30] at hl
    have e: natDegreeIdentity D δ q g⁻¹ h+natDegreeIdentity D δ q g h =
        natDegreeIdentity D δ q 1 h - (natDegreeIdentity D δ q 1 h - natDegreeIdentity D δ q g h - natDegreeIdentity D δ q g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le w
      ((hL102 h hh).trans (mul_le_mul' le_rfl (hsq _ _ hh'))) hl
theorem w722667 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (x y: F)
    (hx: x ≠ 0) (hy: y ≠ 0) (hx1: w x < 1) (hy1: w y < 1)
    (hb: w (x+y) = max (w x) (w y)) :
    x+y ≠ 0 ∧ 1+(x+y) ≠ 0 ∧ w (1+(x+y)) = 1 ∧
    w (subringIdentity D (x+y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ∧
    w (subringIdentity D (1+(x+y))) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ∧
    w (jjImpl D δ x (x+y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ∧
    w (jjImpl D δ y (x+y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ∧
    w (jjImpl D δ x (1+(x+y))) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ∧
    w (jjImpl D δ y (1+(x+y))) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) := by
  obtain ⟨hL114, w547274, -, -, hshift⟩ := w397394 D w δ hap h2
  have hL62: w (jjImpl D δ x y) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) :=
    le_max_left _ _
  have hL47: w (subringIdentity D x) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) :=
    le_max_of_le_right (le_max_left _ _)
  have hL37: w (subringIdentity D y) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) :=
    le_max_of_le_right (le_max_right _ _)
  generalize max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) = M at hL62 hL47 hL37 ⊢
  have hxpos: 0 < w x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hx)
  have hL259: 0 < w (x+y) := by rw [hb]; exact lt_max_of_lt_left hxpos
  have hL12: x+y ≠ 0 := (Valuation.ne_zero_iff w).1 hL259.ne'
  have hb1: w (x+y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hxb: w x ≤ w (x+y) := by rw [hb]; exact le_max_left _ _
  have hyb: w y ≤ w (x+y) := by rw [hb]; exact le_max_right _ _
  have hP: w (1+(x+y)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rwa [map_one]), map_one]
  have hP0: 1+(x+y) ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hP]; exact one_ne_zero)
  have cancel: ∀ t: Γ, w (x+y)*t ≤ w (x+y)*M → t ≤ M := fun t h =>
    (mul_le_mul_iff_of_pos_left hL259).1 h
  have hL57: w (subringIdentity D (x+y)) ≤ M := by
    have e1: (x+y)*subringIdentity D (x+y) = x*subringIdentity D x+y*subringIdentity D y := by
      simp only [subringIdentity]
      rw [map_add D x y]
      field_simp
    apply cancel
    rw [← Valuation.map_mul, e1]
    refine Valuation.map_add_le w ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb hL47
    · rw [Valuation.map_mul]; exact mul_le_mul' hyb hL37
  have hL50: w (subringIdentity D (1+(x+y))) ≤ M := by
    have e2: (1+(x+y))*subringIdentity D (1+(x+y)) = (x+y)*subringIdentity D (x+y) := by
      simp only [subringIdentity]
      rw [map_add D 1 (x+y), Derivation.map_one_eq_zero, zero_add]
      field_simp
    have h3 := congrArg w e2
    rw [Valuation.map_mul w (1+(x+y)), hP, one_mul, Valuation.map_mul] at h3
    rw [h3]
    calc w (x+y)*w (subringIdentity D (x+y)) ≤ 1*M := mul_le_mul' hb1.le hL57
      _ = M := one_mul M
  have hL131: ∀ g, g ≠ 0 → w (subringIdentity D g) ≤ M → w (x*jjImpl D δ x g) ≤ w (x+y)*M →
      w (y*jjImpl D δ y g) ≤ w (x+y)*M → w (jjImpl D δ (x+y) g) ≤ M := by
    intro g hg hL80 h1 h3
    apply cancel
    rw [← Valuation.map_mul]
    have s := w198465 D w δ hap h2 g x y hx hy hL12
    rw [← hb] at s
    have e: (x+y)*jjImpl D δ (x+y) g = ((x+y)*jjImpl D δ (x+y) g - x*jjImpl D δ x g -
        y*jjImpl D δ y g)+x*jjImpl D δ x g+y*jjImpl D δ y g := by ring
    rw [e]
    refine Valuation.map_add_le w (Valuation.map_add_le w (s.trans ?_) h1) h3
    exact mul_le_mul' le_rfl hL80
  have hL230: w (jjImpl D δ (x+y) x) ≤ M := by
    refine hL131 x hx hL47 ?_ ?_
    · rw [w547274 x, mul_zero, map_zero]; exact zero_le
    · rw [hL114 x y, Valuation.map_mul, Valuation.map_neg]; exact mul_le_mul' hyb hL62
  have hL231: w (jjImpl D δ (x+y) y) ≤ M := by
    refine hL131 y hy hL37 ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb hL62
    · rw [w547274 y, mul_zero, map_zero]; exact zero_le
  have hL208: ∀ g, g ≠ 0 → w (subringIdentity D g) ≤ M → w (jjImpl D δ (x+y) g) ≤ M →
      w (jjImpl D δ (1+(x+y)) g) ≤ M := by
    intro g hg hL80 hbg
    have s := hshift (x+y) g hL12 hg hb1.le
    have e: (1+(x+y))*jjImpl D δ (1+(x+y)) g = ((1+(x+y))*jjImpl D δ (1+(x+y)) g -
        (x+y)*jjImpl D δ (x+y) g)+(x+y)*jjImpl D δ (x+y) g := by ring
    have h3 := congrArg w e
    rw [Valuation.map_mul w (1+(x+y)), hP, one_mul] at h3
    rw [h3]
    refine Valuation.map_add_le w (s.trans hL80) ?_
    rw [Valuation.map_mul]
    calc w (x+y)*w (jjImpl D δ (x+y) g) ≤ 1*M := mul_le_mul' hb1.le hbg
      _ = M := one_mul M
  refine ⟨hL12, hP0, hP, hL57, hL50, ?_, ?_, ?_, ?_⟩
  · rw [hL114 (x+y) x, Valuation.map_neg]; exact hL230
  · rw [hL114 (x+y) y, Valuation.map_neg]; exact hL231
  · rw [hL114 (1+(x+y)) x, Valuation.map_neg]; exact hL208 x hx hL47 hL230
  · rw [hL114 (1+(x+y)) y, Valuation.map_neg]; exact hL208 y hy hL37 hL231
theorem w972121: v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y: F, x ≠ 0 → y ≠ 0 →
    w (natDegreeIdentity D δ q (-y) (-x) - (natDegreeIdentity D δ q x y+subringIdentity D x^2+subringIdentity D y^2)) ≤
      w 2*max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y)))^2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q w503105 hap hfr x y hx hy
  have hL' := hL K F D u hu w δ q w503105 hap hfr
  have h2: (2: F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  obtain ⟨halt, -, hmul, hneg, -⟩ := w397394 D w δ hap h2
  set M := max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) with hM
  have hm1: (-1: F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hnx: -x ≠ 0 := neg_ne_zero.2 hx
  have hom: subringIdentity D (-x) = subringIdentity D x := by simp only [subringIdentity, map_neg, neg_div_neg_eq]
  have hom1: subringIdentity D (-1: F) = 0 := by simp [subringIdentity]
  have hL62: w (jjImpl D δ x y) ≤ M := le_max_left _ _
  have hL47: w (subringIdentity D x) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hL37: w (subringIdentity D y) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsym: ∀ g h: F, natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
    intro g h
    simp only [natDegreeIdentity]
    rw [halt g h]
    ring
  have hL373: w (jjImpl D δ (-x) y) ≤ M := by
    have e: jjImpl D δ (-x) y = (jjImpl D δ ((-1)*x) y - jjImpl D δ (-1) y - jjImpl D δ x y) +
        jjImpl D δ (-1) y+jjImpl D δ x y := by rw [neg_one_mul]; ring
    rw [e]
    refine (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) hL62)
    · exact (hmul (-1) x y hm1 hx hy).trans hL37
    · exact (hneg y hy).trans hL37
  have s1: size D w δ (-1) (-x) ≤ M := by
    refine max_le ((hneg (-x) hnx).trans ?_) (max_le ?_ ?_)
    · rw [hom]; exact hL47
    · rw [hom1, map_zero]; exact zero_le
    · rw [hom]; exact hL47
  have s2: size D w δ y (-x) ≤ M := by
    refine max_le ?_ (max_le hL37 ?_)
    · rw [halt (-x) y, Valuation.map_neg]; exact hL373
    · rw [hom]; exact hL47
  have hL63: size D w δ (-1) y ≤ M := by
    refine max_le ((hneg y hy).trans hL37) (max_le ?_ hL37)
    rw [hom1, map_zero]; exact zero_le
  have hL117: size D w δ x y ≤ M := le_rfl
  have e1 := (hL' (-1) (-x) y hm1 hnx hy).1
  have e2 := (hL' (-1) (-x) y hm1 hnx hy).2.1
  have w694113 := (hL' (-1) y x hm1 hy hx).1
  have hL17 := (hL' (-1) y x hm1 hy hx).2.1
  have w747348: w (natDegreeIdentity D δ q ((-1)*y) (-x) - natDegreeIdentity D δ q (-1) (-x) - natDegreeIdentity D δ q y (-x)) ≤
      w 2*M^2 := e1.trans (by gcongr; exact max_le s1 s2)
  have hL1: w (natDegreeIdentity D δ q (-1) (-x) - subringIdentity D (-x)^2) ≤ w 2*M^2 := by
    refine e2.trans ?_
    rw [hom]
    gcongr
  have hL75: w (natDegreeIdentity D δ q ((-1)*x) y - natDegreeIdentity D δ q (-1) y - natDegreeIdentity D δ q x y) ≤ w 2*M^2 :=
    w694113.trans (by gcongr; exact max_le hL63 hL117)
  have hL196: w (natDegreeIdentity D δ q (-1) y - subringIdentity D y^2) ≤ w 2*M^2 := hL17.trans (by gcongr)
  have key: natDegreeIdentity D δ q (-y) (-x) - (natDegreeIdentity D δ q x y+subringIdentity D x^2+subringIdentity D y^2) =
      ((natDegreeIdentity D δ q ((-1)*y) (-x) - natDegreeIdentity D δ q (-1) (-x) - natDegreeIdentity D δ q y (-x)) +
        (natDegreeIdentity D δ q (-1) (-x) - subringIdentity D (-x)^2)) +
      ((natDegreeIdentity D δ q ((-1)*x) y - natDegreeIdentity D δ q (-1) y - natDegreeIdentity D δ q x y) +
        (natDegreeIdentity D δ q (-1) y - subringIdentity D y^2)) := by
    rw [neg_one_mul, neg_one_mul, hom, hsym y (-x)]
    ring
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ w747348 hL1) (Valuation.map_add_le _ hL75 hL196)
theorem w566757 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F) (hg: g ≠ 0): subringIdentity D g⁻¹ = -subringIdentity D g := by
  simp only [subringIdentity, Derivation.leibniz_inv, smul_eq_mul]
  field_simp
theorem w062530 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g*h) = subringIdentity D g+subringIdentity D h := by
  simp only [subringIdentity, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring
theorem w944360: v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y: F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x+y) = max (w x) (w y) →
    w (natDegreeIdentity D δ q (y / (1+(x+y))) (x / (1+(x+y))) - (natDegreeIdentity D δ q x y -
      natDegreeIdentity D δ q x (1+(x+y)) - natDegreeIdentity D δ q y (1+(x+y))+subringIdentity D (1+(x+y))^2)) ≤
      w 2*max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y)))^2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have hL3: (2: F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨-, hP0, -, -, hL50, -, -, w882803, w560019⟩ :=
    w722667 D w δ hap hL3 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, w547274, hL18, -, -⟩ := w397394 D w δ hap hL3
  obtain ⟨-, hinv, -⟩ := w387980 D w δ hap hL3
  obtain ⟨hsym, -, -, hL239⟩ := w965704 hL K F D u hu w δ q h2 hap hfr
  have hL' := hL K F D u hu w δ q h2 hap hfr
  rw [div_eq_mul_inv, div_eq_mul_inv]
  set P := 1+(x+y) with w799076
  set M := max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) with hM
  have hPi: P⁻¹ ≠ 0 := inv_ne_zero hP0
  have hL386: x*P⁻¹ ≠ 0 := mul_ne_zero hx hPi
  have hL14: w (subringIdentity D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have hL27: w (subringIdentity D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have hL133: w (jjImpl D δ x y) ≤ M := le_max_left _ _
  have hL66: w (subringIdentity D P⁻¹) ≤ M := by
    rw [w566757 D P hP0, Valuation.map_neg]
    exact hL50
  have hL267: w (subringIdentity D (x*P⁻¹)) ≤ M := by
    rw [w062530 D x P⁻¹ hx hPi]
    exact Valuation.map_add_le _ hL14 hL66
  have hL216: w (jjImpl D δ P y) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact w560019
  have hL213: w (jjImpl D δ P x) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact w882803
  have hL209: w (jjImpl D δ P⁻¹ y) ≤ M := by
    have e: jjImpl D δ P⁻¹ y = (jjImpl D δ P⁻¹ y+jjImpl D δ P y) - jjImpl D δ P y := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P y hP0 hy).trans hL27) hL216
  have hL399: w (jjImpl D δ P⁻¹ x) ≤ M := by
    have e: jjImpl D δ P⁻¹ x = (jjImpl D δ P⁻¹ x+jjImpl D δ P x) - jjImpl D δ P x := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P x hP0 hx).trans hL14) hL213
  have hL222: w (jjImpl D δ x P⁻¹) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hL399
  have hL282: w (jjImpl D δ P⁻¹ P⁻¹) ≤ M := by
    rw [w547274, map_zero]
    exact zero_le
  have hL378: w (jjImpl D δ (x*P⁻¹) y) ≤ M := by
    have e: jjImpl D δ (x*P⁻¹) y = (jjImpl D δ (x*P⁻¹) y - jjImpl D δ x y - jjImpl D δ P⁻¹ y) +
        jjImpl D δ x y+jjImpl D δ P⁻¹ y := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((hL18 x P⁻¹ y hx hPi hy).trans hL27) hL133) hL209
  have hL424: w (jjImpl D δ y (x*P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hL378
  have hL317: w (jjImpl D δ (x*P⁻¹) P⁻¹) ≤ M := by
    have e: jjImpl D δ (x*P⁻¹) P⁻¹ = (jjImpl D δ (x*P⁻¹) P⁻¹ - jjImpl D δ x P⁻¹ - jjImpl D δ P⁻¹ P⁻¹) +
        jjImpl D δ x P⁻¹+jjImpl D δ P⁻¹ P⁻¹ := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((hL18 x P⁻¹ P⁻¹ hx hPi hPi).trans hL66) hL222) hL282
  have hL411: w (jjImpl D δ P⁻¹ (x*P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hL317
  have hL30: ∀ g h: F, w (jjImpl D δ g h) ≤ M → w (subringIdentity D g) ≤ M → w (subringIdentity D h) ≤ M →
      size D w δ g h ≤ M := fun g h a b c => max_le a (max_le b c)
  have hsq: ∀ a b: Γ, a ≤ M → b ≤ M → w 2*max a b^2 ≤ w 2*M^2 :=
    fun a b ha hb => mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have w747348 := ((hL' y (x*P⁻¹) P⁻¹ hy hL386 hPi).1).trans
    (hsq _ _ (hL30 _ _ hL424 hL27 hL267) (hL30 _ _ hL411 hL66 hL267))
  have hL1 := ((hL' x y P⁻¹ hx hy hPi).1).trans
    (hsq _ _ (hL30 _ _ hL133 hL14 hL27) (hL30 _ _ hL209 hL66 hL27))
  have hL75 := ((hL' x P⁻¹ P⁻¹ hx hPi hPi).1).trans
    (hsq _ _ (hL30 _ _ hL222 hL14 hL66) (hL30 _ _ hL282 hL66 hL66))
  have hL196 := (hL239 P y hP0 hy).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (hL30 _ _ hL216 hL50 hL27) 2))
  have hL382 := (hL239 P x hP0 hx).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (hL30 _ _ hL213 hL50 hL14) 2))
  have hL338 := ((hL' P⁻¹ P⁻¹ P⁻¹ hPi hPi hPi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' hL66 2))
  have hL352: subringIdentity D P⁻¹^2 = subringIdentity D P^2 := by rw [w566757 D P hP0, neg_sq]
  have key: natDegreeIdentity D δ q (y*P⁻¹) (x*P⁻¹) -
      (natDegreeIdentity D δ q x y - natDegreeIdentity D δ q x P - natDegreeIdentity D δ q y P+subringIdentity D P^2) =
      (natDegreeIdentity D δ q (y*P⁻¹) (x*P⁻¹) - natDegreeIdentity D δ q y (x*P⁻¹) - natDegreeIdentity D δ q P⁻¹ (x*P⁻¹)) +
      (natDegreeIdentity D δ q (x*P⁻¹) y - natDegreeIdentity D δ q x y - natDegreeIdentity D δ q P⁻¹ y) +
      (natDegreeIdentity D δ q (x*P⁻¹) P⁻¹ - natDegreeIdentity D δ q x P⁻¹ - natDegreeIdentity D δ q P⁻¹ P⁻¹) +
      (natDegreeIdentity D δ q P⁻¹ y+natDegreeIdentity D δ q P y)+(natDegreeIdentity D δ q P⁻¹ x+natDegreeIdentity D δ q P x) +
      (natDegreeIdentity D δ q P⁻¹ P⁻¹ - subringIdentity D P⁻¹^2) := by
    linear_combination hsym y (x*P⁻¹)+hsym P⁻¹ (x*P⁻¹)+hsym x P⁻¹ - hsym P y -
      hsym P x+hL352
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ w747348 hL1) hL75) hL196) hL382) hL338
theorem w483832 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0)
    (L1: ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      w (natDegreeIdentity D δ q (g*g') h - natDegreeIdentity D δ q g h - natDegreeIdentity D δ q g' h) ≤
        w 2*max (size D w δ g h) (size D w δ g' h)^2)
    (hL128: ∀ g h: F, g ≠ 0 → h ≠ 0 → w h ≤ 1 → w (1+h) = 1 →
      w ((1+h)^2*natDegreeIdentity D δ q g (1+h) - h^2*natDegreeIdentity D δ q g h -
        h*subringIdentity D g*(subringIdentity D h - subringIdentity D g)) ≤
        w 2*max (w (jjImpl D δ g (1+h))) (w (subringIdentity D g))*w (subringIdentity D g))
    (hL129: ∀ g h: F, g ≠ 0 → h ≠ 0 → w (natDegreeIdentity D δ q g h) ≤ size D w δ g h^2)
    (hL130: ∀ g h: F, g ≠ 0 → h ≠ 0 →
      w (natDegreeIdentity D δ q g⁻¹ h+natDegreeIdentity D δ q g h) ≤ w 2*size D w δ g h^2)
    (hL140: ∀ g h: F, g ≠ 0 → h ≠ 0 → w (jjImpl D δ g⁻¹ h+jjImpl D δ g h) ≤ w (subringIdentity D h))
    (g x y: F) (hg: g ≠ 0) (hx: x ≠ 0) (hy: y ≠ 0) (hxy: x+y ≠ 0)
    (hyx: w y ≤ w x) (hb: w (x+y) = w x) :
    w ((x+y)^2*natDegreeIdentity D δ q g (x+y) - x^2*natDegreeIdentity D δ q g x -
      y^2*natDegreeIdentity D δ q g y - x*y*subringIdentity D g*(subringIdentity D x+subringIdentity D y+subringIdentity D g)) ≤
      w 2*w x^2*max (max (w (jjImpl D δ g x)) (w (jjImpl D δ g y)))
        (max (w (subringIdentity D g)) (max (w (subringIdentity D x)) (w (subringIdentity D y))))^2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = max (max (w (jjImpl D δ g x)) (w (jjImpl D δ g y)))
      (max (w (subringIdentity D g)) (max (w (subringIdentity D x)) (w (subringIdentity D y)))) := ⟨_, rfl⟩
  rw [← hS]
  have sjx: w (jjImpl D δ g x) ≤ S := hS ▸ le_max_of_le_left (le_max_left _ _)
  have hL269: w (jjImpl D δ g y) ≤ S := hS ▸ le_max_of_le_left (le_max_right _ _)
  have hL48: w (subringIdentity D g) ≤ S := hS ▸ le_max_of_le_right (le_max_left _ _)
  have hL116: w (subringIdentity D x) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hL244: w (subringIdentity D y) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have anti: ∀ a b: F, jjImpl D δ a b = -jjImpl D δ b a := fun a b => by
    unfold jjImpl symbol
    ring
  have sym: ∀ a b: F, natDegreeIdentity D δ q a b = natDegreeIdentity D δ q b a := fun a b => by
    unfold natDegreeIdentity
    rw [anti a b]
    ring
  have hL97: ∀ a b: F, w (jjImpl D δ a b) = w (jjImpl D δ b a) := fun a b => by
    rw [anti, Valuation.map_neg]
  obtain ⟨-, -, hL381, -, hL401⟩ := w397394 D w δ hap h2
  obtain ⟨t, ht⟩ : ∃ t, t = y*x⁻¹ := ⟨_, rfl⟩
  have hL182: y = x*t := by
    rw [ht]
    field_simp
  have hL274: t ≠ 0 := by
    rw [ht]
    exact mul_ne_zero hy (inv_ne_zero hx)
  have hx0: 0 < w x := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hxt: x*(1+t) = x+y := by
    rw [hL182]
    ring
  have h1t: 1+t ≠ 0 := by
    intro h
    apply hxy
    rw [← hxt, h, mul_zero]
  have wt: w t ≤ 1 := by
    have h: w x*w t ≤ w x*1 := by
      rw [← map_mul, ← hL182, mul_one]
      exact hyx
    exact le_of_mul_le_mul_left h hx0
  have hL198: w (1+t) = 1 := by
    have h: w x*w (1+t) = w x*1 := by
      rw [← map_mul, hxt, hb, mul_one]
    exact mul_left_cancel₀ (ne_of_gt hx0) h
  have hL263: subringIdentity D t = subringIdentity D y - subringIdentity D x := by
    rw [ht, ← div_eq_mul_inv, w423579 D hy hx]
    rfl
  have oinv: subringIdentity D x⁻¹ = -subringIdentity D x := by
    rw [← one_div, w423579 D one_ne_zero hx, Derivation.map_one_eq_zero]
    unfold subringIdentity
    ring
  have hL369: w (subringIdentity D t) ≤ S := by
    rw [hL263]
    exact Valuation.map_sub_le _ hL244 hL116
  have hL306: w (subringIdentity D (1+t)) ≤ S := by
    have e: subringIdentity D (1+t) = t*subringIdentity D t / (1+t) := by
      unfold subringIdentity
      rw [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
    rw [e, map_div₀, hL198, div_one, map_mul]
    exact (mul_le_mul' wt hL369).trans (one_mul S).le
  have hL250: w (jjImpl D δ x⁻¹ g) ≤ S := by
    have e: jjImpl D δ x⁻¹ g = (jjImpl D δ x⁻¹ g+jjImpl D δ x g) - jjImpl D δ x g := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hL140 x g hx hg).trans hL48) (by rw [hL97]; exact sjx)
  have hL333: w (jjImpl D δ t g) ≤ S := by
    have e: jjImpl D δ t g = (jjImpl D δ (y*x⁻¹) g - jjImpl D δ y g - jjImpl D δ x⁻¹ g) +
        jjImpl D δ y g+jjImpl D δ x⁻¹ g := by
      rw [ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) hL250
    · exact (hL381 y x⁻¹ g hy (inv_ne_zero hx) hg).trans hL48
    · rw [hL97]
      exact hL269
  have hL275: w (jjImpl D δ (1+t) g) ≤ S := by
    have e: (1+t)*jjImpl D δ (1+t) g =
        ((1+t)*jjImpl D δ (1+t) g - t*jjImpl D δ t g)+t*jjImpl D δ t g := by ring
    have h := congrArg w e
    rw [map_mul, hL198, one_mul] at h
    rw [h]
    refine Valuation.map_add_le _ ((hL401 t g hL274 hg wt).trans hL48) ?_
    rw [map_mul]
    exact (mul_le_mul' wt hL333).trans (one_mul S).le
  have hL310: size D w δ x g ≤ S := max_le (by rw [hL97]; exact sjx) (max_le hL116 hL48)
  have hL295: size D w δ (1+t) g ≤ S := max_le hL275 (max_le hL306 hL48)
  have hL294: size D w δ y g ≤ S := max_le (by rw [hL97]; exact hL269) (max_le hL244 hL48)
  have hL372: size D w δ x⁻¹ g ≤ S :=
    max_le hL250 (max_le (by rw [oinv, Valuation.map_neg]; exact hL116) hL48)
  have hL427: size D w δ g x ≤ S := max_le sjx (max_le hL48 hL116)
  have hL350: w (natDegreeIdentity D δ q g (x+y) - natDegreeIdentity D δ q g x - natDegreeIdentity D δ q g (1+t)) ≤
      w 2*S^2 := by
    have h := L1 x g (1+t) hx hg h1t
    rw [hxt, sym (x+y) g, sym x g, sym (1+t) g] at h
    refine h.trans ?_
    gcongr
    exact max_le hL310 hL295
  have hL316: w ((1+t)^2*natDegreeIdentity D δ q g (1+t) - t^2*natDegreeIdentity D δ q g t -
      t*subringIdentity D g*(subringIdentity D y - subringIdentity D x - subringIdentity D g)) ≤ w 2*S^2 := by
    have h := hL128 g t hg hL274 wt hL198
    rw [hL263] at h
    refine h.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
    exact max_le (by rw [hL97]; exact hL275) hL48
  have hL331: w (natDegreeIdentity D δ q g t - natDegreeIdentity D δ q g y+natDegreeIdentity D δ q g x) ≤ w 2*S^2 := by
    have e: natDegreeIdentity D δ q g t - natDegreeIdentity D δ q g y+natDegreeIdentity D δ q g x =
        (natDegreeIdentity D δ q (y*x⁻¹) g - natDegreeIdentity D δ q y g - natDegreeIdentity D δ q x⁻¹ g) +
        (natDegreeIdentity D δ q x⁻¹ g+natDegreeIdentity D δ q x g) := by
      rw [sym (y*x⁻¹) g, sym y g, sym x⁻¹ g, sym x g, ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ ((L1 y g x⁻¹ hy hg (inv_ne_zero hx)).trans ?_)
      ((hL130 x g hx hg).trans ?_)
    · gcongr
      exact max_le hL294 hL372
    · gcongr
  have hL343: w (natDegreeIdentity D δ q g x - subringIdentity D g*subringIdentity D x - subringIdentity D g^2) ≤ S^2 := by
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · exact (hL129 g x hg hx).trans (by gcongr)
    · rw [map_mul, sq]
      exact mul_le_mul' hL48 hL116
    · rw [map_pow]
      gcongr
  have key: (x+y)^2*natDegreeIdentity D δ q g (x+y) - x^2*natDegreeIdentity D δ q g x -
      y^2*natDegreeIdentity D δ q g y - x*y*subringIdentity D g*(subringIdentity D x+subringIdentity D y+subringIdentity D g) =
      (x+y)^2*(natDegreeIdentity D δ q g (x+y) - natDegreeIdentity D δ q g x - natDegreeIdentity D δ q g (1+t)) +
      x^2*((1+t)^2*natDegreeIdentity D δ q g (1+t) - t^2*natDegreeIdentity D δ q g t -
        t*subringIdentity D g*(subringIdentity D y - subringIdentity D x - subringIdentity D g)) +
      y^2*(natDegreeIdentity D δ q g t - natDegreeIdentity D δ q g y+natDegreeIdentity D δ q g x) +
      2*x*y*(natDegreeIdentity D δ q g x - subringIdentity D g*subringIdentity D x - subringIdentity D g^2) := by
    linear_combination (natDegreeIdentity D δ q g (1+t)*(2*x+x*t+y) -
      natDegreeIdentity D δ q g t*(y+x*t) - x*subringIdentity D g*(subringIdentity D y - subringIdentity D x - subringIdentity D g))*hL182
  rw [key]
  have ac: ∀ a: Γ, w x^2*(w 2*a) = w 2*w x^2*a := fun a => by
    rw [mul_left_comm, mul_assoc]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow, hb, ← ac]
    exact mul_le_mul' le_rfl hL350
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' le_rfl hL316
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' (pow_le_pow_left' hyx 2) hL331
  · rw [map_mul, map_mul, map_mul, sq (w x), ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hyx) hL343
theorem w627185: v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ g x y: F, g ≠ 0 → x ≠ 0 →
    y ≠ 0 → x+y ≠ 0 → w (x+y) = max (w x) (w y) →
    w ((x+y)^2*natDegreeIdentity D δ q g (x+y) - x^2*natDegreeIdentity D δ q g x - y^2*natDegreeIdentity D δ q g y -
      x*y*subringIdentity D g*(subringIdentity D x+subringIdentity D y+subringIdentity D g)) ≤
      w 2*w (x+y)^2*max (max (w (jjImpl D δ g x)) (w (jjImpl D δ g y)))
        (max (w (subringIdentity D g)) (max (w (subringIdentity D x)) (w (subringIdentity D y))))^2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q w258490 hap hfr g x y hg hx hy hxy hb
  have h2: (2: F) ≠ 0 := by
    have h: algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have L := hL K F D u hu w δ q w258490 hap hfr
  obtain ⟨-, hL129, -, hL130⟩ := w965704 hL K F D u hu w δ q w258490 hap hfr
  obtain ⟨-, hL140, -⟩ := w387980 D w δ hap h2
  have L1 := fun a b c (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) => (L a b c ha hb hc).1
  have hL128 := fun a b (ha: a ≠ 0) (hb: b ≠ 0) => (L a b a ha hb ha).2.2.2
  rcases le_total (w y) (w x) with hyx | hxy'
  · rw [hb, max_eq_left hyx]
    exact w483832 D w δ q hap h2 L1 hL128 hL129 hL130 hL140 g x y hg hx hy hxy hyx
      (hb.trans (max_eq_left hyx))
  · have h := w483832 D w δ q hap h2 L1 hL128 hL129 hL130 hL140 g y x hg hy hx
      (by rwa [add_comm]) hxy' (by rw [add_comm, hb, max_eq_right hxy'])
    rw [add_comm y x] at h
    rw [hb, max_eq_right hxy', max_comm (w (jjImpl D δ g x)), max_comm (w (subringIdentity D x))]
    refine le_of_eq_of_le ?_ h
    congr 1
    ring
theorem w817762: v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y g: F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x+y) = max (w x) (w y) → (g = x ∨ g = y) →
    w ((1+(x+y))^2*natDegreeIdentity D δ q g (1+(x+y)) - (x^2*natDegreeIdentity D δ q g x +
      y^2*natDegreeIdentity D δ q g y+x*y*subringIdentity D g*(subringIdentity D x+subringIdentity D y+subringIdentity D g)) -
      (x+y)*subringIdentity D g*(subringIdentity D (x+y) - subringIdentity D g)) ≤
      w 2*max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y)))^2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y g hx hy hx1 hy1 hb hg
  have hL3: (2: F) ≠ 0 := by
    have h: (algebraMap K F) 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  obtain ⟨hL12, -, hP1, -, -, -, -, w882803, w560019⟩ :=
    w722667 D w δ hap hL3 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, w547274, -⟩ := w397394 D w δ hap hL3
  set M := max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) with w357003
  have hL47: w (subringIdentity D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have hL37: w (subringIdentity D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have hL62: w (jjImpl D δ x y) ≤ M := le_max_left _ _
  have hg0: g ≠ 0 := by rcases hg with rfl | rfl <;> assumption
  have hL80: w (subringIdentity D g) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have hL379: w (jjImpl D δ g (1+(x+y))) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have hbw: w (x+y) ≤ 1 := hb ▸ max_le hx1.le hy1.le
  have hA := ((hL K F D u hu w δ q h2 hap hfr g (x+y) g hg0 hL12 hg0).2.2.2 hbw hP1).trans
    (show w 2*max (w (jjImpl D δ g (1+(x+y)))) (w (subringIdentity D g))*w (subringIdentity D g) ≤ w 2*M^2 by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul' (mul_le_mul' le_rfl (max_le hL379 hL80)) hL80)
  have hS: max (max (w (jjImpl D δ g x)) (w (jjImpl D δ g y)))
      (max (w (subringIdentity D g)) (max (w (subringIdentity D x)) (w (subringIdentity D y)))) ≤ M := by
    refine max_le (max_le ?_ ?_) (max_le hL80 (max_le hL47 hL37))
    · rcases hg with rfl | rfl
      · rw [w547274, map_zero]; exact zero_le
      · rw [hanti, Valuation.map_neg]; exact hL62
    · rcases hg with rfl | rfl
      · exact hL62
      · rw [w547274, map_zero]; exact zero_le
  have hB := (w627185 hL K F D u hu w δ q h2 hap hfr g x y hg0 hx hy hL12 hb).trans
    (show w 2*w (x+y)^2*max (max (w (jjImpl D δ g x)) (w (jjImpl D δ g y)))
        (max (w (subringIdentity D g)) (max (w (subringIdentity D x)) (w (subringIdentity D y))))^2 ≤ w 2*M^2 by
      calc _ ≤ w 2*1*M^2 := by
            gcongr
            exact pow_le_one' hbw 2
        _ = w 2*M^2 := by rw [mul_one])
  have e: (1+(x+y))^2*natDegreeIdentity D δ q g (1+(x+y)) - (x^2*natDegreeIdentity D δ q g x +
      y^2*natDegreeIdentity D δ q g y+x*y*subringIdentity D g*(subringIdentity D x+subringIdentity D y+subringIdentity D g)) -
      (x+y)*subringIdentity D g*(subringIdentity D (x+y) - subringIdentity D g) =
      ((1+(x+y))^2*natDegreeIdentity D δ q g (1+(x+y)) - (x+y)^2*natDegreeIdentity D δ q g (x+y) -
        (x+y)*subringIdentity D g*(subringIdentity D (x+y) - subringIdentity D g)) +
      ((x+y)^2*natDegreeIdentity D δ q g (x+y) - x^2*natDegreeIdentity D δ q g x - y^2*natDegreeIdentity D δ q g y -
        x*y*subringIdentity D g*(subringIdentity D x+subringIdentity D y+subringIdentity D g)) := by ring
  show w _ ≤ w 2*M^2
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hA hB)
theorem w413330 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {a c: F} (ha: a ≠ 0) (hc: c ≠ 0) :
    subringIdentity D (a / c) = subringIdentity D a - subringIdentity D c :=
  w423579 D ha hc
theorem w729374 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w389903 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g: F} (hg: g ≠ 0): subringIdentity D (1 / g) = -subringIdentity D g := by
  rw [w413330 D one_ne_zero hg]
  unfold subringIdentity
  simp
theorem w935626 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g: F} (hg: g ≠ 0): g*subringIdentity D g = D g := by
  unfold subringIdentity
  field_simp
theorem w380998 {F: Type} [Field F]
    (x y hL25 hL23 w289015 hL125 N hL107 hL104 hL207 hL210 w907862 w593085 w468428: F)
    (hP: 1+(x+y) ≠ 0) (hs: x+y ≠ 0)
    (hL50: (1+(x+y))*w289015 = x*hL25+y*hL23) (hL202: (x+y)*hL125 = x*hL25+y*hL23)
    (hyx: w468428 = N) :
    x*hL107 / (-(1+(x+y)))^2+hL23*(hL25 - hL23+w289015) / -(1+(x+y)) -
      (x*hL104+(hL23 - w289015)*(hL25 - hL23 + -w289015)) =
    -(2*(hL23*(hL25 - hL23)*(1+y) / (1+(x+y))^2))
      - 2*(x*(N*(x*y+x+y) - hL25^2*(x*y+1)+hL25*hL23*(y+2)
        - hL23^2*(x*y+y+2)) / (1+(x+y))^2)
      + x / (1+(x+y))^2*(hL107 - (N+hL25^2+hL23^2))
      - x*(hL104 - (N - w907862 - w593085+w289015^2))
      + x / (1+(x+y))^2*((1+(x+y))^2*w907862 - (x^2*hL207+y^2*N
        + x*y*hL25*(hL25+hL23+hL25)) - (x+y)*hL25*(hL125 - hL25))
      + x / (1+(x+y))^2*((1+(x+y))^2*w593085 - (x^2*w468428+y^2*hL210
        + x*y*hL23*(hL25+hL23+hL23)) - (x+y)*hL23*(hL125 - hL23))
      + x^3 / (1+(x+y))^2*(hL207 - hL25^2)
      + x*y^2 / (1+(x+y))^2*(hL210 - hL23^2) := by
  have e1: w289015 = (x*hL25+y*hL23) / (1+(x+y)) := by
    rw [eq_div_iff hP]; linear_combination hL50
  have e2: hL125 = (x*hL25+y*hL23) / (x+y) := by
    rw [eq_div_iff hs]; linear_combination hL202
  subst hyx
  rw [e1, e2]
  have hn: -(1+(x+y)) ≠ 0 := neg_ne_zero.mpr hP
  field_simp
  ring
theorem w484905 {a s e c m t: Γ} (ha: a ≤ s) (he: e ≤ c*m)
    (ht: c*(s*m) ≤ t): a*e ≤ t :=
  calc a*e ≤ s*(c*m) := mul_le_mul' ha he
    _ = c*(s*m) := mul_left_comm _ _ _
    _ ≤ t := ht
theorem w902918: v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y r: F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x+y) = max (w x) (w y) → 1+x+y+r = 0 →
    w ((x*natDegreeIdentity D δ q (-y) (-x) / r^2+subringIdentity D y*(subringIdentity D (x / y)+subringIdentity D r) / r) -
      (x*natDegreeIdentity D δ q (-y / r) (-x / r)+subringIdentity D (y / r)*(subringIdentity D (x / y)+subringIdentity D (1 / r)))) ≤
      w 2*max (w (subringIdentity D y)*w (subringIdentity D x - subringIdentity D y)) (w x*max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y)))^2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y r hx hy hx1 hy1 hb hr
  obtain ⟨hsym, hN, -, -⟩ := w965704 hL K F D u hu w δ q h2 hap hfr
  have hD := w972121 hL K F D u hu w δ q h2 hap hfr x y hx hy
  have hE := w944360 hL K F D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have hL417 := w817762 hL K F D u hu w δ q h2 hap hfr x y x hx hy hx1 hy1 hb (Or.inl rfl)
  have hL332 := w817762 hL K F D u hu w δ q h2 hap hfr x y y hx hy hx1 hy1 hb (Or.inr rfl)
  have hL362 := (hL K F D u hu w δ q h2 hap hfr x x x hx hx hx).2.2.1
  have hL329 := (hL K F D u hu w δ q h2 hap hfr y y y hy hy hy).2.2.1
  have hNM: w (natDegreeIdentity D δ q x y) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y)))^2 :=
    hN x y hx hy
  set M := max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) with hM
  have hxy1: w (x+y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hP1: w (1+(x+y)) = 1 := Valuation.map_one_add_of_lt w hxy1
  have hP0: 1+(x+y) ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have hs0: x+y ≠ 0 := fun h => by
    rw [h, map_zero] at hb
    exact hx ((Valuation.zero_iff w).1
      (le_antisymm ((le_max_left (w x) (w y)).trans hb.symm.le) zero_le))
  obtain rfl: r = -(1+(x+y)) := by linear_combination hr
  have hL262: -(1+(x+y)) ≠ 0 := neg_ne_zero.mpr hP0
  rw [neg_div_neg_eq y, neg_div_neg_eq x, w413330 D hy hL262,
    w389903 D hL262, w729374, w413330 D hx hy]
  have hL50: (1+(x+y))*subringIdentity D (1+(x+y)) = x*subringIdentity D x+y*subringIdentity D y := by
    rw [w935626 D hP0, w935626 D hx, w935626 D hy,
      map_add, map_add, Derivation.map_one_eq_zero, zero_add]
  have hL202: (x+y)*subringIdentity D (x+y) = x*subringIdentity D x+y*subringIdentity D y := by
    rw [w935626 D hs0, w935626 D hx, w935626 D hy,
      map_add]
  rw [w380998 x y (subringIdentity D x) (subringIdentity D y) (subringIdentity D (1+(x+y))) (subringIdentity D (x+y))
    (natDegreeIdentity D δ q x y) (natDegreeIdentity D δ q (-y) (-x))
    (natDegreeIdentity D δ q (y / (1+(x+y))) (x / (1+(x+y)))) (natDegreeIdentity D δ q x x) (natDegreeIdentity D δ q y y)
    (natDegreeIdentity D δ q x (1+(x+y))) (natDegreeIdentity D δ q y (1+(x+y))) (natDegreeIdentity D δ q y x)
    hP0 hs0 hL50 hL202 (hsym y x)]
  have hwx: w x ≤ 1 := hx1.le
  have hwy: w y ≤ 1 := hy1.le
  have w503105: w 2 ≤ 1 := h2.le
  have hL14: w (subringIdentity D x) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL27: w (subringIdentity D y) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL77: w ((1+(x+y))^2) = 1 := by rw [Valuation.map_pow, hP1, one_pow]
  have hT: w 2*(w x*M^2) ≤
      w 2*max (w (subringIdentity D y)*w (subringIdentity D x - subringIdentity D y)) (w x*M^2) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have hL359: w (1+y) ≤ 1 := w.map_add_le w.map_one.le hwy
  have hsq: ∀ a b: F, w a ≤ M → w b ≤ M → w (a*b) ≤ M^2 := fun a b ha hb' => by
    rw [Valuation.map_mul, sq]; exact mul_le_mul' ha hb'
  have hL221: ∀ a: F, w a ≤ M → w (a^2) ≤ M^2 := fun a ha => by
    rw [sq]; exact hsq a a ha ha
  have hR: w (natDegreeIdentity D δ q x y*(x*y+x+y) - subringIdentity D x^2*(x*y+1) +
      subringIdentity D x*subringIdentity D y*(y+2) - subringIdentity D y^2*(x*y+y+2)) ≤ M^2 := by
    have i1Impl: w (x*y) ≤ 1 := by rw [Valuation.map_mul]; exact mul_le_one' hwx hwy
    refine w.map_sub_le (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one hNM (w.map_add_le (w.map_add_le i1Impl hwx) hwy)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hL221 _ hL14) (w.map_add_le i1Impl w.map_one.le)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hsq _ _ hL14 hL27) (w.map_add_le hwy w503105)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hL221 _ hL27) (w.map_add_le (w.map_add_le i1Impl hwy) w503105)
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_div, hL77, div_one, Valuation.map_mul,
      Valuation.map_mul]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' hL359).trans (le_max_left _ _))
  · rw [Valuation.map_mul, Valuation.map_div, hL77, div_one, Valuation.map_mul]
    exact le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hR)) hT
  · rw [Valuation.map_mul, Valuation.map_div, hL77, div_one]
    exact w484905 le_rfl hD hT
  · rw [Valuation.map_mul]
    exact w484905 le_rfl hE hT
  · rw [Valuation.map_mul, Valuation.map_div, hL77, div_one]
    exact w484905 le_rfl hL417 hT
  · rw [Valuation.map_mul, Valuation.map_div, hL77, div_one]
    exact w484905 le_rfl hL332 hT
  · rw [Valuation.map_mul, Valuation.map_div, hL77, div_one, Valuation.map_pow, pow_succ]
    exact w484905 (mul_le_of_le_one_left' (pow_le_one' hwx 2))
      (hL362.trans (mul_le_mul' le_rfl (pow_le_pow_left' hL14 2))) hT
  · rw [Valuation.map_mul, Valuation.map_div, hL77, div_one, Valuation.map_mul]
    exact w484905 (mul_le_of_le_one_right' (by
        rw [Valuation.map_pow]; exact pow_le_one' hwy 2))
      (hL329.trans (mul_le_mul' le_rfl (pow_le_pow_left' hL27 2))) hT
theorem w765114: Val fun D u w _ _ => pairedWronskianRatio D w u < maxWronskianRatio D w u → ¬ CondSuccCondition D w u →
    w (u 0) < maxCoordinateValuation w u → w (u 1) < maxCoordinateValuation w u → w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u →
    u 0 / u 3 ≠ 0 ∧ u 1 / u 3 ≠ 0 ∧ w (u 0 / u 3) < 1 ∧ w (u 1 / u 3) < 1 ∧
    w (u 0 / u 3+u 1 / u 3) = max (w (u 0 / u 3)) (w (u 1 / u 3)) ∧
    1+u 0 / u 3+u 1 / u 3+u 2 / u 3 = 0 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' hL4
  have hL176: u 3 ≠ 0 := hu.ne 3
  have hL139: w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hL176
  have hd: ∀ a: F, w (a / u 3) = w a / w (u 3) := fun a => map_div₀ w a (u 3)
  have hlt: ∀ a: F, w a < w (u 3) → w (a / u 3) < 1 := fun a ha => by
    rw [hd, div_lt_one₀ (zero_lt_iff.2 hL139)]
    exact ha
  have hmono: Monotone fun t: Γ => t / w (u 3) := fun s t hst => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul_left hst _
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hmax: w (u 0+u 1) = max (w (u 0)) (w (u 1)) := by
    have hle: w (u 0+u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    have hL365: w (u 0+u 1) < w (u 3) := by
      rw [hL4]
      exact lt_of_le_of_lt hle (max_lt h0 h1)
    have hL301: w (u 1) ≤ w (u 0+u 1) := by
      by_contra hc
      exact hN ⟨hnn, lt_of_not_ge hc, hL365⟩
    rcases lt_or_ge (w (u 1)) (w (u 0)) with hc | hc
    · rw [Valuation.map_add_eq_of_lt_left w hc, max_eq_left hc.le]
    · rw [max_eq_right hc]
      exact le_antisymm (hle.trans (max_eq_right hc).le) hL301
  refine ⟨div_ne_zero (hu.ne 0) hL176, div_ne_zero (hu.ne 1) hL176, hlt _ (by rw [hL4]; exact h0),
    hlt _ (by rw [hL4]; exact h1), ?_, ?_⟩
  · rw [← add_div, hd, hd, hd, hmax]
    exact hmono.map_max
  · field_simp
    linear_combination hsum
theorem w256121 {F: Type} [Field F] (a0 a2 a3 f1 f2 w802905 w538570 w179563 w413218 w225275: F)
    (h2: a2 ≠ 0) (h3: a3 ≠ 0) :
    (a0*f1 / a2^2+w802905*(w538570+w179563) / a2) - (a0*f2 / a3^2+w413218*(w538570+w225275) / a3) =
      ((a0 / a3*f1 / (a2 / a3)^2+w802905*(w538570+w179563) / (a2 / a3)) -
        (a0 / a3*f2+w413218*(w538570+w225275))) / a3 := by
  field_simp
theorem w965782 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hu: ∀ i, u i ≠ 0) (h23: w (u 2) = w (u 3)) (H: F) :
    isUnitIffEval w u (H / u 3) = (w (u 0 / u 3)*w (u 1 / u 3)^2*w H^7)^7 := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have e: (∏ i, u i)^2*(H / u 3)^7 / u 0 =
      u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2*H^7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hr: w (u 2 / u 3) = 1 := by
    rw [Valuation.map_div, h23]
    exact div_self ((Valuation.ne_zero_iff w).2 h3)
  unfold isUnitIffEval
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hr, one_pow, mul_one]
theorem w241774: Val fun D u w δ q => w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u → ∀ W: Γ,
    w ((u 0 / u 3*natDegreeIdentity D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) / (u 2 / u 3)^2 +
        subringIdentity D (u 1 / u 3)*(subringIdentity D (u 0 / u 3 / (u 1 / u 3))+subringIdentity D (u 2 / u 3)) / (u 2 / u 3)) -
      (u 0 / u 3*natDegreeIdentity D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) +
        subringIdentity D (u 1 / u 3 / (u 2 / u 3))*(subringIdentity D (u 0 / u 3 / (u 1 / u 3))+subringIdentity D (1 / (u 2 / u 3))))) ≤
      w 2*W →
    isUnitIffEval w u ((u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0*prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2^2+subringIdentity D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        gam D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
      w 2^49*(w (u 0 / u 3)*w (u 1 / u 3)^2*W^7)^7 := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ hL297 w202155 W hW
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have a0: (u ∘ Equiv.swap 2 3) 0 = u 0 := rfl
  have a1: (u ∘ Equiv.swap 2 3) 1 = u 1 := rfl
  have a2: (u ∘ Equiv.swap 2 3) 2 = u 3 := rfl
  have a3: (u ∘ Equiv.swap 2 3) 3 = u 2 := rfl
  have e1: prodMemF D δ q (u ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) := by
    show natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) = _
    rw [neg_div, neg_div]
  have e2: gam D u = subringIdentity D (u 0 / u 3 / (u 1 / u 3))+subringIdentity D (u 2 / u 3) := by
    show subringIdentity D (u 0 / u 1)+subringIdentity D (u 2 / u 3) = _
    congr 2
    field_simp
  have w694113: prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      natDegreeIdentity D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) := by
    show natDegreeIdentity D δ q (-u 1 / u 2) (-u 0 / u 2) = _
    congr 1 <;> field_simp
  have hL17: subringIdentity D (u 1 / u 2) = subringIdentity D (u 1 / u 3 / (u 2 / u 3)) := by
    congr 1
    field_simp
  have hL24: gam D (u ∘ Equiv.swap 2 3) =
      subringIdentity D (u 0 / u 3 / (u 1 / u 3))+subringIdentity D (1 / (u 2 / u 3)) := by
    show subringIdentity D (u 0 / u 1)+subringIdentity D (u 3 / u 2) = _
    congr 2 <;> field_simp
  rw [a0, a1, a2, a3, e1, e2, w694113, hL17, hL24, w256121 _ _ _ _ _ _ _ _ _ _ h2 h3,
    w965782 w u hu.ne (hL297.trans w202155.symm)]
  calc (w (u 0 / u 3)*w (u 1 / u 3)^2*w _^7)^7
      ≤ (w (u 0 / u 3)*w (u 1 / u 3)^2*(w 2*W)^7)^7 :=
        pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hW 7)) 7
    _ = w 2^49*(w (u 0 / u 3)*w (u 1 / u 3)^2*W^7)^7 := by
        rw [mul_pow (w 2) W 7, mul_left_comm _ (w 2^7),
          mul_pow (w 2^7), ← pow_mul]
theorem w847781 (X Y w570889 hL34 w590554 J w033713 maxWronskianRatio nn s maxNonnegative: Γ) (hX: X ≤ 1) (hL366: Y ≤ s)
    (hXs: X ≤ s) (h13: Y*hL34^7 ≤ maxWronskianRatio) (hL26: X*w570889^7 ≤ maxWronskianRatio)
    (hL15: X*Y*w590554^7 ≤ nn)
    (hjs: X*Y*J^7 ≤ maxNonnegative) (hL9: w033713 ≤ max J (max w570889 hL34)) :
    X*Y^2*max (hL34*w590554) (X*max w033713 (max w570889 hL34)^2)^7 ≤
      max (maxWronskianRatio*nn) (max ((s*maxWronskianRatio)^2) (maxNonnegative^2)) := by
  have hM: max w033713 (max w570889 hL34) ≤ max J (max w570889 hL34) := max_le hL9 (le_max_right _ _)
  rcases le_total (hL34*w590554) (X*max w033713 (max w570889 hL34)^2) with h | h
  · rw [max_eq_right h]
    refine (mul_le_mul' le_rfl
      (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hM 2)) 7)).trans ?_
    rcases max_choice J (max w570889 hL34) with e | e <;> rw [e]
    · calc X*Y^2*(X*J^2)^7 = (X*Y*J^7)^2*X^6 := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ maxNonnegative^2*1 := mul_le_mul' (pow_le_pow_left' hjs 2) (pow_le_one' hX 6)
        _ ≤ _ := by rw [mul_one]; exact le_max_of_le_right (le_max_right _ _)
    · have hL73: maxWronskianRatio^2*(1*s^2) ≤ max (maxWronskianRatio*nn) (max ((s*maxWronskianRatio)^2) (maxNonnegative^2)) := by
        rw [one_mul, mul_pow, mul_comm]; exact le_max_of_le_right (le_max_left _ _)
      rcases max_choice w570889 hL34 with e' | e' <;> rw [e']
      · calc X*Y^2*(X*w570889^2)^7 = (X*w570889^7)^2*(X^6*Y^2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ maxWronskianRatio^2*(1*s^2) := mul_le_mul' (pow_le_pow_left' hL26 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' hL366 2))
          _ ≤ _ := hL73
      · calc X*Y^2*(X*hL34^2)^7 = (Y*hL34^7)^2*(X^6*X^2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ maxWronskianRatio^2*(1*s^2) := mul_le_mul' (pow_le_pow_left' h13 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' hXs 2))
          _ ≤ _ := hL73
  · rw [max_eq_left h]
    calc X*Y^2*(hL34*w590554)^7 = (Y*hL34^7)*(X*Y*w590554^7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ maxWronskianRatio*nn := mul_le_mul' h13 hL15
      _ ≤ _ := le_max_left _ _
theorem w058729: Val fun D u w δ _ => pairedWronskianRatio D w u < maxWronskianRatio D w u → ¬ CondSuccCondition D w u →
    w (u 0) < maxCoordinateValuation w u → w (u 1) < maxCoordinateValuation w u → w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u →
    (w (u 0 / u 3)*w (u 1 / u 3)^2 *
      max (w (subringIdentity D (u 1 / u 3))*w (subringIdentity D (u 0 / u 3) - subringIdentity D (u 1 / u 3)))
        (w (u 0 / u 3)*max (w (jjImpl D δ (u 0 / u 3) (u 1 / u 3))) (max (w (subringIdentity D (u 0 / u 3))) (w (subringIdentity D (u 1 / u 3))))^2)^7)^7 ≤
      maxNonnegative_2 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' hL4
  obtain ⟨hx, hy, hx1, hy1, hb, -⟩ :=
    w765114 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' hL4
  have hL0 := hu.ne
  have hu0 := hL0 0
  have hu1 := hL0 1
  have hu3 := hL0 3
  have hA: maxCoordinateValuation w u ≠ 0 := by rw [← hL4]; exact (Valuation.ne_zero_iff w).2 (hL0 3)
  have hL3: (2: F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have hL72: ∀ (a: F) (n: ℕ), w a / maxCoordinateValuation w u^n = w (a / u 3^n) := fun a n => by
    rw [map_div₀, map_pow, hL4]
  have hL101: pp D w u 1 3 = w (u 1 / u 3)*w (subringIdentity D (u 1 / u 3))^7 := by
    unfold Arithmetic.LevelSeven.pp
    rw [hL72, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have w061671: pp D w u 0 3 = w (u 0 / u 3)*w (subringIdentity D (u 0 / u 3))^7 := by
    unfold Arithmetic.LevelSeven.pp
    rw [hL72, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have hL135: subringIdentity D (u 0 / u 1) = subringIdentity D (u 0 / u 3) - subringIdentity D (u 1 / u 3) := by
    rw [w423579 D (hL0 0) (hL0 1), w423579 D (hL0 0) (hL0 3),
      w423579 D (hL0 1) (hL0 3)]
    ring
  have hL44: pp D w u 0 1 =
      w (u 0 / u 3)*w (u 1 / u 3)*w (subringIdentity D (u 0 / u 3) - subringIdentity D (u 1 / u 3))^7 := by
    unfold Arithmetic.LevelSeven.pp
    rw [hL135, hL72, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    field_simp
  have hep: ∀ i j, pp D w u i j ≤ maxWronskianRatio D w u := fun i j => by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hL123: pp D w u 0 1 ≤ pairedWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    exact le_max_left _ _
  have hs: w (u 0+u 1) / maxCoordinateValuation w u = w (u 0 / u 3+u 1 / u 3) := by
    rw [← add_div, map_div₀, hL4]
  have hL13: smallerPairValuationRatio w u = w (u 0 / u 3+u 1 / u 3) := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [h2', hL4, max_self, min_eq_left (max_lt h0 h1).le, hb, map_div₀, map_div₀, hL4]
    rcases le_total (w (u 0)) (w (u 1)) with h | h
    · rw [max_eq_right h, max_eq_right (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
    · rw [max_eq_left h, max_eq_left (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
  have hs0: w (u 0 / u 3+u 1 / u 3) ≠ 0 := by
    refine (Valuation.ne_zero_iff w).2 ?_
    rw [← add_div]
    exact div_ne_zero (hu.off 0 1 (by decide)) (hL0 3)
  have hL9: w (jjImpl D δ (u 0 / u 3) (u 1 / u 3)) ≤ max (w (jjImpl D δ (1 / (u 1 / u 3))
      (u 0 / u 3 / (u 1 / u 3)))) (max (w (subringIdentity D (u 0 / u 3))) (w (subringIdentity D (u 1 / u 3)))) := by
    obtain ⟨-, -, w569935⟩ := w387980 D w δ hap hL3
    have h3 := w569935 _ _ hx hy
    have e: jjImpl D δ (u 0 / u 3) (u 1 / u 3) = (jjImpl D δ (u 0 / u 3) (u 1 / u 3) -
        jjImpl D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) +
        jjImpl D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (h3.trans (le_max_right _ _)) (le_max_left _ _))
  have hjs: maxNonnegative D w δ u = w (u 0 / u 3)*w (u 1 / u 3) *
      w (jjImpl D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3)))^7 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_neg hN, if_neg (ne_of_lt h0)]
    unfold Arithmetic.LevelSeven.matrixIdentityEqToP
    have hac: Arithmetic.FourTermSeventhPowers.existsFrameFlat u =
        u ∘ ⇑(Equiv.swap (0: Fin 4) 2*Equiv.swap (1: Fin 4) 3) := by
      funext i
      fin_cases i <;> rfl
    have hnA: maxCoordinateValuation w (Arithmetic.FourTermSeventhPowers.existsFrameFlat u) = maxCoordinateValuation w u := by rw [hac, w641135]
    have hL54: (∏ i, Arithmetic.FourTermSeventhPowers.existsFrameFlat u i) = u 0*u 1*u 2*u 3 := by
      rw [Fin.prod_univ_four]
      show u 2*u 3*u 0*u 1 = _
      ring
    have a1: Arithmetic.FourTermSeventhPowers.existsFrameFlat u 1 = u 3 := rfl
    have a2: Arithmetic.FourTermSeventhPowers.existsFrameFlat u 2 = u 0 := rfl
    have a3: Arithmetic.FourTermSeventhPowers.existsFrameFlat u 3 = u 1 := rfl
    have hL376: u 3 / u 1 = 1 / (u 1 / u 3) := by field_simp
    have hL112: u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
    have key: ∀ j: F, u 0*u 1*u 2*u 3*j^7 / u 3^4 =
        u 0 / u 3*(u 1 / u 3)*(u 2 / u 3)*j^7 := fun j => by field_simp
    have hL78: w (u 2 / u 3) = 1 := by rw [map_div₀, h2', hL4, div_self hA]
    rw [hnA, hL54, a1, a2, a3, hL376, hL112, hL72, key, map_mul, map_mul, map_mul, map_pow, hL78,
      mul_one]
  have hL340 := w847781 (w (u 0 / u 3)) (w (u 1 / u 3)) (w (subringIdentity D (u 0 / u 3)))
    (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 0 / u 3) - subringIdentity D (u 1 / u 3)))
    (w (jjImpl D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))))
    (w (jjImpl D δ (u 0 / u 3) (u 1 / u 3))) (maxWronskianRatio D w u) (pairedWronskianRatio D w u) (w (u 0 / u 3+u 1 / u 3))
    (maxNonnegative D w δ u) hx1.le (by rw [hb]; exact le_max_right _ _) (by rw [hb]; exact le_max_left _ _)
    (by rw [← hL101]; exact hep 1 3) (by rw [← w061671]; exact hep 0 3)
    (by rw [← hL44]; exact hL123) hjs.symm.le hL9
  refine (pow_le_pow_left' hL340 7).trans ?_
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  rw [hs, hL13]
  have e2: w (u 0 / u 3+u 1 / u 3)^7*maxWronskianRatio D w u^2 / w (u 0 / u 3+u 1 / u 3)^5 =
      (w (u 0 / u 3+u 1 / u 3)*maxWronskianRatio D w u)^2 := by
    rw [show w (u 0 / u 3+u 1 / u 3)^7 = w (u 0 / u 3+u 1 / u 3)^5 *
      w (u 0 / u 3+u 1 / u 3)^2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 hs0), mul_pow]
  rw [e2]
  rcases max_choice (maxWronskianRatio D w u*pairedWronskianRatio D w u)
      (max ((w (u 0 / u 3+u 1 / u 3)*maxWronskianRatio D w u)^2) (maxNonnegative D w δ u^2)) with e | e <;> rw [e]
  · exact le_max_of_le_left (le_max_left _ _)
  · rcases max_choice ((w (u 0 / u 3+u 1 / u 3)*maxWronskianRatio D w u)^2) (maxNonnegative D w δ u^2)
      with e' | e' <;> rw [e']
    · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)
end w770290
theorem w830446: w851393 → v652425 → Val fun D u w δ q => pairedWronskianRatio D w u < maxWronskianRatio D w u →
    ¬ CondSuccCondition D w u → w (u 0) < maxCoordinateValuation w u → w (u 1) < maxCoordinateValuation w u → w (u 2) = maxCoordinateValuation w u →
    w (u 3) = maxCoordinateValuation w u →
    isUnitIffEval w u ((u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0*prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2^2+subringIdentity D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        gam D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤ w 2^49*maxNonnegative_2 D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' hL4
  obtain ⟨hx, hy, hx1, hy1, hb, hr⟩ :=
    w770290.w765114 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' hL4
  have hH := w770290.w902918 hA.2.1 K F D u hu w δ q h2 hap hfr _ _ _ hx hy hx1 hy1 hb hr
  refine (w770290.w241774 K F D u hu w δ q h2 hap hfr h2' hL4 _ hH).trans ?_
  exact mul_le_mul' le_rfl
    (w770290.w058729 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' hL4)
theorem w770290: w851393 → v652425 → Val fun D u w δ q => ∀ i, pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u →
    (∀ j, ¬ CondSuccCondition D w (toFunInvFun j u)) → w (u 0) < maxCoordinateValuation w u →
    ∀ (σ: Equiv.Perm (Fin 4)) E E', σ 0 = 0 → GamEquivCondition D w δ q u E → GamEquivCondition D w δ q (u ∘ σ) E' →
      isUnitIffEval w u (E - E') ≤ w 2^49*maxNonnegative_2 D w δ (toFunInvFun i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE hL32
  have hle := w046069 w u
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨hL56, -⟩ | ⟨-, h2', hL4, rfl⟩⟩
  · exact absurd (by rw [w944059]; exact hN) (hnn 0)
  · exact absurd hL56 (ne_of_lt h0)
  have hsum: ∀ k, w (u k) = maxCoordinateValuation w u → w (u 0+u k) = maxCoordinateValuation w u := fun k hk => by
    rw [Valuation.map_add_eq_of_lt_right w (by rw [hk]; exact h0), hk]
  have t0: ∀ j: Fin 3, toFunInvFun j u 0 = u 0 := fun j => by
    simp only [toFunInvFun, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm]
  have t1: ∀ j: Fin 3, toFunInvFun j u 1 = u j.succ := fun j => by simp [toFunInvFun]
  have hL261: w (toFunInvFun i u 0+toFunInvFun i u 1) ≠ maxCoordinateValuation w u := fun hj => by
    have w573381: SubMatrixRelEqCases D (toFunInvFun i u) := w274894 D u hu _
    have hn: maxCoordinateValuation w (toFunInvFun i u) = maxCoordinateValuation w u := w641135 w u _
    have h' := w840144 D w (toFunInvFun i u) w573381 (hj.trans hn.symm)
    have he: maxWronskianRatio D w (toFunInvFun i u) = maxWronskianRatio D w u := w847387 D w u _
    rw [he] at h'
    exact absurd hi (not_lt.2 h')
  have hL409: i = 0 := by
    by_contra hL0
    apply hL261
    rw [t0, t1]
    apply hsum
    fin_cases i
    · exact absurd rfl hL0
    · simpa using h2'
    · simpa using hL4
  subst hL409
  rw [w944059] at hi ⊢
  have h1: w (u 1) < maxCoordinateValuation w u := by
    refine lt_of_le_of_ne (hle 1) fun h1 => hL261 ?_
    rw [t0, t1]
    exact hsum _ h1
  have hL160: ¬ CondSuccCondition D w u := by simpa [w944059] using hnn 0
  rcases w538697 σ hσ with rfl | rfl | ⟨hs1, hL321⟩
  · rcases hL32 with ⟨hN', -⟩ | ⟨-, ⟨hL56, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exact absurd (by simpa using hN') hL160
    · exact absurd (by simpa [w641135] using hL56) (ne_of_lt h0)
    · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, integralIdentityEq]
      exact zero_le
  · rcases hL32 with ⟨hN', -⟩ | ⟨-, ⟨hL56, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exfalso
      apply hL160
      refine ⟨hi, ?_, ?_⟩
      · simpa [Equiv.swap_apply_def] using hN'.2.1
      · exact (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt h0 h1)).trans_eq hL4.symm
    · exfalso
      have e0: (u ∘ Equiv.swap (2: Fin 4) 3) 0 = u 0 := by simp [Equiv.swap_apply_def]
      rw [e0, w641135] at hL56
      exact ne_of_lt h0 hL56
    · exact w830446 hA hS K F D u hu w δ q h2 hap hfr hi hL160 h0 h1 h2' hL4
  · have hσ1: w (u (σ 1)) = maxCoordinateValuation w u := by
      rcases hs1 with h | h <;> rw [h]
      exacts [h2', hL4]
    exfalso
    rcases hL32 with ⟨hN', -⟩ | ⟨-, ⟨hL56, -⟩ | ⟨-, w155332, w249260, -⟩⟩
    · have h' := hN'.2.1
      simp only [Function.comp_apply, hσ] at h'
      rw [hsum _ hσ1, hσ1] at h'
      exact lt_irrefl _ h'
    · simp only [Function.comp_apply, hσ, w641135] at hL56
      exact ne_of_lt h0 hL56
    · rw [w641135] at w155332 w249260
      simp only [Function.comp_apply] at w155332 w249260
      rcases hL321 with h | h
      · rw [h] at w155332
        exact ne_of_lt h1 w155332
      · rw [h] at w249260
        exact ne_of_lt h1 w249260
end w902381
theorem w902381: w419456 := by
  refine w902381.w452647 ?_
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr E hE
  have hsup: ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤
      Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) := fun k =>
    Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)
  have hL380: matrixIdentityEqToP D w δ u ≤ Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) := by
    simpa using hsup 0
  have hL268: CondSuccCondition D w u → dEqAdd D w δ u = maxNonnegative_2 D w δ u := fun hN =>
    (hS K F D u hu w δ q h2 hap hfr).2.2 hN.1
  refine ⟨?_, ?_⟩
  · by_cases hz: NonnegativeMaxNonnegativeCondition D w u
    · rcases hE with ⟨hN, rfl⟩ | ⟨hnn, ⟨h0, rfl⟩ | ⟨h0, h2', hL4, rfl⟩⟩
      · rw [hL268 hN, w902381.w071038 K F D u hu δ q]
        exact w902381.w140516 hA hS K F D u hu w δ q h2 hap hfr hN
      · obtain ⟨i, hi⟩ := hz
        rw [w902381.w649737 hS D u hu w δ q h2 hap hfr i hi]
        exact w902381.w755314 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0
      · obtain ⟨i, hi⟩ := hz
        rw [w902381.w649737 hS D u hu w δ q h2 hap hfr i hi]
        exact w902381.w225058 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 h2' hL4
    · rw [Arithmetic.LevelSeven.dEqAdd, dif_neg hz]
      rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h0, rfl⟩ | ⟨-, h2', hL4, rfl⟩⟩
      · exact absurd (w902381.w852126 D w u hN) hz
      · exact (w902381.w051253 K F D u hu w δ q h2 hap hfr h0).trans
          (pow_le_pow_left' (max_le_max le_rfl hL380) 14)
      · exact (w902381.w503374 K F D u hu w δ q h2 hap hfr h2' hL4).trans
          (pow_le_pow_left' (max_le_max le_rfl (hsup 2)) 14)
  · intro σ E' hσ hL32
    by_cases hz: NonnegativeMaxNonnegativeCondition D w u
    · by_cases hN: CondSuccCondition D w u
      · have hL311: E = gam_3 D δ q u / u 0 := by
          rcases hE with ⟨-, h⟩ | ⟨hnn, -⟩
          · exact h
          · exact absurd (by rw [w902381.w944059]; exact hN) (hnn 0)
        subst hL311
        obtain ⟨hL353, w688451⟩ := w902381.w325546 K F D u hu w δ q h2 hap hfr hN σ hσ
        rcases hL32 with ⟨hN', rfl⟩ | ⟨hnn', -⟩
        · rcases hL353 hN' with rfl | rfl
          · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, w902381.integralIdentityEq]
            exact zero_le
          · rw [hL268 hN]
            have h0: (u ∘ Equiv.swap (2: Fin 4) 3) 0 = u 0 := by
              simp [Equiv.swap_apply_of_ne_of_ne]
            rw [h0]
            exact w902381.w196488 hA hS K F D u hu w δ q h2 hap hfr hN
        · obtain ⟨j, hj⟩ := w688451
          exact absurd hj (hnn' j)
      · rcases hE with ⟨hN', -⟩ | ⟨hnn, hL81⟩
        · exact absurd hN' hN
        · obtain ⟨i, hi⟩ := hz
          rw [w902381.w649737 hS D u hu w δ q h2 hap hfr i hi]
          rcases eq_or_lt_of_le (w902381.w046069 w u 0) with h0 | h0
          · exact w902381.w750451 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, hL81⟩) hL32
          · exact w902381.w770290 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, hL81⟩) hL32
    · rw [Arithmetic.LevelSeven.dEqAdd, dif_neg hz]
      rcases eq_or_lt_of_le (w902381.w046069 w u 0) with h0 | h0
      · exact w902381.w397919 hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hL32
      · exact w902381.w673205 hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hL32
end Arithmetic.LevelSeven
end
end

/- P.M75425 · DirectionalValuations.SwapApplyDefSymbol -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace SymbolDirection
theorem w792865 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (x y: F) :
    isUnitIffEval w u (x+y) ≤ max (isUnitIffEval w u x) (isUnitIffEval w u y) := by
  have key: ∀ a b: F, w a ≤ w b → isUnitIffEval w u a ≤ isUnitIffEval w u b := by
    intro a b h
    simp only [isUnitIffEval, map_pow, map_div₀, map_mul]
    gcongr
    all_goals exact zero_le
  rcases le_total (w x) (w y) with h | h
  · exact (key _ _ ((w.map_add x y).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add x y).trans (max_le le_rfl h))).trans (le_max_left _ _)
def w133080: ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply ofLex.injective
    ext <;> simp
theorem w283447 (x: ℝ ×ₗ ℤ): w133080 x = toLex ((ofLex x).1, 0) := rfl
def w779208: Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative w133080)
theorem w017084: Monotone w779208 := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      rw [w779208, WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_le_coe]
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := h
      show w133080 (Multiplicative.toAdd a) ≤ w133080 (Multiplicative.toAdd b)
      rw [Prod.Lex.le_iff] at h' ⊢
      simp only [w283447, ofLex_toLex]
      rcases h' with h' | ⟨h', -⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h', le_rfl⟩
theorem w635032 (x y: Γ) (h0: x = 0 ↔ y = 0) (hl: logLeNatAbs x = logLeNatAbs y) (ho: primrecSucc y = 0) :
    w779208 x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [map_zero]; exact (h0.mp rfl).symm
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (by simp)
    | coe b =>
      rw [w779208, WithZero.map'_coe, WithZero.coe_inj]
      simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
        neg_eq_zero] at hl ho
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      show ofLex (w133080 (Multiplicative.toAdd a)) = ofLex (Multiplicative.toAdd b)
      rw [w283447, ofLex_toLex]
      ext
      · exact hl
      · exact ho.symm
theorem w240498 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (g: F): w779208 (S.w d g) = S.finsuppStrictBound g :=
  w635032 _ _ (by simp) (S.size d g) (S.hPrimrecSuccEqZero g)
theorem w920509 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} (S: DualNumberInProof 2 K F D)
    (d: S.Dir) (v: Fin 4 → F): CondSuccCondition D S.finsuppStrictBound v → CondSuccCondition D (S.w d) v := by
  have w573381: ∀ g, w779208 (S.w d g) = S.finsuppStrictBound g := w240498 S d
  have hm: Monotone w779208 := w017084
  have hA: w779208 (maxCoordinateValuation (S.w d) v) = maxCoordinateValuation S.finsuppStrictBound v := by
    unfold maxCoordinateValuation
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, w573381]
  have hp: ∀ i j, w779208 (Arithmetic.LevelSeven.pp D (S.w d) v i j) =
      Arithmetic.LevelSeven.pp D S.finsuppStrictBound v i j := by
    intro i j
    simp only [Arithmetic.LevelSeven.pp, map_div₀, map_pow, w573381, hA]
  have he: w779208 (Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) v) = Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound v := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, hp]
  have hn: w779208 (Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) v) = Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound v := by
    simp only [Arithmetic.LevelSeven.pairedWronskianRatio, hm.map_max, hp]
  have lt: ∀ a b: Γ, w779208 a < w779208 b → a < b :=
    fun a b h => lt_of_not_ge fun h' => h.not_ge (hm h')
  rintro ⟨h1, h2, h3⟩
  refine ⟨lt _ _ ?_, lt _ _ ?_, lt _ _ ?_⟩
  · rw [hn, he]; exact h1
  · rw [w573381, w573381]; exact h2
  · rw [w573381, w573381]; exact h3
theorem w456666 (γ: Γ) (hγ: γ ≠ 0) :
    ∃ x: Multiplicative (ℝ ×ₗ ℤ), γ = (x: Γ) ∧ logLeNatAbs γ = (ofLex (Multiplicative.toAdd x)).1 ∧
      primrecSucc γ = -(ofLex (Multiplicative.toAdd x)).2 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  refine ⟨x, rfl, ?_, ?_⟩
  · simp [logLeNatAbs, WithZero.coe_ne_zero]
  · simp [primrecSucc, WithZero.coe_ne_zero]
theorem w712913 {γ δ: Γ} (hγ: γ ≠ 0) (hδ: δ ≠ 0) (h: γ ≤ δ): logLeNatAbs γ ≤ logLeNatAbs δ := by
  obtain ⟨x, rfl, hx, -⟩ := w456666 γ hγ
  obtain ⟨y, rfl, hy, -⟩ := w456666 δ hδ
  rw [hx, hy]
  have h1: x ≤ y := WithZero.coe_le_coe.mp h
  have h2: Multiplicative.toAdd x ≤ Multiplicative.toAdd y := Multiplicative.toAdd_le.mpr h1
  rcases Prod.Lex.le_iff.mp h2 with h3 | ⟨h3, -⟩
  · exact h3.le
  · exact h3.le
theorem w893865 {γ δ: Γ} (hγ: γ ≠ 0) (hδ: δ ≠ 0) (h: logLeNatAbs γ ≤ logLeNatAbs δ)
    (hL254: primrecSucc γ = 0) (hL191: primrecSucc δ = 0): γ ≤ δ := by
  obtain ⟨x, rfl, hx, hxo⟩ := w456666 γ hγ
  obtain ⟨y, rfl, hy, hyo⟩ := w456666 δ hδ
  rw [hx, hy] at h
  rw [hxo] at hL254
  rw [hyo] at hL191
  apply WithZero.coe_le_coe.mpr
  apply Multiplicative.toAdd_le.mp
  apply Prod.Lex.le_iff.mpr
  rcases h.lt_or_eq with h3 | h3
  · exact Or.inl h3
  · exact Or.inr ⟨h3, by omega⟩
theorem w436979 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} (S: DualNumberInProof 2 K F D)
    (d: S.Dir) (v: Fin 4 → F) (i: Fin 4): S.w d (v i) = maxCoordinateValuation (S.w d) v → S.finsuppStrictBound (v i) = maxCoordinateValuation S.finsuppStrictBound v := by
  intro h
  apply le_antisymm
  · exact Finset.le_sup (f := fun j => S.finsuppStrictBound (v j)) (Finset.mem_univ i)
  · apply Finset.sup_le
    intro j _
    have hj: S.w d (v j) ≤ maxCoordinateValuation (S.w d) v :=
      Finset.le_sup (f := fun j => S.w d (v j)) (Finset.mem_univ j)
    rw [← h] at hj
    by_cases hL72: v j = 0
    · simp [hL72]
    have hL151: v i ≠ 0 := by
      intro h0
      apply hL72
      rw [h0, map_zero] at hj
      exact (S.w d).zero_iff.mp (le_antisymm hj zero_le)
    have hdj: S.w d (v j) ≠ 0 := (S.w d).ne_zero_iff.mpr hL72
    have hdi: S.w d (v i) ≠ 0 := (S.w d).ne_zero_iff.mpr hL151
    have hl := w712913 hdj hdi hj
    rw [S.size, S.size] at hl
    exact w893865 ((S.finsuppStrictBound).ne_zero_iff.mpr hL72) ((S.finsuppStrictBound).ne_zero_iff.mpr hL151) hl
      (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)
theorem w586384 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (τ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ τ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this
theorem w906389 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (τ: Perm (Fin 4)) (i j: Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, w586384, Function.comp]
theorem w129451 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (τ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ τ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w906389]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [w906389] using this
theorem w766431 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x: F): subringIdentity D x⁻¹ = -subringIdentity D x := by
  by_cases hx: x = 0
  · simp [subringIdentity, hx]
  · simp only [subringIdentity, Derivation.leibniz_inv, smul_eq_mul]
    field_simp
theorem w289629 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], w766431,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]
theorem w741646 (a b c: Fin 4) (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) (hab: a ≠ b)
    (hac: a ≠ c) (hbc: b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide
theorem w348036 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (τ: Perm (Fin 4)) (hτ: τ 0 = 0) :
    NonnegativeMaxNonnegativeCondition D w (u ∘ τ) → NonnegativeMaxNonnegativeCondition D w u := by
  rintro ⟨i, hi⟩
  set ρ: Perm (Fin 4) := (swap 1 i.succ).trans τ with w782590
  have hρ: toFunInvFun i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [toFunInvFun, ρ]
  have hL15: ρ 0 = 0 := by
    simp only [w782590, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have hL0: ∀ a b: Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1: ρ 1 ≠ 0 := hL15 ▸ hL0 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j: Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, w129451] at hi
  have e1: Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [Arithmetic.LevelSeven.pairedWronskianRatio, w906389, hL15]
  have e2: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have: toFunInvFun j u = u ∘ (swap 1 j.succ: Perm (Fin 4)) := rfl
    rw [this]
    simp only [Arithmetic.LevelSeven.pairedWronskianRatio, w906389, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have w694113: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) = Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases w741646 (ρ 1) (ρ 2) (ρ 3) h1 (hL15 ▸ hL0 2 0 (by decide))
      (hL15 ▸ hL0 3 0 (by decide)) (hL0 1 2 (by decide)) (hL0 1 3 (by decide))
      (hL0 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, w289629 D w u (swap 1 (ρ 1) 3)]
  rw [w694113]
  exact hi
theorem w421425 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (two: (2: F) ≠ 0)
    (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    w (jjImpl D δ (-x) (-y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) := by
  have h2: w 2 ≠ 0 := by simpa using two
  have hL103: δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg: ∀ z: F, w (δ (-z)+δ z) ≤ w 2*w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, hL103, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x)+δ x with he1
  set e2 := δ (-y)+δ y with w441559
  have key: jjImpl D δ (-x) (-y) = jjImpl D δ x y+((e2 / y)*subringIdentity D x - (e1 / x)*subringIdentity D y) / 2 := by
    have a1: δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2: δ (-y) = e2 - δ y := by rw [w441559]; ring
    simp only [jjImpl, symbol, subringIdentity, map_neg, a1, a2]
    field_simp
    ring
  have b: ∀ (e z t: F), z ≠ 0 → w e ≤ w 2*w z → w (e / z*t) ≤ w 2*w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e*(w z)⁻¹*w t ≤ w 2*w z*(w z)⁻¹*w t := by gcongr
      _ = w 2*w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2*w (subringIdentity D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2*w (subringIdentity D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _
theorem w983845 (hA: w851393) (hS: v652425) (hN: w558669) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (q0: F → F)
    (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL1: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d: S.Dir) (σ: Perm (Fin 4)) (hσ: σ 0 = 0)
    (h1: (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ)))) (h2: (S.w d) ((u ∘ σ) 0) = maxCoordinateValuation (S.w d) (u ∘ σ))
    (hL12: (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)))) (h2' : S.finsuppStrictBound ((u ∘ σ) 0) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ))
    (hz: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    isUnitIffEval S.finsuppStrictBound u ((prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (prodMemF D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have two: (2: F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero: (2: K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have hL93 := hS K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1
  have hL24: maxCoordinateValuation S.finsuppStrictBound (u ∘ σ) = maxCoordinateValuation S.finsuppStrictBound u := w586384 _ _ _
  have hL57: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound (u ∘ σ) := fun h => hz (w348036 D S.finsuppStrictBound u σ hσ h)
  have hL13: Arithmetic.LevelSeven.dEqAdd D S.finsuppStrictBound S.δ0 u = (max (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (u ∘ σ))
      (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ swap 0 k)))^14 := by
    rw [← hL93.2.1 σ]
    simp only [Arithmetic.LevelSeven.dEqAdd, hL57, ↓reduceDIte]
  set v := u ∘ σ with w573381
  set M := max (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound v) (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (v ∘ swap 0 k))
    with hM
  set w := S.finsuppStrictBound with hw
  set N := maxCoordinateValuation w u with hN
  have hL3: ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have hL22: v 0 = u 0 := by simp [w573381, hσ]
  have hw0: w (v 0) = N := h2'.trans hL24
  have hL32: N ≠ 0 := by rw [← hw0]; simpa using hL3 0
  have hL44: 0 < N := zero_lt_iff.mpr hL32
  have hle: ∀ i, w (v i) ≤ N := fun i =>
    hL24 ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hL20: ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have hL202: P = N*w (v 1)*w (v 2)*w (v 3) := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0]
  set x := v 1 / v 3 with hx
  set y := v 2 / v 3 with hy
  have hx0: x ≠ 0 := div_ne_zero (hL3 1) (hL3 3)
  have hy0: y ≠ 0 := div_ne_zero (hL3 2) (hL3 3)
  set s := max (w (jjImpl D S.δ0 x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) with hs
  have hL277: P*w (jjImpl D S.δ0 x y)^7 / N^4 ≤ M := by
    have e: matrixIdentityEqToP D w S.δ0 v = P*w (jjImpl D S.δ0 x y)^7 / N^4 := by
      simp only [matrixIdentityEqToP, map_mul, map_pow, hL24, hP, hx, hy]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => matrixIdentityEqToP D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have tom: ∀ a b: Fin 4, (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) →
      P*w (subringIdentity D (v a / v 3))^7 / N^4 ≤ M := by
    intro a b hab
    have hep: pp D w v a 3 ≤ M := by
      refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, 3))
    refine le_trans ?_ hep
    have hL181: pp D w v a 3 = w (v a)*w (v 3)*w (subringIdentity D (v a / v 3))^7 / N^2 := by
      simp only [pp, map_mul, map_pow, hL24]
    rw [hL181, hL202]
    have e: N*w (v 1)*w (v 2)*w (v 3) = N*w (v a)*w (v b)*w (v 3) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [mul_assoc N, mul_comm (w (v 1)), ← mul_assoc N]
    rw [e]
    have e2: N*w (v a)*w (v b)*w (v 3)*w (subringIdentity D (v a / v 3))^7 / N^4 =
        w (v a)*w (v 3)*w (subringIdentity D (v a / v 3))^7 / N^2*(w (v b) / N) := by
      field_simp
    rw [e2]
    calc _ ≤ w (v a)*w (v 3)*w (subringIdentity D (v a / v 3))^7 / N^2*1 := by
          gcongr
          exact (div_le_iff₀ hL44).2 (by simpa using hle b)
      _ = _ := mul_one _
  have hL280: P*w (subringIdentity D x)^7 / N^4 ≤ M := tom 1 2 (Or.inl ⟨rfl, rfl⟩)
  have ty: P*w (subringIdentity D y)^7 / N^4 ≤ M := tom 2 1 (Or.inr ⟨rfl, rfl⟩)
  have hL111: P*s^7 / N^4 ≤ M := by
    have hc: s = w (jjImpl D S.δ0 x y) ∨ s = w (subringIdentity D x) ∨ s = w (subringIdentity D y) := by
      rcases max_choice (w (jjImpl D S.δ0 x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) with h | h
      · exact Or.inl (hs.trans h)
      · rcases max_choice (w (subringIdentity D x)) (w (subringIdentity D y)) with h' | h'
        · exact Or.inr (Or.inl ((hs.trans h).trans h'))
        · exact Or.inr (Or.inr ((hs.trans h).trans h'))
    rcases hc with e | e | e <;> rw [e] <;> assumption
  have hL26: size D w S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ s := by
    have hL65: ∀ z: F, subringIdentity D (-z) = subringIdentity D z := fun z => by simp [subringIdentity, neg_div_neg_eq]
    rw [neg_div, neg_div]
    unfold size
    rw [hL65, hL65]
    exact max_le (w421425 D w S.δ0 (by simpa using S.subgroupEquivIdentity) two x y hx0 hy0)
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have hU := hA.2.2.2 K F D u hu S q0 q hB hL1 hq d (-v 1 / v 3) (-v 2 / v 3)
    (div_ne_zero (neg_ne_zero.mpr (hL3 1)) (hL3 3))
    (div_ne_zero (neg_ne_zero.mpr (hL3 2)) (hL3 3))
  have hXY: w (prodMemF D S.δ0 q0 v - prodMemF D (S.δ d) (q d) v) ≤ w 2*s^2 := by
    rw [Valuation.map_sub_swap]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hL26 2))
  rw [hL13]
  unfold isUnitIffEval
  rw [← sub_div, hL22, hL20]
  have w694113: w ((∏ i, v i)^2*((prodMemF D S.δ0 q0 v - prodMemF D (S.δ d) (q d) v) / u 0)^7 / u 0) =
      P^2*w (prodMemF D S.δ0 q0 v - prodMemF D (S.δ d) (q d) v)^7 / N^8 := by
    rw [← hL22]
    simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    field_simp
  rw [w694113]
  have hL52: P^2*(w 2*s^2)^7 / N^8 = w 2^7*(P*s^7 / N^4)^2 := by
    field_simp
  calc (P^2*w (prodMemF D S.δ0 q0 v - prodMemF D (S.δ d) (q d) v)^7 / N^8)^7
      ≤ (P^2*(w 2*s^2)^7 / N^8)^7 :=
        pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
          (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hXY 7)) zero_le) 7
    _ = w 2^49*(P*s^7 / N^4)^14 := by rw [hL52, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ w 2^49*M^14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hL111 14)
theorem w411463 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {g h: F} (hg: g ≠ 0) (hh: h ≠ 0): subringIdentity D (g*h) = subringIdentity D g+subringIdentity D h := by
  simp only [subringIdentity, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring
theorem w144119 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F): subringIdentity D (-g) = subringIdentity D g := by
  simp only [subringIdentity, Derivation.map_neg, neg_div_neg_eq]
theorem w346946 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) {a b: F} (ha: a ≠ 0) (hb: b ≠ 0) :
    w (subringIdentity D (b / a)) = w (subringIdentity D (a / b)) := by
  have e := w411463 D (div_ne_zero ha hb) (div_ne_zero hb ha)
  rw [show a / b*(b / a) = 1 by field_simp] at e
  have e1: subringIdentity D (1: F) = 0 := by simp [subringIdentity]
  rw [e1] at e
  have: subringIdentity D (b / a) = - subringIdentity D (a / b) := by linear_combination -e
  rw [this, Valuation.map_neg]
theorem w671476 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y z: F} (hx: x ≠ 0) (hy: y ≠ 0) (hz: z ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D (x / z) - subringIdentity D (y / z) := by
  have e := w411463 D (div_ne_zero hx hy) (div_ne_zero hy hz)
  rw [show x / y*(y / z) = x / z by field_simp] at e
  rw [e]; ring
theorem w204681 {F: Type} [Field F] (w: Valuation F Γ) (h2: (2: F) ≠ 0)
    (a b c d: F) (ha: w a ≤ w 2) (hb: w b ≤ w 2) :
    w ((a*c+b*d) / 2) ≤ max (w c) (w d) := by
  have w503105: 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [map_div₀, div_le_iff₀ w503105]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) ha
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) hb
theorem w710990 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at h
  linear_combination -h
theorem w057523 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) {A: F} (hA: A ≠ 0): w ((δ (-A)+δ A) / A) ≤ w 2 := by
  have h := hap.add A (-A)
  rw [add_neg_cancel, w710990 w δ hap, Valuation.map_neg, max_self,
    Nat.cast_ofNat] at h
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  rw [map_div₀, div_le_iff₀ hA']
  rw [show (0: F) - δ A - δ (-A) = -(δ (-A)+δ A) by ring, Valuation.map_neg] at h
  exact h
theorem w170121 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {A B: F}
    (hA: A ≠ 0) (hB: B ≠ 0) :
    w (jjImpl D δ (-A) (-B)) ≤ max (w (jjImpl D δ A B)) (max (w (subringIdentity D A)) (w (subringIdentity D B))) := by
  have key: jjImpl D δ (-A) (-B) = jjImpl D δ A B +
      ((-((δ (-A)+δ A) / A))*subringIdentity D B+((δ (-B)+δ B) / B)*subringIdentity D A) / 2 := by
    simp only [jjImpl, symbol, subringIdentity, Derivation.map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  refine (w204681 w h2 _ _ _ _ ?_ (w057523 w δ hap hB)).trans ?_
  · rw [Valuation.map_neg]; exact w057523 w δ hap hA
  · rw [max_comm]
theorem w921362 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (A B: F): jjImpl D δ B A = - jjImpl D δ A B := by
  simp only [jjImpl, symbol]
  ring
theorem w615639 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0)
    {A B: F} (hA: A ≠ 0) (hB: B ≠ 0) :
    w (jjImpl D δ (A / B) B⁻¹+jjImpl D δ A B) ≤ max (w (subringIdentity D B)) (w (subringIdentity D (A / B))) := by
  have key: jjImpl D δ (A / B) B⁻¹+jjImpl D δ A B =
      (((δ A - A / B*δ B - B*δ (A / B)) / A)*subringIdentity D B +
        (-(B*δ B⁻¹+B⁻¹*δ B))*subringIdentity D (A / B)) / 2 := by
    simp only [jjImpl, symbol, subringIdentity, Derivation.leibniz_div, Derivation.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [key]
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  refine w204681 w h2 _ _ _ _ ?_ ?_
  · have h := hap.mul (A / B) B
    rw [div_mul_cancel₀ A hB, Nat.cast_ofNat, ← Valuation.map_mul, div_mul_cancel₀ A hB] at h
    rw [map_div₀, div_le_iff₀ hA']
    exact h
  · have h := hap.mul B B⁻¹
    rw [mul_inv_cancel₀ hB, Nat.cast_ofNat, ← Valuation.map_mul, mul_inv_cancel₀ hB,
      Valuation.map_one, mul_one] at h
    have h1 := hap.mul 1 1
    rw [mul_one, Nat.cast_ofNat, Valuation.map_one, mul_one, mul_one, one_mul] at h1
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
    rw [Valuation.map_neg, show B*δ B⁻¹+B⁻¹*δ B = δ 1 - (δ 1 - B*δ B⁻¹ - B⁻¹*δ B) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le h1 h)
theorem w434323 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0)
    {x y z: F} (hx: x ≠ 0) (hy: y ≠ 0) (hz: z ≠ 0) :
    w (jjImpl D δ (x / y) (z / y)) ≤
      max (w (jjImpl D δ (x / z) (y / z))) (max (w (subringIdentity D (y / z))) (w (subringIdentity D (x / y)))) := by
  have h := w615639 D w δ hap h2 (div_ne_zero hx hz) (div_ne_zero hy hz)
  rw [show x / z / (y / z) = x / y by field_simp, inv_div] at h
  rw [show jjImpl D δ (x / y) (z / y) = (jjImpl D δ (x / y) (z / y)+jjImpl D δ (x / z) (y / z)) -
    jjImpl D δ (x / z) (y / z) by ring]
  refine (Valuation.map_sub w _ _).trans ?_
  rw [max_comm]
  exact max_le_max le_rfl h
theorem w096659: ∀ a b c: Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
    (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
theorem w211898 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0)
    (t: Fin 4 → F) (hL0: ∀ i, t i ≠ 0) (a b c: Fin 4)
    (habc: (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
      (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1)) :
    size D w δ (-t a / t c) (-t b / t c) ≤ max (w (jjImpl D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (subringIdentity D (t 1 / t 2))) (w (subringIdentity D (t 1 / t 3)))) (w (subringIdentity D (t 2 / t 3)))) := by
  have hn := w170121 D w δ hap h2 (div_ne_zero (hL0 a) (hL0 c))
    (div_ne_zero (hL0 b) (hL0 c))
  have hs: size D w δ (-t a / t c) (-t b / t c) ≤ max (w (jjImpl D δ (t a / t c) (t b / t c)))
      (max (w (subringIdentity D (t a / t c))) (w (subringIdentity D (t b / t c)))) := by
    unfold size
    rw [neg_div, neg_div, w144119, w144119]
    exact max_le hn (le_max_right _ _)
  refine hs.trans ?_
  have hL92 := w346946 D w (hL0 1) (hL0 2)
  have hL152 := w346946 D w (hL0 1) (hL0 3)
  have hL161 := w346946 D w (hL0 2) (hL0 3)
  have s := fun i j => congrArg w (w921362 D δ (t i / t 3) (t j / t 3))
  have s2 := fun i j => congrArg w (w921362 D δ (t i / t 2) (t j / t 2))
  have s1 := fun i j => congrArg w (w921362 D δ (t i / t 1) (t j / t 1))
  have hL145 := w434323 D w δ hap h2 (hL0 1) (hL0 2) (hL0 3)
  have hL45 := w434323 D w δ hap h2 (hL0 2) (hL0 1) (hL0 3)
  simp only [Valuation.map_neg] at s s2 s1
  rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2]
    (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [hL161]
    refine max_le (hL145.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s2 1 3, hL161]
    refine max_le (hL145.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at hL45
    rw [hL92] at hL45
    rw [hL92, hL152]
    refine max_le (hL45.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at hL45
    rw [hL92] at hL45
    rw [s1 2 3, hL92, hL152]
    refine max_le (hL45.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
theorem w230684 {F: Type} [Field F] (w: Valuation F Γ) (t: Fin 4 → F)
    (π: Equiv.Perm (Fin 4)): maxCoordinateValuation w (t ∘ π) = maxCoordinateValuation w t := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((t ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this
theorem w054157 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (t: Fin 4 → F) (π: Equiv.Perm (Fin 4)) (i j: Fin 4) :
    pp D w (t ∘ π) i j = pp D w t (π i) (π j) := by
  unfold pp
  rw [w230684]
  rfl
theorem w408597 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (t: Fin 4 → F) (π: Equiv.Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (t ∘ π) = Arithmetic.LevelSeven.maxWronskianRatio D w t := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [w054157]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w t c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w t (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using this
theorem w211536 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (t: Fin 4 → F) {i j: Fin 4} (hi: t i ≠ 0) (hj: t j ≠ 0) :
    pp D w t i j = pp D w t j i := by
  unfold pp
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_mul,
    Valuation.map_mul, Valuation.map_pow, w346946 D w hj hi, mul_comm (w (t i))]
theorem w906951 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (t: Fin 4 → F) (hs: ∑ i, t i = 0) (hL0: ∀ i, t i ≠ 0)
    (π: Equiv.Perm (Fin 4)) (h0: π 0 = 0) (h1: π 1 = 1)
    (h23: (π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)): CondSuccCondition D w t → CondSuccCondition D w (t ∘ π) := by
  rintro ⟨hn, hb1, w924906⟩
  have hnn: pairedWronskianRatio D w (t ∘ π) = pairedWronskianRatio D w t := by
    unfold pairedWronskianRatio
    rw [w054157, w054157, h0, h1]
    rcases h23 with ⟨e2, w694113⟩ | ⟨e2, w694113⟩
    · rw [e2, w694113]
    · rw [e2, w694113, w211536 D w t (hL0 3) (hL0 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnn, w408597]; exact hn
  · simp only [Function.comp_apply, h0, h1]; exact hb1
  · simp only [Function.comp_apply, h0, h1]
    rcases h23 with ⟨_, w694113⟩ | ⟨_, w694113⟩
    · rw [w694113]; exact w924906
    · rw [w694113]
      rw [Fin.sum_univ_four] at hs
      have e: t 2 = -((t 0+t 1)+t 3) := by linear_combination hs
      rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_right w w924906]
      exact w924906
theorem w699498 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (t: Fin 4 → F) (hs: ∑ i, t i = 0) (hL0: ∀ i, t i ≠ 0)
    (h0: w (t 0) = maxCoordinateValuation w t) (hL21: ¬ CondSuccCondition D w t) (hL62: pairedWronskianRatio D w t < Arithmetic.LevelSeven.maxWronskianRatio D w t) :
    smallerPairValuationRatio w t ≤ w (t 0+t 1) / maxCoordinateValuation w t ∧ smallerPairValuationRatio w t ≠ 0 := by
  have pos: ∀ i, 0 < w (t i) := fun i => (Valuation.pos_iff w).2 (hL0 i)
  have hn: 0 < maxCoordinateValuation w t := h0 ▸ pos 0
  have le: ∀ i, w (t i) ≤ maxCoordinateValuation w t := fun i =>
    Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)
  unfold smallerPairValuationRatio
  refine ⟨?_, div_ne_zero ?_ hn.ne'⟩
  · apply div_le_div_of_nonneg_right _ zero_le
    have hc: w (t 1) ≤ w (t 0+t 1) ∨ w (t 3) ≤ w (t 0+t 1) := by
      by_contra hc
      simp only [not_or, not_le] at hc
      exact hL21 ⟨hL62, hc.1, hc.2⟩
    rcases hc with hc | hc
    · refine (min_le_left _ _).trans ((max_le (le 0) (le 1)).trans ?_)
      rw [← h0]
      have e: t 0 = (t 0+t 1) - t 1 := by ring
      rw [e]
      exact (Valuation.map_sub w _ _).trans (max_le le_rfl hc) |>.trans_eq (by rw [← e])
    · refine (min_le_right _ _).trans (max_le ?_ hc)
      rw [Fin.sum_univ_four] at hs
      have e: t 2 = -((t 0+t 1)+t 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact (Valuation.map_add w _ _).trans (max_le le_rfl hc)
  · exact (lt_min (lt_max_of_lt_left (pos 0)) (lt_max_of_lt_left (pos 2))).ne'
theorem w284374 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (t: Fin 4 → F) (X: F) (hs: ∑ i, t i = 0)
    (hL0: ∀ i, t i ≠ 0) (h0: w (t 0) = maxCoordinateValuation w t) (hL21: ¬ CondSuccCondition D w t)
    (hL62: pairedWronskianRatio D w t < Arithmetic.LevelSeven.maxWronskianRatio D w t)
    (hX: w X ≤ w 2*max (w (jjImpl D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (subringIdentity D (t 1 / t 2))) (w (subringIdentity D (t 1 / t 3)))) (w (subringIdentity D (t 2 / t 3))))^2) :
    w ((∏ i, t i)^2*(X / t 0)^7 / t 0)^7 ≤ w 2^49*Arithmetic.LevelSeven.maxNonnegative_2 D w δ t := by
  have hT: t 0 ≠ 0 := hL0 0
  have hn: 0 < w (t 0) := (Valuation.pos_iff w).2 hT
  have le: ∀ i, w (t i) ≤ w (t 0) := fun i =>
    (Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)).trans_eq h0.symm
  have gen: ∀ f: F, w X ≤ w 2*w f^2 →
      w ((∏ i, t i)^2*(f^2 / t 0)^7 / t 0)^7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ t →
      w ((∏ i, t i)^2*(X / t 0)^7 / t 0)^7 ≤ w 2^49*Arithmetic.LevelSeven.maxNonnegative_2 D w δ t := by
    intro f hf hz
    have e: w ((∏ i, t i)^2*(X / t 0)^7 / t 0) ≤
        w (2^7*((∏ i, t i)^2*(f^2 / t 0)^7 / t 0)) := by
      rw [show (2: F)^7*((∏ i, t i)^2*(f^2 / t 0)^7 / t 0) =
        (∏ i, t i)^2*(2*f^2 / t 0)^7 / t 0 by ring]
      simp only [map_mul, map_div₀, map_pow]
      gcongr
    calc _ ≤ w (2^7*((∏ i, t i)^2*(f^2 / t 0)^7 / t 0))^7 :=
          pow_le_pow_left₀ zero_le e 7
      _ = w 2^49*w ((∏ i, t i)^2*(f^2 / t 0)^7 / t 0)^7 := by
          rw [map_mul, map_pow, mul_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul' le_rfl hz
  obtain ⟨hL7, hL113⟩ := w699498 D w t hs hL0 h0 hL21 hL62
  have hL246: 0 < smallerPairValuationRatio w t^5 := pow_pos (zero_lt_iff.2 hL113) 5
  have hL269: (Arithmetic.LevelSeven.maxWronskianRatio D w t*pairedWronskianRatio D w t)^7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ t := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2; exact le_max_of_le_left (le_max_left _ _)
  have hL239: ((w (t 0+t 1) / maxCoordinateValuation w t)^7*Arithmetic.LevelSeven.maxWronskianRatio D w t^2 / smallerPairValuationRatio w t^5)^7 ≤
      Arithmetic.LevelSeven.maxNonnegative_2 D w δ t := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2; exact le_max_of_le_left (le_max_right _ _)
  have hL230: Arithmetic.LevelSeven.maxNonnegative D w δ t^14 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ t := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2; exact le_max_of_le_right (le_max_right _ _)
  have A2: Arithmetic.LevelSeven.maxWronskianRatio D w t^2*smallerPairValuationRatio w t^2 ≤
      (w (t 0+t 1) / maxCoordinateValuation w t)^7*Arithmetic.LevelSeven.maxWronskianRatio D w t^2 / smallerPairValuationRatio w t^5 := by
    rw [le_div_iff₀ hL246]
    calc Arithmetic.LevelSeven.maxWronskianRatio D w t^2*smallerPairValuationRatio w t^2*smallerPairValuationRatio w t^5
        = Arithmetic.LevelSeven.maxWronskianRatio D w t^2*smallerPairValuationRatio w t^7 := by rw [mul_assoc, ← pow_add]
      _ ≤ Arithmetic.LevelSeven.maxWronskianRatio D w t^2*(w (t 0+t 1) / maxCoordinateValuation w t)^7 :=
          mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hL7 7)
      _ = _ := mul_comm _ _
  have hL144: ∀ i j, pp D w t i j = w (t i*t j*subringIdentity D (t i / t j)^7 / t 0^2) := by
    intro i j
    unfold pp
    rw [← h0, map_div₀, map_pow]
  have hpp: ∀ i j, w (t i*t j*subringIdentity D (t i / t j)^7 / t 0^2) ≤ Arithmetic.LevelSeven.maxWronskianRatio D w t := by
    intro i j
    rw [← hL144]
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w t c.1 c.2) (Finset.mem_univ (i, j))
  have hL256: ∀ i, i = 2 ∨ i = 3 → w (t i) / w (t 0) ≤ smallerPairValuationRatio w t := by
    intro i hi
    unfold smallerPairValuationRatio
    rw [← h0]
    refine div_le_div_of_nonneg_right (le_min ((le i).trans (le_max_left _ _)) ?_) zero_le
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have cross: ∀ i j k, i ≠ 0 → (k = 2 ∨ k = 3) →
      (∏ i, t i)^2*(subringIdentity D (t i / t j)^2 / t 0)^7 / t 0 =
        (t i*t j*subringIdentity D (t i / t j)^7 / t 0^2)^2*(t k / t 0)^2 →
      w ((∏ i, t i)^2*(subringIdentity D (t i / t j)^2 / t 0)^7 / t 0)^7 ≤
        Arithmetic.LevelSeven.maxNonnegative_2 D w δ t := by
    intro i j k _ hk e
    refine le_trans ?_ hL239
    apply pow_le_pow_left₀ zero_le _ 7
    rw [e, map_mul, map_pow, map_pow, map_div₀ w (t k)]
    exact (mul_le_mul' (pow_le_pow_left₀ zero_le (hpp i j) 2)
      (pow_le_pow_left₀ zero_le (hL256 k hk) 2)).trans A2
  rcases max_choice (w (jjImpl D δ (t 1 / t 3) (t 2 / t 3)))
    (max (max (w (subringIdentity D (t 1 / t 2))) (w (subringIdentity D (t 1 / t 3)))) (w (subringIdentity D (t 2 / t 3))))
    with hm | hm <;> rw [hm] at hX
  · refine gen _ hX (le_trans (le_of_eq ?_) hL230)
    unfold Arithmetic.LevelSeven.maxNonnegative at ⊢
    simp only [hL21, h0, ↓reduceIte]
    unfold matrixIdentityEqToP
    rw [← h0, show (∏ i, t i)^2*(jjImpl D δ (t 1 / t 3) (t 2 / t 3)^2 / t 0)^7 / t 0 =
      ((∏ i, t i)*jjImpl D δ (t 1 / t 3) (t 2 / t 3)^7 / t 0^4)^2 by field_simp]
    simp only [map_pow, map_div₀, map_mul, ← pow_mul, Nat.reduceMul]
  rcases max_choice (max (w (subringIdentity D (t 1 / t 2))) (w (subringIdentity D (t 1 / t 3)))) (w (subringIdentity D (t 2 / t 3)))
    with w304552 | w304552 <;> rw [w304552] at hX
  · rcases max_choice (w (subringIdentity D (t 1 / t 2))) (w (subringIdentity D (t 1 / t 3))) with w078760 | w078760 <;>
      rw [w078760] at hX
    · refine gen _ hX (cross 1 2 3 (by decide) (Or.inr rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
    · refine gen _ hX (cross 1 3 2 (by decide) (Or.inl rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
  · refine gen _ hX (le_trans ?_ hL269)
    apply pow_le_pow_left₀ zero_le _ 7
    rw [show (∏ i, t i)^2*(subringIdentity D (t 2 / t 3)^2 / t 0)^7 / t 0 =
      (t 2*t 3*subringIdentity D (t 2 / t 3)^7 / t 0^2)^2*(t 1 / t 0)^2 by
        rw [Fin.prod_univ_four]; field_simp]
    rw [map_mul, map_pow, map_pow, map_div₀ w (t 1)]
    have h1: (w (t 1) / w (t 0))^2 ≤ 1 := pow_le_one₀ zero_le ((div_le_one₀ hn).2 (le 1))
    have hnn: w (t 2*t 3*subringIdentity D (t 2 / t 3)^7 / t 0^2) ≤ pairedWronskianRatio D w t := by
      rw [← hL144]
      unfold pairedWronskianRatio
      exact le_max_right _ _
    calc _ ≤ w (t 2*t 3*subringIdentity D (t 2 / t 3)^7 / t 0^2)^2*1 := mul_le_mul' le_rfl h1
      _ = w (t 2*t 3*subringIdentity D (t 2 / t 3)^7 / t 0^2) *
          w (t 2*t 3*subringIdentity D (t 2 / t 3)^7 / t 0^2) := by rw [mul_one, sq]
      _ ≤ _ := mul_le_mul' (hpp 2 3) hnn
theorem w359941 (hA: w851393) (hS: v652425) (hN: w558669) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (q0: F → F)
    (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL1: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d: S.Dir) (σ: Perm (Fin 4)) (hσ: σ 0 = 0)
    (h1: (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ)))) (h2: (S.w d) ((u ∘ σ) 0) = maxCoordinateValuation (S.w d) (u ∘ σ))
    (hL12: (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)))) (h2' : S.finsuppStrictBound ((u ∘ σ) 0) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ))
    (hz: NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    isUnitIffEval S.finsuppStrictBound u ((prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (prodMemF D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hL19: (2: F) ≠ 0 := by
    have e: (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hap := S.subgroupEquivIdentity
  unfold Arithmetic.LevelSeven.dEqAdd
  rw [dite_cond_eq_true (eq_true hz)]
  obtain ⟨t, ht⟩ : ∃ t, t = toFunInvFun hz.choose u := ⟨_, rfl⟩
  have hspec: pairedWronskianRatio D S.finsuppStrictBound t < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u := ht ▸ hz.choose_spec
  rw [← ht]
  set τ := Equiv.swap (1: Fin 4) hz.choose.succ with hτ
  have htu: t = u ∘ τ := ht
  have hL105: τ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero hz.choose).symm
  have hL253: t 0 = u 0 := by rw [htu, Function.comp_apply, hL105]
  have hL20: ∏ i, t i = ∏ i, u i := by rw [htu]; exact Equiv.prod_comp τ u
  have hsum: ∑ i, t i = 0 := by
    rw [htu]
    exact (Equiv.sum_comp τ u).trans hu.eq
  have htne: ∀ j, t j ≠ 0 := fun j => by rw [htu]; exact hu.ne _
  have h0t: S.finsuppStrictBound (t 0) = maxCoordinateValuation S.finsuppStrictBound t := by
    rw [htu, w230684, Function.comp_apply, hL105]
    simpa [hσ, w230684] using h2'
  have hL62: pairedWronskianRatio D S.finsuppStrictBound t < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound t := by
    rw [htu, w408597]
    rw [htu] at hspec
    exact hspec
  set ρ := σ.trans τ with hρ
  have w573381: u ∘ σ = t ∘ ρ := by
    funext k
    simp [htu, hρ, hτ, Equiv.swap_apply_self]
  have hL15: ρ 0 = 0 := by simp [hρ, hσ, hL105]
  have hinj: ∀ a b: Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have hcases := w096659 (ρ 1) (ρ 2) (ρ 3)
    (fun e => absurd (hL15.trans e.symm) (hinj 0 1 (by decide)))
    (fun e => absurd (hL15.trans e.symm) (hinj 0 2 (by decide)))
    (fun e => absurd (hL15.trans e.symm) (hinj 0 3 (by decide)))
    (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  have hL21: ¬ CondSuccCondition D S.finsuppStrictBound t := by
    intro hN
    have key: ∀ j: Fin 3, (ρ (Equiv.swap 1 j.succ 1) = 1) →
        ((ρ (Equiv.swap 1 j.succ 2) = 2 ∧ ρ (Equiv.swap 1 j.succ 3) = 3) ∨
          (ρ (Equiv.swap 1 j.succ 2) = 3 ∧ ρ (Equiv.swap 1 j.succ 3) = 2)) → False := by
      intro j e1 hL31
      apply hL12 j
      have e: toFunInvFun j (u ∘ σ) = t ∘ ((Equiv.swap 1 j.succ).trans ρ) := by
        rw [w573381]; rfl
      rw [e]
      refine w906951 D S.finsuppStrictBound t hsum htne _ ?_ e1 hL31 hN
      show ρ (Equiv.swap 1 j.succ 0) = 0
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm, hL15]
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact key 0 (by simpa using a) (Or.inl ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inl ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 0 (by simpa using a) (Or.inr ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inr ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inr ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inl ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
  have hsize := w211898 D S.finsuppStrictBound S.δ0 hap hL19 t htne (ρ 1) (ρ 2) (ρ 3) hcases
  have hg: -(u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hh' : -(u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hU := hA.2.2.2 K F D u hu S q0 q hB hL1 hq d _ _ hg hh'
  have hX: S.finsuppStrictBound (prodMemF D S.δ0 q0 (u ∘ σ) - prodMemF D (S.δ d) (q d) (u ∘ σ)) ≤ S.finsuppStrictBound 2 *
      max (S.finsuppStrictBound (jjImpl D S.δ0 (t 1 / t 3) (t 2 / t 3))) (max (max (S.finsuppStrictBound (subringIdentity D (t 1 / t 2)))
        (S.finsuppStrictBound (subringIdentity D (t 1 / t 3)))) (S.finsuppStrictBound (subringIdentity D (t 2 / t 3))))^2 := by
    unfold prodMemF
    rw [Valuation.map_sub_swap]
    refine hU.trans ?_
    rw [w573381]
    gcongr
    exact hsize
  have hs := w284374 D S.finsuppStrictBound S.δ0 t _ hsum htne h0t hL21 hL62 hX
  rw [hL20, hL253] at hs
  have e: (u ∘ σ) 0 = u 0 := by simp [hσ]
  unfold isUnitIffEval
  rw [e, ← sub_div]
  exact hs
theorem w899627 {F: Type} [Field F] (w: Valuation F Γ) (a: Fin 4 → F)
    (τ: Perm (Fin 4)): maxCoordinateValuation w (a ∘ τ) = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((a ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this
theorem w571742 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (a b: F) (ha: a ≠ 0) (hb: b ≠ 0) :
    subringIdentity D (b / a) = -subringIdentity D (a / b) := by
  have hx: a / b ≠ 0 := div_ne_zero ha hb
  have hy: b / a ≠ 0 := div_ne_zero hb ha
  have hxy: a / b*(b / a) = 1 := by field_simp
  have h := D.leibniz (a / b) (b / a)
  rw [hxy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold subringIdentity
  generalize a / b = x at *
  generalize b / a = y at *
  calc D y / y = x*D y := by rw [div_eq_iff hy]; linear_combination (-D y)*hxy
    _ = -(y*D x) := by linear_combination -h
    _ = -(D x / x) := by rw [neg_inj, eq_div_iff hx]; linear_combination (D x)*hxy
theorem w190069 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (a: Fin 4 → F) (ha: ∀ i, a i ≠ 0)
    (i j: Fin 4): pp D w a i j = pp D w a j i := by
  unfold pp
  rw [w571742 D (a i) (a j) (ha i) (ha j), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]
theorem w707016 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (a: Fin 4 → F) (τ: Perm (Fin 4))
    (i j: Fin 4): pp D w (a ∘ τ) i j = pp D w a (τ i) (τ j) := by
  simp only [pp, Function.comp_apply, w899627]
theorem w645382 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (a: Fin 4 → F) (τ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (a ∘ τ) = Arithmetic.LevelSeven.maxWronskianRatio D w a := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w707016]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (a ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [w707016] using this
theorem w027193 :
    ∀ a b c: Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    ∀ i: Fin 3,
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (0: Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (0: Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0: Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0: Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0: Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0: Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (1: Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (1: Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1: Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1: Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1: Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1: Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (2: Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (2: Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2: Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2: Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2: Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2: Fin 3).succ 2))) := by
  decide
theorem w744955 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu0: ∀ i, u i ≠ 0)
    (σ: Perm (Fin 4)) (hσ: σ 0 = 0) (hz: ¬ NonnegativeMaxNonnegativeCondition D w u): ¬ NonnegativeMaxNonnegativeCondition D w (u ∘ σ) := by
  rintro ⟨i, hi⟩
  apply hz
  have hL220: ∀ k, σ k = ![0, σ 1, σ 2, σ 3] k := by
    intro k; fin_cases k <;> simp [hσ]
  have hL0: ∀ k, k ≠ 0 → σ k ≠ 0 := fun k hk h => hk (σ.injective (h.trans hσ.symm))
  have hdi: ∀ k l: Fin 4, k ≠ l → σ k ≠ σ l := fun k l w794563 h => w794563 (σ.injective h)
  rw [w645382] at hi
  have key := w027193 (σ 1) (σ 2) (σ 3) (hL0 1 (by decide)) (hL0 2 (by decide))
    (hL0 3 (by decide)) (hdi 1 2 (by decide)) (hdi 1 3 (by decide)) (hdi 2 3 (by decide)) i
  simp only [← hL220] at key
  rcases key with ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ <;>
  [refine ⟨0, lt_of_eq_of_lt ?_ hi⟩; refine ⟨1, lt_of_eq_of_lt ?_ hi⟩;
    refine ⟨2, lt_of_eq_of_lt ?_ hi⟩] <;>
  · simp only [Arithmetic.LevelSeven.pairedWronskianRatio, toFunInvFun]
    rw [w707016 D w (u ∘ σ), w707016 D w (u ∘ σ),
      w707016 D w u σ, w707016 D w u σ, w707016 D w u,
      w707016 D w u]
    rw [e0, e1]
    rcases he with ⟨e2, w694113⟩ | ⟨e2, w694113⟩
    · rw [e2, w694113]
    · rw [e2, w694113]
      congr 1
      exact w190069 D w u hu0 _ _
end SymbolDirection
end Arithmetic.LevelSeven
end
end
end
