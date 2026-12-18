import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData
import Conjectures.Goldbach.AlreadFourTerm.Geometry.TwoAdicUniformBounds3

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M71748 · FourTermFunctionFields.GetCondition -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace TwoAdicBounds
theorem w206594 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (s: Fin 4 → F) (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2: w 2 < 1)
    (hL2: w (s 0) ≤ w (s 1)) (h1: w (s 1) < maxCoordinateValuation w s)
    (h2s: w (s 2) = maxCoordinateValuation w s) (h3s: w (s 3) = maxCoordinateValuation w s)
    (hL47: ¬ CondSuccCondition D w s) (hz: Arithmetic.LevelSeven.dEqAdd D w δ s = Arithmetic.LevelSeven.maxNonnegative_2 D w δ s)
    (hL26: Arithmetic.LevelSeven.dEqAdd D w δ s = (smallerPairValuationRatio w s*Arithmetic.LevelSeven.maxWronskianRatio D w s)^14) (hL11: smallerPairValuationRatio w s = w (s 1 / s 3))
    (hep: Arithmetic.LevelSeven.maxWronskianRatio D w s = w (s 1 / s 3)*w (lam D s)^7) (hL: w (lam D s) ≠ 0) :
    w (s 0 / s 3)*w (jjImpl D δ (s 3 / s 1) (s 0 / s 1))^7 ≤ w (s 1 / s 3)*w (lam D s)^7 := by
  have hL0 := hL6.ne
  have hL108: ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hL0 i)
  have hA: maxCoordinateValuation w s ≠ 0 := by rw [← h3s]; exact hL108 3
  have hL534: 0 < maxCoordinateValuation w s := zero_lt_iff.2 hA
  have hμ: w (s 1 / s 3) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (hL108 1) (hL108 3)
  have hL68: smallerPairValuationRatio w s*Arithmetic.LevelSeven.maxWronskianRatio D w s ≠ 0 := by
    rw [hL11, hep]; exact mul_ne_zero hμ (mul_ne_zero hμ (pow_ne_zero _ hL))
  have hz' : (smallerPairValuationRatio w s*Arithmetic.LevelSeven.maxWronskianRatio D w s)^6*Arithmetic.LevelSeven.maxNonnegative D w δ s^8 ≤
      (smallerPairValuationRatio w s*Arithmetic.LevelSeven.maxWronskianRatio D w s)^6*(smallerPairValuationRatio w s*Arithmetic.LevelSeven.maxWronskianRatio D w s)^8 := by
    rw [← pow_add, ← hL26, hz]
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hL518 := (mul_le_mul_iff_right₀ (zero_lt_iff.2 (pow_ne_zero 6 hL68))).1 hz'
  have hjs: Arithmetic.LevelSeven.maxNonnegative D w δ s ≤ smallerPairValuationRatio w s*Arithmetic.LevelSeven.maxWronskianRatio D w s :=
    (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 hL518
  have h0: w (s 0) ≠ maxCoordinateValuation w s :=
    ne_of_lt (lt_of_le_of_lt hL2 h1)
  have e0: existsFrameFlat s 0 = s 2 := rfl
  have e1: existsFrameFlat s 1 = s 3 := rfl
  have e2: existsFrameFlat s 2 = s 0 := rfl
  have w694113: existsFrameFlat s 3 = s 1 := rfl
  have hle: ∀ j, w (s j) ≤ maxCoordinateValuation w s := fun j =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ j)
  have hnA: maxCoordinateValuation w (existsFrameFlat s) = maxCoordinateValuation w s := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (congrArg w e0).le.trans (hle 2)
      · exact (congrArg w e1).le.trans (hle 3)
      · exact (congrArg w e2).le.trans (hle 0)
      · exact (congrArg w w694113).le.trans (hle 1)
    · rw [← h3s, ← e1]
      exact Finset.le_sup (f := fun i => w (existsFrameFlat s i)) (Finset.mem_univ 1)
  unfold Arithmetic.LevelSeven.maxNonnegative at hjs
  rw [if_neg hL47, if_neg h0] at hjs
  unfold matrixIdentityEqToP at hjs
  rw [hnA, hL11, hep, Fin.prod_univ_four, e0, e1, e2, w694113] at hjs
  have h4: maxCoordinateValuation w s^4 = w (s 2*s 3^3) := by
    rw [map_mul, map_pow, h2s, h3s, ← pow_succ']
  rw [h4, ← map_div₀] at hjs
  have hF: s 2*s 3*s 0*s 1*jjImpl D δ (s 3 / s 1) (s 0 / s 1)^7 / (s 2*s 3^3) =
      s 0 / s 3*jjImpl D δ (s 3 / s 1) (s 0 / s 1)^7*(s 1 / s 3) := by
    have := hL0 2
    have := hL0 3
    field_simp
  rw [hF, map_mul, ← mul_assoc, mul_right_comm (w (s 1 / s 3)) (w (s 1 / s 3))] at hjs
  have hfin := (mul_le_mul_iff_left₀ (zero_lt_iff.2 hμ)).1 hjs
  rw [map_mul, map_pow] at hfin
  exact hfin
theorem w539368 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) :
    (∀ a b, w (δ (a+b) - δ a - δ b) ≤ w 2*max (w a) (w b)) ∧
    ∀ a b, w (δ (a*b) - a*δ b - b*δ a) ≤ w 2*(w a*w b) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := hap.add a b
    simpa only [Nat.cast_ofNat] using this
  · have := hap.mul a b
    simpa only [Nat.cast_ofNat] using this
theorem w596669 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  obtain ⟨hL360, hmul⟩ := w539368 hap
  have h0: δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have h1: w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simpa using this
  have hm: w (δ (-1)) ≤ w 2 := by
    have := hL360 1 (-1)
    rw [add_neg_cancel, h0, w.map_neg 1, max_self, w.map_one, mul_one] at this
    have e: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1
  exact ⟨h0, h1, hm⟩
theorem w213776 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) {g: F} (hg: g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (-g) / (-g) = δ g / g+e := by
  obtain ⟨-, -, hm⟩ := w596669 hap
  have hY := (w539368 hap).2 (-1) g
  rw [w.map_neg 1, w.map_one, one_mul, neg_one_mul] at hY
  refine ⟨-(δ (-g)+δ g) / g, ?_, by field_simp; ring⟩
  have key: w (δ (-g)+δ g) ≤ w 2*w g := by
    have e: δ (-g)+δ g = (δ (-g) - -1*δ g - g*δ (-1))+g*δ (-1) := by ring
    rw [e]
    refine Valuation.map_add_le _ hY ?_
    rw [map_mul, mul_comm (w 2)]
    exact mul_le_mul' le_rfl hm
  rw [map_div₀, Valuation.map_neg]
  exact div_le_of_le_mul₀ zero_le' zero_le' key
theorem w564966 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) {g: F} (hg: g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (1 / g) / (1 / g) = -(δ g / g)+e := by
  obtain ⟨-, h1, -⟩ := w596669 hap
  have hY := (w539368 hap).2 g (1 / g)
  have hg1: g*(1 / g) = 1 := mul_one_div_cancel hg
  have hw1: w g*w (1 / g) = 1 := by rw [← map_mul, hg1, map_one]
  rw [hw1, mul_one, hg1] at hY
  refine ⟨δ (1 / g) / (1 / g)+δ g / g, ?_, by ring⟩
  have e: δ (1 / g) / (1 / g)+δ g / g = δ 1 - (δ 1 - g*δ (1 / g) - 1 / g*δ g) := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [e]
  exact Valuation.map_sub_le _ h1 hY
theorem w011127 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) {a b: F} (ha: a ≠ 0) (hb: b ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (a*b) / (a*b) = δ a / a+δ b / b+e := by
  have hY := (w539368 hap).2 a b
  refine ⟨(δ (a*b) - a*δ b - b*δ a) / (a*b), ?_, by field_simp; ring⟩
  rw [map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le' zero_le' hY
theorem w343217 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {a b: F} (ha: a ≠ 0) (hb: b ≠ 0) :
    subringIdentity D (a*b) = subringIdentity D a+subringIdentity D b := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w477730 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g: F} (hg: g ≠ 0) :
    subringIdentity D (-g) = subringIdentity D g ∧ subringIdentity D (1 / g) = -subringIdentity D g := by
  refine ⟨by unfold subringIdentity; rw [D.map_neg, neg_div_neg_eq], ?_⟩
  have h := w343217 D hg (one_div_ne_zero hg)
  rw [mul_one_div_cancel hg] at h
  have h1: subringIdentity D 1 = 0 := by unfold subringIdentity; rw [D.map_one_eq_zero, zero_div]
  rw [h1] at h
  linear_combination -h
theorem w534476 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (a b: F) :
    symbol D δ a b = δ a / a*subringIdentity D b - δ b / b*subringIdentity D a := by
  unfold symbol subringIdentity
  ring
theorem w020263 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g h: F)
    (hg: g ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ (-g) (-h)+jjImpl D δ (1 / g) (h / g)) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) ∧
    w (jjImpl D δ (-g) h - jjImpl D δ g h) ≤ w (subringIdentity D h) := by
  have hL268: ∀ (x: F) (M: Γ), w x ≤ w 2*M → w (x / 2) ≤ M := by
    intro x M hx
    rw [map_div₀]
    exact div_le_of_le_mul₀ zero_le' zero_le' (by rwa [mul_comm] at hx)
  have hL130: ∀ (e x: F) (M: Γ), w e ≤ w 2 → w x ≤ M → w (e*x) ≤ w 2*M := by
    intro e x M he hx
    rw [map_mul]
    exact mul_le_mul' he hx
  obtain ⟨e1, he1, hL87⟩ := w213776 hap hg
  obtain ⟨e2, w441559, hL66⟩ := w213776 hap hh
  obtain ⟨w694113, w166399, w491648⟩ := w564966 hap hg
  obtain ⟨hL139, w337467, w356582⟩ := w011127 hap hh (one_div_ne_zero hg)
  obtain ⟨hL266, w144416⟩ := w477730 D hg
  obtain ⟨hL474, -⟩ := w477730 D hh
  have hL442 := w343217 D hh (one_div_ne_zero hg)
  have hL346: w (subringIdentity D g) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := le_max_left _ _
  have hL275: w (subringIdentity D h) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := le_max_right _ _
  constructor
  · unfold jjImpl
    rw [← add_div]
    apply hL268
    have key: symbol D δ (-g) (-h)+symbol D δ (1 / g) (h / g) =
        e1*subringIdentity D h - e2*subringIdentity D g+w694113*subringIdentity D h+hL139*subringIdentity D g := by
      rw [div_eq_mul_one_div h g, w534476, w534476,
        hL87, hL66, w356582, w491648, hL442, w144416, hL266, hL474]
      ring
    rw [key]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · exact hL130 _ _ _ he1 hL275
    · exact hL130 _ _ _ w441559 hL346
    · exact hL130 _ _ _ w166399 hL275
    · exact hL130 _ _ _ w337467 hL346
  · unfold jjImpl
    rw [← sub_div]
    apply hL268
    have key: symbol D δ (-g) h - symbol D δ g h = e1*subringIdentity D h := by
      rw [w534476, w534476, hL87, hL266]
      ring
    rw [key]
    exact hL130 _ _ _ he1 le_rfl
theorem w291411 {a b: Γ} (h: a^7 < b^7): a < b := by
  by_contra hc
  exact absurd h (not_lt.2 (pow_le_pow_left₀ zero_le (not_lt.1 hc) 7))
theorem w674702 {α μ L T J x: Γ} (hL40: α ≤ μ) (hμ: μ < 1) (hL: L ≠ 0)
    (hT: μ*L < T) (hB: α*T^7 ≤ μ*L^7) (hL24: α*J^7 ≤ μ*L^7)
    (hx: x ≤ J ∨ x ≤ T ∨ x ≤ L): α*x^2 < L*T := by
  have hL12: 0 < L := zero_lt_iff.2 hL
  have hα1: α < 1 := lt_of_le_of_lt hL40 hμ
  have hL378: α*L < T := lt_of_le_of_lt (mul_le_mul_left hL40 L) hT
  have hL50: 0 < T := lt_of_le_of_lt zero_le hT
  have hL511: α*L^2 < L*T := by
    calc α*L^2 = (α*L)*L := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T*L := mul_lt_mul_of_pos_right hL378 hL12
      _ = L*T := mul_comm _ _
  have hL396: α*T^2 < L*T := by
    have hL149: α*T < L := by
      apply w291411
      have hL508: α^6*μ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le hα1.le)) hμ
      calc (α*T)^7 = α^6*(α*T^7) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ α^6*(μ*L^7) := mul_le_mul_right hB _
        _ = (α^6*μ)*L^7 := (mul_assoc _ _ _).symm
        _ < L^7 := mul_lt_of_lt_one_left (pow_pos hL12 7) hL508
    calc α*T^2 = (α*T)*T := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < L*T := mul_lt_mul_of_pos_right hL149 hL50
  have hL400: α*J^2 < L*T := by
    apply w291411
    have hL160: (μ*L)^7 < T^7 := pow_lt_pow_left₀ hT zero_le (by norm_num)
    have h5: α^5*μ^2 ≤ μ^7 := by
      calc α^5*μ^2 ≤ μ^5*μ^2 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le hL40 5) _
        _ = μ^7 := (pow_add _ _ _).symm
    calc (α*J^2)^7 = α^5*(α*J^7)^2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ α^5*(μ*L^7)^2 := mul_le_mul_right (pow_le_pow_left₀ zero_le hL24 2) _
      _ = (α^5*μ^2)*L^14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ μ^7*L^14 := mul_le_mul_left h5 _
      _ = (μ*L)^7*L^7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T^7*L^7 := mul_lt_mul_of_pos_right hL160 (pow_pos hL12 7)
      _ = (L*T)^7 := by rw [mul_pow, mul_comm]
  have mono: ∀ y, x ≤ y → α*y^2 < L*T → α*x^2 < L*T := fun y hy h =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le hy 2) _) h
  rcases hx with h | h | h
  · exact mono _ h hL400
  · exact mono _ h hL396
  · exact mono _ h hL511
theorem w217314 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q)
    (s: Fin 4 → F) (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2: w 2 < 1) (hL2: w (s 0) ≤ w (s 1))
      (h1: w (s 1) < maxCoordinateValuation w s)
    (h2s: w (s 2) = maxCoordinateValuation w s) (h3s: w (s 3) = maxCoordinateValuation w s)
    (hT: w (s 1 / s 3)*w (lam D s) < w (subringIdentity D (s 0 / s 1)))
    (hB: w (s 0 / s 3)*w (subringIdentity D (s 0 / s 1))^7 ≤ w (s 1 / s 3)*w (lam D s)^7)
    (hL24: w (s 0 / s 3)*w (jjImpl D δ (s 3 / s 1) (s 0 / s 1))^7 ≤ w (s 1 / s 3)*w (lam D s)^7)
      :
    w (s 0 / s 3*prodMemF D δ q (s ∘ swap 0 2)) < w (lam D s)*w (subringIdentity D (s 0 / s 1)) := by
  have hL0 := hL6.ne
  set a := s 0 / s 3 with w112074
  set b := s 1 / s 3 with w749989
  have ha0: a ≠ 0 := div_ne_zero (hL0 0) (hL0 3)
  have hL70: b ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hL8: lam D s = subringIdentity D b := rfl
  have hom: ∀ x: F, subringIdentity D (-x) = subringIdentity D x := fun x => by
    unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
  have hL210: prodMemF D δ q (s ∘ swap 0 2) = natDegreeIdentity D δ q (-b) (-a) := by
    unfold prodMemF
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div, w112074, w749989]
  have h3: w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (hL0 3)
  have hL40: w a ≤ w b := by
    rw [w112074, w749989, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left hL2 _
  have hμ: w b < 1 := by
    rw [w749989, map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le h1)).2 h1
  have hα0: w a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have hL322: 0 < w (subringIdentity D (s 0 / s 1)) := lt_of_le_of_lt zero_le hT
  have hL: w (lam D s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hB
    have := le_antisymm hB zero_le
    rcases mul_eq_zero.1 this with h | h
    · exact hα0 h
    · exact hL322.ne' (pow_eq_zero_iff (by norm_num) |>.1 h)
  rw [hL8] at hL hT hB hL24 ⊢
  have hsq := fun x => @w674702 (w a) (w b) (w (subringIdentity D b)) (w (subringIdentity D (s 0 / s 1)))
    (w (jjImpl D δ (s 3 / s 1) (s 0 / s 1))) x hL40 hμ hL hT hB hL24
  have hL217: w (subringIdentity D a) ≤ w (subringIdentity D (s 0 / s 1)) ∨ w (subringIdentity D a) ≤ w (subringIdentity D b) :=
    le_max_iff.1 (w522074 D w s hL6 (h2s.trans h3s.symm)).1
  have hJ' : w (jjImpl D δ (-b) (-a)) ≤ w (jjImpl D δ (s 3 / s 1) (s 0 / s 1)) ∨
      w (jjImpl D δ (-b) (-a)) ≤ w (subringIdentity D (s 0 / s 1)) ∨ w (jjImpl D δ (-b) (-a)) ≤ w (subringIdentity D b) := by
    obtain ⟨hF, -⟩ := w020263 D w δ hap b a hL70 ha0
    have e1: 1 / b = s 3 / s 1 := by rw [w749989, one_div_div]
    have e2: a / b = s 0 / s 1 := by
      rw [w112074, w749989]; field_simp [hL0 1, hL0 3]
    rw [e1, e2] at hF
    have hs: jjImpl D δ (-b) (-a) = (jjImpl D δ (-b) (-a)+jjImpl D δ (s 3 / s 1) (s 0 / s 1)) -
        jjImpl D δ (s 3 / s 1) (s 0 / s 1) := by ring
    have hle: w (jjImpl D δ (-b) (-a)) ≤ max (w (jjImpl D δ (-b) (-a)+jjImpl D δ (s 3 / s 1) (s 0 / s 1)))
        (w (jjImpl D δ (s 3 / s 1) (s 0 / s 1))) :=
      calc w (jjImpl D δ (-b) (-a)) = w ((jjImpl D δ (-b) (-a)+jjImpl D δ (s 3 / s 1) (s 0 / s 1)) -
            jjImpl D δ (s 3 / s 1) (s 0 / s 1)) := congrArg w hs
        _ ≤ _ := w.map_sub _ _
    rcases le_max_iff.1 hle with h | h
    · rcases le_max_iff.1 (h.trans hF) with h' | h'
      · right; right; exact h'
      · rcases hL217 with h'' | h''
        · right; left; exact h'.trans h''
        · right; right; exact h'.trans h''
    · left; exact h
  have hq: ∀ g: F, w (q g / g^2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le
  rw [hL210]
  unfold natDegreeIdentity
  rw [hom, hom, mul_add, mul_add, mul_add]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow]; exact hsq _ hJ'
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (hL217.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (Or.inr (Or.inr le_rfl))
  · rw [map_mul, map_mul]
    rcases hL217 with h | h
    · calc w a*(w (subringIdentity D b)*w (subringIdentity D a)) ≤ w a*(w (subringIdentity D b)*w (subringIdentity D (s 0 / s 1))) :=
            mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (subringIdentity D b)*w (subringIdentity D (s 0 / s 1)) :=
            mul_lt_of_lt_one_left (mul_pos (zero_lt_iff.2 hL) hL322) (lt_of_le_of_lt hL40 hμ)
    · calc w a*(w (subringIdentity D b)*w (subringIdentity D a)) ≤ w a*w (subringIdentity D b)^2 := by
            rw [sq]; exact mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (subringIdentity D b)*w (subringIdentity D (s 0 / s 1)) := hsq _ (Or.inr (Or.inr le_rfl))
theorem w896751 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (s: Fin 4 → F) (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s)
    (h2: w 2 < 1) (hL2: w (s 0) ≤ w (s 1)) (h1: w (s 1) < maxCoordinateValuation w s)
    (h2s: w (s 2) = maxCoordinateValuation w s) (h3s: w (s 3) = maxCoordinateValuation w s)
    (hT: w (s 1 / s 3)*w (lam D s) < w (subringIdentity D (s 0 / s 1)))
    (hL79: w (s 0 / s 3*prodMemF D δ q (s ∘ swap 0 2)) < w (lam D s)*w (subringIdentity D (s 0 / s 1))) :
    w (s 0*prodMemF D δ q (s ∘ swap 0 2) / s 2^2+subringIdentity D (s 1 / s 3)*gam D s / s 2) =
      w (lam D s*subringIdentity D (s 0 / s 1) / s 2) := by
  have hL0 := hL6.ne
  have hN: maxCoordinateValuation w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (hL0 3)
  have h32: w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hμ: w (s 1 / s 3) < 1 := by
    rw [map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le' h1)).2 h1
  have hL40: w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right hL2 zero_le'
  have hα: w (s 0 / s 3) < 1 := lt_of_le_of_lt hL40 hμ
  have hL163: 0 < w (subringIdentity D (s 0 / s 1)) := lt_of_le_of_lt zero_le' hT
  obtain ⟨hB1, hL58⟩ := w522074 D w s hL6 (h2s.trans h3s.symm)
  have hL149: w (s 0 / s 3)*w (subringIdentity D (s 0 / s 3)) < w (subringIdentity D (s 0 / s 1)) := by
    rcases max_choice (w (subringIdentity D (s 0 / s 1))) (w (subringIdentity D (s 1 / s 3))) with hm | hm
    · rw [hm] at hB1
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hB1) (mul_lt_of_lt_one_left hL163 hα)
    · rw [hm] at hB1
      calc w (s 0 / s 3)*w (subringIdentity D (s 0 / s 3)) ≤ w (s 1 / s 3)*w (subringIdentity D (s 1 / s 3)) :=
            mul_le_mul' hL40 hB1
        _ < _ := hT
  have h23: w (subringIdentity D (s 2 / s 3)) < w (subringIdentity D (s 0 / s 1)) :=
    lt_of_le_of_lt hL58 (max_lt hL149 hT)
  have hL202: w (gam D s) = w (subringIdentity D (s 0 / s 1)) := by
    unfold gam; exact Valuation.map_add_eq_of_lt_left _ h23
  have hB: w (subringIdentity D (s 1 / s 3)*gam D s / s 2) = w (lam D s*subringIdentity D (s 0 / s 1) / s 2) := by
    simp only [map_mul, map_div₀, hL202]; rfl
  have hA: w (s 0*prodMemF D δ q (s ∘ swap 0 2) / s 2^2) <
      w (lam D s*subringIdentity D (s 0 / s 1) / s 2) := by
    have he1: s 0*prodMemF D δ q (s ∘ swap 0 2) / s 2^2 =
        s 0 / s 3*prodMemF D δ q (s ∘ swap 0 2)*(s 3 / s 2) / s 2 := by
      field_simp [hL0 2, hL0 3]
    have hL407: 0 < w (s 2) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hL0 2))
    have hl: w (s 0*prodMemF D δ q (s ∘ swap 0 2) / s 2^2) =
        w (s 0 / s 3*prodMemF D δ q (s ∘ swap 0 2)) / w (s 2) := by
      rw [he1, map_div₀, map_mul, h32, mul_one]
    have hr: w (lam D s*subringIdentity D (s 0 / s 1) / s 2) =
        w (lam D s)*w (subringIdentity D (s 0 / s 1)) / w (s 2) := by
      rw [map_div₀, map_mul]
    rw [hl, hr, div_lt_div_iff_of_pos_right hL407]
    exact hL79
  rw [Valuation.map_add_eq_of_lt_right _ (hB ▸ hA), hB]
theorem w294133 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (s: Fin 4 → F)
    (h0: w (s 0) < w (s 2)) (hL512: w (s 0) < w (s 3)) (hnc: ¬ w (s 0+s 1) < w (s 1)) :
    ∀ i, ¬ CondSuccCondition D w (toFunInvFun i s) := by
  intro i hN
  obtain ⟨-, h, -⟩ := hN
  fin_cases i
  · exact hnc (by simpa [toFunInvFun] using h)
  · have h' : w (s 0+s 2) < w (s 2) := by simpa [toFunInvFun, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h0] at h'; exact lt_irrefl _ h'
  · have h' : w (s 0+s 3) < w (s 3) := by simpa [toFunInvFun, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ hL512] at h'; exact lt_irrefl _ h'
theorem w808012 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (s: Fin 4 → F) (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2: w 2 < 1)
    (hL2: w (s 0) ≤ w (s 1)) (h1: w (s 1) < maxCoordinateValuation w s)
    (h2s: w (s 2) = maxCoordinateValuation w s) (h3s: w (s 3) = maxCoordinateValuation w s)
    (hnc: ¬ w (s 0+s 1) < w (s 1)) (hT: w (s 1 / s 3)*w (lam D s) < w (subringIdentity D (s 0 / s 1)))
    (hL79: w (s 0 / s 3*prodMemF D δ q (s ∘ swap 0 2)) < w (lam D s)*w (subringIdentity D (s 0 / s 1)))
    (hq: ∀ E, GamEquivCondition D w δ q s E → isUnitIffEval w s E ≤ w 2^49*Arithmetic.LevelSeven.dEqAdd D w δ s)
    (hL26: Arithmetic.LevelSeven.dEqAdd D w δ s = (smallerPairValuationRatio w s*Arithmetic.LevelSeven.maxWronskianRatio D w s)^14) (hL11: smallerPairValuationRatio w s = w (s 1 / s 3))
    (hep: Arithmetic.LevelSeven.maxWronskianRatio D w s = w (s 1 / s 3)*w (lam D s)^7) :
    w (s 0 / s 1*w563421 D s^7) ≤ w 2^7*w (s 1 / s 3)^4 / w (s 1 / s 3)^3 := by
  have hL0 := hL6.ne
  by_cases hL: lam D s = 0
  · have: w563421 D s = 0 := by unfold w563421; rw [hL, div_zero]
    rw [this]; simp
  have hN: maxCoordinateValuation w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (hL0 3)
  have hL527: 0 < maxCoordinateValuation w s := zero_lt_iff.2 hN
  have hlt: w (s 0) < maxCoordinateValuation w s :=
    lt_of_le_of_lt hL2 h1
  have hE: GamEquivCondition D w δ q s (s 0*prodMemF D δ q (s ∘ swap 0 2) / s 2^2 +
      subringIdentity D (s 1 / s 3)*gam D s / s 2) :=
    Or.inr ⟨w294133 D w s (h2s ▸ hlt) (h3s ▸ hlt) hnc,
      Or.inr ⟨hlt, h2s, h3s, rfl⟩⟩
  have hL367 := w896751 D w δ q s hL6 h2 hL2 h1 h2s h3s hT hL79
  have hL20 := hq _ hE
  rw [hL26, hL11, hep] at hL20
  unfold isUnitIffEval at hL20
  have h32: w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hP: w ((∏ i, s i)^2*(s 0*prodMemF D δ q (s ∘ swap 0 2) / s 2^2 +
      subringIdentity D (s 1 / s 3)*gam D s / s 2)^7 / s 0) =
      w (s 0 / s 1*w563421 D s^7)*w ((s 1 / s 3)^3*lam D s^14) := by
    have e1: w ((∏ i, s i)^2*(s 0*prodMemF D δ q (s ∘ swap 0 2) / s 2^2 +
        subringIdentity D (s 1 / s 3)*gam D s / s 2)^7 / s 0) =
        w ((∏ i, s i)^2*(lam D s*subringIdentity D (s 0 / s 1) / s 2)^7 / s 0) := by
      simp only [map_mul, map_div₀, map_pow, hL367]
    have e2: (∏ i, s i)^2*(lam D s*subringIdentity D (s 0 / s 1) / s 2)^7 / s 0 =
        s 0 / s 1*w563421 D s^7*((s 1 / s 3)^3*lam D s^14)*(s 3 / s 2)^5 := by
      unfold w563421
      rw [Fin.prod_univ_four]
      field_simp [hL0 0, hL0 1, hL0 2, hL0 3, hL]
    rw [e1, e2, map_mul, map_pow, h32, one_pow, mul_one, map_mul]
  have hR: w 2^49*(w (s 1 / s 3)*(w (s 1 / s 3)*w (lam D s)^7))^14 =
      (w (2^7*(s 1 / s 3)^4 / (s 1 / s 3)^3)*w ((s 1 / s 3)^3*lam D s^14))^7 := by
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp [hL0 1, hL0 3]
  rw [hP, hR] at hL20
  have hc: 0 < w ((s 1 / s 3)^3*lam D s^14) := by
    refine zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ?_)
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (hL0 1) (hL0 3))) (pow_ne_zero _ hL)
  have h7 := le_of_pow_le_pow_left₀ (by norm_num) zero_le' hL20
  have w376869 := le_of_mul_le_mul_right h7 hc
  simpa only [map_mul, map_div₀, map_pow] using w376869
theorem w419826 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q)
    (s: Fin 4 → F) (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2: w 2 < 1) (hL2: w (s 0) ≤ w (s 1))
    (h2s: w (s 2) = maxCoordinateValuation w s) (h3s: w (s 3) = maxCoordinateValuation w s) (hcan: w (s 0+s 1) < w (s 1)) :
    w (s 1 / s 3)*w (lam D s)*w (subringIdentity D (s 0 / s 1)) ≤ max (w (gam_3 D δ q s))
      (w ((s 0+s 1) / s 3)^2 *
      max (max (w (jjImpl D δ (s 1 / s 3) ((s 0+s 1) / s 3))^2) (w (subringIdentity D ((s 0+s 1) / s 3))^2))
        (max (w (lam D s)^2) (w (lam D s)*w (subringIdentity D ((s 0+s 1) / s 3))))) := by
  have hs0 := hL6.ne 0
  have hs1 := hL6.ne 1
  have hL54 := hL6.ne 3
  have hL332: s 0+s 1 ≠ 0 := hL6.off 0 1 (by decide)
  have hsum: s 0+s 1+s 2+s 3 = 0 := by
    have := hL6.eq; rw [Fin.sum_univ_four] at this; exact this
  have hc0: s 1 / s 3 ≠ 0 := div_ne_zero hs1 hL54
  have hL70: (s 0+s 1) / s 3 ≠ 0 := div_ne_zero hL332 hL54
  have hx1: s 0 / s 1+1 ≠ 0 := by
    rw [div_add_one hs1]; exact div_ne_zero hL332 hs1
  have hL301: (s 0+s 1) / s 3 = s 1 / s 3*(s 0 / s 1+1) := by
    field_simp
  have hU: -s 1 / s 3 = -(s 1 / s 3) := neg_div _ _
  have hL271: subringIdentity D (-s 1 / s 3) = lam D s := by
    unfold lam subringIdentity; rw [hU, map_neg, neg_div_neg_eq]
  have hL249: D ((s 0+s 1) / s 3) =
      s 1 / s 3*D (s 0 / s 1)+(s 0 / s 1+1)*D (s 1 / s 3) := by
    rw [hL301, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero, add_zero]
  have hY: (s 0+s 1) / s 3*subringIdentity D (-s 1 / s 3) *
      (subringIdentity D ((s 0+s 1) / s 3) - subringIdentity D (-s 1 / s 3)) = lam D s*(s 1 / s 3)*D (s 0 / s 1) := by
    have key: ∀ c x e f: F, c ≠ 0 → x+1 ≠ 0 →
        c*(x+1)*(e / c)*((c*f+(x+1)*e) / (c*(x+1)) - e / c) =
          e / c*c*f := by
      intro c x e f hc hx; field_simp; ring
    rw [hL271]; unfold lam subringIdentity; rw [hL249, hL301]
    exact key _ _ _ _ hc0 hx1
  have hL498: 1+(s 0+s 1) / s 3 = -(s 2 / s 3) := by
    field_simp
    linear_combination hsum
  have hnA: maxCoordinateValuation w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 hL54
  have hL206: w (1+(s 0+s 1) / s 3) = 1 := by
    rw [hL498, Valuation.map_neg, map_div₀, h2s, h3s, div_self hnA]
  have h1b: 1+(s 0+s 1) / s 3 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hL206; exact zero_ne_one hL206
  have hH: gam_3 D δ q s*(1+(s 0+s 1) / s 3)^2 =
      ((s 0+s 1) / s 3)^2*natDegreeIdentity D δ q (-s 1 / s 3) ((s 0+s 1) / s 3) +
        lam D s*(s 1 / s 3)*D (s 0 / s 1) := by
    rw [← hY]; unfold gam_3; dsimp only; exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)
  have hw01: w (s 0) = w (s 1) := by
    by_contra hL0
    exact absurd (w.map_add_eq_of_lt_right (lt_of_le_of_ne hL2 hL0)) (ne_of_lt hcan)
  have hwx: w (s 0 / s 1) = 1 := by
    rw [map_div₀, hw01, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have hL89: D (s 0 / s 1) = s 0 / s 1*subringIdentity D (s 0 / s 1) := by
    unfold subringIdentity; rw [mul_div_cancel₀ _ (div_ne_zero hs0 hs1)]
  have hL413: w (lam D s*(s 1 / s 3)*D (s 0 / s 1)) =
      w (s 1 / s 3)*w (lam D s)*w (subringIdentity D (s 0 / s 1)) := by
    rw [hL89, map_mul, map_mul, map_mul, hwx, one_mul, mul_comm (w (lam D s))]
  have hL258: w (lam D s*(s 1 / s 3)*D (s 0 / s 1)) ≤ max (w (gam_3 D δ q s))
      (w (((s 0+s 1) / s 3)^2*natDegreeIdentity D δ q (-s 1 / s 3) ((s 0+s 1) / s 3))) := by
    have e: lam D s*(s 1 / s 3)*D (s 0 / s 1) = gam_3 D δ q s*(1+(s 0+s 1) / s 3)^2 -
        ((s 0+s 1) / s 3)^2*natDegreeIdentity D δ q (-s 1 / s 3) ((s 0+s 1) / s 3) := by
      rw [hH]; ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) le_rfl)
    rw [map_mul, map_pow, hL206, one_pow, mul_one]
  have hL125: ∀ g: F, g ≠ 0 → w (q g / g^2) ≤ 1 := by
    intro g hg; rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le'
  have hj: w (jjImpl D δ (-(s 1 / s 3)) ((s 0+s 1) / s 3)) ≤
      max (w (jjImpl D δ (s 1 / s 3) ((s 0+s 1) / s 3))) (w (subringIdentity D ((s 0+s 1) / s 3))) := by
    have h := (w020263 D w δ hap (s 1 / s 3) ((s 0+s 1) / s 3) hc0 hL70).2
    rw [← sub_add_cancel (jjImpl D δ (-(s 1 / s 3)) ((s 0+s 1) / s 3))
      (jjImpl D δ (s 1 / s 3) ((s 0+s 1) / s 3))]
    exact (Valuation.map_add w _ _).trans
      (max_le (h.trans (le_max_right _ _)) (le_max_left _ _))
  have hL210: w (natDegreeIdentity D δ q (-s 1 / s 3) ((s 0+s 1) / s 3)) ≤
      max (max (w (jjImpl D δ (s 1 / s 3) ((s 0+s 1) / s 3))^2)
        (w (subringIdentity D ((s 0+s 1) / s 3))^2))
        (max (w (lam D s)^2) (w (lam D s)*w (subringIdentity D ((s 0+s 1) / s 3)))) := by
    unfold natDegreeIdentity
    rw [hL271, hU]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      refine le_max_of_le_left ?_
      rcases le_total (w (jjImpl D δ (s 1 / s 3) ((s 0+s 1) / s 3)))
        (w (subringIdentity D ((s 0+s 1) / s 3))) with h | h
      · rw [max_eq_right h] at hj
        exact le_max_of_le_right (pow_le_pow_left₀ zero_le' hj 2)
      · rw [max_eq_left h] at hj
        exact le_max_of_le_left (pow_le_pow_left₀ zero_le' hj 2)
    · rw [map_mul, map_pow]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      calc _ ≤ 1*w (subringIdentity D ((s 0+s 1) / s 3))^2 :=
            mul_le_mul' (hL125 _ (neg_ne_zero.2 hc0)) le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_left ?_)
      calc _ ≤ 1*w (lam D s)^2 := mul_le_mul' (hL125 _ hL70) le_rfl
        _ = _ := one_mul _
    · rw [map_mul]
      exact le_max_of_le_right (le_max_right _ _)
  rw [← hL413]
  refine hL258.trans (max_le_max le_rfl ?_)
  rw [map_mul, map_pow]
  exact mul_le_mul' le_rfl hL210
theorem w644710 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (s: Fin 4 → F) (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2: w 2 < 1) (hL2: w (s 0) ≤ w (s 1))
    (h2s: w (s 2) = maxCoordinateValuation w s) (h3s: w (s 3) = maxCoordinateValuation w s) (hcan: w (s 0+s 1) < w (s 1)) :
    w (D ((s 0+s 1) / s 3)) ≤ max (w (s 1 / s 3)*w (subringIdentity D (s 0 / s 1)))
      (w ((s 0+s 1) / s 3)*w (lam D s)) := by
  have hL0 := hL6.ne
  have hx: s 1 / s 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hr: s 0 / s 1 ≠ 0 := div_ne_zero (hL0 0) (hL0 1)
  have hb: (s 0+s 1) / s 3 = s 1 / s 3*(s 0 / s 1+1) := by
    field_simp [hL0 1, hL0 3]
  have hL89: D (s 1 / s 3) = s 1 / s 3*lam D s := by
    unfold lam subringIdentity; rw [mul_div_assoc', eq_div_iff hx, mul_comm]
  have hL212: D (s 0 / s 1) = s 0 / s 1*subringIdentity D (s 0 / s 1) := by
    unfold subringIdentity; rw [mul_div_assoc', eq_div_iff hr, mul_comm]
  have hL249: D ((s 0+s 1) / s 3) =
      (s 0+s 1) / s 3*lam D s+s 1 / s 3*(s 0 / s 1*subringIdentity D (s 0 / s 1)) := by
    rw [hb, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul, hL89, ← hL212]
    ring
  have hr1: w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hL2 zero_le
  rw [hL249]
  refine le_trans (w.map_add _ _) (max_le ?_ ?_)
  · exact le_max_of_le_right (by rw [map_mul])
  · apply le_max_of_le_left
    rw [map_mul, map_mul]
    calc w (s 1 / s 3)*(w (s 0 / s 1)*w (subringIdentity D (s 0 / s 1)))
        ≤ w (s 1 / s 3)*(1*w (subringIdentity D (s 0 / s 1))) :=
          mul_le_mul' le_rfl (mul_le_mul' hr1 le_rfl)
      _ = w (s 1 / s 3)*w (subringIdentity D (s 0 / s 1)) := by rw [one_mul]
theorem w237788 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (s: Fin 4 → F) (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2: w 2 < 1)
    (hL2: w (s 0) ≤ w (s 1))
    (h2s: w (s 2) = maxCoordinateValuation w s) (h3s: w (s 3) = maxCoordinateValuation w s)
    (hcan: w (s 0+s 1) < w (s 1)) (hnn: Arithmetic.LevelSeven.pairedWronskianRatio D w s < Arithmetic.LevelSeven.maxWronskianRatio D w s)
    (hL26: Arithmetic.LevelSeven.dEqAdd D w δ s = (smallerPairValuationRatio w s*Arithmetic.LevelSeven.maxWronskianRatio D w s)^6*Arithmetic.LevelSeven.maxNonnegative D w δ s^8)
    (hlast: ((w (s 0+s 1) / maxCoordinateValuation w s)^7*Arithmetic.LevelSeven.maxWronskianRatio D w s^2 / smallerPairValuationRatio w s^5)^7 < Arithmetic.LevelSeven.dEqAdd D w δ s)
    (hq: ∀ E, GamEquivCondition D w δ q s E → isUnitIffEval w s E ≤ w 2^49*Arithmetic.LevelSeven.dEqAdd D w δ s)
    (hL11: smallerPairValuationRatio w s = w (s 1 / s 3)) (hep: Arithmetic.LevelSeven.maxWronskianRatio D w s = w (s 1 / s 3)*w (lam D s)^7)
      (hL: w (lam D s) ≠ 0) (Θ: Γ)
    (hΘ: w (s 1*nonnegativeMaxNonnegative D δ s / lam D s)^2 = Θ*w (s 1 / s 3)) :
    w (gam_3 D δ q s)^7 ≤ w 2^7*Θ^4*w (s 1 / s 3)^4*w (lam D s)^14 ∧
      w ((s 0+s 1) / s 3)^7 < Θ^4*w (s 1 / s 3)^3 := by
  have hL0 := hL6.ne
  have hA: maxCoordinateValuation w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (hL0 3)
  have hμ: w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (hL0 1) (hL0 3))
  have hw1: w (s 1) = w (s 1 / s 3)*maxCoordinateValuation w s := by
    rw [map_div₀, h3s, div_mul_cancel₀ _ hA]
  have hw0: w (s 0) = w (s 1) := by
    have e: s 0 = (s 0+s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have h13: w (s 1) ≤ w (s 3) :=
    by rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have hL47: CondSuccCondition D w s := ⟨hnn, hcan, lt_of_lt_of_le hcan h13⟩
  have hjs: Arithmetic.LevelSeven.maxNonnegative D w δ s = w (s 1 / s 3)^2*maxCoordinateValuation w s^7*w (nonnegativeMaxNonnegative D δ s)^7 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_pos hL47, Fin.prod_univ_four, map_mul, map_pow, map_mul, map_mul, map_mul, hw0, hw1,
      h2s, h3s]
    field_simp
  have key: w (s 1 / s 3)*maxCoordinateValuation w s^2*w (nonnegativeMaxNonnegative D δ s)^2 = Θ*w (lam D s)^2 := by
    rw [map_div₀, map_mul, hw1] at hΘ
    calc w (s 1 / s 3)*maxCoordinateValuation w s^2*w (nonnegativeMaxNonnegative D δ s)^2
        = (w (s 1 / s 3)*maxCoordinateValuation w s*w (nonnegativeMaxNonnegative D δ s) / w (lam D s))^2 / w (s 1 / s 3) *
            w (lam D s)^2 := by field_simp
      _ = Θ*w (s 1 / s 3) / w (s 1 / s 3)*w (lam D s)^2 := by rw [hΘ]
      _ = Θ*w (lam D s)^2 := by field_simp
  have hL311: Arithmetic.LevelSeven.dEqAdd D w δ s = Θ^28*w (lam D s)^98 := by
    rw [hL26, hL11, hep, hjs]
    calc (w (s 1 / s 3)*(w (s 1 / s 3)*w (lam D s)^7))^6 *
          (w (s 1 / s 3)^2*maxCoordinateValuation w s^7*w (nonnegativeMaxNonnegative D δ s)^7)^8
        = (w (s 1 / s 3)*maxCoordinateValuation w s^2*w (nonnegativeMaxNonnegative D δ s)^2)^28*w (lam D s)^42 := by
          field_simp
      _ = (Θ*w (lam D s)^2)^28*w (lam D s)^42 := by rw [key]
      _ = Θ^28*w (lam D s)^98 := by field_simp
  have hμ0: 0 < w (s 1 / s 3) := zero_lt_iff.2 hμ
  constructor
  · have hE := hq (gam_3 D δ q s / s 0) (Or.inl ⟨hL47, rfl⟩)
    have hL20: isUnitIffEval w s (gam_3 D δ q s / s 0) = (w (gam_3 D δ q s)^7 / w (s 1 / s 3)^4)^7 := by
      unfold isUnitIffEval
      rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
        map_mul, hw0, hw1, h2s, h3s]
      field_simp
    rw [hL20, hL311] at hE
    have hL245: (w (gam_3 D δ q s)^7 / w (s 1 / s 3)^4)^7 ≤
        (w 2^7*Θ^4*w (lam D s)^14)^7 := by
      refine le_of_le_of_eq hE ?_
      field_simp
    have h7 := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 hL245
    rw [div_le_iff₀ (pow_pos hμ0 4)] at h7
    refine le_of_le_of_eq h7 ?_
    field_simp
  · rw [hL11, hep, hL311] at hlast
    have hβ: w ((s 0+s 1) / s 3) = w (s 0+s 1) / maxCoordinateValuation w s := by rw [map_div₀, h3s]
    have hl' : (w ((s 0+s 1) / s 3)^7 / w (s 1 / s 3)^3*w (lam D s)^14)^7 <
        (Θ^4*w (lam D s)^14)^7 := by
      rw [hβ]
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hlast ?_)
      · field_simp
      · field_simp
    have h7 := lt_of_pow_lt_pow_left₀ 7 zero_le' hl'
    have w376869 := lt_of_mul_lt_mul_right' h7
    rwa [div_lt_iff₀ (pow_pos hμ0 3)] at w376869
theorem w735832 (μ L T β J O H Θ c: Γ) (hμ0: μ ≠ 0) (hμ1: μ ≤ 1)
    (hL12: L ≠ 0) (hL247: T < L)
    (hI: μ*L*T ≤ max H (β^2*max (max (J^2) (O^2)) (max (L^2) (L*O))))
    (hL24: β*O ≤ max (μ*T) (β*L)) (hK: H^7 ≤ c^7*Θ^4*μ^4*L^14)
    (hβ: β^7 < Θ^4*μ^3) (hΘ: β^2*J^2 = Θ*μ*L^2) (hL75: Θ ≤ μ) :
    T^7 ≤ max (c^7*Θ^4 / μ^3) (Θ^7)*L^7 := by
  have hμp: 0 < μ := zero_lt_iff.2 hμ0
  have hLp: 0 < L := zero_lt_iff.2 hL12
  have hA: μ*T ≤ β^2*L → T^7 ≤ max (c^7*Θ^4 / μ^3) (Θ^7)*L^7 := by
    intro h
    have h1: (μ*T)^7 ≤ (β^2*L)^7 := pow_le_pow_left₀ zero_le' h 7
    have h2: (β^7)^2 ≤ (Θ^4*μ^3)^2 := pow_le_pow_left₀ zero_le' hβ.le 2
    have h3: Θ^8*μ^6 ≤ Θ^7*μ^7 := by
      have := mul_le_mul_right hL75 (Θ^7*μ^6)
      rw [pow_succ Θ 7, pow_succ μ 6]
      calc Θ^7*Θ*μ^6 = Θ^7*μ^6*Θ := mul_right_comm _ _ _
        _ ≤ Θ^7*μ^6*μ := this
        _ = Θ^7*(μ^6*μ) := mul_assoc _ _ _
    have h4: μ^7*T^7 ≤ μ^7*(Θ^7*L^7) := by
      calc μ^7*T^7 = (μ*T)^7 := (mul_pow _ _ _).symm
        _ ≤ (β^2*L)^7 := h1
        _ = (β^7)^2*L^7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (Θ^4*μ^3)^2*L^7 := mul_le_mul_left h2 _
        _ = Θ^8*μ^6*L^7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ Θ^7*μ^7*L^7 := mul_le_mul_left h3 _
        _ = μ^7*(Θ^7*L^7) := by rw [mul_comm (Θ^7), mul_assoc]
    have h5 := (mul_le_mul_iff_right₀ (pow_pos hμp 7)).1 h4
    exact h5.trans (mul_le_mul_left (le_max_right _ _) _)
  have hL2: μ*L*T ≤ β^2*L^2 →
      T^7 ≤ max (c^7*Θ^4 / μ^3) (Θ^7)*L^7 := by
    intro h
    apply hA
    apply (mul_le_mul_iff_right₀ hLp).1
    calc L*(μ*T) = μ*L*T := by ac_rfl
      _ ≤ β^2*L^2 := h
      _ = L*(β^2*L) := by rw [pow_two L]; ac_rfl
  have hL386: β < 1 := by
    have h7: β^7 < 1 := by
      calc β^7 < Θ^4*μ^3 := hβ
        _ ≤ 1*1 := mul_le_mul' (pow_le_one₀ zero_le' (hL75.trans hμ1))
            (pow_le_one₀ zero_le' hμ1)
        _ = 1 := one_mul 1
    by_contra hc
    exact absurd (one_le_pow₀ (not_lt.1 hc): 1 ≤ β^7) (not_le.2 h7)
  rcases eq_or_ne T 0 with hT | hT
  · rw [hT, zero_pow (by norm_num)]
    exact zero_le'
  have hL163: 0 < T := zero_lt_iff.2 hT
  rcases le_max_iff.1 hI with hH | hM
  · refine le_trans ?_ (mul_le_mul_left (le_max_left _ _) _)
    have h1: (μ*L*T)^7 ≤ c^7*Θ^4*μ^4*L^14 :=
      (pow_le_pow_left₀ zero_le' hH 7).trans hK
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμp 3)]
    apply (mul_le_mul_iff_left₀ (mul_pos (pow_pos hμp 4) (pow_pos hLp 7))).1
    calc T^7*μ^3*(μ^4*L^7) = (μ*L*T)^7 := by
          rw [mul_pow, mul_pow, show μ^7 = μ^3*μ^4 by rw [← pow_add]]
          simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ c^7*Θ^4*μ^4*L^14 := h1
      _ = c^7*Θ^4*L^7*(μ^4*L^7) := by
          rw [show L^14 = L^7*L^7 by rw [← pow_add]]
          ac_rfl
  rcases max_choice (max (J^2) (O^2)) (max (L^2) (L*O)) with h | h <;> rw [h] at hM
  · rcases max_choice (J^2) (O^2) with h' | h' <;> rw [h'] at hM
    · rw [hΘ] at hM
      have h1: μ*L*T ≤ μ*L*(Θ*L) := by
        calc μ*L*T ≤ Θ*μ*L^2 := hM
          _ = μ*L*(Θ*L) := by rw [pow_two]; ac_rfl
      have hT' := (mul_le_mul_iff_right₀ (mul_pos hμp hLp)).1 h1
      calc T^7 ≤ (Θ*L)^7 := pow_le_pow_left₀ zero_le' hT' 7
        _ = Θ^7*L^7 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · rcases le_max_iff.1 hL24 with hO | hO
      · exfalso
        have h1: μ*T*L ≤ μ*T*(μ*T) := by
          calc μ*T*L = μ*L*T := mul_right_comm _ _ _
            _ ≤ β^2*O^2 := hM
            _ = (β*O)^2 := (mul_pow _ _ _).symm
            _ ≤ (μ*T)^2 := pow_le_pow_left₀ zero_le' hO 2
            _ = μ*T*(μ*T) := pow_two _
        have h2 := (mul_le_mul_iff_right₀ (mul_pos hμp hL163)).1 h1
        have h3: μ*T ≤ T := mul_le_of_le_one_left' hμ1
        exact lt_irrefl L ((h2.trans h3).trans_lt hL247)
      · apply hL2
        calc μ*L*T ≤ β^2*O^2 := hM
          _ = (β*O)^2 := (mul_pow _ _ _).symm
          _ ≤ (β*L)^2 := pow_le_pow_left₀ zero_le' hO 2
          _ = β^2*L^2 := mul_pow _ _ _
  · rcases max_choice (L^2) (L*O) with h' | h' <;> rw [h'] at hM
    · exact hL2 hM
    · have hL273: μ*T ≤ β*(β*O) := by
        apply (mul_le_mul_iff_right₀ hLp).1
        calc L*(μ*T) = μ*L*T := by ac_rfl
          _ ≤ β^2*(L*O) := hM
          _ = L*(β*(β*O)) := by rw [pow_two]; ac_rfl
      rcases le_max_iff.1 hL24 with hO | hO
      · exfalso
        have h1: μ*T ≤ β*(μ*T) := hL273.trans (mul_le_mul_right hO β)
        have h2: β*(μ*T) < μ*T := mul_lt_of_lt_one_left (mul_pos hμp hL163) hL386
        exact lt_irrefl _ (h1.trans_lt h2)
      · apply hA
        calc μ*T ≤ β*(β*O) := hL273
          _ ≤ β*(β*L) := mul_le_mul_right hO β
          _ = β^2*L := by rw [pow_two, mul_assoc]
theorem w324278 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (s: Fin 4 → F) (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2: w 2 < 1)
    (hL2: w (s 0) ≤ w (s 1))
    (h2s: w (s 2) = maxCoordinateValuation w s) (h3s: w (s 3) = maxCoordinateValuation w s)
    (hcan: w (s 0+s 1) < w (s 1)) (hL: w (lam D s) ≠ 0)
    (hT: w (subringIdentity D (s 0 / s 1)) < w (lam D s))
    (hI: w (s 1 / s 3)*w (lam D s)*w (subringIdentity D (s 0 / s 1)) ≤ max (w (gam_3 D δ q s))
      (w ((s 0+s 1) / s 3)^2 *
      max (max (w (jjImpl D δ (s 1 / s 3) ((s 0+s 1) / s 3))^2) (w (subringIdentity D ((s 0+s 1) / s 3))^2))
        (max (w (lam D s)^2) (w (lam D s)*w (subringIdentity D ((s 0+s 1) / s 3))))))
    (hL24: w (D ((s 0+s 1) / s 3)) ≤ max (w (s 1 / s 3)*w (subringIdentity D (s 0 / s 1)))
      (w ((s 0+s 1) / s 3)*w (lam D s))) (Θ: Γ)
    (hK: w (gam_3 D δ q s)^7 ≤ w 2^7*Θ^4*w (s 1 / s 3)^4*w (lam D s)^14)
    (hβ: w ((s 0+s 1) / s 3)^7 < Θ^4*w (s 1 / s 3)^3)
    (hΘ: w (s 1*nonnegativeMaxNonnegative D δ s / lam D s)^2 = Θ*w (s 1 / s 3)) (hL75: Θ ≤ w (s 1 / s 3)) :
    w (s 0 / s 1*w563421 D s^7) ≤ max (w 2^7*Θ^4 / w (s 1 / s 3)^3) (Θ^7) := by
  have hL0 := hL6.ne
  have hw: ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hL0 i)
  have hs1: s 1 ≠ 0 := hL0 1
  have hL54: s 3 ≠ 0 := hL0 3
  have hL8: lam D s ≠ 0 := (Valuation.ne_zero_iff w).1 hL
  have hs0: w (s 0) = w (s 1) := by
    apply le_antisymm hL2
    have e: s 1 = (s 0+s 1) - s 0 := by ring
    have hm: w (s 1) ≤ max (w (s 0+s 1)) (w (s 0)) := by
      rw [e]
      conv_rhs => rw [← e]
      exact Valuation.map_sub _ _ _
    rcases le_max_iff.1 hm with h | h
    · exact absurd h (not_le.2 hcan)
    · exact h
  have hμ0: w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs1 hL54)
  have hμ1: w (s 1 / s 3) ≤ 1 := by
    have hA: 0 < maxCoordinateValuation w s := by rw [← h3s]; exact zero_lt_iff.2 (hw 3)
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have hL247: w (subringIdentity D (s 0 / s 1)) < w (lam D s) := hT
  have hJ' : w ((s 0+s 1) / s 3)*w (subringIdentity D ((s 0+s 1) / s 3)) ≤
      max (w (s 1 / s 3)*w (subringIdentity D (s 0 / s 1))) (w ((s 0+s 1) / s 3)*w (lam D s)) := by
    have hb: (s 0+s 1) / s 3 ≠ 0 := div_ne_zero (hL6.off 0 1 (by decide)) hL54
    have e: (s 0+s 1) / s 3*subringIdentity D ((s 0+s 1) / s 3) = D ((s 0+s 1) / s 3) := by
      unfold subringIdentity
      exact mul_div_cancel₀ _ hb
    rw [← map_mul, e]
    exact hL24
  have hL143: w ((s 0+s 1) / s 3)^2*w (jjImpl D δ (s 1 / s 3) ((s 0+s 1) / s 3))^2 =
      Θ*w (s 1 / s 3)*w (lam D s)^2 := by
    have e: s 1*nonnegativeMaxNonnegative D δ s / lam D s =
        (s 0+s 1) / s 3*jjImpl D δ (s 1 / s 3) ((s 0+s 1) / s 3) / lam D s := by
      unfold nonnegativeMaxNonnegative
      field_simp
    rw [e, map_div₀, map_mul, div_pow, div_eq_iff (pow_ne_zero 2 hL), mul_pow] at hΘ
    exact hΘ
  have hgoal: w (s 0 / s 1*w563421 D s^7) = w (subringIdentity D (s 0 / s 1))^7 / w (lam D s)^7 := by
    rw [map_mul, map_pow, map_div₀ w (s 0), hs0, div_self (hw 1), one_mul, w563421, map_div₀,
      div_pow]
  rw [hgoal, div_le_iff₀ (pow_pos (zero_lt_iff.2 hL) 7)]
  exact w735832 _ _ _ _ _ _ _ Θ (w 2) hμ0 hμ1 hL hL247 hI hJ' hK hβ hL143 hL75
theorem w946650 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (s: Fin 4 → F) (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2: w 2 < 1)
    (hL2: w (s 0) ≤ w (s 1)) (h2s: w (s 2) = maxCoordinateValuation w s) (h3s: w (s 3) = maxCoordinateValuation w s)
    (hcan: w (s 0+s 1) < w (s 1)) (hnn: Arithmetic.LevelSeven.pairedWronskianRatio D w s < smallerPairValuationRatio w s^2*Arithmetic.LevelSeven.maxWronskianRatio D w s) :
    w (subringIdentity D (s 0 / s 1)) < w (lam D s) := by
  have hL0 := hL6.ne
  obtain ⟨hL11, -, w791923, -⟩ := w618374 D w s hL6 h2 hL2 h2s h3s
  obtain ⟨hep, -, -⟩ := w144164 D w s hL6 h2 hL2 h2s h3s hnn
  have hw0: w (s 0) = w (s 1) := by
    have e: s 0 = (s 0+s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have hα: w (s 0 / s 3) = w (s 1 / s 3) := by rw [map_div₀, map_div₀, hw0]
  have hL61: pp D w s 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w s := le_max_left _ _
  have h := lt_of_le_of_lt hL61 hnn
  rw [w791923, hL11, hep, hα] at h
  have hA: 0 < maxCoordinateValuation w s := by rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hL0 3))
  have hμ0: 0 < w (s 1 / s 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero (hL0 1) (hL0 3)))
  have hμ1: w (s 1 / s 3) ≤ 1 := by
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h' : w (s 1 / s 3)^2*w (subringIdentity D (s 0 / s 1))^7 <
      w (s 1 / s 3)^2*(w (s 1 / s 3)*w (lam D s)^7) := by
    simpa only [pow_two] using h
  have h7 := (mul_lt_mul_iff_right₀ (pow_pos hμ0 2)).1 h'
  exact w291411 (h7.trans_le (mul_le_of_le_one_left' hμ1))
theorem w135638 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (u: Fin 4 → F)
    (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (hS: v652425) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q)
    (σ: Perm (Fin 4)) (hL73: SubmoduleCondition D w δ q u)
    (hq: ∀ (τ: Perm (Fin 4)) E, GamEquivCondition D w δ q (u ∘ τ) E → isUnitIffEval w (u ∘ τ) E ≤ w 2^49*Arithmetic.LevelSeven.dEqAdd D w δ u) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) ∧ SubmoduleCondition D w δ q (u ∘ σ) ∧
    (∀ E, GamEquivCondition D w δ q (u ∘ σ) E → isUnitIffEval w (u ∘ σ) E ≤ w 2^49*Arithmetic.LevelSeven.dEqAdd D w δ (u ∘ σ)) ∧
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u ∧ maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  have hR: Arithmetic.LevelSeven.dEqAdd D w δ (u ∘ σ) = Arithmetic.LevelSeven.dEqAdd D w δ u := (hS K F D u hu w δ q h2 hap hfr).2.1 σ
  refine ⟨w390193 hu σ, fun τ E hE => ?_, fun E hE => ?_,
    w364661 D w u σ, w120330 w u σ⟩
  · rw [hR]; exact hL73 (σ*τ) E hE
  · rw [hR]; exact hq σ E hE
theorem w952754 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (b: Fin 4 → F)
    (hb: b ∈ [w859662 w u, existsFrameFlat (w859662 w u)]) :
    ∃ σ: Perm (Fin 4), b = u ∘ σ ∧ Arithmetic.LevelSeven.pairedWronskianRatio D w b = Arithmetic.LevelSeven.pairedWronskianRatio D w u ∧ w (b 0) ≤ w (b 1) ∧
      w (b 2+b 3) = w (u 0+u 1) ∧ w (lam D b) = w (lam D (w859662 w u)) := by
  obtain ⟨π, hπ, hL404, hL392⟩ := w242148 w u
  obtain ⟨hL167, hL55, hL61, w663212⟩ := w082158 w u
  have hL63: Arithmetic.LevelSeven.pairedWronskianRatio D w (w859662 w u) = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [hπ, w683569, w683569]
    rcases hL404 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hL392 with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp only [a, b, c, d, w846880 D w u 1 0,
        w846880 D w u 3 2]
  have hsum: u 2+u 3 = -(u 0+u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hL483: w859662 w u 0+w859662 w u 1 = u 0+u 1 := by
    rcases hL167 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  have hL147: w859662 w u 2+w859662 w u 3 = u 2+u 3 := by
    rcases hL55 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨π, hπ, hL63, hL61, ?_, rfl⟩
    rw [hL147, hsum, Valuation.map_neg]
  · set ρ: Perm (Fin 4) := swap 0 2*swap 1 3 with hρ
    have hL307: existsFrameFlat (w859662 w u) = w859662 w u ∘ ρ := by
      funext i
      fin_cases i <;> rfl
    have hL0 := (w390193 hu π).ne
    rw [← hπ] at hL0
    refine ⟨π*ρ, by rw [hL307, hπ]; rfl, ?_, w663212, ?_, ?_⟩
    · have hL358: ρ 0 = 2 ∧ ρ 1 = 3 ∧ ρ 2 = 0 ∧ ρ 3 = 1 := by rw [hρ]; decide
      obtain ⟨e0, e1, e2, w694113⟩ := hL358
      rw [hL307, ← hL63]
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [w683569, w683569, e0, e1, e2,                           w694113]
      exact max_comm _ _
    · show w (w859662 w u 0+w859662 w u 1) = _
      rw [hL483]
    · rw [w217165.w012082 D _ (hL0 1) (hL0 3), Valuation.map_neg]
theorem w625302 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (s: Fin 4 → F)
    (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (hS: v652425) (hTi: w277112) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (hfr: BoundMaxOfFnData w δ q) (hL433: SubmoduleCondition D w δ q s) (hL63: Arithmetic.LevelSeven.pairedWronskianRatio D w s < Arithmetic.LevelSeven.maxWronskianRatio D w s)
    (hL309: ∀ E, GamEquivCondition D w δ q s E → isUnitIffEval w s E ≤ w 2^49*Arithmetic.LevelSeven.dEqAdd D w δ s)
    (hL2: w (s 0) ≤ w (s 1)) (h2s: w (s 2) = maxCoordinateValuation w s) (h3s: w (s 3) = maxCoordinateValuation w s)
    (hL: w (lam D s) ≠ 0) (Θ: Γ)
    (hΘ: if w (s 0+s 1) < w (s 1) then
      w (s 1*nonnegativeMaxNonnegative D δ s / lam D s)^2 = Θ*w (s 1 / s 3) else w (s 1 / s 3) = Θ)
    (hL75: Θ ≤ w (s 1 / s 3)) (hL21: Θ < 1) :
    w (s 0 / s 1*w563421 D s^7) ≤ max (w 2^7*Θ^4 / w (s 1 / s 3)^3) (Θ^7) := by
  have hL0 := hL6.ne
  obtain ⟨hL48, hL103, w828013⟩ := hTi K F D s hL6 w δ q h2 hap hfr hL433 hL63
  obtain ⟨hep, hL11, hB⟩ := w144164 D w s hL6 h2 hL2 h2s h3s hL48
  split_ifs at hΘ with hcan
  · have h13: w (s 1) ≤ w (s 3) := by
      rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
    have hL47: CondSuccCondition D w s := ⟨hL63, hcan, lt_of_lt_of_le hcan h13⟩
    obtain ⟨hR, -, -, hlast⟩ := w828013 hL47
    obtain ⟨hK1, hK2⟩ := w237788 D w δ q s hL6 h2 hL2 h2s h3s
      hcan hL63 hR hlast hL309 hL11 hep hL Θ hΘ
    have hI := w419826 D w δ q hap hfr s hL6 h2 hL2 h2s h3s hcan
    have hL24 := w644710 D w s hL6 h2 hL2 h2s h3s hcan
    have hT := w946650 D w s hL6 h2 hL2 h2s h3s hcan hL48
    exact w324278 D w δ q s hL6 h2 hL2 h2s h3s hcan hL hT hI hL24 Θ hK1 hK2 hΘ hL75
  · subst hΘ
    have h1: w (s 1) < maxCoordinateValuation w s := by
      have hA: 0 < maxCoordinateValuation w s := by
        rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hL0 3))
      have := hL21
      rwa [map_div₀, h3s, div_lt_one₀ hA] at this
    by_cases hT: w (subringIdentity D (s 0 / s 1)) ≤ w (s 1 / s 3)*w (lam D s)
    · exact le_trans (w742363 D w s hL2 hL0 hL hT) (le_max_right _ _)
    · replace hT := not_le.1 hT
      have hL47: ¬ CondSuccCondition D w s := fun h => hcan h.2.1
      obtain ⟨-, hR⟩ := hL103 hL47
      have hz := (hS K F D s hL6 w δ q h2 hap hfr).2.2 hL63
      have hL24 := w206594 D w δ s hL6 h2 hL2 h1 h2s h3s hL47 hz hR hL11 hep hL
      have hL15 := w217314 D w δ q hap hfr s hL6 h2 hL2 h1 h2s h3s hT hB hL24
      exact le_trans (w808012 D w δ q s hL6 h2 hL2 h1 h2s h3s hcan hT hL15 hL309 hR hL11
        hep) (le_max_left _ _)
theorem w356316: placeMax → w775528 fun {_ F} _ _ _ D u => ∀ (w: Valuation F Γ) (δ q: F → F)
    (L Θ: Γ), w276563 D w δ q u L Θ → ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (b 3) = maxCoordinateValuation w b →
      w (b 0 / b 1*w563421 D b^7) ≤ max (w 2^7*Θ^4 / w (b 1 / b 3)^3) (Θ^7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb w233372
  obtain ⟨hsum, hL43⟩ := w428502 hG K F D u hu w δ q L Θ h
  obtain ⟨hL75, hΘ⟩ := hL43 b hb w233372
  obtain ⟨h2, hap, hfr, hL73, hq, hnn, hL, hL12, -, -, -, -, hL21⟩ := h
  have hS: v652425 := hG.1.2.1
  have hTi: w277112 := hG.1.2.2.2.2.2
  obtain ⟨σ, hσ, w995022, hb01, w865380, hL223⟩ := w952754 D w u hu b hb
  subst hσ
  obtain ⟨hL482, w586058, hqb, w128856, w503482⟩ :=
    w135638 D w δ q u hu hS h2 hap hfr σ hL73 hq
  have h2b: w ((u ∘ σ) 2) = maxCoordinateValuation w (u ∘ σ) := by
    have hlt: w ((u ∘ σ) 2+(u ∘ σ) 3) < w (-((u ∘ σ) 3)) := by
      rw [w865380, Valuation.map_neg, w233372, w503482]; exact hsum
    have e: (u ∘ σ) 2 = ((u ∘ σ) 2+(u ∘ σ) 3) + -((u ∘ σ) 3) := by ring
    rw [e, w.map_add_eq_of_lt_right hlt, Valuation.map_neg, w233372]
  have hL63: Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) := by rw [w995022, w128856]; exact hnn
  exact w625302 D w δ q (u ∘ σ) hL482 hS hTi h2 hap hfr w586058 hL63 hqb hb01 h2b w233372
    (by rw [hL223, hL]; exact hL12) Θ hΘ hL75 hL21
theorem w565052 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (h: IsHomogeneousSubalgebraCondition 2 w δ): w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [add_neg_cancel, w217165.w915121 h, Valuation.map_neg, map_one,
    max_self, mul_one, Nat.cast_ofNat] at h1
  have e: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (w217165.w235976 h)
theorem w278503 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0)
    {g x: F} (hg: g ≠ 0) (hx: x ≠ 0) :
    w (jjImpl D δ g (-x) - jjImpl D δ g x) ≤ w (subringIdentity D g) := by
  have h2: (2: F) ≠ 0 := fun e => w503105 (by rw [e, map_zero])
  have hm: w (δ (-x)+δ x - x*δ (-1)) ≤ w 2*w x := by
    have := h.mul (-1) x
    rw [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul, neg_one_mul, neg_one_mul,
      sub_neg_eq_add] at this
    exact this
  have e: jjImpl D δ g (-x) - jjImpl D δ g x =
      ((δ (-x)+δ x - x*δ (-1)) / x+δ (-1))*subringIdentity D g / 2 := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.map_neg]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105), map_mul, mul_comm (w (subringIdentity D g))]
  refine mul_le_mul' ?_ le_rfl
  refine (w.map_add _ _).trans (max_le ?_ (w565052 h))
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]
  exact hm
theorem w228620 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0)
    {r k: F} (hr: r ≠ 0) (hk: k ≠ 0) :
    w (jjImpl D δ (r*k) k - jjImpl D δ r k) ≤ w (subringIdentity D k) := by
  have hm := w217165.w164805 D h hr hk hk
  rw [w217165.w115506, sub_zero] at hm
  have e: jjImpl D δ (r*k) k - jjImpl D δ r k = (symbol D δ (r*k) k - symbol D δ r k) / 2 := by
    unfold jjImpl; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105), mul_comm (w (subringIdentity D k))]
  exact hm
theorem w966527 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ q: F → F} (hq: BoundMaxOfFnData w δ q) {g k: F}
    (hg: g ≠ 0) (hk: k ≠ 0) :
    w (jjImpl D δ g k)^2 ≤ max (w (natDegreeIdentity D δ q g k)) (max (w (subringIdentity D g)) (w (subringIdentity D k))^2) := by
  have hL125: ∀ y: F, y ≠ 0 → w (q y / y^2) ≤ 1 := fun y hy => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hy) 2)]
    exact hq.bound y
  have e: jjImpl D δ g k^2 = natDegreeIdentity D δ q g k - (q g / g^2*subringIdentity D k^2 +
      q k / k^2*subringIdentity D g^2+subringIdentity D g*subringIdentity D k) := by
    unfold natDegreeIdentity; ring
  have hM1: w (subringIdentity D g) ≤ max (w (subringIdentity D g)) (w (subringIdentity D k)) := le_max_left _ _
  have hM2: w (subringIdentity D k) ≤ max (w (subringIdentity D g)) (w (subringIdentity D k)) := le_max_right _ _
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (hL125 g hg) (pow_le_pow_left' hM2 2)).trans_eq (one_mul _)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (hL125 k hk) (pow_le_pow_left' hM1 2)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hM1 hM2
theorem w908306 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ q: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ)
    (hfr: BoundMaxOfFnData w δ q) (w503105: w 2 ≠ 0) {r x: F} (hr: r ≠ 0) (hx: x ≠ 0) :
    w (jjImpl D δ r x)^2 ≤ max (w (natDegreeIdentity D δ q (r * -x) (-x)))
      (max (w (subringIdentity D r)) (w (subringIdentity D x))^2) := by
  set M := max (w (subringIdentity D r)) (w (subringIdentity D x)) with w357003
  have hnx: -x ≠ 0 := neg_ne_zero.2 hx
  have hom: subringIdentity D (-x) = subringIdentity D x := by unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
  have hf := w966527 D hfr (mul_ne_zero hr hnx) hnx
  have hM: max (w (subringIdentity D (r * -x))) (w (subringIdentity D (-x))) ≤ M := by
    rw [w217165.w329352 D hr hnx, hom]
    exact max_le ((w.map_add _ _).trans le_rfl) (le_max_right _ _)
  have hL123 := w228620 D h w503105 hr hnx
  rw [hom] at hL123
  have hL487 := w278503 D h w503105 hr hx
  have e: jjImpl D δ r x = jjImpl D δ (r * -x) (-x) - (jjImpl D δ (r * -x) (-x) - jjImpl D δ r (-x)) -
      (jjImpl D δ r (-x) - jjImpl D δ r x) := by ring
  have h1: w (jjImpl D δ r x) ≤ max (w (jjImpl D δ (r * -x) (-x))) M := by
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le (le_max_left _ _) ?_)) ?_)
    · exact le_max_of_le_right (hL123.trans (le_max_right _ _))
    · exact le_max_of_le_right (hL487.trans (le_max_left _ _))
  rcases le_max_iff.1 h1 with h2 | h2
  · exact (pow_le_pow_left' h2 2).trans (hf.trans (max_le_max le_rfl (pow_le_pow_left' hM 2)))
  · exact le_max_of_le_right (pow_le_pow_left' h2 2)
theorem w566251 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0)
    {Θ: Γ} {r x: F} (hr: r ≠ 0) (hx: x ≠ 0) (hg: 1+r ≠ 0) (hl: subringIdentity D x ≠ 0)
    (hr1: w r = 1) (hg1: w (1+r) ≤ 1) (hΘ: Θ ≤ w x)
    (h5: w ((1+r)*x*jjImpl D δ x ((1+r)*x) / subringIdentity D x)^2 = Θ*w x) :
    w (jjImpl D δ r x) ≤ w (subringIdentity D x) := by
  have h2: (2: F) ≠ 0 := fun e => w503105 (by rw [e, map_zero])
  have hL186: w (subringIdentity D x) ≠ 0 := (Valuation.ne_zero_iff w).2 hl
  have hxw: w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  set l := w (subringIdentity D x) with w004168
  set J := w (jjImpl D δ x ((1+r)*x)) with w094489
  set g := w (1+r) with w799495
  have hL67: (g*J)^2*w x^2 = Θ*w x*l^2 := by
    rw [← h5, map_div₀, map_mul, map_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hL186)]
    simp only [mul_pow]
    rw [mul_right_comm]
  have hY: (g*J)^2*w x^2 ≤ l^2*w x^2 := by
    rw [hL67, sq (w x), mul_comm (l^2)]
    exact mul_le_mul' (mul_le_mul' hΘ le_rfl) le_rfl
  have hA: g*J ≤ l := by
    have := (mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hxw) 2)).1 hY
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 this
  have e1: r*symbol D δ r x =
      (1+r)*symbol D δ (1+r) x+(δ r - δ (1+r))*subringIdentity D x := by
    have hD: D (1+r) = D r := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
    unfold symbol subringIdentity
    rw [hD]
    field_simp
    ring
  have hd: w (δ r - δ (1+r)) ≤ w 2 := by
    have ha := h.add 1 r
    rw [Nat.cast_ofNat, map_one, hr1, max_self, mul_one] at ha
    have e: δ r - δ (1+r) = -(δ (1+r) - δ 1 - δ r) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact ha) (w217165.w235976 h)
  have e2 := w217165.w164805 D h hg hx hx
  rw [w217165.w115506, sub_zero] at e2
  have w694113: symbol D δ ((1+r)*x) x = -(2*jjImpl D δ x ((1+r)*x)) := by
    rw [w217165.w938710 D δ ((1+r)*x) x]
    unfold jjImpl
    rw [mul_div_cancel₀ _ h2]
  have hL69: r*symbol D δ r x = -((1+r)*(symbol D δ ((1+r)*x) x - symbol D δ (1+r) x))
      + (1+r) * -(2*jjImpl D δ x ((1+r)*x))+(δ r - δ (1+r))*subringIdentity D x := by
    rw [e1, ← w694113]; ring
  have hS: w (symbol D δ r x) ≤ w 2*l := by
    have hL139: w (r*symbol D δ r x) = w (symbol D δ r x) := by rw [map_mul, hr1, one_mul]
    rw [← hL139, hL69]
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [Valuation.map_neg, map_mul]
      exact (mul_le_mul' hg1 e2).trans_eq (one_mul _)
    · rw [map_mul, Valuation.map_neg, map_mul]
      calc g*(w 2*J) = w 2*(g*J) := by rw [mul_left_comm]
        _ ≤ w 2*l := mul_le_mul' le_rfl hA
    · rw [map_mul]
      exact mul_le_mul' hd le_rfl
  unfold jjImpl
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105), mul_comm]
  exact hS
theorem w323482 {a J l t H two: Γ} (hl: l ≠ 0)
    (hL24: (J*l)^2 ≤ max H ((l*max 1 t)^2))
    (hH: a^2*H^7 ≤ two^7*l^14) (hT: a^2*t^14 ≤ two^7) :
    a^2*J^14 ≤ max (two^7) (a^2) := by
  have hL134: 0 < l^14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rcases le_max_iff.1 hL24 with h | h
  · refine le_max_of_le_left ?_
    rw [← mul_le_mul_iff_left₀ hL134]
    calc a^2*J^14*l^14 = a^2*((J*l)^2)^7 := by
          rw [← pow_mul, mul_pow, mul_assoc]
      _ ≤ a^2*H^7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ ≤ two^7*l^14 := hH
  · have hL353: J ≤ max 1 t := by
      have h' := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h
      rw [mul_comm l] at h'
      exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 hl)).1 h'
    rcases le_max_iff.1 hL353 with h1 | h1
    · exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h1 14)).trans_eq (mul_one _))
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' h1 14)).trans hT)
theorem w822112 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F)
    (hb: ∀ i, b i ≠ 0) (w387038: F) (h23: w (b 2) = w (b 3)) :
    w ((b 2*b 0*b 1*b 3)^2*(w387038 / b 2)^7 / b 2) =
      w (b 0 / b 1)^2*w (b 1 / b 3)^4*w w387038^7 := by
  have e: (b 2*b 0*b 1*b 3)^2*(w387038 / b 2)^7 / b 2 =
      (b 0 / b 1)^2*(b 1 / b 3)^4*(b 3 / b 2)^6*w387038^7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
  have e1: w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, e1, one_pow, mul_one]
theorem w528740 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], ∃ τ: Perm (Fin 4), b = u ∘ τ := by
  intro b hb
  obtain ⟨τ, hτ⟩ : ∃ τ: Perm (Fin 4), w859662 w u = u ∘ τ :=
    ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1)*(if w (u 3) < w (u 2) then swap 2 3 else 1),
      by unfold w859662; rw [Perm.coe_mul]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨τ, hτ⟩
  · refine ⟨τ*(swap 0 2*swap 1 3), ?_⟩
    rw [w217165.w605359, hτ, Perm.coe_mul, Perm.coe_mul]
    funext i
    fin_cases i <;> rfl
theorem w563187 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (b 0) ≤ w (b 1) := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · unfold w859662
    split_ifs with h1 h2
    · exact h1.le
    · exact h1.le
    · exact not_lt.1 h1
    · exact not_lt.1 h1
  · show w (w859662 w u 2) ≤ w (w859662 w u 3)
    unfold w859662
    split_ifs <;> first | exact le_of_lt (by assumption) | exact not_lt.1 (by assumption)
theorem w799034 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (L: Γ)
    (hL: w (lam D (w859662 w u)) = L): ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (lam D b) = L := by
  intro b hb
  obtain ⟨τ, hτ⟩ := w528740 w u (w859662 w u) (by simp)
  have hs: ∀ i, w859662 w u i ≠ 0 := fun i => by rw [hτ]; exact hu _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hL
  · rw [← hL]
    show w (subringIdentity D (w859662 w u 3 / w859662 w u 1)) = w (subringIdentity D (w859662 w u 1 / w859662 w u 3))
    rw [← inv_div, w217165.w569940 D (div_ne_zero (hs 1) (hs 3)),
      Valuation.map_neg]
theorem w225414 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity jjImpl symbol
  ring
theorem w688416 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F)
    (hb: ∀ i, b i ≠ 0) (E: F) (h23: w (b 2) = w (b 3)) :
    w ((b 0*b 1*b 2*b 3)^2*(E / b 2)^7 / b 0) =
      w (b 0 / b 1)*w (b 1 / b 3)^3*w E^7 := by
  have e: (b 0*b 1*b 2*b 3)^2*(E / b 2)^7 / b 0 =
      b 0 / b 1*(b 1 / b 3)^3*(b 3 / b 2)^5*E^7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
    try ring
  have e1: w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, e1, one_pow, mul_one]
theorem w091893 {a t L H E Θ two: Γ} (ha: a ≤ 1) (hΘ: Θ ≤ 1) (hL135: Θ ≠ 0)
    (hl: L ≠ 0) (hH: a^2*H^7 ≤ two^7*L^14)
    (hn: (a*Θ^3*E^7)^7 ≤ two^49*(Θ^28*L^98))
    (hs: t*L^2 ≤ max E (a*Θ*H)): a*t^7 ≤ two^7 := by
  have hn1: a*Θ^3*E^7 ≤ two^7*Θ^4*L^14 := by
    rw [show two^49*(Θ^28*L^98) = (two^7*Θ^4*L^14)^7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hE: a*E^7 ≤ two^7*L^14 := by
    have h3: (0: Γ) < Θ^3 := zero_lt_iff.2 (pow_ne_zero 3 hL135)
    rw [← mul_le_mul_iff_left₀ h3]
    calc a*E^7*Θ^3 = a*Θ^3*E^7 := mul_right_comm _ _ _
      _ ≤ two^7*Θ^4*L^14 := hn1
      _ = two^7*L^14*Θ^3*Θ := by rw [pow_succ Θ 3]; ac_rfl
      _ ≤ two^7*L^14*Θ^3 := mul_le_of_le_one_right' hΘ
  have hL134: 0 < L^14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rw [← mul_le_mul_iff_left₀ hL134]
  have e: a*t^7*L^14 = a*(t*L^2)^7 := by
    rw [mul_pow, ← pow_mul, mul_assoc]
  rw [e]
  rcases le_max_iff.1 hs with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hE
  · calc a*(t*L^2)^7 ≤ a*(a*Θ*H)^7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ = a*a^7*Θ^7*H^7 := by rw [mul_pow, mul_pow]; ac_rfl
      _ = a^6*a^2*Θ^7*H^7 := by rw [← pow_succ', ← pow_add]
      _ = (a^6*Θ^7)*(a^2*H^7) := by ac_rfl
      _ ≤ 1*(two^7*L^14) :=
        mul_le_mul' (mul_le_one' (pow_le_one' ha 6) (pow_le_one' hΘ 7)) hH
      _ = two^7*L^14 := one_mul _
theorem w797625 {A B C: Γ} (hB: B ≤ 1) (hC: C < 1) (hA: A ≠ 0) :
    C*(A*B) < A := by
  calc C*(A*B) ≤ C*A := mul_le_mul' le_rfl (mul_le_of_le_one_right' hB)
    _ < 1*A := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hA)).2 hC
    _ = A := one_mul A
theorem w874127 (hG: placeMax) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) {w: Valuation F Γ}
    {δ q: F → F} {L Θ: Γ} (h: w276563 D w δ q u L Θ) {b: Fin 4 → F}
    (hb: b ∈ [w859662 w u, existsFrameFlat (w859662 w u)]) (h3: w (b 3) = maxCoordinateValuation w b)
    (hc: ¬ w (b 0+b 1) < w (b 1)) :
    w ((b 0 / b 1)^2*w721339 D δ b^14) ≤ max (w 2^7) (w (b 0 / b 1)^2) := by
  have hL43 := (w428502 hG K F D u hu w δ q L Θ h).2 b hb h3
  obtain ⟨h21, hap, hfr, -, hL20, -, hL, hL12, -, hL26, hL135, -, hL18⟩ := id h
  have hL132: (2: F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero: (2: K) ≠ 0)
    rwa [map_ofNat] at this
  have w503105: w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hL132
  obtain ⟨τ, hτ⟩ := w528740 w u b hb
  have hL7: ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum: b 0+b 1+b 2+b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hL106 := w563187 w u b hb
  have hL8 := w799034 D w u hu.ne L hL b hb
  have hL186: w (subringIdentity D (b 1 / b 3)) = L := hL8
  have hx: b 1 / b 3 ≠ 0 := div_ne_zero (hL7 1) (hL7 3)
  have hr: b 0 / b 1 ≠ 0 := div_ne_zero (hL7 0) (hL7 1)
  rw [if_neg hc] at hL43
  have hμ := hL43.2
  have hL220: w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hL7 3)
  have hL177: w (b 1) < w (b 3) := by
    have: w (b 1 / b 3) < 1 := hμ ▸ hL18
    rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 hL220)] at this
  have hL2: w (b 0+b 1) = w (b 1) :=
    le_antisymm ((w.map_add _ _).trans (max_le hL106 le_rfl)) (not_lt.1 hc)
  have h23: w (b 2) = w (b 3) := by
    apply w217165.w308986 w (a := b 3) (b := b 2)
    rw [show b 3+b 2 = -(b 0+b 1) by linear_combination hsum, Valuation.map_neg, hL2]
    exact hL177
  have hL166: w (b 0) < w (b 2) := h23 ▸ lt_of_le_of_lt hL106 hL177
  have hL337: w (b 1) < w (b 2) := h23 ▸ hL177
  set c: Perm (Fin 4) := swap 0 1*swap 0 2 with w839225
  set v := b ∘ ⇑c with w826706
  have hL343: v 0 = b 2 := rfl
  have hv1: v 1 = b 0 := rfl
  have hL90: v 2 = b 1 := rfl
  have hL141: v 3 = b 3 := rfl
  have hσ: u ∘ ⇑(τ*c) = v := by rw [Perm.coe_mul, w826706, hτ]; rfl
  have hL47: ∀ i, ¬ CondSuccCondition D w (toFunInvFun i v) := by
    intro i hN
    obtain ⟨-, h1, h2⟩ := hN
    fin_cases i
    · change w (b 2+b 0) < w (b 0) at h1
      rw [w.map_add_eq_of_lt_left hL166] at h1
      exact absurd (h1.trans hL166) (lt_irrefl _)
    · change w (b 2+b 1) < w (b 1) at h1
      rw [w.map_add_eq_of_lt_left hL337] at h1
      exact absurd (h1.trans hL337) (lt_irrefl _)
    · change w (b 2+b 3) < w (b 0) at h2
      rw [show b 2+b 3 = -(b 0+b 1) by linear_combination hsum, Valuation.map_neg, hL2]
        at h2
      exact absurd (lt_of_le_of_lt hL106 h2) (lt_irrefl _)
  have hL62: w (v 0) = maxCoordinateValuation w v := by
    rw [hL343, w826706, w217165.w694820 w b c c.surjective, ← h3, h23]
  have hIs: GamEquivCondition D w δ q v (prodMemF D δ q v / v 0) := Or.inr ⟨hL47, Or.inl ⟨hL62, rfl⟩⟩
  have hn := hL20 (τ*c) (prodMemF D δ q v / v 0) (by rw [hσ]; exact hIs)
  rw [hσ, hL26] at hn
  unfold isUnitIffEval prodMemF at hn
  rw [Fin.prod_univ_four, hL343, hv1, hL90, hL141, w822112 w b hL7 _ h23, hμ] at hn
  set H := w (natDegreeIdentity D δ q (-b 0 / b 3) (-b 1 / b 3)) with w736681
  have hn' : w (b 0 / b 1)^2*Θ^4*H^7 ≤ w 2^7*Θ^4*L^14 := by
    rw [show w 2^49*(Θ^28*L^98) = (w 2^7*Θ^4*L^14)^7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hH: w (b 0 / b 1)^2*H^7 ≤ w 2^7*L^14 := by
    rw [mul_right_comm _ (Θ^4), mul_right_comm (w 2^7)] at hn'
    exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 (pow_ne_zero 4 hL135))).1 hn'
  have hj := w908306 D hap hfr w503105 hr hx
  have hL123: b 0 / b 1 * -(b 1 / b 3) = -b 0 / b 3 := by field_simp [hL7 1]
  rw [hL123, ← neg_div] at hj
  have hα: w (subringIdentity D (b 0 / b 1)) = w (w563421 D b)*L := by
    unfold w563421; rw [map_div₀, hL8, div_mul_cancel₀ _ hL12]
  have hM: max (w (subringIdentity D (b 0 / b 1))) (w (subringIdentity D (b 1 / b 3))) ≤ L*max 1 (w (w563421 D b)) := by
    have hl' : w (subringIdentity D (b 1 / b 3)) = L := hL8
    rw [hα, hl', mul_comm (w (w563421 D b))]
    exact max_le ((mul_le_mul' le_rfl (le_max_right _ _)))
      ((mul_le_mul' le_rfl (le_max_left _ _)).trans_eq' (mul_one _))
  have hL24: (w (w721339 D δ b)*L)^2 ≤ max H ((L*max 1 (w (w563421 D b)))^2) := by
    have e: w (w721339 D δ b)*L = w (jjImpl D δ (b 0 / b 1) (b 1 / b 3)) := by
      unfold w721339; rw [map_div₀, hL8, div_mul_cancel₀ _ hL12]
    rw [e]
    exact hj.trans (max_le_max le_rfl (pow_le_pow_left' hM 2))
  have hL59: w (b 0 / b 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (hL7 1))]; exact hL106
  rw [map_mul, map_pow, map_pow]
  by_cases hL260: 1 < w (w563421 D b)
  swap
  ·
    have e: max 1 (w (w563421 D b)) = max (1: Γ) 0 := by
      rw [max_eq_left (not_lt.1 hL260), max_eq_left zero_le']
    rw [e] at hL24
    have hL50: w (b 0 / b 1)^2*(0: Γ)^14 ≤ w 2^7 := by
      rw [zero_pow (by norm_num), mul_zero]; exact zero_le'
    exact w323482 hL12 hL24 hH hL50
  have hL329: L < w (subringIdentity D (b 0 / b 1)) := by
    rw [hα]
    calc L = 1*L := (one_mul L).symm
      _ < w (w563421 D b)*L := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hL12)).2 hL260
  have hL477: w (subringIdentity D (b 0 / b 1)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hL329)
  have hs: b 2 / b 3 = -1 - b 1 / b 3 - b 0 / b 1*(b 1 / b 3) := by
    field_simp [hL7 1, hL7 3]
    first
      | linear_combination hsum
      | linear_combination -hsum
      | linear_combination b 3*hsum
      | linear_combination -(b 3*hsum)
  have hL89: D (b 1 / b 3) = subringIdentity D (b 1 / b 3)*(b 1 / b 3) := by
    unfold subringIdentity; rw [div_mul_cancel₀ _ hx]
  have hL212: D (b 0 / b 1) = subringIdentity D (b 0 / b 1)*(b 0 / b 1) := by
    unfold subringIdentity; rw [div_mul_cancel₀ _ hr]
  have hL371: D (b 2 / b 3) = -(subringIdentity D (b 1 / b 3)*(b 1 / b 3)) -
      (b 0 / b 1*(subringIdentity D (b 1 / b 3)*(b 1 / b 3)) +
        b 1 / b 3*(subringIdentity D (b 0 / b 1)*(b 0 / b 1))) := by
    rw [hs, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, hL89, hL212]
    simp only [smul_eq_mul]
    ring
  have hL117: w (b 2 / b 3) = 1 := by rw [map_div₀, h23, div_self hL220]
  have hL181: w (b 1 / b 3) = Θ := hμ
  have hL335: Θ ≤ 1 := hL18.le
  have hβ: w (subringIdentity D (b 2 / b 3)) < w (subringIdentity D (b 0 / b 1)) := by
    have hxl: w (subringIdentity D (b 1 / b 3)*(b 1 / b 3)) < w (subringIdentity D (b 0 / b 1)) := by
      rw [map_mul, hL186, hL181]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hL335) hL329
    have eβ: w (subringIdentity D (b 2 / b 3)) = w (D (b 2 / b 3)) := by
      unfold subringIdentity; rw [map_div₀, hL117, div_one]
    rw [eβ, hL371]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact hxl
    · refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hL59) hxl
      · rw [map_mul, map_mul, hL181]
        exact w797625 hL59 hL18 hL477
  have hL202: w (gam D b) = w (subringIdentity D (b 0 / b 1)) := by
    unfold gam; exact w.map_add_eq_of_lt_left hβ
  have hL429: ∀ i, ¬ CondSuccCondition D w (toFunInvFun i b) := by
    intro i hN
    obtain ⟨-, h1, -⟩ := hN
    fin_cases i
    · change w (b 0+b 1) < w (b 1) at h1
      exact hc h1
    · change w (b 0+b 2) < w (b 2) at h1
      rw [w.map_add_eq_of_lt_right hL166] at h1
      exact lt_irrefl _ h1
    · change w (b 0+b 3) < w (b 3) at h1
      rw [w.map_add_eq_of_lt_right (h23 ▸ hL166)] at h1
      exact lt_irrefl _ h1
  set X := prodMemF D δ q (b ∘ swap 0 2) with w836095
  have hL88: w X = H := by
    rw [w836095, w736681]
    unfold prodMemF
    rw [w225414]
    rfl
  set E' := b 0*X / b 2+subringIdentity D (b 1 / b 3)*gam D b with w656409
  have hL352: GamEquivCondition D w δ q b (b 0*X / b 2^2+subringIdentity D (b 1 / b 3)*gam D b / b 2) :=
    Or.inr ⟨hL429, Or.inr ⟨h3 ▸ lt_of_le_of_lt hL106 hL177, h23.trans h3, h3, rfl⟩⟩
  have hn2 := hL20 τ _ (by rw [← hτ]; exact hL352)
  rw [← hτ, hL26] at hn2
  have hL198: b 0*X / b 2^2+subringIdentity D (b 1 / b 3)*gam D b / b 2 = E' / b 2 := by
    rw [w656409]; field_simp [hL7 2]; try ring
  unfold isUnitIffEval at hn2
  rw [hL198, Fin.prod_univ_four, w688416 w b hL7 _ h23, hL181] at hn2
  have hsplit: w (w563421 D b)*L^2 ≤ max (w E') (w (b 0 / b 1)*Θ*H) := by
    have e1: subringIdentity D (b 1 / b 3)*gam D b = E' - b 0*X / b 2 := by rw [w656409]; ring
    have e2: w (subringIdentity D (b 1 / b 3)*gam D b) = w (w563421 D b)*L^2 := by
      rw [map_mul, hL202, hα, hL186, sq]; ac_rfl
    have w694113: w (b 0*X / b 2) = w (b 0 / b 1)*Θ*H := by
      have e: b 0*X / b 2 = b 0 / b 1*(b 1 / b 3)*(b 3 / b 2)*X := by
        field_simp [hL7 1, hL7 2, hL7 3]
        try ring
      have hL69: w (b 3 / b 2) = 1 := by
        rw [map_div₀, h23, div_self hL220]
      rw [e, map_mul, map_mul, map_mul, hL69, mul_one, hL181, hL88]
    rw [← e2, e1, ← w694113]
    exact w.map_sub _ _
  have hL372 := w091893 hL59 hL335 hL135 hL12 hH hn2 hsplit
  have hT: w (b 0 / b 1)^2*w (w563421 D b)^14 ≤ w 2^7 := by
    have hL225: w 2^7 ≤ 1 := pow_le_one' h21.le 7
    calc w (b 0 / b 1)^2*w (w563421 D b)^14 = (w (b 0 / b 1)*w (w563421 D b)^7)^2 := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (w 2^7)^2 := pow_le_pow_left' hL372 2
      _ = w 2^7*w 2^7 := sq _
      _ ≤ w 2^7*1 := mul_le_mul' le_rfl hL225
      _ = w 2^7 := mul_one _
  exact w323482 hL12 hL24 hH hT
theorem w872465: placeMax → w775528 fun {_ F} _ _ _ D u => ∀ (w: Valuation F Γ) (δ q: F → F)
    (L Θ: Γ), w276563 D w δ q u L Θ → ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (b 3) = maxCoordinateValuation w b →
      w ((b 0 / b 1)^2*w721339 D δ b^14) ≤ max (w 2^7) (w (b 0 / b 1)^2) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have hL43 := (w428502 hG K F D u hu w δ q L Θ h).2 b hb h3
  have hP := w356316 hG K F D u hu w δ q L Θ h b hb h3
  obtain ⟨h21, hap, hfr, -, hL20, -, hL, hL12, -, hL26, hL135, -, hL21⟩ := id h
  have hL132: (2: F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero: (2: K) ≠ 0)
    rwa [map_ofNat] at this
  have w503105: w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hL132
  obtain ⟨τ, hτ⟩ := w528740 w u b hb
  have hL7: ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum: b 0+b 1+b 2+b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hoff: b 0+b 1 ≠ 0 := by
    rw [hτ]; exact hu.off _ _ (fun e => absurd (τ.injective e) (by decide))
  have hL106 := w563187 w u b hb
  have hb1 := hL7 1
  have hL31 := hL7 3
  have hL8 := w799034 D w u hu.ne L hL b hb
  have hl: subringIdentity D (b 1 / b 3) ≠ 0 := fun e => hL12 (by rw [← hL8]; unfold lam; rw [e, map_zero])
  have hx: b 1 / b 3 ≠ 0 := div_ne_zero (hL7 1) (hL7 3)
  have hr: b 0 / b 1 ≠ 0 := div_ne_zero (hL7 0) (hL7 1)
  by_cases hc: w (b 0+b 1) < w (b 1)
  ·
    rw [if_pos hc] at hL43
    refine w217165.w527600 b ?_
    have hg: 1+b 0 / b 1 ≠ 0 := by
      rw [show 1+b 0 / b 1 = (b 0+b 1) / b 1 by rw [add_div, div_self (hL7 1), add_comm]]
      exact div_ne_zero hoff (hL7 1)
    have hL139: b 1*nonnegativeMaxNonnegative D δ b / lam D b = (1+b 0 / b 1)*(b 1 / b 3) *
        jjImpl D δ (b 1 / b 3) ((1+b 0 / b 1)*(b 1 / b 3)) / subringIdentity D (b 1 / b 3) := by
      rw [show (1+b 0 / b 1)*(b 1 / b 3) = (b 0+b 1) / b 3 by field_simp; try ring]
      unfold nonnegativeMaxNonnegative lam
      field_simp
      try ring
    have hr1: w (b 0 / b 1) = 1 := by
      rw [map_div₀, w217165.w308986 w (a := b 1) (b := b 0)
        (by rw [add_comm]; exact hc), div_self ((Valuation.ne_zero_iff w).2 (hL7 1))]
    have hg1: w (1+b 0 / b 1) ≤ 1 := by
      rw [show 1+b 0 / b 1 = (b 0+b 1) / b 1 by
          rw [add_div, div_self (hL7 1), add_comm], map_div₀,
        div_le_one₀ ((Valuation.pos_iff w).2 (hL7 1))]
      exact hc.le
    have hj := w566251 D hap w503105 hr hx hg hl hr1 hg1 hL43.1 (hL139 ▸ hL43.2)
    unfold w721339 lam
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 hl)]
    exact hj
  ·
    exact w874127 hG hu h hb h3 hc
theorem w006808 (hG: placeMax) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) {w: Valuation F Γ}
    {δ q: F → F} {L Θ: Γ} (h: w276563 D w δ q u L Θ): One D w δ u L Θ := by
  obtain ⟨hs, hL43⟩ := w428502 hG K F D u hu w δ q L Θ h
  have h2 := w057747 hG K F D u hu w δ q L Θ h
  have h3 := w356316 hG K F D u hu w δ q L Θ h
  have h4 := w872465 hG K F D u hu w δ q L Θ h
  have hL57: ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], SubDegLowFlagData D w δ b Θ := fun b hb w233372 =>
    ⟨(hL43 b hb w233372).1, h2 b hb w233372, h3 b hb w233372, h4 b hb w233372, (hL43 b hb w233372).2⟩
  exact ⟨h.2.2.2.2.2.2.1, hs, hL57 _ (by simp), hL57 _ (by simp)⟩
theorem w429162 (hG: placeMax) (hQ: w200138) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B: Set F} (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    (hz: ∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) :
    ∃ L, L ≠ 0 ∧ primrecSucc L = 0 ∧ ∀ y, (C.S y).finsuppStrictBound (lam D (w859662 (C.S y).finsuppStrictBound u)) = L ∧
      ∀ d, (C.S y).w d (lam D (w859662 ((C.S y).w d) u)) = L := by
  have hI := w777117 hG hQ K F D u hu hL3 B hB C hz
  have hL24 := w619963 hG hQ K F D u hu hL3 B hB C hz
  have hL0: ∀ y, lam D (w859662 (C.S y).finsuppStrictBound u) ≠ 0 := by
    intro y h0
    obtain ⟨q0, hL17⟩ := (w217165.w415805 hG hQ K F D u hu hL3 B hB C y).1
    have hL30 := ((w217165.w415805 hG hQ K F D u hu hL3 B hB C y).2 q0 hL17).1
    have hL15: (C.S y).finsuppStrictBound 2 < 1 := by simpa using (C.S y).small
    have hH := w693916 hG K F D u hu (C.S y).finsuppStrictBound (C.S y).δ0 q0 hL15 (C.S y).subgroupEquivIdentity hL17 hL30 (hz y).1
    exact hH.1 (by rw [h0, map_zero])
  have hK := w603218 C (fun y => lam D (w859662 (C.S y).finsuppStrictBound u)) hL0
    (fun y d hd => hL24 y d hd) (fun y d y' d' he => hI.2 y d y' d' he)
  refine ⟨(C.S C.root).finsuppStrictBound (lam D (w859662 (C.S C.root).finsuppStrictBound u)),
    (Valuation.ne_zero_iff _).mpr (hL0 C.root), (C.S C.root).hPrimrecSuccEqZero _, fun y => ?_⟩
  have hc: (C.S y).finsuppStrictBound (lam D (w859662 (C.S y).finsuppStrictBound u)) =
      (C.S C.root).finsuppStrictBound (lam D (w859662 (C.S C.root).finsuppStrictBound u)) :=
    w461213 _ _ ((Valuation.ne_zero_iff _).mpr (hL0 y))
      ((Valuation.ne_zero_iff _).mpr (hL0 C.root)) (hK y).1
      (((C.S y).hPrimrecSuccEqZero _).trans ((C.S C.root).hPrimrecSuccEqZero _).symm)
  refine ⟨hc, fun d => ?_⟩
  rw [← hI.1 y d, ← hc]
  exact w461213 _ _ ((Valuation.ne_zero_iff _).mpr (hL0 y))
    ((Valuation.ne_zero_iff _).mpr (hL0 y)) ((C.S y).size d _)
    (((hK y).2 d).trans ((C.S y).hPrimrecSuccEqZero _).symm)
theorem w951544: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u → ∀ y,
      Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C x hx y
  have w424931: ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S a).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S a).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S a).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S a).w e) u) →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S b).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S b).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S b).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact w154119 hG hQ hL1 hL3 hB C b e' (w317772 hL1.ne C hE (ha.2 e))
  have hL142: ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S a).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S a).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S a).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S a).w e) u) →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S b).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S b).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S b).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact w424931 _ _ hbc ih
  have hL205: ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx: Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u ∧
      ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S x).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w e) u := by
    refine ⟨hx, fun e => ?_⟩
    have := w445379 (C.S x) e hL1.ne 1 (by simpa using hx)
    simpa using this
  have hL251 := hL142 x C.root (hL205 x (C.conn x)) hPx
  exact hL142 C.root y (C.conn y) hL251
theorem w322811: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → primrecSucc L = 0 → (∀ y, (C.S y).finsuppStrictBound (lam D (w859662 (C.S y).finsuppStrictBound u)) = L ∧
      ∀ d, (C.S y).w d (lam D (w859662 ((C.S y).w d) u)) = L) →
    ∃ X, X ≠ 0 ∧ primrecSucc X = 0 ∧ X < L^98 ∧ ∀ y, Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u = X := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hz L hL hL9 hL33
  have hQ' := hQ K F D u hL1 hL3 B hB C
  obtain ⟨X, w221785⟩ := hQ'.1.1
  obtain ⟨t, hBt, -⟩ := C.levelSeven C.root
  obtain ⟨d⟩ := w217165.w175607 (C.S C.root) hBt.1
  have hBA := w217165.w076096 hG hQ K F D u hL1 hL3 B hB C C.root d
  have hX: X ≠ 0 := by rw [← w221785 C.root]; exact hBA.2
  have hL68: primrecSucc X = 0 := by
    have hodd: primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S C.root).w d) ((C.S C.root).δ d) u) = 0 :=
      hQ'.1.2 C.root |>.1 d
    rw [← w221785 C.root, ← hBA.1]; exact hodd
  refine ⟨X, hX, hL68, ?_, w221785⟩
  have htwo := w217165.w793764 (C.S C.root) d
  have hL15: (C.S C.root).w d 2 < 1 := by rw [htwo]; simpa using (C.S C.root).small
  have hBC := (w217165.w819069 hG hQ K F D u hL1 hL3 B hB C C.root d).1
  have hnn := (hz C.root).2 d
  have hH := w693916 hG K F D u hL1 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    hL15 ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hT := hG.1.2.2.2.2.2 K F D u hL1 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    hL15 ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hep := hH.2.2.1
  rw [(hL33 C.root).2 d] at hep
  have hL38 := (w034625 ((C.S C.root).w d) u (hL1.ne 0)).1
  rw [← w221785 C.root, ← hBA.1]
  have hL447: L^7 ≠ 0 := pow_ne_zero 7 hL
  have hL156: (L^7)^14 = L^98 := by rw [← pow_mul]
  by_cases hN: CondSuccCondition D ((C.S C.root).w d) u
  · obtain ⟨hR, hjs, -⟩ := hT.2.2 hN
    rw [hR, ← hL156]
    set s := smallerPairValuationRatio ((C.S C.root).w d) u
    set e := Arithmetic.LevelSeven.maxWronskianRatio D ((C.S C.root).w d) u
    have hL471: s*e ≠ 0 := fun h0 => by rw [h0] at hjs; exact not_lt.2 zero_le hjs
    have h1: (s*e)^6*Arithmetic.LevelSeven.maxNonnegative D ((C.S C.root).w d) ((C.S C.root).δ d) u^8 <
        (s*e)^14 := by
      rw [show (s*e)^14 = (s*e)^6*(s*e)^(7+1) by rw [← pow_add]]
      exact w989040 (pow_ne_zero 6 hL471) (w459990 hjs 7)
    refine lt_of_lt_of_le h1 (pow_le_pow_left' ?_ 14)
    rw [hep]
    calc s*(s*L^7) ≤ 1*(1*L^7) := by gcongr
      _ = L^7 := by rw [one_mul, one_mul]
  · obtain ⟨hs1, hR⟩ := hT.2.1 hN
    rw [hR, ← hL156, hep]
    set s := smallerPairValuationRatio ((C.S C.root).w d) u
    have h1: s*(s*L^7) < L^7 :=
      calc s*(s*L^7) ≤ 1*(s*L^7) := by gcongr
        _ = s*L^7 := one_mul _
        _ < L^7 := mul_lt_of_lt_one_left (zero_lt_iff.2 hL447) hs1
    have := w459990 h1 13
    exact this
theorem w572363: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → primrecSucc L = 0 → (∀ y, (C.S y).finsuppStrictBound (lam D (w859662 (C.S y).finsuppStrictBound u)) = L ∧
      ∀ d, (C.S y).w d (lam D (w859662 ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ primrecSucc Θ = 0 ∧ Θ < 1 ∧ ∀ y, Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u = Θ^28*L^98 := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hz L hL hL9 hL33
  obtain ⟨X, hX, hL68, w032724, w221785⟩ := w322811 hG hQ K F D u hL1 hL3 B hB C hz L hL hL9 hL33
  obtain ⟨Θ, hΘ, hL4, w433214, -⟩ := w023325 hX hL hL68 hL9
  refine ⟨Θ, hΘ, hL4, ?_, fun y => by rw [w221785 y, w433214]⟩
  by_contra hc
  have h1: (1: Γ) ≤ Θ^28 := by
    have := pow_le_pow_left' (not_lt.1 hc) 28
    rwa [one_pow] at this
  have h2: L^98 ≤ X := by
    rw [w433214]
    calc L^98 = 1*L^98 := (one_mul _).symm
      _ ≤ Θ^28*L^98 := mul_le_mul' h1 le_rfl
  exact absurd w032724 (not_lt.2 h2)
theorem w498957 {x Θ L: Γ} (hΘ: Θ ≤ 1) (h: x^7 ≤ Θ^4*L^7) :
    x^14 ≤ Θ^4*L^14 := by
  calc x^14 = (x^7)^2 := by rw [← pow_mul]
    _ ≤ (Θ^4*L^7)^2 := pow_le_pow_left₀ zero_le h 2
    _ = (Θ^4)^2*L^14 := by rw [mul_pow, ← pow_mul L]
    _ ≤ Θ^4*L^14 :=
      mul_le_mul' (by rw [sq]; exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hΘ)) le_rfl
theorem w028612 {x Θ L: Γ} (hΘ: Θ ≤ 1) (h: x^2 = Θ*L^2) :
    x^14 ≤ Θ^4*L^14 := by
  calc x^14 = (x^2)^7 := by rw [← pow_mul]
    _ = Θ^7*L^14 := by rw [h, mul_pow, ← pow_mul]
    _ ≤ Θ^4*L^14 := mul_le_mul' (pow_le_pow_right_of_le_one' hΘ (by norm_num)) le_rfl
theorem w972520 {t y Θ L: Γ} (h: y^14 ≤ Θ^4*L^14) :
    (t*y^2)^7 ≤ t^7*Θ^4*(L^2)^7 := by
  calc (t*y^2)^7 = t^7*y^14 := by rw [mul_pow, ← pow_mul]
    _ ≤ t^7*(Θ^4*L^14) := mul_le_mul' le_rfl h
    _ = t^7*Θ^4*(L^2)^7 := by rw [← pow_mul L, mul_assoc]
theorem w976001 {t b x Θ L: Γ} (hb: b^7 ≤ Θ^4) (hx: x^7 ≤ Θ^4*L^7)
    (hΘ: Θ ≤ 1): (t*(b*L*x))^7 ≤ t^7*Θ^4*(L^2)^7 := by
  have h4: Θ^4 ≤ 1 := pow_le_one₀ zero_le hΘ
  calc (t*(b*L*x))^7 = t^7*b^7*L^7*x^7 := by simp only [mul_pow]; ac_rfl
    _ ≤ t^7*Θ^4*L^7*(Θ^4*L^7) := by gcongr
    _ ≤ t^7*Θ^4*L^7*(1*L^7) := by gcongr
    _ = t^7*Θ^4*(L^2)^7 := by
      rw [one_mul, mul_assoc (t^7*Θ^4), ← pow_add, ← pow_mul]
theorem w041387 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity
  rw [w554125 D δ g h]
  ring
theorem w024256 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ q: F → F} (frob: BoundMaxOfFnData w δ q) {g h: F}
    (hg: g ≠ 0) (hh: h ≠ 0): w (natDegreeIdentity D δ q g h) ≤ size D w δ g h^2 := by
  have hL431: w (q g / g^2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact frob.bound g
  have hL459: w (q h / h^2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact frob.bound h
  have hL438: w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hL228: w (subringIdentity D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have hL209: w (subringIdentity D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold natDegreeIdentity
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le hL438 2
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q g / g^2)*w (subringIdentity D h)^2 ≤ 1*(size D w δ g h*size D w δ g h) :=
          mul_le_mul' hL431 (by rw [sq]; exact mul_le_mul' hL209 hL209)
      _ = _ := one_mul _
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q h / h^2)*w (subringIdentity D g)^2 ≤ 1*(size D w δ g h*size D w δ g h) :=
          mul_le_mul' hL459 (by rw [sq]; exact mul_le_mul' hL228 hL228)
      _ = _ := one_mul _
  · rw [map_mul, sq]; exact mul_le_mul' hL228 hL209
theorem w782693 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (hL16: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0)
    {x k: F} (hx: x ≠ 0) (hk: k ≠ 0) :
    w (jjImpl D δ (1 / x) k) ≤ max (w (jjImpl D δ x k)) (w (subringIdentity D k)) := by
  have a := w867593 D hL16 w503105 hx hk
  have e: jjImpl D δ (1 / x) k = (jjImpl D δ x k+jjImpl D δ (1 / x) k) - jjImpl D δ x k := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le (le_max_of_le_right a) (le_max_left _ _))
theorem w157941 {F: Type} [Field F] {w: Valuation F Γ} {a b: F} {M: Γ}
    (ha: w a^7 ≤ M) (hb: w b^7 ≤ M): w (a+b)^7 ≤ M := by
  refine (pow_le_pow_left₀ zero_le (w.map_add a b) 7).trans ?_
  rcases le_total (w a) (w b) with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha
theorem w451899 {F: Type} [Field F] {w: Valuation F Γ} {a b: F} {M: Γ}
    (ha: w a^7 ≤ M) (hb: w b^7 ≤ M): w (a - b)^7 ≤ M := by
  rw [sub_eq_add_neg]
  exact w157941 ha (by rw [Valuation.map_neg]; exact hb)
theorem w348376 {c x y K: Γ} {n: ℕ} (hx: (c*x)^n ≤ K) (hy: (c*y)^n ≤ K) :
    (c*max x y)^n ≤ K := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx
theorem w441512 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {b: Fin 4 → F} (hb: ∀ i, b i ≠ 0) (hsum: b 0+b 1+b 2+b 3 = 0)
    (hs0: b 0+b 1 ≠ 0) :
    gam D b*(((b 0+b 1) / b 3 + -b 1 / b 3)*(1+(b 0+b 1) / b 3)) =
      (b 0+b 1) / b 3*((1+2*((b 0+b 1) / b 3) + -b 1 / b 3) *
        subringIdentity D ((b 0+b 1) / b 3) - (1+(b 0+b 1) / b 3)*subringIdentity D (-b 1 / b 3)) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have e2: b 2 = -(b 0+b 1+b 3) := by linear_combination hsum
  have hL530: b 0+b 1+b 3 ≠ 0 := by
    intro h; apply h2; rw [e2, h, neg_zero]
  unfold gam
  rw [w217165.w521431 D h0 h1, w217165.w521431 D h2 h3,
    w217165.w521431 D hs0 h3, neg_div, w187797,
    w217165.w521431 D h1 h3]
  rw [e2]
  unfold subringIdentity
  simp only [map_neg, map_add]
  field_simp
  ring
theorem w391839 {F: Type} [Field F] {β U a l g w459039 hL289 w248530 w249891: F} (hU: U ≠ 0)
    (hg: g*((β+U)*(1+β)) = β*((1+2*β+U)*a - (1+β)*l))
    (hX: w248530 = β^2*w459039+β*l*(a - l))
    (hY: w249891 = (β / U)^2*hL289+β / U * -l*((a - l) - -l)) :
    l*g*((β+U)*(1+β)) = w248530 - U^2*w249891 - 2*(β^2*w459039) +
      β^2*(hL289+w459039 - l^2)+2*(β*l*(β*a)) := by
  rw [show l*g*((β+U)*(1+β)) = l*(g*((β+U)*(1+β))) by ring, hg, hX, hY]
  field_simp
  ring
theorem w233124 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (s: Fin 4 → F) (h1b: 1+(s 0+s 1) / s 3 ≠ 0) :
    gam_3 D δ q s*(1+(s 0+s 1) / s 3)^2 =
      ((s 0+s 1) / s 3)^2*natDegreeIdentity D δ q (-s 1 / s 3) ((s 0+s 1) / s 3) +
      (s 0+s 1) / s 3*subringIdentity D (-s 1 / s 3)*(subringIdentity D ((s 0+s 1) / s 3) - subringIdentity D (-s 1 / s 3)) := by
  unfold gam_3; dsimp only
  exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)
theorem w894074 (hG: placeMax) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    {w: Valuation F Γ} {δ q: F → F} (h2: w 2 < 1) (hL16: IsHomogeneousSubalgebraCondition 2 w δ) (frob: BoundMaxOfFnData w δ q)
    {U β: F} (hU: U ≠ 0) (hβ: β ≠ 0) :
    w (natDegreeIdentity D δ q (1 / U) (β / U)+natDegreeIdentity D δ q U β - subringIdentity D U^2) ≤
      w 2*max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β)))^2 := by
  have hL27: (2: F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have w503105: w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hL27
  have hL52 := hG.1.1.2.1 K F D u hu w δ q h2 hL16 frob
  have hiU: 1 / U ≠ 0 := one_div_ne_zero hU
  have hL154: subringIdentity D (1 / U) = -subringIdentity D U := by
    rw [one_div]; exact w217165.w569940 D hU
  have wi: w (subringIdentity D (1 / U)) = w (subringIdentity D U) := by rw [hL154, Valuation.map_neg]
  have hL287: w (jjImpl D δ U β) ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) :=
    le_max_left _ _
  have mU: w (subringIdentity D U) ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) :=
    le_max_of_le_right (le_max_left _ _)
  have hL115: w (subringIdentity D β) ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) :=
    le_max_of_le_right (le_max_right _ _)
  have hL285: w (jjImpl D δ (1 / U) β) ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) :=
    (w782693 D hL16 w503105 hU hβ).trans (max_le hL287 hL115)
  have hL349: size D w δ U β ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) :=
    max_le hL287 (max_le mU hL115)
  have hL348: size D w δ (1 / U) β ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) :=
    max_le hL285 (max_le (wi ▸ mU) hL115)
  have hL454: size D w δ β (1 / U) ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) := by
    refine max_le ?_ (max_le hL115 (wi ▸ mU))
    rw [w554125 D δ β (1 / U), Valuation.map_neg]; exact hL285
  have hL479: size D w δ (1 / U) (1 / U) ≤
      max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) := by
    refine max_le ?_ (max_le (wi ▸ mU) (wi ▸ mU))
    have: jjImpl D δ (1 / U) (1 / U) = 0 := by
      unfold jjImpl; rw [w217165.w115506]; simp
    rw [this, map_zero]; exact zero_le
  have hL310: size D w δ 1 β ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) := by
    refine max_le ((w299381 D hL16 w503105 β).trans hL115) (max_le ?_ hL115)
    have: subringIdentity D 1 = 0 := by unfold subringIdentity; rw [Derivation.map_one_eq_zero, zero_div]
    rw [this, map_zero]; exact zero_le
  have e1 := (hL52 β (1 / U) (1 / U) hβ hiU hiU).1
  have e2 := (hL52 (1 / U) (1 / U) (1 / U) hiU hiU hiU).2.2.1
  have w694113 := (hL52 U β (1 / U) hU hβ hiU).1
  have hL69 := (hL52 1 β 1 one_ne_zero hβ one_ne_zero).1
  rw [mul_one_div_cancel hU] at w694113
  rw [mul_one] at hL69
  rw [wi, hL154, neg_sq] at e2
  have hL381: natDegreeIdentity D δ q (1 / U) (β / U) = natDegreeIdentity D δ q (β*(1 / U)) (1 / U) := by
    rw [w041387, mul_one_div]
  have hL465: natDegreeIdentity D δ q β (1 / U) = natDegreeIdentity D δ q (1 / U) β := w041387 D δ q _ _
  have e: natDegreeIdentity D δ q (1 / U) (β / U)+natDegreeIdentity D δ q U β - subringIdentity D U^2 =
      (natDegreeIdentity D δ q (β*(1 / U)) (1 / U) - natDegreeIdentity D δ q β (1 / U) - natDegreeIdentity D δ q (1 / U) (1 / U)) +
      (natDegreeIdentity D δ q (1 / U) (1 / U) - subringIdentity D U^2) -
      (natDegreeIdentity D δ q 1 β - natDegreeIdentity D δ q U β - natDegreeIdentity D δ q (1 / U) β) -
      (natDegreeIdentity D δ q 1 β - natDegreeIdentity D δ q 1 β - natDegreeIdentity D δ q 1 β) := by
    rw [hL381, hL465]; ring
  rw [e]
  refine w.map_sub_le (w.map_sub_le (w.map_add_le ?_ ?_) ?_) ?_
  · exact e1.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hL454 hL479) 2))
  · exact e2.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le mU 2))
  · exact w694113.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hL349 hL348) 2))
  · exact hL69.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hL310 hL310) 2))
example {Θ: Γ} (h: Θ ≤ 1): Θ^7 ≤ Θ^4 := pow_le_pow_right_of_le_one' h (by norm_num)
example {t: Γ} (h: t ≤ 1): t^7 ≤ 1 := pow_le_one₀ zero_le h
theorem w696813 (hG: placeMax) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    {w: Valuation F Γ} {δ q: F → F} {L Θ: Γ} (h: w276563 D w δ q u L Θ)
    (hO: One D w δ u L Θ) (hL11: smallerPairValuationRatio w u = 1) :
    w (gam D u)^7 ≤ w 2^7*Θ^4*L^7 := by
  obtain ⟨h2, hL16, frob, -, hL20, hnn, -, hL12, -, hL26, -, -, hL18⟩ := h
  obtain ⟨hL8, hs, hL25, -⟩ := hO
  have h0 := hu.ne 0; have h1 := hu.ne 1; have h2' := hu.ne 2; have h3 := hu.ne 3
  have hL27: (2: F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have w503105: w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hL27
  have hL221: w 2 ≤ 1 := h2.le
  have hL92: Θ ≤ 1 := hL18.le
  have hle := w217165.w726496 w u
  have hL108: maxCoordinateValuation w u ≠ 0 := ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).2 h0) (hle 0))
  have hL153: min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) = maxCoordinateValuation w u := by
    unfold smallerPairValuationRatio at hL11; rwa [div_eq_one_iff_eq hL108] at hL11
  have hL314: max (w (u 0)) (w (u 1)) = maxCoordinateValuation w u := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have := min_le_left (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [hL153] at this
  have hL261: max (w (u 2)) (w (u 3)) = maxCoordinateValuation w u := by
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    have := min_le_right (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [hL153] at this
  have hL36: u 2+u 3 = -(u 0+u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have hL55: w (u 2+u 3) < maxCoordinateValuation w u := by rw [hL36, Valuation.map_neg]; exact hs
  have hL23: w (u 0) = w (u 1) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [hL314] at this; rw [this] at hs; exact lt_irrefl _ hs
  have hL13: w (u 2) = w (u 3) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [hL261] at this; rw [this] at hL55; exact lt_irrefl _ hL55
  have finsuppStrictBound: w (u 0) = maxCoordinateValuation w u := by rw [← hL314, hL23, max_self]
  have hL157: w (u 1) = maxCoordinateValuation w u := by rw [← hL23]; exact finsuppStrictBound
  have hL276: w (u 2) = maxCoordinateValuation w u := by rw [← hL261, hL13, max_self]
  have hL189: w (u 3) = maxCoordinateValuation w u := by rw [← hL13]; exact hL276
  have wall: ∀ i, w (u i) = maxCoordinateValuation w u := by
    intro i; fin_cases i
    exacts [finsuppStrictBound, hL157, hL276, hL189]
  have rat: ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, wall i, wall j, div_self hL108]
  have hc: w (u 0+u 1) < w (u 1) := by rw [hL157]; exact hs
  have hL199: w859662 w u = u := by unfold w859662; simp [hL23, hL13]
  rw [hL199] at hL8 hL25
  obtain ⟨-, c2, hL14, -, hL22⟩ := hL25 hL189
  rw [if_pos hc, rat 1 3, mul_one] at hL22
  rw [rat 1 3, one_pow, div_one, map_mul, rat 0 1, one_mul, map_pow] at hL14
  have hL345: max (w 2^7*Θ^4) (Θ^7) ≤ Θ^4 :=
    max_le (mul_le_of_le_one_left' (pow_le_one₀ zero_le hL221))
      (pow_le_pow_right_of_le_one' hL92 (by norm_num))
  have hL535: Θ^4 ≤ 1 := pow_le_one₀ zero_le hL92
  have hL242: w ((u 0+u 1) / u 3)^7 ≤ Θ^4 := c2.trans hL345
  have hs0: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hL185: ((u 0+u 1) / u 3) ≠ 0 := div_ne_zero hs0 h3
  have hL51: (-u 1 / u 3) ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hl: subringIdentity D (-u 1 / u 3) = lam D u := by
    rw [neg_div, w187797]; rfl
  have wl: w (subringIdentity D (-u 1 / u 3)) = L := by rw [hl, hL8]
  have hL243: lam D u ≠ 0 := fun e => hL12 (by rw [← hL8, e, map_zero])
  have hL507: w (subringIdentity D (u 0 / u 1))^7 ≤ Θ^4*L^7 := by
    have e: subringIdentity D (u 0 / u 1) = w563421 D u*lam D u := by
      unfold w563421; exact (div_mul_cancel₀ _ hL243).symm
    rw [e, map_mul, hL8, mul_pow]
    exact mul_le_mul' (hL14.trans hL345) le_rfl
  have hL230: w (((u 0+u 1) / u 3)*subringIdentity D ((u 0+u 1) / u 3))^7 ≤ Θ^4*L^7 := by
    have e := w733161 D hu.ne hs0
    have e' : ((u 0+u 1) / u 3)*subringIdentity D ((u 0+u 1) / u 3) = ((u 0+u 1) / u 3)*subringIdentity D (-u 1 / u
        3)+u 1 / u 3*(u 0 / u 1*subringIdentity D (u 0 / u 1)) := by
      rw [← e]; ring
    rw [e']
    refine w157941 ?_ ?_
    · rw [map_mul, wl, mul_pow]; exact mul_le_mul' hL242 le_rfl
    · rw [map_mul, map_mul, rat 1 3, rat 0 1, one_mul, one_mul]; exact hL507
  have hL522: (w ((u 0+u 1) / u 3)*w (jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3)))^14 ≤ Θ^4*L
      ^ 14 := by
    have hL136: u 1*nonnegativeMaxNonnegative D δ u = ((u 0+u 1) / u 3)*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3) := by
      unfold nonnegativeMaxNonnegative; field_simp
    rw [hL136, map_div₀, hL8, div_pow] at hL22
    have hL364: w (((u 0+u 1) / u 3)*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))^2 = Θ*L^2 :=
      (div_eq_iff (pow_ne_zero 2 hL12)).1 hL22
    have maxMinorValuationRatio := w869902 D hL16 w503105 (div_ne_zero h1 h3) hL185
    rw [← neg_div] at maxMinorValuationRatio
    have hL419: w ((u 0+u 1) / u 3)*w (jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3)) ≤
        max (w (((u 0+u 1) / u 3)*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (w (((u 0+u 1) / u
            3)*subringIdentity D ((u 0+u 1) / u 3))) := by
      rw [← map_mul]
      have e: ((u 0+u 1) / u 3)*jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3) = ((u 0+u 1) / u 3)
          * jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3) +
          ((u 0+u 1) / u 3)*(jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3) - jjImpl D δ (u 1 / u 3) ((u 0
              + u 1) / u 3)) := by ring
      rw [e]
      refine (w.map_add _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul, map_mul]; exact mul_le_mul' le_rfl maxMinorValuationRatio
    refine (pow_le_pow_left₀ zero_le hL419 14).trans ?_
    rcases le_total (w (((u 0+u 1) / u 3)*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (w (((u 0 +
        u 1) / u 3)*subringIdentity D ((u 0+u 1) / u 3))) with hh | hh
    · rw [max_eq_right hh]; exact w498957 hL92 hL230
    · rw [max_eq_left hh]; exact w028612 hL92 hL364
  have hL502: (w ((u 0+u 1) / u 3)*w (subringIdentity D (-u 1 / u 3)))^14 ≤ Θ^4*L^14 :=
    w498957 hL92 (by rw [wl, mul_pow]; exact mul_le_mul' hL242 le_rfl)
  have hL402: (w ((u 0+u 1) / u 3)*w (subringIdentity D ((u 0+u 1) / u 3)))^14 ≤ Θ^4*L^14 :=
    w498957 hL92 (by rw [← map_mul]; exact hL230)
  have hM: (w ((u 0+u 1) / u 3)*max (w (jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3))) (max (w (subringIdentity
      D (-u 1 / u 3))) (w (subringIdentity D ((u 0+u 1) / u 3)))))^14 ≤
      Θ^4*L^14 := w348376 hL522 (w348376 hL502 hL402)
  have hK: w 2^49*Arithmetic.LevelSeven.dEqAdd D w δ u = (w 2^7*Θ^4*(L^2)^7)^7 := by
    rw [hL26]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have hL493: CondSuccCondition D w u := ⟨hnn, hc, by rw [hL189, ← hL157]; exact hc⟩
  have hac := w217165.w960589 u
  have hL244: CondSuccCondition D w (existsFrameFlat u) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [w217165.w034172, hac, w217165.w993674]
      exact hnn
    · show w (u 2+u 3) < w (u 3)
      rw [hL189]; exact hL55
    · show w (u 2+u 3) < w (u 1)
      rw [hL157]; exact hL55
  have hL91: w (gam_3 D δ q u)^7 ≤ w 2^7*Θ^4*(L^2)^7 := by
    have n := hL20 1 (gam_3 D δ q u / u 0)
    simp only [Equiv.Perm.coe_one, Function.comp_id] at n
    have n' := n (Or.inl ⟨hL493, rfl⟩)
    rw [hK] at n'
    unfold isUnitIffEval at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have hL67: (∏ i, u i)^2*(gam_3 D δ q u / u 0)^7 / u 0 =
        gam_3 D δ q u^7*((u 1 / u 0)^2*(u 2 / u 0)^2*(u 3 / u 0)^2) := by
      rw [Fin.prod_univ_four]; field_simp
    rw [hL67] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have N2: w (gam_3 D δ q (existsFrameFlat u))^7 ≤ w 2^7*Θ^4*(L^2)^7 := by
    have n := hL20 (swap 0 2*swap 1 3) (gam_3 D δ q (existsFrameFlat u) / existsFrameFlat u 0)
    rw [← hac] at n
    have n' := n (Or.inl ⟨hL244, rfl⟩)
    rw [hK] at n'
    unfold isUnitIffEval at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have hL67: (∏ i, existsFrameFlat u i)^2*(gam_3 D δ q (existsFrameFlat u) / existsFrameFlat u 0)^7 / existsFrameFlat u 0 =
        gam_3 D δ q (existsFrameFlat u)^7*((u 3 / u 2)^2*(u 0 / u 2)^2*(u 1 / u 2)^2) := by
      rw [Fin.prod_univ_four]
      show (u 2*u 3*u 0*u 1)^2*(gam_3 D δ q (existsFrameFlat u) / u 2)^7 / u 2 = _
      field_simp
    rw [hL67] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have hL308: 1+((u 0+u 1) / u 3) = -u 2 / u 3 := by
    field_simp; linear_combination hL36
  have h1b: 1+((u 0+u 1) / u 3) ≠ 0 := by rw [hL308]; exact div_ne_zero (neg_ne_zero.2 h2') h3
  have hL319: w (1+((u 0+u 1) / u 3)) = 1 := by rw [hL308, neg_div, Valuation.map_neg, rat]
  have hL451: ((u 0+u 1) / u 3)+(-u 1 / u 3) = u 0 / u 3 := by ring
  have hL350: w (((u 0+u 1) / u 3)+(-u 1 / u 3)) = 1 := by rw [hL451, rat]
  have hL476: w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, rat]
  have hX := w233124 D δ q u h1b
  have hY := w233124 D δ q (existsFrameFlat u)
    (show 1+(u 2+u 3) / u 1 ≠ 0 by
      rw [show 1+(u 2+u 3) / u 1 = -u 0 / u 1 by
        field_simp; linear_combination hu.eq.symm.trans (Fin.sum_univ_four u) |>.symm]
      exact div_ne_zero (neg_ne_zero.2 h0) h1)
  simp only [show existsFrameFlat u 0 = u 2 from rfl, show existsFrameFlat u 1 = u 3 from rfl,
    show existsFrameFlat u 3 = u 1 from rfl] at hY
  have hL389: -u 3 / u 1 = 1 / (-u 1 / u 3) := by field_simp
  have hL450: (u 2+u 3) / u 1 = ((u 0+u 1) / u 3) / (-u 1 / u 3) := by
    rw [hL36]; field_simp
  have hL154: subringIdentity D (1 / (-u 1 / u 3)) = -subringIdentity D (-u 1 / u 3) := by
    rw [one_div]; exact w217165.w569940 D hL51
  have hL444: subringIdentity D (((u 0+u 1) / u 3) / (-u 1 / u 3)) = subringIdentity D ((u 0+u 1) / u 3) - subringIdentity D (-u 1 / u
      3) :=
    w217165.w521431 D hL185 hL51
  rw [hL389, hL450, hL154, hL444] at hY
  have hL377: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hg := w441512 D hu.ne hL377 hs0
  have hL374 := w391839 hL51 hg hX hY
  have w747348: w (gam_3 D δ q u*(1+((u 0+u 1) / u 3))^2)^7 ≤ w 2^7*Θ^4*(L^2)^7 :=
      by
    rw [map_mul, map_pow, hL319, one_pow, mul_one]; exact hL91
  have hL174: w ((-u 1 / u 3)^2*(gam_3 D δ q (existsFrameFlat u)*(1+((u 0+u 1) / u 3) / (-u 1 / u 3))
      ^ 2))^7 ≤
      w 2^7*Θ^4*(L^2)^7 := by
    have e: 1+((u 0+u 1) / u 3) / (-u 1 / u 3) = -u 0 / u 1 := by
      field_simp; ring
    rw [map_mul, map_pow, hL476, one_pow, one_mul, map_mul, map_pow, e, neg_div, Valuation.map_neg,
      rat, one_pow, mul_one]
    exact N2
  have f1 := w024256 D frob hL51 hL185
  have hL94: w (2*(((u 0+u 1) / u 3)^2*natDegreeIdentity D δ q (-u 1 / u 3) ((u 0+u 1) / u 3)))^7 ≤ w
      2^7*Θ^4*(L^2)^7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (w972520 hM)
    rw [map_mul, map_mul, map_pow, mul_pow]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl f1)
  have hE := w894074 hG hu h2 hL16 frob hL51 hL185
  have hL494: w (((u 0+u 1) / u 3)^2*(natDegreeIdentity D δ q (1 / (-u 1 / u 3)) (((u 0+u 1) / u 3) / (-u
      1 / u 3))+natDegreeIdentity D δ q (-u 1 / u 3) ((u 0+u 1) / u 3) -
      subringIdentity D (-u 1 / u 3)^2))^7 ≤ w 2^7*Θ^4*(L^2)^7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (w972520 hM)
    rw [map_mul, map_pow, mul_pow]
    calc w ((u 0+u 1) / u 3)^2*w (natDegreeIdentity D δ q (1 / (-u 1 / u 3)) (((u 0+u 1) / u 3) / (-u 1
        / u 3))+natDegreeIdentity D δ q (-u 1 / u 3) ((u 0+u 1) / u 3) - subringIdentity D (-u 1 / u 3)^2)
        ≤ w ((u 0+u 1) / u 3)^2*(w 2*max (w (jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3))) (max
            (w (subringIdentity D (-u 1 / u 3))) (w (subringIdentity D ((u 0+u 1) / u 3))))^2) :=
          mul_le_mul' le_rfl hE
      _ = _ := by ac_rfl
  have hL458: w (2*(((u 0+u 1) / u 3)*subringIdentity D (-u 1 / u 3)*(((u 0+u 1) / u 3)*subringIdentity D ((u 0+u
      1) / u 3))))^7 ≤ w 2^7*Θ^4*(L^2)^7 := by
    rw [map_mul, map_mul, map_mul, wl]
    exact w976001 hL242 hL230 hL92
  have hL168 := w157941 (w157941 (w451899 (w451899 w747348 hL174)
    hL94) hL494) hL458
  rw [← hL374] at hL168
  simp only [map_mul, wl, hL350, hL319, mul_one, mul_pow] at hL168
  have e: w 2^7*Θ^4*(L^2)^7 = w 2^7*Θ^4*L^7*L^7 := by
    rw [← pow_mul, mul_assoc (w 2^7*Θ^4), ← pow_add]
  rw [e, mul_comm (L^7)] at hL168
  exact le_of_mul_le_mul_right hL168 (pow_pos (zero_lt_iff.2 hL12) 7)
theorem w255101: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) →
    ∀ L Θ, (∀ y, (C.S y).finsuppStrictBound (lam D (w859662 (C.S y).finsuppStrictBound u)) = L ∧
      ∀ d, (C.S y).w d (lam D (w859662 ((C.S y).w d) u)) = L) →
    (∀ y, Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u = Θ^28*L^98) →
    (∀ y, Arithmetic.FourTermFunctionFields.w582286 u (C.S y) L Θ) →
    ∀ y, Arithmetic.FourTermFunctionFields.w594461 u (C.S y) L Θ := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hz L Θ hL33 hL26 hN y hL11
  obtain ⟨q0, hL17⟩ := (w217165.w415805 hG hQ K F D u hL1 hL3 B hB C y).1
  have hL145 := (w217165.w415805 hG hQ K F D u hL1 hL3 B hB C y).2 q0 hL17
  have hL15: (C.S y).finsuppStrictBound 2 < 1 := by simpa using (C.S y).small
  obtain ⟨hL, hL9, hΘ, hL4, hL18, hO, -⟩ := hN y
  exact w696813 hG hL1 ⟨hL15, (C.S y).subgroupEquivIdentity, hL17, hL145.1, hL145.2, (hz y).1, (hL33 y).1, hL, hL9,
    hL26 y, hΘ, hL4, hL18⟩ hO hL11
end TwoAdicBounds
theorem w422528: w182625 := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C x hx
  have hz := TwoAdicBounds.w951544 hG hQ K F D u hL1 hL3 B hB C x hx
  obtain ⟨L, hL, hL9, hL33⟩ := TwoAdicBounds.w429162 hG hQ hL1 hL3 hB C hz
  obtain ⟨Θ, hΘ, hL4, hL18, hL26⟩ :=
    TwoAdicBounds.w572363 hG hQ K F D u hL1 hL3 B hB C hz L hL hL9 hL33
  have hN: ∀ y, Arithmetic.FourTermFunctionFields.w582286 u (C.S y) L Θ := by
    intro y
    obtain ⟨q0, hL17⟩ := (TwoAdicBounds.w217165.w415805 hG hQ K F D u hL1 hL3 B hB C y).1
    have hL145 := (TwoAdicBounds.w217165.w415805 hG hQ K F D u hL1 hL3 B hB C y).2 q0 hL17
    have hL15: (C.S y).finsuppStrictBound 2 < 1 := by simpa using (C.S y).small
    refine ⟨hL, hL9, hΘ, hL4, hL18, ?_, fun e => ?_⟩
    · exact TwoAdicBounds.w006808 hG hL1
        ⟨hL15, (C.S y).subgroupEquivIdentity, hL17, hL145.1, hL145.2, (hz y).1, (hL33 y).1, hL, hL9, hL26 y, hΘ, hL4, hL18⟩
    · have htwo := TwoAdicBounds.w217165.w793764 (C.S y) e
      have hBC := TwoAdicBounds.w217165.w819069 hG hQ K F D u hL1 hL3 B hB C y e
      have hBA := (TwoAdicBounds.w217165.w076096 hG hQ K F D u hL1 hL3 B hB C y e).1
      have hL411: (C.S y).w e 2 < 1 := by rw [htwo]; exact hL15
      exact TwoAdicBounds.w006808 hG hL1
        ⟨hL411, (C.S y).ap e, C.frob y e, hBC.1, hBC.2, (hz y).2 e, (hL33 y).2 e, hL, hL9,
          hBA.trans (hL26 y), hΘ, hL4, hL18⟩
  exact ⟨L, Θ, fun y => ⟨hN y,
    TwoAdicBounds.w255101 hG hQ K F D u hL1 hL3 B hB C hz L Θ hL33 hL26 hN y⟩⟩
end Arithmetic.FourTermFunctionFields
end
end
