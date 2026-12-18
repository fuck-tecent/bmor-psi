import Conjectures.Goldbach.AlreadFourTerm.Geometry.MaximalDirection2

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
namespace w673205
theorem w026765 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (B: Γ)
    (s: Set Fˣ) (hO: ∀ a ∈ s, w (subringIdentity D (a: F)) ≤ B)
    (hL9: ∀ a ∈ s, ∀ b ∈ s, w (jjImpl D δ (a: F) b) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), ∀ b ∈ Subgroup.closure (insert (-1) s),
      w (jjImpl D δ (a: F) b) ≤ B := by
  intro a ha b hb
  have h1: ∀ c ∈ s, w (jjImpl D δ (b: F) c) ≤ B := fun c hc =>
    w165826 D w δ hap B c c.ne_zero (hO c hc) s (fun x hx => hL9 x hx c hc) b hb
  have h2: ∀ c ∈ s, w (jjImpl D δ (c: F) b) ≤ B := by
    intro c hc
    rw [(w402501 D w δ hap _ _ _ c.ne_zero c.ne_zero b.ne_zero).2.2.2, Valuation.map_neg]
    exact h1 c hc
  exact w165826 D w δ hap B b b.ne_zero (w409199 D w B s hO b hb) s h2
    a ha
theorem w267848 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g k: F)
    (hg: g ≠ 0) (hk: k ≠ 0): natDegreeIdentity D δ q g k = natDegreeIdentity D δ q k g := by
  unfold natDegreeIdentity
  rw [(w402501 D w δ hap g g k hg hg hk).2.2.2]
  ring
theorem w302737 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g: F)
    (hg: g ≠ 0): jjImpl D δ g g = 0 := by
  have h := (w402501 D w δ hap g g g hg hg hg).2.2.2
  have h2: (2: F) ≠ 0 := by
    have: algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at this
  have h3: (2: F)*jjImpl D δ g g = 0 := by linear_combination h
  exact (mul_eq_zero.1 h3).resolve_left h2
theorem w539551: v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ (x y z: F) (B: Γ), x ≠ 0 →
    y ≠ 0 → z ≠ 0 → w (subringIdentity D x) ≤ B → w (subringIdentity D y) ≤ B → w (subringIdentity D z) ≤ B → w (jjImpl D δ x y) ≤ B →
    w (jjImpl D δ x z) ≤ B → w (jjImpl D δ z y) ≤ B →
    w (natDegreeIdentity D δ q (-x / z) (-y / z) - natDegreeIdentity D δ q (-x) (-y) - natDegreeIdentity D δ q (-x) (-z) -
      natDegreeIdentity D δ q (-z) (-y) - subringIdentity D (x / z)^2 - subringIdentity D (y / z)^2 - subringIdentity D z^2) ≤ w 2*B^2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y z B hx hy hz hL14 hL27 w774830 hxy hxz hzy
  have hL150 := hL K F D u hu w δ q h2 hap hfr
  have hB := w557005 hL K F D u hu w δ q h2 hap hfr
  have hL227: ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz}: Set Fˣ),
      w (subringIdentity D (a: F)) ≤ B := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> simpa
  have alt: ∀ g k: F, g ≠ 0 → k ≠ 0 → jjImpl D δ g k = -jjImpl D δ k g := fun g k hg hk =>
    (w402501 D w δ hap g g k hg hg hk).2.2.2
  have dg: ∀ g: F, g ≠ 0 → w (jjImpl D δ g g) ≤ B := fun g hg => by
    rw [w302737 D w δ hap g hg, Valuation.map_zero]
    exact zero_le
  have hL335: ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz}: Set Fˣ),
      ∀ b ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz}: Set Fˣ),
      w (jjImpl D δ (a: F) b) ≤ B := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [Units.val_mk0]
    · exact dg x hx
    · exact hxy
    · exact hxz
    · rw [alt y x hy hx, Valuation.map_neg]; exact hxy
    · exact dg y hy
    · rw [alt y z hy hz, Valuation.map_neg]; exact hzy
    · rw [alt z x hz hx, Valuation.map_neg]; exact hxz
    · exact hzy
    · exact dg z hz
  have hL9 := w026765 D w δ hap B _ hL227 hL335
  have hO := w409199 D w B _ hL227
  have m1: (-1: Fˣ) ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz}: Set Fˣ)) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hL346: Units.mk0 x hx ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz}: Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have my: Units.mk0 y hy ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz}: Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have hL187: Units.mk0 z hz ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz}: Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have hL59 := Subgroup.mul_mem _ m1 hL346
  have hL58 := Subgroup.mul_mem _ m1 my
  have hL52 := Subgroup.inv_mem _ hL187
  have hL190 := Subgroup.mul_mem _ hL58 hL52
  have hL212 := Subgroup.one_mem (Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz}: Set Fˣ)))
  have hL67: ((-1*Units.mk0 x hx: Fˣ): F) = -x := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have hL71: ((-1*Units.mk0 y hy: Fˣ): F) = -y := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have hL60: (((Units.mk0 z hz)⁻¹: Fˣ): F) = z⁻¹ := by
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  have hL167: ((-1*Units.mk0 y hy*(Units.mk0 z hz)⁻¹: Fˣ): F) = -y / z := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    ring
  have hL256: ((Units.mk0 z hz: Fˣ): F) = z := Units.val_mk0 hz
  have c1: ((1: Fˣ): F) = 1 := Units.val_one
  have hL248: ((-1: Fˣ): F) = -1 := by simp
  have hL35: ∀ (a b: Fˣ) (g k: F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz}: Set Fˣ)) →
      b ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz}: Set Fˣ)) →
      (a: F) = g → (b: F) = k → w (jjImpl D δ g k) ≤ B := by
    rintro a b g k ha hb rfl rfl
    exact hL9 a ha b hb
  have hL136: ∀ (a: Fˣ) (g: F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz}: Set Fˣ)) →
      (a: F) = g → w (subringIdentity D g) ≤ B := by
    rintro a g ha rfl
    exact hO a ha
  have hX: -x ≠ 0 := neg_ne_zero.2 hx
  have hY: -y ≠ 0 := neg_ne_zero.2 hy
  have hzi: z⁻¹ ≠ 0 := inv_ne_zero hz
  have hL181: -y / z ≠ 0 := div_ne_zero hY hz
  have hL141 := hL136 _ _ hL59 hL67
  have hL179 := hL136 _ _ hL58 hL71
  have hL91 := hL136 _ _ hL52 hL60
  have hL242 := hL136 _ _ hL190 hL167
  have sz: ∀ g k: F, w (jjImpl D δ g k) ≤ B → w (subringIdentity D g) ≤ B → w (subringIdentity D k) ≤ B →
      size D w δ g k ≤ B := fun g k h1 h2 h3 => max_le h1 (max_le h2 h3)
  have hL191: ∀ a b: Γ, a ≤ B → b ≤ B → w 2*max a b^2 ≤ w 2*B^2 := fun a b ha hb =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have e1 := ((hL150 (-x) (-y / z) z⁻¹ hX hL181 hzi).1).trans (hL191 _ _
    (sz _ _ (hL35 _ _ _ _ hL59 hL190 hL67 hL167) hL141 hL242) (sz _ _ (hL35 _ _ _ _ hL52 hL190 hL60 hL167) hL91 hL242))
  have e2 := ((hL150 (-y) (-x) z⁻¹ hY hX hzi).1).trans (hL191 _ _
    (sz _ _ (hL35 _ _ _ _ hL58 hL59 hL71 hL67) hL179 hL141) (sz _ _ (hL35 _ _ _ _ hL52 hL59 hL60 hL67) hL91 hL141))
  have w694113 := ((hL150 (-y) z⁻¹ z⁻¹ hY hzi hzi).1).trans (hL191 _ _
    (sz _ _ (hL35 _ _ _ _ hL58 hL52 hL71 hL60) hL179 hL91) (sz _ _ (hL35 _ _ _ _ hL52 hL52 hL60 hL60) hL91 hL91))
  have hL17 := ((hL150 z⁻¹ z⁻¹ z⁻¹ hzi hzi hzi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' hL91 2))
  have hL206 := hB z (-x) B hz hX w774830 hL141 (hL35 _ _ _ _ hL187 hL59 hL256 hL67) (hL35 _ _ _ _ hL52 hL59 hL60 hL67)
    (hL35 _ _ _ _ hL212 hL59 c1 hL67) (hL35 _ _ _ _ m1 hL59 hL248 hL67)
  have hL232 := hB z (-y) B hz hY w774830 hL179 (hL35 _ _ _ _ hL187 hL58 hL256 hL71) (hL35 _ _ _ _ hL52 hL58 hL60 hL71)
    (hL35 _ _ _ _ hL212 hL58 c1 hL71) (hL35 _ _ _ _ m1 hL58 hL248 hL71)
  have hL24 := hL206.2.2.1
  have hL29 := hL206.2.2.2
  have hL38 := hL232.2.2.1
  have hL39 := hL232.2.2.2
  rw [← div_eq_mul_inv, w267848 D w δ q hap (-x) (-y / z) hX hL181,
    w267848 D w δ q hap z⁻¹ (-y / z) hzi hL181] at e1
  rw [← div_eq_mul_inv, w267848 D w δ q hap (-y) (-x) hY hX] at e2
  rw [← div_eq_mul_inv, w267848 D w δ q hap (-y) z⁻¹ hY hzi] at w694113
  rw [w095651 D z hz] at hL17
  rw [w267848 D w δ q hap (-z) (-x) (neg_ne_zero.2 hz) hX,
    w418843 D x] at hL29
  rw [w418843 D y] at hL39
  have pr: ∀ g k: F, w g ≤ B → w k ≤ B → w (g*k) ≤ B^2 := fun g k hg hk => by
    rw [Valuation.map_mul, sq]
    exact mul_le_mul' hg hk
  have hL334: w (2*(-(subringIdentity D x*subringIdentity D x) - subringIdentity D y*subringIdentity D y+subringIdentity D x*subringIdentity D z+subringIdentity D y*subringIdentity D z -
      subringIdentity D z*subringIdentity D z)) ≤ w 2*B^2 := by
    rw [Valuation.map_mul]
    refine mul_le_mul' le_rfl ?_
    refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ (pr _ _ hL27 hL27)) (pr _ _ hL14 w774830)) (pr _ _ hL27 w774830))
      (pr _ _ w774830 w774830)
    rw [Valuation.map_neg]
    exact pr _ _ hL14 hL14
  have s1 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w e1 e2) hL24) hL29
  have s2 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w s1 w694113) hL38) hL39
  have hsum := Valuation.map_add_le w (Valuation.map_add_le w s2 hL17) hL334
  refine le_trans (le_of_eq (congrArg w ?_)) hsum
  rw [w582195 D x z hx hz, w582195 D y z hy hz]
  ring
theorem w704367 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (g k: F) :
    natDegreeIdentity D δ q g k = natDegreeIdentity D δ q k g := by
  unfold Arithmetic.LevelSeven.natDegreeIdentity Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
  ring
theorem w165005 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (a b: F) (ha: a ≠ 0) (hb: b ≠ 0) :
    subringIdentity D (a*b) = subringIdentity D a+subringIdentity D b := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w468760 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w987761 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g k: F)
    (B: Γ) (hg: g ≠ 0) (hk: k ≠ 0) (hL19: w (subringIdentity D k) ≤ B) (hj: w (jjImpl D δ g k) ≤ B) :
    w (jjImpl D δ (-g) k) ≤ B ∧ w (jjImpl D δ g⁻¹ k) ≤ B ∧ w (jjImpl D δ k g) ≤ B := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := w402501 D w δ hap (-1) g k (by norm_num) hg hk
    have e: jjImpl D δ (-g) k = (jjImpl D δ (-1*g) k - jjImpl D δ (-1) k - jjImpl D δ g k) +
        jjImpl D δ (-1) k+jjImpl D δ g k := by
      rw [neg_one_mul]; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h1.trans hL19) (h2.trans hL19)) hj
  · obtain ⟨h1, -, h3, -⟩ := w402501 D w δ hap g⁻¹ g k (inv_ne_zero hg) hg hk
    have e: jjImpl D δ g⁻¹ k = -(jjImpl D δ (g⁻¹*g) k - jjImpl D δ g⁻¹ k - jjImpl D δ g k) +
        jjImpl D δ 1 k - jjImpl D δ g k := by
      rw [inv_mul_cancel₀ hg]; ring
    rw [e]
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ (h3.trans hL19)) hj
    rw [Valuation.map_neg]
    exact h1.trans hL19
  · have e: jjImpl D δ k g = -jjImpl D δ g k := by
      unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
      ring
    rw [e, Valuation.map_neg]
    exact hj
theorem w522220 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g k: F)
    (B: Γ) (hg: g ≠ 0) (hk: k ≠ 0) (hL11: w (subringIdentity D g) ≤ B) (hL19: w (subringIdentity D k) ≤ B)
    (hj: w (jjImpl D δ g k) ≤ B) :
    w (subringIdentity D (-g)) ≤ B ∧ w (subringIdentity D (-k)) ≤ B ∧ w (jjImpl D δ (-g) (-k)) ≤ B ∧
      w (jjImpl D δ (-g)⁻¹ (-k)) ≤ B ∧ w (jjImpl D δ 1 (-k)) ≤ B ∧ w (jjImpl D δ (-1) (-k)) ≤ B := by
  have hL143: -g ≠ 0 := neg_ne_zero.2 hg
  have hL164: -k ≠ 0 := neg_ne_zero.2 hk
  have hL199: w (subringIdentity D (-g)) ≤ B := by rw [w468760]; exact hL11
  have ok: w (subringIdentity D (-k)) ≤ B := by rw [w468760]; exact hL19
  have a1 := (w987761 D w δ hap g k B hg hk hL19 hj).1
  have a2 := (w987761 D w δ hap (-g) k B hL143 hk hL19 a1).2.2
  have a3 := (w987761 D w δ hap k (-g) B hk hL143 hL199 a2).1
  have hL246 := (w987761 D w δ hap (-k) (-g) B hL164 hL143 hL199 a3).2.2
  have hL370 := (w987761 D w δ hap (-g) (-k) B hL143 hL164 ok hL246).2.1
  obtain ⟨-, h2, h3, -⟩ := w402501 D w δ hap 1 1 (-k) one_ne_zero one_ne_zero hL164
  exact ⟨hL199, ok, hL246, hL370, h3.trans ok, h2.trans ok⟩
theorem w555050: v602443 → Val fun D u w δ q => ∀ B: Γ, (∀ i j, w (subringIdentity D (u i / u j)) ≤ B) →
    w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (jjImpl D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w (prodMemF D δ q u+prodMemF D δ q (u ∘ Equiv.swap 0 1)+prodMemF D δ q (u ∘ Equiv.swap 0 2) +
      prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - gam D u^2) ≤ w 2*B^2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr B hom hj1 hj2 hL45
  have hL0 := hu.ne
  have hL163: u 1 / u 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hL134: u 0 / u 3 ≠ 0 := div_ne_zero (hL0 0) (hL0 3)
  have hL137: u 2 / u 3 ≠ 0 := div_ne_zero (hL0 2) (hL0 3)
  have hC := w539551 hL K F D u hu w δ q h2 hap hfr (u 1 / u 3) (u 0 / u 3) (u 2 / u 3) B
    hL163 hL134 hL137 (hom 1 3) (hom 0 3) (hom 2 3) hL45 hj1
    (w987761 D w δ hap _ _ B hL134 hL137 (hom 2 3) hj2).2.2
  have e1: -(u 1 / u 3) / (u 2 / u 3) = -u 1 / u 2 := by field_simp [hL0 3]
  have e2: -(u 0 / u 3) / (u 2 / u 3) = -u 0 / u 2 := by field_simp [hL0 3]
  have w694113: u 1 / u 3 / (u 2 / u 3) = u 1 / u 2 := by field_simp [hL0 3]
  have hL17: u 0 / u 3 / (u 2 / u 3) = u 0 / u 2 := by field_simp [hL0 3]
  rw [e1, e2, w694113, hL17] at hC
  simp only [← neg_div] at hC
  rw [w704367 D δ q (-u 2 / u 3) (-u 0 / u 3)] at hC
  have h0: prodMemF D δ q u = natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  have h1: prodMemF D δ q (u ∘ Equiv.swap 0 1) = natDegreeIdentity D δ q (-u 0 / u 3) (-u 2 / u 3) := rfl
  have h2' : prodMemF D δ q (u ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) := rfl
  have hL4: prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      natDegreeIdentity D δ q (-u 1 / u 2) (-u 0 / u 2) := rfl
  have hg: subringIdentity D (u 0 / u 1) = subringIdentity D (u 0 / u 2) - subringIdentity D (u 1 / u 2) := by
    have e: u 0 / u 2 = u 0 / u 1*(u 1 / u 2) := by field_simp [hL0 1, hL0 2]
    rw [e, w165005 D _ _ (div_ne_zero (hL0 0) (hL0 1))
      (div_ne_zero (hL0 1) (hL0 2))]
    ring
  have key: prodMemF D δ q u+prodMemF D δ q (u ∘ Equiv.swap 0 1)+prodMemF D δ q (u ∘ Equiv.swap 0 2) +
      prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - gam D u^2 =
      (natDegreeIdentity D δ q (-u 1 / u 2) (-u 0 / u 2) - natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) -
        natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) - natDegreeIdentity D δ q (-u 0 / u 3) (-u 2 / u 3) -
        subringIdentity D (u 1 / u 2)^2 - subringIdentity D (u 0 / u 2)^2 - subringIdentity D (u 2 / u 3)^2) +
      2*(natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3)+natDegreeIdentity D δ q (-u 0 / u 3) (-u 2 / u 3) +
        natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3)+subringIdentity D (u 1 / u 2)*subringIdentity D (u 0 / u 2) -
        subringIdentity D (u 0 / u 2)*subringIdentity D (u 2 / u 3)+subringIdentity D (u 1 / u 2)*subringIdentity D (u 2 / u 3)) := by
    rw [h0, h1, h2', hL4]
    unfold Arithmetic.LevelSeven.gam
    rw [hg]
    ring
  rw [key]
  have hF: ∀ g k: F, g ≠ 0 → k ≠ 0 → w (subringIdentity D g) ≤ B → w (subringIdentity D k) ≤ B →
      w (jjImpl D δ g k) ≤ B → w (natDegreeIdentity D δ q (-g) (-k)) ≤ B^2 := by
    intro g k hg hk hL11 hL19 hj
    obtain ⟨a, b, c, d, e, f⟩ := w522220 D w δ hap g k B hg hk hL11 hL19 hj
    exact (w557005 hL K F D u hu w δ q h2 hap hfr (-g) (-k) B (neg_ne_zero.2 hg)
      (neg_ne_zero.2 hk) a b c d e f).2.1
  have hL107 := hF _ _ hL163 hL137 (hom 1 3) (hom 2 3) hj1
  have hL104 := hF _ _ hL134 hL137 (hom 0 3) (hom 2 3) hj2
  have hL280 := hF _ _ hL163 hL134 (hom 1 3) (hom 0 3) hL45
  simp only [← neg_div] at hL107 hL104 hL280
  have hL85: ∀ i j k l: Fin 4, w (subringIdentity D (u i / u j)*subringIdentity D (u k / u l)) ≤ B^2 := by
    intro i j k l
    rw [map_mul, sq]
    exact mul_le_mul' (hom i j) (hom k l)
  have hX: w (natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3)+natDegreeIdentity D δ q (-u 0 / u 3) (-u 2 / u 3) +
      natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3)+subringIdentity D (u 1 / u 2)*subringIdentity D (u 0 / u 2) -
      subringIdentity D (u 0 / u 2)*subringIdentity D (u 2 / u 3)+subringIdentity D (u 1 / u 2)*subringIdentity D (u 2 / u 3)) ≤ B^2 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ (Valuation.map_add_le _ hL107 hL104) hL280) (hL85 1 2 0 2)) (hL85 0 2 2 3)) (hL85 1 2 2 3)
  refine Valuation.map_add_le _ hC ?_
  rw [map_mul]
  exact mul_le_mul' le_rfl hX
theorem w558777 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g h: F): jjImpl D δ g h = -jjImpl D δ h g := by
  unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
  ring
theorem w266752 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold Arithmetic.LevelSeven.natDegreeIdentity
  rw [w558777 D δ g h]
  ring
theorem w069889 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (g h: F) (B: Γ)
    (hg: w (subringIdentity D g) ≤ B) (hh' : w (subringIdentity D h) ≤ B) (hj: w (jjImpl D δ h g) ≤ B) :
    size D w δ g h ≤ B := by
  unfold Arithmetic.LevelSeven.size
  rw [w558777 D δ g h, Valuation.map_neg]
  exact max_le hj (max_le hg hh')
theorem w961115 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hu3: u 3 ≠ 0) (h3: w (u 3) = maxCoordinateValuation w u) (X: F) (B: Γ)
    (hX: w X ≤ w 2*(maxCoordinateValuation w u*B)^2): w (X / u 3^2) ≤ w 2*B^2 := by
  have hL0: maxCoordinateValuation w u^2 ≠ 0 := pow_ne_zero _ (h3 ▸ (Valuation.ne_zero_iff w).2 hu3)
  rw [map_div₀, map_pow, h3, div_eq_mul_inv]
  calc w X*(maxCoordinateValuation w u^2)⁻¹ ≤ (w 2*B^2*maxCoordinateValuation w u^2)*(maxCoordinateValuation w u^2)⁻¹ :=
        mul_le_mul' (by rw [mul_pow, mul_comm (maxCoordinateValuation w u^2), ← mul_assoc] at hX; exact hX) le_rfl
    _ = w 2*B^2 := by rw [mul_assoc _ (maxCoordinateValuation w u^2), mul_inv_cancel₀ hL0, mul_one]
theorem w540634 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (h3: w (u 3) = maxCoordinateValuation w u) (a b: Fin 4) (s t: Γ) (x: F) (B: Γ) (hs: s ≤ B)
    (ht: t ≤ B) (ho: w x ≤ B) :
    w 2*max (max (w (u a)*s) (w (u b)*t)) (w (u 3*x))^2 ≤ w 2*(maxCoordinateValuation w u*B)^2 := by
  refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ 2)
  refine max_le (max_le ?_ ?_) ?_
  · exact mul_le_mul' (w046069 w u a) hs
  · exact mul_le_mul' (w046069 w u b) ht
  · rw [map_mul, h3]; exact mul_le_mul' le_rfl ho
theorem w492867: v870906 → Val fun D u w δ q => w (u 3) = maxCoordinateValuation w u → ∀ B: Γ,
    (∀ i j, w (subringIdentity D (u i / u j)) ≤ B) →
    w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (jjImpl D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w ((u 2 / u 3)^2*prodMemF D δ q u+(u 0 / u 3)^2*prodMemF D δ q (u ∘ Equiv.swap 0 2) -
      u 0 / u 3*(u 2 / u 3)*subringIdentity D (u 1 / u 3)*(subringIdentity D (u 0 / u 2)+subringIdentity D (u 1 / u 3))) ≤
        w 2*B^2 ∧
    w ((u 2 / u 3)^2*prodMemF D δ q (u ∘ Equiv.swap 0 1) +
      (u 1 / u 3)^2*prodMemF D δ q (u ∘ Equiv.swap 0 2) -
      u 1 / u 3*(u 2 / u 3)*subringIdentity D (u 0 / u 3)*(subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3))) ≤
        w 2*B^2 := by
  intro hK K F _ _ _ _ _ D u hu w δ q h2 hap hfr h3 B hom w705016 w564939 w236931
  have hu3: u 3 ≠ 0 := hu.ne 3
  have a0: Equiv.swap (1: Fin 4) 2 0 = 0 := by decide
  have a1: Equiv.swap (1: Fin 4) 2 1 = 2 := by decide
  have a2: Equiv.swap (1: Fin 4) 2 2 = 1 := by decide
  have a3: Equiv.swap (1: Fin 4) 2 3 = 3 := by decide
  have w747348: Equiv.swap (0: Fin 4) 1 1 = 0 := by decide
  have hL1: Equiv.swap (0: Fin 4) 1 2 = 2 := by decide
  have hL75: Equiv.swap (0: Fin 4) 1 3 = 3 := by decide
  obtain ⟨c, c0, c1, c2, hL40⟩ : ∃ c: Equiv.Perm (Fin 4), c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0 ∧ c 3 = 3 :=
    ⟨Equiv.swap 0 2*Equiv.swap 0 1, by decide⟩
  have d1: Equiv.swap (0: Fin 4) 2 1 = 1 := by decide
  have d2: Equiv.swap (0: Fin 4) 2 2 = 0 := by decide
  have d3: Equiv.swap (0: Fin 4) 2 3 = 3 := by decide
  have hjs: ∀ g h: F, w (jjImpl D δ h g) = w (jjImpl D δ g h) := fun g h => by
    rw [w558777 D δ h g, Valuation.map_neg]
  constructor
  · have k := (hK K F D (u ∘ Equiv.swap 1 2) (w274894 D u hu _) w δ q h2 hap hfr
      (by rw [w641135]; simpa [a3] using h3)).2
    simp only [Function.comp_apply, Arithmetic.LevelSeven.prodMemF, Arithmetic.LevelSeven.gam, a0, a1, a2, a3, w747348, hL1,
      hL75] at k
    have e: (u 2 / u 3)^2*prodMemF D δ q u+(u 0 / u 3)^2*prodMemF D δ q (u ∘ Equiv.swap 0 2) -
        u 0 / u 3*(u 2 / u 3)*subringIdentity D (u 1 / u 3)*(subringIdentity D (u 0 / u 2)+subringIdentity D (u 1 / u 3)) =
        (u 2^2*natDegreeIdentity D δ q (-u 2 / u 3) (-u 1 / u 3)+u 0^2*natDegreeIdentity D δ q (-u 0 / u 3)
          (-u 1 / u 3) - u 0*u 2*subringIdentity D (u 1 / u 3)*(subringIdentity D (u 0 / u 2)+subringIdentity D (u 1 / u 3))) /
          u 3^2 := by
      simp only [Arithmetic.LevelSeven.prodMemF, Function.comp_apply, d1, d2, d3]
      rw [w266752 D δ q (-u 2 / u 3), w266752 D δ q (-u 0 / u 3)]
      ring
    rw [e]
    refine w961115 w u hu3 h3 _ B (le_trans k ?_)
    refine w540634 w u h3 2 0 _ _ _ B ?_ ?_ (hom 1 3)
    · exact w069889 D w δ _ _ B (hom 2 3) (hom 1 3) w705016
    · exact w069889 D w δ _ _ B (hom 0 3) (hom 1 3) w236931
  · have k := (hK K F D (u ∘ c) (w274894 D u hu _) w δ q h2 hap
      hfr (by rw [w641135]; simpa [hL40] using h3)).2
    simp only [Function.comp_apply, Arithmetic.LevelSeven.prodMemF, Arithmetic.LevelSeven.gam, c0, c1, c2, hL40, w747348, hL1,
      hL75] at k
    have e: (u 2 / u 3)^2*prodMemF D δ q (u ∘ Equiv.swap 0 1) +
        (u 1 / u 3)^2*prodMemF D δ q (u ∘ Equiv.swap 0 2) -
        u 1 / u 3*(u 2 / u 3)*subringIdentity D (u 0 / u 3)*(subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3)) =
        (u 2^2*natDegreeIdentity D δ q (-u 2 / u 3) (-u 0 / u 3)+u 1^2*natDegreeIdentity D δ q (-u 1 / u 3)
          (-u 0 / u 3) - u 1*u 2*subringIdentity D (u 0 / u 3)*(subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3))) /
          u 3^2 := by
      simp only [Arithmetic.LevelSeven.prodMemF, Function.comp_apply, w747348, hL1, hL75, d1, d2, d3]
      rw [w266752 D δ q (-u 0 / u 3) (-u 2 / u 3)]
      ring
    rw [e]
    refine w961115 w u hu3 h3 _ B (le_trans k ?_)
    refine w540634 w u h3 2 1 _ _ _ B ?_ ?_ (hom 0 3)
    · exact w069889 D w δ _ _ B (hom 2 3) (hom 0 3) w564939
    · exact w069889 D w δ _ _ B (hom 1 3) (hom 0 3) (by rw [hjs]; exact w236931)
theorem w503867 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {a c: F} (ha: a ≠ 0) (hc: c ≠ 0): subringIdentity D (a / c) = subringIdentity D a - subringIdentity D c := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w557119 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hsum: ∑ i, u i = 0) (hL0: ∀ i, u i ≠ 0) :
    u 0*subringIdentity D (u 0)+u 1*subringIdentity D (u 1)+u 2*subringIdentity D (u 2)+u 3*subringIdentity D (u 3) = 0 := by
  have h: ∀ i, u i*subringIdentity D (u i) = D (u i) := fun i => by
    unfold subringIdentity
    exact mul_div_cancel₀ _ (hL0 i)
  rw [h, h, h, h, ← map_add, ← map_add, ← map_add]
  rw [Fin.sum_univ_four] at hsum
  rw [hsum, map_zero]
theorem w486435 {F: Type} [Field F] (hL16 w747348 hL1 finsuppStrictBound hL8 w187560 w850106 H0 H1 H2 w478572: F)
    (hs: hL16+w747348+hL1+1 = 0) (ht: hL16*finsuppStrictBound+w747348*hL8+hL1*w187560+w850106 = 0) :
    H2 - hL1^2*w478572+hL1*(finsuppStrictBound - hL8)*((finsuppStrictBound - hL8)+(w187560 - w850106)) =
      -hL1^2*(H0+H1+H2+w478572 - ((finsuppStrictBound - hL8)+(w187560 - w850106))^2) +
        (hL1^2*H0+hL16^2*H2 - hL16*hL1*(hL8 - w850106)*((finsuppStrictBound - w187560)+(hL8 - w850106))) +
        (hL1^2*H1+w747348^2*H2 - w747348*hL1*(finsuppStrictBound - w850106)*((hL8 - w187560)+(finsuppStrictBound - w850106))) +
        2*(hL16*w747348 - hL1)*H2 +
        2*(hL1*((hL8 - w187560)*(hL16*(hL8 - w850106)+w747348*(finsuppStrictBound - w850106)) -
          ((finsuppStrictBound - hL8)+(w187560 - w850106))*(hL16*(finsuppStrictBound - hL8)+hL1*((finsuppStrictBound - hL8)+(w187560 - w850106))))) := by
  linear_combination
    (-H2*hL16 - H2*w747348+H2*hL1+H2+hL16^2*hL1*finsuppStrictBound^2+2*hL16*w747348*hL1*finsuppStrictBound*hL8+2*hL16*hL1^2*finsuppStrictBound*w187560
      + 2*hL16*hL1*finsuppStrictBound^2 - 2*hL16*hL1*finsuppStrictBound*hL8+hL16*hL1*finsuppStrictBound*w187560+w747348^2*hL1*hL8^2+2*w747348*hL1^2*hL8*w187560
      + 2*w747348*hL1*finsuppStrictBound*hL8 - 2*w747348*hL1*hL8^2+w747348*hL1*hL8*w187560+hL1^3*w187560^2+2*hL1^2*finsuppStrictBound*w187560 - 2*hL1^2*hL8*w187560
      + hL1^2*w187560^2+hL1*finsuppStrictBound^2 - 2*hL1*finsuppStrictBound*hL8+hL1*finsuppStrictBound*w187560+hL1*hL8^2 - hL1*hL8*w187560)*hs +
    (-hL1*(hL16^2*finsuppStrictBound+hL16*w747348*finsuppStrictBound+hL16*w747348*hL8+hL16*hL1*finsuppStrictBound+hL16*hL1*w187560+3*hL16*finsuppStrictBound - 2*hL16*hL8+hL16*w187560
      - hL16*w850106+w747348^2*hL8+w747348*hL1*hL8+w747348*hL1*w187560+2*w747348*finsuppStrictBound - w747348*hL8+w747348*w187560 - w747348*w850106+hL1^2*w187560
      + 2*hL1*finsuppStrictBound - 2*hL1*hL8+2*hL1*w187560 - hL1*w850106+finsuppStrictBound - hL8))*ht
theorem w822102 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (H0 H1 H2 w478572: F) (B: Γ) (hsum: ∑ i, u i = 0)
    (hL0: ∀ i, u i ≠ 0) (h3: w (u 3) = maxCoordinateValuation w u) (hom: ∀ i j, w (subringIdentity D (u i / u j)) ≤ B)
    (hL193: w H2 ≤ B^2) (hC: w (H0+H1+H2+w478572 - gam D u^2) ≤ w 2*B^2)
    (hL51: w ((u 2 / u 3)^2*H0+(u 0 / u 3)^2*H2 -
      u 0 / u 3*(u 2 / u 3)*subringIdentity D (u 1 / u 3)*(subringIdentity D (u 0 / u 2)+subringIdentity D (u 1 / u 3))) ≤
        w 2*B^2)
    (h12: w ((u 2 / u 3)^2*H1+(u 1 / u 3)^2*H2 -
      u 1 / u 3*(u 2 / u 3)*subringIdentity D (u 0 / u 3)*(subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3))) ≤
        w 2*B^2) :
    w (H2 - (u 2 / u 3)^2*w478572+u 2 / u 3*subringIdentity D (u 0 / u 1)*gam D u) ≤ w 2*B^2 := by
  have hω: ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i) - subringIdentity D (u j) := fun i j =>
    w503867 D (hL0 i) (hL0 j)
  have hL384 := hL0 3
  have hs: u 0 / u 3+u 1 / u 3+u 2 / u 3+1 = 0 := by
    have h := hsum
    rw [Fin.sum_univ_four] at h
    field_simp
    linear_combination h
  have ht: u 0 / u 3*subringIdentity D (u 0)+u 1 / u 3*subringIdentity D (u 1)+u 2 / u 3*subringIdentity D (u 2) +
      subringIdentity D (u 3) = 0 := by
    have h := w557119 D u hsum hL0
    field_simp
    linear_combination h
  have e := w486435 (u 0 / u 3) (u 1 / u 3) (u 2 / u 3) (subringIdentity D (u 0)) (subringIdentity D (u 1))
    (subringIdentity D (u 2)) (subringIdentity D (u 3)) H0 H1 H2 w478572 hs ht
  rw [← hω 0 1, ← hω 2 3, ← hω 1 3, ← hω 0 2, ← hω 0 3, ← hω 1 2] at e
  unfold gam at hC ⊢
  rw [e]
  have hpos: 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hL384)
  have hb: ∀ i, w (u i / u 3) ≤ 1 := fun i => by
    rw [map_div₀]
    exact (div_le_one₀ hpos).2 (h3 ▸ w046069 w u i)
  have hm: ∀ x y: F, w x ≤ 1 → w y ≤ B → w (x*y) ≤ B := fun x y hx hy => by
    rw [map_mul]
    simpa using mul_le_mul' hx hy
  have hga: w (subringIdentity D (u 0 / u 1)+subringIdentity D (u 2 / u 3)) ≤ B := w.map_add_le (hom 0 1) (hom 2 3)
  have hL266: ∀ x y: F, w x ≤ B → w y ≤ B → w (x*y) ≤ B^2 := fun x y hx hy => by
    rw [map_mul, pow_two]
    exact mul_le_mul' hx hy
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ hL51) h12) ?_) ?_
  · rw [map_mul, Valuation.map_neg, map_pow]
    calc _ ≤ 1*(w 2*B^2) := mul_le_mul' (pow_le_one' (hb 2) 2) hC
      _ = _ := one_mul _
  · have hb01: w (u 0 / u 3*(u 1 / u 3) - u 2 / u 3) ≤ 1 :=
      w.map_sub_le (by rw [map_mul]; exact mul_le_one' (hb 0) (hb 1)) (hb 2)
    rw [map_mul, map_mul]
    calc _ ≤ w 2*1*B^2 := mul_le_mul' (mul_le_mul' le_rfl hb01) hL193
      _ = _ := by rw [mul_one]
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul]
    calc _ ≤ 1*B^2 := by
          refine mul_le_mul' (hb 2) (w.map_sub_le (hL266 _ _ (hom 1 2) ?_) (hL266 _ _ hga ?_))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 1 3)) (hm _ _ (hb 1) (hom 0 3))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 0 1)) (hm _ _ (hb 2) hga)
      _ = _ := one_mul _
theorem w451972 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {a b: F} (ha: a ≠ 0) (hb: b ≠ 0) :
    subringIdentity D (a / b) = subringIdentity D a - subringIdentity D b := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w063988 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hsum: ∑ i, u i = 0) (hL0: ∀ i, u i ≠ 0) :
    u 0*(subringIdentity D (u 0) - subringIdentity D (u 1))+u 2*(subringIdentity D (u 2) - subringIdentity D (u 1)) +
      u 3*(subringIdentity D (u 3) - subringIdentity D (u 1)) = 0 := by
  have hD: ∑ i, D (u i) = 0 := by rw [← map_sum, hsum, map_zero]
  have hw: ∀ i, D (u i) = u i*subringIdentity D (u i) := fun i => by
    unfold Arithmetic.LevelSeven.subringIdentity
    field_simp [hL0 i]
  rw [Fin.sum_univ_four] at hsum hD
  rw [hw, hw, hw, hw] at hD
  linear_combination hD - subringIdentity D (u 1)*hsum
theorem w152777 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (u: Fin 4 → F) (hsum: ∑ i, u i = 0) (hL0: ∀ i, u i ≠ 0) :
    w430484 D δ q u - w430484 D δ q (u ∘ Equiv.swap 2 3) =
      u 0 / u 2^2*(prodMemF D δ q (u ∘ Equiv.swap 0 2) -
        (u 2 / u 3)^2*prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) +
        u 2 / u 3*subringIdentity D (u 0 / u 1)*gam D u) - 2*subringIdentity D (u 0 / u 1)*subringIdentity D (u 1 / u 2) / u 3 := by
  have e0: (u ∘ Equiv.swap 2 3) 0 = u 0 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e1: (u ∘ Equiv.swap 2 3) 1 = u 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2: (u ∘ Equiv.swap 2 3) 2 = u 3 := by simp
  have w694113: (u ∘ Equiv.swap 2 3) 3 = u 2 := by simp
  have hE := w063988 D u hsum hL0
  unfold w430484 Arithmetic.LevelSeven.gam
  rw [e0, e1, e2, w694113, w451972 D (hL0 1) (hL0 3),
    w451972 D (hL0 1) (hL0 2), w451972 D (hL0 0) (hL0 1),
    w451972 D (hL0 2) (hL0 3), w451972 D (hL0 3) (hL0 2)]
  have h2 := hL0 2
  have h3 := hL0 3
  generalize prodMemF D δ q (u ∘ Equiv.swap 0 2) = X at *
  generalize prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) = Y at *
  generalize subringIdentity D (u 0) = a at *
  generalize subringIdentity D (u 1) = b at *
  generalize subringIdentity D (u 2) = c at *
  generalize subringIdentity D (u 3) = d at *
  rw [← sub_eq_zero]
  have hz: -(a - b+(c - d))*(u 0*(a - b)+u 2*(c - b)+u 3*(d - b)) /
      (u 2*u 3) = 0 := by rw [hE]; simp
  rw [← hz]
  field_simp
  ring
theorem w675709 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w516798 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x: F) (hx: x ≠ 0): x*subringIdentity D x = D x := by
  unfold Arithmetic.LevelSeven.subringIdentity
  field_simp
theorem w059742 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (v: Fin 4 → F) (hsum: ∑ i, v i = 0) (hL0: ∀ i, v i ≠ 0) :
    w430484 D δ q v - w430484 D δ q (v ∘ Equiv.swap 1 2) =
      v 0 / (v 1^2*v 2^2)*(v 1^2*prodMemF D δ q (v ∘ Equiv.swap 0 2) -
        v 2^2*prodMemF D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
        v 1*v 2*subringIdentity D (v 0 / v 3)*gam D v) - 2*subringIdentity D (v 0 / v 3)*subringIdentity D (v 2 / v 3) / v 1 := by
  have w573381: v 0+v 1+v 2+v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hS: v 0*subringIdentity D (v 0)+v 1*subringIdentity D (v 1)+v 2*subringIdentity D (v 2)+v 3*subringIdentity D (v 3) = 0 := by
    rw [w516798 D _ (hL0 0), w516798 D _ (hL0 1),
      w516798 D _ (hL0 2), w516798 D _ (hL0 3), ← map_add, ← map_add,
      ← map_add, w573381, map_zero]
  have e1: prodMemF D δ q (v ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-v 1 / v 3) (-v 0 / v 3) := by
    unfold Arithmetic.LevelSeven.prodMemF
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2: prodMemF D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) =
      natDegreeIdentity D δ q (-v 2 / v 3) (-v 0 / v 3) := by
    unfold Arithmetic.LevelSeven.prodMemF
    simp [Equiv.swap_apply_of_ne_of_ne]
  have w694113: gam D (v ∘ Equiv.swap 1 2) = subringIdentity D (v 0 / v 2)+subringIdentity D (v 1 / v 3) := by
    unfold Arithmetic.LevelSeven.gam
    simp [Equiv.swap_apply_of_ne_of_ne]
  have hL17: (v ∘ Equiv.swap 1 2) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hL24: (v ∘ Equiv.swap 1 2) 1 = v 2 := by simp
  have hL29: (v ∘ Equiv.swap 1 2) 2 = v 1 := by simp
  have hL38: (v ∘ Equiv.swap 1 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  unfold w430484
  rw [e1, e2, w694113, hL17, hL24, hL29, hL38]
  unfold Arithmetic.LevelSeven.gam
  have hL99 := hL0 0
  have hn1 := hL0 1
  have hn2 := hL0 2
  have hn3 := hL0 3
  rw [w675709 D _ _ hn1 hn3, w675709 D _ _ hL99 hn1,
    w675709 D _ _ hn2 hn3, w675709 D _ _ hL99 hn2,
    w675709 D _ _ hL99 hn3]
  generalize natDegreeIdentity D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize natDegreeIdentity D δ q (-v 2 / v 3) (-v 0 / v 3) = f2
  generalize subringIdentity D (v 0) = a at hS ⊢
  generalize subringIdentity D (v 1) = b at hS ⊢
  generalize subringIdentity D (v 2) = c at hS ⊢
  generalize subringIdentity D (v 3) = d at hS ⊢
  have hT: v 0*a+v 1*b+v 2*c+v 3*d - d*(v 0+v 1+v 2+v 3) = 0 := by
    rw [hS, w573381]
    ring
  linear_combination (norm := skip) ((a - d) - (b - d)+(c - d)) / (v 1*v 2)*hT
  field_simp
  ring
theorem w499340 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (a: F): subringIdentity D (-a) = subringIdentity D a := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w208029 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (a b: F) (ha: a ≠ 0) (hb: b ≠ 0)
    (B: Γ) (hL238: w (subringIdentity D a) ≤ B) (hL57: w (subringIdentity D b) ≤ B) (hba: w (jjImpl D δ b a) ≤ B) :
    w (jjImpl D δ a b) ≤ B ∧ w (jjImpl D δ (-a) (-b)) ≤ B := by
  have hab := (w673205.w402501 D w δ hap a 1 b ha one_ne_zero hb).2.2.2
  have hnb := (w673205.w402501 D w δ hap a 1 (-b) ha one_ne_zero (neg_ne_zero.2 hb)).2.2.2
  obtain ⟨h1, h2, -, -⟩ :=
    w673205.w402501 D w δ hap (-1) a (-b) (by norm_num) ha (neg_ne_zero.2 hb)
  obtain ⟨h3, h4, -, -⟩ :=
    w673205.w402501 D w δ hap (-1) b a (by norm_num) hb ha
  rw [w499340, neg_one_mul] at h1
  rw [w499340] at h2
  rw [neg_one_mul] at h3
  refine ⟨by rw [hab, Valuation.map_neg]; exact hba, ?_⟩
  have hX: w (jjImpl D δ (-b) a) ≤ B := by
    have e: jjImpl D δ (-b) a =
        (jjImpl D δ (-b) a - jjImpl D δ (-1) a - jjImpl D δ b a)+jjImpl D δ (-1) a+jjImpl D δ b a := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h3.trans hL238) (h4.trans hL238)) hba
  rw [hnb] at h1
  have e' : jjImpl D δ (-a) (-b) =
      (jjImpl D δ (-a) (-b) - jjImpl D δ (-1) (-b) - -jjImpl D δ (-b) a)+jjImpl D δ (-1) (-b) -
        jjImpl D δ (-b) a := by ring
  rw [e']
  exact Valuation.map_sub_le _ (Valuation.map_add_le _ (h1.trans hL57) (h2.trans hL57)) hX
theorem w695242 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hfr: BoundMaxOfFnData w δ q) (g h: F)
    (hg: g ≠ 0) (hh' : h ≠ 0) (B: Γ) (hj: w (jjImpl D δ g h) ≤ B) (hL11: w (subringIdentity D g) ≤ B)
    (hL28: w (subringIdentity D h) ≤ B): w (natDegreeIdentity D δ q g h) ≤ B^2 := by
  have hq: ∀ x: F, x ≠ 0 → w (q x / x^2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hfr.bound x) zero_le
  unfold natDegreeIdentity
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    calc w (q g / g^2)*w (subringIdentity D h)^2 ≤ 1*B^2 :=
          mul_le_mul' (hq g hg) (pow_le_pow_left' hL28 2)
      _ = B^2 := one_mul _
  · rw [map_mul, map_pow]
    calc w (q h / h^2)*w (subringIdentity D g)^2 ≤ 1*B^2 :=
          mul_le_mul' (hq h hh') (pow_le_pow_left' hL11 2)
      _ = B^2 := one_mul _
  · rw [map_mul, pow_two]; exact mul_le_mul' hL11 hL28
theorem w916672 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (a b: F) (ha: a ≠ 0) (hb: b ≠ 0) :
    subringIdentity D (a / b) = subringIdentity D a - subringIdentity D b := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c*b := ⟨a / b, (div_mul_cancel₀ a hb).symm⟩
  have hc: c ≠ 0 := left_ne_zero_of_mul ha
  rw [mul_div_cancel_right₀ c hb]
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w450441: v870906 → Val fun D v w δ q => w (v 3) = maxCoordinateValuation w v → ∀ B: Γ,
    (∀ i j, w (subringIdentity D (v i / v j)) ≤ B) →
    w (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) ≤ B → w (jjImpl D δ (v 0 / v 3) (v 2 / v 3)) ≤ B →
    w (jjImpl D δ (v 1 / v 3) (v 0 / v 3)) ≤ B →
    w (v 1^2*prodMemF D δ q (v ∘ Equiv.swap 0 2) -
      v 2^2*prodMemF D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
      v 1*v 2*subringIdentity D (v 0 / v 3)*gam D v) ≤ w 2*(maxCoordinateValuation w v*B)^2 := by
  intro hK K F _ _ _ _ _ D v w573381 w δ q h2 hap hfr h3 B hom hj1 hj2 hL45
  have hL0: ∀ i, v i ≠ 0 := w573381.ne
  set v' := (v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2 with hv'
  have e0: v' 0 = v 1 := congrArg v (by decide)
  have e1: v' 1 = v 2 := congrArg v (by decide)
  have e2: v' 2 = v 0 := congrArg v (by decide)
  have w694113: v' 3 = v 3 := congrArg v (by decide)
  have hs' : SubMatrixRelEqCases D v' := w274894 D _ (w274894 D v w573381 _) _
  have hn' : maxCoordinateValuation w v' = maxCoordinateValuation w v := by rw [hv', w641135, w641135]
  have hL4: w (v' 3) = maxCoordinateValuation w v' := by rw [w694113, hn', h3]
  obtain ⟨-, hk⟩ := hK K F D v' hs' w δ q h2 hap hfr hL4
  have hH: prodMemF D δ q (v' ∘ Equiv.swap 0 1) = prodMemF D δ q (v ∘ Equiv.swap 0 2) := by
    unfold prodMemF
    simp [v', Equiv.swap_apply_def]
  have hg' : gam D v' = subringIdentity D (v 1 / v 2)+subringIdentity D (v 0 / v 3) := by
    unfold gam
    rw [e0, e1, e2, w694113]
  have hg: gam D v = subringIdentity D (v 1 / v 2)+subringIdentity D (v 0 / v 3)+2*subringIdentity D (v 2 / v 1) := by
    unfold gam
    simp only [w916672 D _ _ (hL0 _) (hL0 _)]
    ring
  rw [e0, e1, e2, w694113, hH, hg'] at hk
  obtain ⟨hL374, w774822⟩ := w208029 D w δ hap (v 2 / v 3) (v 0 / v 3)
    (div_ne_zero (hL0 2) (hL0 3)) (div_ne_zero (hL0 0) (hL0 3)) B (hom 2 3) (hom 0 3) hj2
  have hL412: w (prodMemF D δ q v') ≤ B^2 := by
    unfold prodMemF
    rw [e1, e2, w694113, neg_div, neg_div]
    refine w695242 D w δ q hfr _ _ (neg_ne_zero.2 (div_ne_zero (hL0 2) (hL0 3)))
      (neg_ne_zero.2 (div_ne_zero (hL0 0) (hL0 3))) B w774822 ?_ ?_
    · rw [w499340]; exact hom 2 3
    · rw [w499340]; exact hom 0 3
  have hL92: ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i => w046069 w v i
  have hL361: size D w δ (v 2 / v 3) (v 0 / v 3) ≤ B :=
    max_le hL374 (max_le (hom 2 3) (hom 0 3))
  have hL410: size D w δ (v 1 / v 3) (v 0 / v 3) ≤ B :=
    max_le hL45 (max_le (hom 1 3) (hom 0 3))
  have hM: max (max (w (v 2)*size D w δ (v 2 / v 3) (v 0 / v 3))
      (w (v 1)*size D w δ (v 1 / v 3) (v 0 / v 3))) (w (v 3*subringIdentity D (v 0 / v 3))) ≤
      maxCoordinateValuation w v*B := by
    refine max_le (max_le (mul_le_mul' (hL92 2) hL361) (mul_le_mul' (hL92 1) hL410)) ?_
    rw [map_mul]
    exact mul_le_mul' (hL92 3) (hom 0 3)
  have hK' : w (v 2^2*prodMemF D δ q v' + v 1^2*prodMemF D δ q (v ∘ Equiv.swap 0 2) -
      v 1*v 2*subringIdentity D (v 0 / v 3)*(subringIdentity D (v 1 / v 2)+subringIdentity D (v 0 / v 3))) ≤
      w 2*(maxCoordinateValuation w v*B)^2 :=
    hk.trans (mul_le_mul_right (pow_le_pow_left' hM 2) _)
  have hX: w (2*v 2^2*prodMemF D δ q v') ≤ w 2*(maxCoordinateValuation w v*B)^2 := by
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
    exact mul_le_mul_right (mul_le_mul' (pow_le_pow_left' (hL92 2) 2) hL412) _
  have hY: w (2*v 1*v 2*subringIdentity D (v 0 / v 3)*subringIdentity D (v 2 / v 1)) ≤
      w 2*(maxCoordinateValuation w v*B)^2 := by
    have e: 2*v 1*v 2*subringIdentity D (v 0 / v 3)*subringIdentity D (v 2 / v 1) =
        2*((v 1*subringIdentity D (v 0 / v 3))*(v 2*subringIdentity D (v 2 / v 1))) := by ring
    rw [e, map_mul, map_mul, pow_two]
    refine mul_le_mul_right (mul_le_mul' ?_ ?_) _
    · rw [map_mul]; exact mul_le_mul' (hL92 1) (hom 0 3)
    · rw [map_mul]; exact mul_le_mul' (hL92 2) (hom 2 1)
  have hT: v 1^2*prodMemF D δ q (v ∘ Equiv.swap 0 2) - v 2^2*prodMemF D δ q v' -
      v 1*v 2*subringIdentity D (v 0 / v 3)*gam D v =
      (v 2^2*prodMemF D δ q v' + v 1^2*prodMemF D δ q (v ∘ Equiv.swap 0 2) -
        v 1*v 2*subringIdentity D (v 0 / v 3)*(subringIdentity D (v 1 / v 2)+subringIdentity D (v 0 / v 3))) -
      2*v 2^2*prodMemF D δ q v' - 2*v 1*v 2*subringIdentity D (v 0 / v 3)*subringIdentity D (v 2 / v 1) := by
    rw [hg]; ring
  rw [hT]
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hK' hX) hY
theorem w241924 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g k: F): jjImpl D δ k g = -jjImpl D δ g k := by
  unfold jjImpl symbol
  rw [mul_comm k g]
  ring
theorem w031065 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g: F): jjImpl D δ g g = 0 := by
  unfold jjImpl symbol
  simp
theorem w221950 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (g k: F) (B: Γ)
    (h: w (jjImpl D δ g k) ≤ B): w (jjImpl D δ k g) ≤ B := by
  rw [w241924, Valuation.map_neg]
  exact h
theorem w256552 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g g' k: F)
    (hg: g ≠ 0) (hg' : g' ≠ 0) (hk: k ≠ 0) (B: Γ) (h1: w (jjImpl D δ g k) ≤ B)
    (h2: w (jjImpl D δ g' k) ≤ B) (hk' : w (subringIdentity D k) ≤ B): w (jjImpl D δ (g*g') k) ≤ B := by
  have hA := (w402501 D w δ hap g g' k hg hg' hk).1
  have e: jjImpl D δ (g*g') k =
      (jjImpl D δ (g*g') k - jjImpl D δ g k - jjImpl D δ g' k)+jjImpl D δ g k+jjImpl D δ g' k := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (hA.trans hk') h1)) h2)
theorem w187072 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g k: F)
    (hg: g ≠ 0) (hk: k ≠ 0) (B: Γ) (h1: w (jjImpl D δ g k) ≤ B) (hk' : w (subringIdentity D k) ≤ B) :
    w (jjImpl D δ g⁻¹ k) ≤ B := by
  obtain ⟨hA, -, hL367, -⟩ := w402501 D w δ hap g g⁻¹ k hg (inv_ne_zero hg) hk
  rw [mul_inv_cancel₀ hg] at hA
  have e: jjImpl D δ g⁻¹ k =
      jjImpl D δ 1 k - jjImpl D δ g k - (jjImpl D δ 1 k - jjImpl D δ g k - jjImpl D δ g⁻¹ k) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
    (max_le (hL367.trans hk') h1)) (hA.trans hk'))
theorem w423866 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g k: F)
    (hg: g ≠ 0) (hk: k ≠ 0) (B: Γ) (h1: w (jjImpl D δ g k) ≤ B) (hk' : w (subringIdentity D k) ≤ B) :
    w (jjImpl D δ (-g) k) ≤ B := by
  have h := (w402501 D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk).2.1
  rw [neg_eq_neg_one_mul g]
  exact w256552 D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk B (h.trans hk')
    h1 hk'
theorem w741830 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [Derivation.map_neg, neg_div_neg_eq]
theorem w406708 {F: Type} [Field F] (w: Valuation F Γ) (δ q: F → F)
    (hq: BoundMaxOfFnData w δ q) (g: F) (hg: g ≠ 0): w (q g / g^2) ≤ 1 := by
  have h0: w g^2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hg)
  rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 h0)]
  exact hq.bound g
theorem w592011 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hq: BoundMaxOfFnData w δ q) (g h: F)
    (hg: g ≠ 0) (hh: h ≠ 0) (B: Γ) (hj: w (jjImpl D δ g h) ≤ B) (hL11: w (subringIdentity D g) ≤ B)
    (hL28: w (subringIdentity D h) ≤ B): w (natDegreeIdentity D δ q g h) ≤ B^2 := by
  unfold natDegreeIdentity
  have t1: w (jjImpl D δ g h^2) ≤ B^2 := by rw [map_pow]; exact pow_le_pow_left' hj 2
  have t2: w (q g / g^2*subringIdentity D h^2) ≤ B^2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (w406708 w δ q hq g hg) (pow_le_pow_left' hL28 2)).trans_eq
      (one_mul _)
  have w823203: w (q h / h^2*subringIdentity D g^2) ≤ B^2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (w406708 w δ q hq h hh) (pow_le_pow_left' hL11 2)).trans_eq
      (one_mul _)
  have w748634: w (subringIdentity D g*subringIdentity D h) ≤ B^2 := by
    rw [map_mul, sq]; exact mul_le_mul' hL11 hL28
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (le_trans (Valuation.map_add _ _ _) (max_le t1 t2)) w823203)) w748634)
theorem w046504 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0)
    (B: Γ) (hom: ∀ i j, w (subringIdentity D (u i / u j)) ≤ B) (hj1: w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ≤ B)
    (hj2: w (jjImpl D δ (u 0 / u 3) (u 2 / u 3)) ≤ B) (hL45: w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ B)
    (a b c: Fin 4): w (jjImpl D δ (u a / u c) (u b / u c)) ≤ B ∧
      ∀ q: F → F, BoundMaxOfFnData w δ q → w (natDegreeIdentity D δ q (-u a / u c) (-u b / u c)) ≤ B^2 := by
  have h3: u 3 ≠ 0 := hL0 3
  have hL115: ∀ i, u i / u 3 ≠ 0 := fun i => div_ne_zero (hL0 i) h3
  have hX: ∀ i j, w (jjImpl D δ (u i / u 3) (u j / u 3)) ≤ B := by
    have hL144: u 3 / u 3 = 1 := div_self h3
    have hL102: ∀ j, w (jjImpl D δ 1 (u j / u 3)) ≤ B := fun j =>
      ((w402501 D w δ hap 1 1 (u j / u 3) one_ne_zero one_ne_zero
        (hL115 j)).2.2.1).trans (hom j 3)
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (rw [w031065, Valuation.map_zero]; exact zero_le)
      | exact hj1 | exact hj2 | exact hL45
      | exact w221950 D w δ _ _ B hj1
      | exact w221950 D w δ _ _ B hj2
      | exact w221950 D w δ _ _ B hL45
      | (simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at *
         first
         | (rw [hL144]; exact hL102 _)
         | (rw [hL144]; exact w221950 D w δ _ _ B (hL102 _)))
  have hr: ∀ a c, u a / u c = u a / u 3*(u c / u 3)⁻¹ := fun a c => by
    have := hL0 a; have := hL0 c; field_simp
  have hL: ∀ k: F, k ≠ 0 → w (subringIdentity D k) ≤ B → (∀ i, w (jjImpl D δ (u i / u 3) k) ≤ B) →
      ∀ a c, w (jjImpl D δ (u a / u c) k) ≤ B := by
    intro k hk hL19 hik a c
    rw [hr a c]
    exact w256552 D w δ hap _ _ k (hL115 a) (inv_ne_zero (hL115 c)) hk B (hik a)
      (w187072 D w δ hap _ k (hL115 c) hk B (hik c) hL19) hL19
  have hL9: ∀ a b c, w (jjImpl D δ (u a / u c) (u b / u c)) ≤ B := by
    intro a b c
    refine hL _ (div_ne_zero (hL0 b) (hL0 c)) (hom b c) (fun i => ?_) a c
    exact w221950 D w δ _ _ B
      (hL _ (hL115 i) (hom i 3) (fun j => hX j i) b c)
  refine ⟨hL9 a b c, fun q hq => ?_⟩
  have hx: u a / u c ≠ 0 := div_ne_zero (hL0 a) (hL0 c)
  have hy: u b / u c ≠ 0 := div_ne_zero (hL0 b) (hL0 c)
  rw [neg_div, neg_div]
  refine w592011 D w δ q hq _ _ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy) B ?_
    (by rw [w741830]; exact hom a c) (by rw [w741830]; exact hom b c)
  have hxy: w (jjImpl D δ (-(u a / u c)) (u b / u c)) ≤ B :=
    w423866 D w δ hap _ _ hx hy B (hL9 a b c) (hom b c)
  have hyx: w (jjImpl D δ (-(u b / u c)) (-(u a / u c))) ≤ B :=
    w423866 D w δ hap _ _ hy (neg_ne_zero.2 hx) B (w221950 D w δ _ _ B hxy)
      (by rw [w741830]; exact hom a c)
  exact w221950 D w δ _ _ B hyx
theorem w566842 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (h2: w (u 2) = maxCoordinateValuation w u) (h3: w (u 3) = maxCoordinateValuation w u) (i j: Fin 4) (hij: i ≠ j) :
    w (u 0)*w (u 1) ≤ w (u i)*w (u j) := by
  have ha := w046069 w u 0
  have hb := w046069 w u 1
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h2, h3]
       first
        | exact le_rfl
        | exact (mul_comm _ _).le
        | exact mul_le_mul_right hb _
        | exact (mul_le_mul_right hb _).trans (mul_comm _ _).le
        | exact mul_le_mul_left ha _
        | exact (mul_le_mul_left ha _).trans (mul_comm _ _).le
        | exact mul_le_mul' ha hb)
theorem w304443 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (h2: w (u 2) = maxCoordinateValuation w u)
    (h3: w (u 3) = maxCoordinateValuation w u) :
    w562578 D w δ u^7*(w (u 0)*w (u 1)) ≤
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))*maxCoordinateValuation w u^2 := by
  set M := max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := maxCoordinateValuation w u with hN
  have hL10: N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (hL0 2)
  have hL83: 0 < N := zero_lt_iff.mpr hL10
  have hL54: w (∏ i, u i) = w (u 0)*w (u 1)*N^2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have hom: ∀ c: Fin 4 × Fin 4,
      w (subringIdentity D (u c.1 / u c.2))^7*(w (u 0)*w (u 1)) ≤ M*N^2 := by
    intro ⟨i, j⟩
    by_cases hij: i = j
    · subst hij
      have: subringIdentity D (u i / u i) = 0 := by
        rw [div_self (hL0 i)]; unfold Arithmetic.LevelSeven.subringIdentity; simp
      rw [this, map_zero, zero_pow (by norm_num), zero_mul]
      exact zero_le
    · have hpp: pp D w u i j ≤ M :=
        le_trans (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
          (Finset.mem_univ (i, j))) (le_max_left _ _)
      unfold Arithmetic.LevelSeven.pp at hpp
      rw [div_le_iff₀ (pow_pos hL83 2), map_mul, map_mul, map_pow] at hpp
      calc w (subringIdentity D (u i / u j))^7*(w (u 0)*w (u 1))
          ≤ w (subringIdentity D (u i / u j))^7*(w (u i)*w (u j)) :=
            mul_le_mul_right (w566842 w u h2 h3 i j hij) _
        _ = w (u i)*w (u j)*w (subringIdentity D (u i / u j))^7 := mul_comm _ _
        _ ≤ M*N^2 := hpp
  have hjk: ∀ k: Fin 4, w (jjImpl D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3))^7*(w (u 0)*w (u 1)) ≤ M*N^2 := by
    intro k
    have hj: matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ M :=
      le_trans (Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
        (le_max_right _ _)
    unfold Arithmetic.LevelSeven.matrixIdentityEqToP at hj
    have hpc: ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i := Equiv.prod_comp (Equiv.swap 0 k) u
    rw [w641135, ← hN, hpc, div_le_iff₀ (pow_pos hL83 4), map_mul, map_pow, hL54] at hj
    rw [← mul_le_mul_iff_left₀ (pow_pos hL83 2)]
    convert hj using 1
    · ac_rfl
    · rw [mul_assoc, ← pow_add]
  have hL183 := hjk 0
  have hL184 := hjk 1
  have hL156 := hjk 2
  simp only [Equiv.swap_self, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.swap_apply_def]
    at hL183 hL184 hL156
  simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true] at hL183 hL184 hL156
  unfold w562578
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
  rw [hc]
  have key: ∀ x y: Γ, x^7*(w (u 0)*w (u 1)) ≤ M*N^2 →
      y^7*(w (u 0)*w (u 1)) ≤ M*N^2 → max x y^7*(w (u 0)*w (u 1)) ≤ M*N^2 := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  exact key _ _ (hom c) (key _ _ hL183 (key _ _ hL184 hL156))
theorem w256632 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (h2: w (u 2) = maxCoordinateValuation w u)
    (h3: w (u 3) = maxCoordinateValuation w u) (X: F)
    (hX: w X ≤ w 2*(w (u 0)*w562578 D w δ u^2 / maxCoordinateValuation w u^2)) :
    isUnitIffEval w u X ≤ w 2^49 *
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14 := by
  set M := max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) with hM
  have hB := w304443 D w δ u hL0 h2 h3
  rw [← hM] at hB
  set N := maxCoordinateValuation w u with hN
  set hL217 := w562578 D w δ u with w500740
  have hL10: N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (hL0 2)
  have hL83: 0 < N := zero_lt_iff.mpr hL10
  have ha0: w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hL0 0)
  have hap: 0 < w (u 0) := zero_lt_iff.mpr ha0
  have hL54: w (∏ i, u i) = w (u 0)*w (u 1)*N^2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have key: w (∏ i, u i)^2*w X^7 / w (u 0) ≤ w 2^7*M^2 := by
    rw [div_le_iff₀ hap, hL54]
    calc (w (u 0)*w (u 1)*N^2)^2*w X^7
        ≤ (w (u 0)*w (u 1)*N^2)^2*(w 2*(w (u 0)*hL217^2 / N^2))^7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2^7*w (u 0)*(hL217^7*(w (u 0)*w (u 1)))^2*(w (u 0)^6 / N^10) := by
          field_simp
      _ ≤ w 2^7*w (u 0)*(M*N^2)^2*(w (u 0)^6 / N^10) :=
          mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' hB 2) _) _
      _ = w 2^7*M^2*w (u 0)*(w (u 0)^6 / N^6) := by field_simp
      _ ≤ w 2^7*M^2*w (u 0)*1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos hL83 6)).mpr (pow_le_pow_left' (w046069 w u 0) 6)) _
      _ = w 2^7*M^2*w (u 0) := mul_one _
  unfold isUnitIffEval
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2^7*M^2)^7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]
theorem w329212 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (i j: Fin 4) :
    w (u i)*w (u j)*w (subringIdentity D (u i / u j))^7 ≤
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))*maxCoordinateValuation w u^2 := by
  have hN: 0 < maxCoordinateValuation w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hL0 0))) (w046069 w u 0)
  have hpp: pp D w u i j ≤
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) :=
    le_trans (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  unfold Arithmetic.LevelSeven.pp at hpp
  rwa [div_le_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow] at hpp
theorem w052677 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (h2: w (u 2) = maxCoordinateValuation w u)
    (h3: w (u 3) = maxCoordinateValuation w u) (a b: Fin 4) (ha: a = 1 ∨ w (u a) = maxCoordinateValuation w u)
    (hb: w (u b) = maxCoordinateValuation w u) (X: F)
    (hX: w X ≤ w 2*(w (subringIdentity D (u 0 / u a))*w (subringIdentity D (u a / u b)) / maxCoordinateValuation w u)) :
    isUnitIffEval w u X ≤ w 2^49 *
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14 := by
  have hL341: w (u 1) ≤ w (u a) := by
    rcases ha with rfl | ha
    · exact le_rfl
    · rw [ha]; exact w046069 w u 1
  have h1 := w329212 D w δ u hL0 0 a
  have h2' := w329212 D w δ u hL0 a b
  rw [hb] at h2'
  set M := max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := maxCoordinateValuation w u with hN
  have hL10: N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (hL0 2)
  have hL83: 0 < N := zero_lt_iff.mpr hL10
  have hL290: w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hL0 0)
  have hL323: 0 < w (u 0) := zero_lt_iff.mpr hL290
  have hL189: w (u a) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hL0 a)
  have hL383: 0 < w (u a) := zero_lt_iff.mpr hL189
  have hL54: w (∏ i, u i) = w (u 0)*w (u 1)*N^2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  set hL223 := w (subringIdentity D (u 0 / u a)) with w594065
  set w130405 := w (subringIdentity D (u a / u b)) with w087399
  set Z := w (u 0) with hL5
  set Y := w (u 1) with hY
  set A := w (u a) with hA
  have key: w (∏ i, u i)^2*w X^7 / Z ≤ w 2^7*M^2 := by
    rw [div_le_iff₀ hL323, hL54]
    calc (Z*Y*N^2)^2*w X^7
        ≤ (Z*Y*N^2)^2*(w 2*(hL223*w130405 / N))^7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2^7*Z*((Z*A*hL223^7)*(A*N*w130405^7))*(Y^2 / (A^2*N^4)) := by
          field_simp
      _ ≤ w 2^7*Z*((M*N^2)*(M*N^2))*(Y^2 / (A^2*N^4)) :=
          mul_le_mul_left (mul_le_mul_right (mul_le_mul' h1 h2') _) _
      _ = w 2^7*M^2*Z*(Y^2 / A^2) := by field_simp
      _ ≤ w 2^7*M^2*Z*1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos hL383 2)).mpr (pow_le_pow_left' hL341 2)) _
      _ = w 2^7*M^2*Z := mul_one _
  unfold isUnitIffEval
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2^7*M^2)^7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]
end w673205
theorem w417115 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (X Y: F)
    (h: w X ≤ w Y): isUnitIffEval w u X ≤ isUnitIffEval w u Y := by
  unfold isUnitIffEval
  apply pow_le_pow_left'
  simp only [map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
theorem w289410 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (X Y: F) :
    isUnitIffEval w u (X - Y) ≤ max (isUnitIffEval w u X) (isUnitIffEval w u Y) := by
  rcases le_total (w X) (w Y) with h | h
  · refine le_max_of_le_right (w417115 w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le h le_rfl
  · refine le_max_of_le_left (w417115 w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le le_rfl h
theorem w393108 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (i j: Fin 4) :
    w (subringIdentity D (u i / u j)) ≤ w562578 D w δ u :=
  le_max_of_le_left (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
    (Finset.mem_univ (i, j)))
theorem w000790 (hA: w851393) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q)
    (hu2: w (u 2) = maxCoordinateValuation w u) (hu3: w (u 3) = maxCoordinateValuation w u) (τ: Equiv.Perm (Fin 4)) (hτ: τ 0 = 0)
    (hL43: τ 1 = 1 ∨ w (u (τ 1)) = maxCoordinateValuation w u) (hL103: w (u (τ 2)) = maxCoordinateValuation w u)
    (hL96: w (u (τ 3)) = maxCoordinateValuation w u) :
    isUnitIffEval w u (w430484 D δ q (u ∘ τ) - w430484 D δ q ((u ∘ τ) ∘ Equiv.swap 2 3)) ≤
      w 2^49*max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14 := by
  have w573381: SubMatrixRelEqCases D (u ∘ τ) := w274894 D u hu τ
  have hL152: maxCoordinateValuation w (u ∘ τ) = maxCoordinateValuation w u := w641135 w u τ
  have hom: ∀ i j, w (subringIdentity D ((u ∘ τ) i / (u ∘ τ) j)) ≤ w562578 D w δ u :=
    fun i j => w393108 D w δ u (τ i) (τ j)
  have hL9 := w673205.w046504 D w δ hap u hu.ne (w562578 D w δ u)
    (w393108 D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hj1: w (jjImpl D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ w562578 D w δ u :=
    (hL9 (τ 1) (τ 2) (τ 3)).1
  have hj2: w (jjImpl D δ ((u ∘ τ) 0 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ w562578 D w δ u :=
    (hL9 (τ 0) (τ 2) (τ 3)).1
  have hL45: w (jjImpl D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 0 / (u ∘ τ) 3)) ≤ w562578 D w δ u :=
    (hL9 (τ 1) (τ 0) (τ 3)).1
  have hL65: w ((u ∘ τ) 3) = maxCoordinateValuation w (u ∘ τ) := by rw [hL152]; exact hL96
  have hC := w673205.w555050 hA.2.1 K F D (u ∘ τ) w573381 w δ q h2 hap hfr _ hom hj1 hj2 hL45
  obtain ⟨hL288, w676849⟩ := w673205.w492867 hA.2.2.1 K F D (u ∘ τ) w573381 w δ q h2 hap hfr hL65
    _ hom hj1 hj2 hL45
  have hL193: w (prodMemF D δ q ((u ∘ τ) ∘ Equiv.swap 0 2)) ≤ w562578 D w δ u^2 :=
    (hL9 (τ 1) (τ 0) (τ 3)).2 q hfr
  have hKx := w673205.w822102 D w (u ∘ τ) _ _ _ _ _ w573381.eq w573381.ne hL65 hom hL193 hC hL288 w676849
  rw [w673205.w152777 D δ q (u ∘ τ) w573381.eq w573381.ne]
  have hL99: maxCoordinateValuation w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (w289410 w u _ _).trans (max_le ?_ ?_)
  · apply w673205.w256632 D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / u (τ 2)^2*_) ≤ _
    rw [hτ, map_mul, map_div₀, map_pow, hL103]
    calc w (u 0) / maxCoordinateValuation w u^2*w _ ≤ w (u 0) / maxCoordinateValuation w u^2*(w 2*w562578 D w δ u^2) :=
          mul_le_mul_right hKx _
      _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
  · apply w673205.w052677 D w δ u hu.ne hu2 hu3 (τ 1) (τ 2) hL43 hL103
    show w (2*subringIdentity D (u (τ 0) / u (τ 1))*subringIdentity D (u (τ 1) / u (τ 2)) / u (τ 3)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, hL96, mul_assoc, mul_div_assoc]
theorem w312016 (hA: w851393) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q)
    (hu2: w (u 2) = maxCoordinateValuation w u) (hu3: w (u 3) = maxCoordinateValuation w u) (τ: Equiv.Perm (Fin 4)) (hτ: τ 0 = 0)
    (hL43: w (u (τ 1)) = maxCoordinateValuation w u) (hL103: w (u (τ 2)) = maxCoordinateValuation w u) (hL96: w (u (τ 3)) = maxCoordinateValuation w u) :
    isUnitIffEval w u (w430484 D δ q (u ∘ τ) - w430484 D δ q ((u ∘ τ) ∘ Equiv.swap 1 2)) ≤
      w 2^49*max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14 := by
  have w573381: SubMatrixRelEqCases D (u ∘ τ) := w274894 D u hu τ
  have hL152: maxCoordinateValuation w (u ∘ τ) = maxCoordinateValuation w u := w641135 w u τ
  have hom: ∀ i j, w (subringIdentity D ((u ∘ τ) i / (u ∘ τ) j)) ≤ w562578 D w δ u :=
    fun i j => w393108 D w δ u (τ i) (τ j)
  have hL9 := w673205.w046504 D w δ hap u hu.ne (w562578 D w δ u)
    (w393108 D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hL65: w ((u ∘ τ) 3) = maxCoordinateValuation w (u ∘ τ) := by rw [hL152]; exact hL96
  have hR := w673205.w450441 hA.2.2.1 K F D (u ∘ τ) w573381 w δ q h2 hap hfr hL65 _ hom
    (hL9 (τ 1) (τ 2) (τ 3)).1 (hL9 (τ 0) (τ 2) (τ 3)).1 (hL9 (τ 1) (τ 0) (τ 3)).1
  rw [hL152] at hR
  rw [w673205.w059742 D δ q (u ∘ τ) w573381.eq w573381.ne]
  have hL99: maxCoordinateValuation w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (w289410 w u _ _).trans (max_le ?_ ?_)
  · apply w673205.w256632 D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / (u (τ 1)^2*u (τ 2)^2)*_) ≤ _
    rw [hτ, map_mul, map_div₀, map_mul, map_pow, map_pow, hL43, hL103]
    calc w (u 0) / (maxCoordinateValuation w u^2*maxCoordinateValuation w u^2)*w _ ≤
          w (u 0) / (maxCoordinateValuation w u^2*maxCoordinateValuation w u^2)*(w 2*(maxCoordinateValuation w u*w562578 D w δ u)^2) :=
          mul_le_mul_right hR _
      _ = _ := by
        rw [mul_pow]
        field_simp
  · apply w673205.w052677 D w δ u hu.ne hu2 hu3 (τ 3) (τ 2) (Or.inr hL96) hL103
    show w (2*subringIdentity D (u (τ 0) / u (τ 3))*subringIdentity D (u (τ 2) / u (τ 3)) / u (τ 1)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, hL43, ← inv_div (u (τ 2)) (u (τ 3)), w864735,
      Valuation.map_neg, mul_assoc, mul_div_assoc]
theorem w065980 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (X Y: F) :
    isUnitIffEval w u (X+Y) ≤ max (isUnitIffEval w u X) (isUnitIffEval w u Y) := by
  have h := w289410 w u X (-Y)
  rw [sub_neg_eq_add] at h
  exact h.trans (max_le_max le_rfl (w417115 w u _ _ (by rw [Valuation.map_neg])))
theorem w235583: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 0 →
    σ = 1 ∨ σ = 1*Equiv.swap 2 3 ∨ σ = 1*Equiv.swap 1 2 ∨
      σ = 1*Equiv.swap 2 3*Equiv.swap 1 2 ∨ σ = 1*Equiv.swap 1 2*Equiv.swap 2 3 ∨
      σ = 1*Equiv.swap 1 2*Equiv.swap 2 3*Equiv.swap 1 2 := by
  decide
theorem w044434: ∀ j: Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by
  decide
theorem w471558 (hA: w851393) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q)
    (hu1: w (u 1) = maxCoordinateValuation w u) (hu2: w (u 2) = maxCoordinateValuation w u) (hu3: w (u 3) = maxCoordinateValuation w u)
    (σ: Equiv.Perm (Fin 4)) (hσ: σ 0 = 0) :
    isUnitIffEval w u (w430484 D δ q u - w430484 D δ q (u ∘ σ)) ≤ w 2^49*max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14 := by
  have hL89: ∀ τ: Equiv.Perm (Fin 4), τ 0 = 0 → ∀ i: Fin 4, i ≠ 0 → w (u (τ i)) = maxCoordinateValuation w u := by
    intro τ hτ i hi
    have h0: τ i ≠ 0 := fun h => hi (τ.injective (h.trans hτ.symm))
    rcases w044434 _ h0 with h | h | h <;> rw [h]
    · exact hu1
    · exact hu2
    · exact hu3
  have ext: ∀ τ s: Equiv.Perm (Fin 4), τ 0 = 0 → (s = Equiv.swap 2 3 ∨ s = Equiv.swap 1 2) →
      isUnitIffEval w u (w430484 D δ q u - w430484 D δ q (u ∘ τ)) ≤ w 2^49*max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14 →
      isUnitIffEval w u (w430484 D δ q u - w430484 D δ q (u ∘ ⇑(τ*s))) ≤ w 2^49*max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14 := by
    intro τ s hτ hs hP
    have e: w430484 D δ q u - w430484 D δ q (u ∘ ⇑(τ*s)) =
        (w430484 D δ q u - w430484 D δ q (u ∘ τ)) +
          (w430484 D δ q (u ∘ τ) - w430484 D δ q ((u ∘ τ) ∘ s)) := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
      ring
    rw [e]
    refine (w065980 w u _ _).trans (max_le hP ?_)
    rcases hs with rfl | rfl
    · exact w000790 hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (Or.inr (hL89 τ hτ 1 (by decide))) (hL89 τ hτ 2 (by decide)) (hL89 τ hτ 3 (by decide))
    · exact w312016 hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (hL89 τ hτ 1 (by decide)) (hL89 τ hτ 2 (by decide)) (hL89 τ hτ 3 (by decide))
  have colIdentityMemValuationSubring: isUnitIffEval w u (w430484 D δ q u - w430484 D δ q (u ∘ ⇑(1: Equiv.Perm (Fin 4)))) ≤
      w 2^49*max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14 := by
    have e1: (u ∘ ⇑(1: Equiv.Perm (Fin 4))) = u := rfl
    rw [e1, sub_self, integralIdentityEq]
    exact zero_le
  have A1 := ext 1 (Equiv.swap 2 3) rfl (Or.inl rfl) colIdentityMemValuationSubring
  have A2 := ext 1 (Equiv.swap 1 2) rfl (Or.inr rfl) colIdentityMemValuationSubring
  have hL195 := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) A1
  have hL205 := ext _ (Equiv.swap 2 3) (by decide) (Or.inl rfl) A2
  have hL405 := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) hL205
  rcases w235583 σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact colIdentityMemValuationSubring
  · exact A1
  · exact A2
  · exact hL195
  · exact hL205
  · exact hL405
theorem w673205: w851393 → v652425 → Val fun D u w δ q => ¬ NonnegativeMaxNonnegativeCondition D w u → w (u 0) < maxCoordinateValuation w u →
    ∀ (σ: Equiv.Perm (Fin 4)) E E', σ 0 = 0 → GamEquivCondition D w δ q u E → GamEquivCondition D w δ q (u ∘ σ) E' →
      isUnitIffEval w u (E - E') ≤ w 2^49*max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14 := by
  refine w060555 ?_ ?_
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ h2u w619063
    exact w000790 hA D u hu w δ q h2 hap hfr h2u w619063 1 rfl (Or.inl rfl) h2u w619063
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ w794512 h2u w619063 σ hσ
    exact w471558 hA D u hu w δ q h2 hap hfr w794512 h2u w619063 σ hσ
theorem w360174 {F: Type} [Field F] (w: Valuation F Γ) (B: Γ) :
    ∀ (l: List F), (∀ y ∈ l, w y ≤ B) → w l.sum ≤ B
  | [], _ => by rw [List.sum_nil, Valuation.map_zero]; exact zero_le
  | y :: l, h => by
    rw [List.sum_cons]
    exact (Valuation.map_add w _ _).trans (max_le (h y (by simp))
      (w360174 w B l fun z hz => h z (by simp [hz])))
theorem w839035 {F: Type} [Field F] (w: Valuation F Γ) (B: Γ) {x: F}
    (l: List F) (hx: x = l.sum) (h: ∀ y ∈ l, w y ≤ B): w x ≤ B := by
  rw [hx]
  exact w360174 w B l h
theorem w933126 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2: F) ≠ 0 := by
  have h: (algebraMap K F) 2 = 2 := map_ofNat _ 2
  rw [← h]
  exact (map_ne_zero _).mpr two_ne_zero
theorem w875502 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have h := hap.mul 0 0
  simpa using h
theorem w901909 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one, Nat.cast_ofNat] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h
theorem w909194 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, Valuation.map_one, Valuation.map_neg, max_self, mul_one,
    Nat.cast_ofNat, w875502 w δ hap] at h
  have e: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub w _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (w901909 w δ hap))
theorem w486436 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g h: F} (hg: g ≠ 0) (hL36: h ≠ 0) :
    subringIdentity D (g*h) = subringIdentity D g+subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w878060 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w364107 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {a b: F} (ha: a ≠ 0) (hb: b ≠ 0) :
    subringIdentity D (b / a) = -subringIdentity D (a / b) := by
  have h := w486436 D (div_ne_zero hb ha) (div_ne_zero ha hb)
  rw [show b / a*(a / b) = 1 by field_simp] at h
  have h1: subringIdentity D (1: F) = 0 := by simp [subringIdentity]
  rw [h1] at h
  linear_combination -h
theorem w943115 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g h: F): jjImpl D δ g h = -jjImpl D δ h g := by
  unfold jjImpl symbol
  ring
theorem w159665 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g: F): jjImpl D δ g g = 0 := by
  unfold jjImpl symbol
  ring
theorem w088844 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) {g g' h: F} (hg: g ≠ 0) (hg' : g' ≠ 0)
    (hL36: h ≠ 0) (h2: (2: F) ≠ 0) :
    jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h =
      (δ (g*g') - g*δ g' - g' * δ g) / (2*(g*g'))*subringIdentity D h := by
  unfold jjImpl symbol subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w719656 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) {g g' h: F} (hg: g ≠ 0) (hg' : g' ≠ 0) (hL36: h ≠ 0) :
    w (jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h) := by
  rw [w088844 D δ hg hg' hL36 h2, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  have hm := hap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have hw: w 2*w (g*g') ≠ 0 := by
    rw [← Valuation.map_mul]
    exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h2 (mul_ne_zero hg hg'))
  have hle: w (δ (g*g') - g*δ g' - g' * δ g) / (w 2*w (g*g')) ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul, Valuation.map_mul]
    exact hm
  calc _ ≤ 1*w (subringIdentity D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _
theorem w294600 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (h2: (2: F) ≠ 0) {c h: F}
    (hc: w c = 1) (hL158: D c = 0) (hδ: w (δ c) ≤ w 2) :
    w (jjImpl D δ c h) ≤ w (subringIdentity D h) := by
  have hc0: c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hc
    exact zero_ne_one hc
  by_cases hL36: h = 0
  · subst hL36
    simp [jjImpl, symbol]
  have e: jjImpl D δ c h = δ c / (2*c)*subringIdentity D h := by
    unfold jjImpl symbol subringIdentity
    rw [hL158, mul_zero, sub_zero]
    field_simp
  rw [e, Valuation.map_mul, Valuation.map_div, Valuation.map_mul, hc, mul_one]
  have hw: w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hle: w (δ c) / w 2 ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul]
    exact hδ
  calc _ ≤ 1*w (subringIdentity D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _
theorem w956929 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity
  rw [w943115 D δ g h]
  ring
theorem w875437 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hfr: BoundMaxOfFnData w δ q) (g h: F) :
    w (natDegreeIdentity D δ q g h) ≤ size D w δ g h^2 := by
  have hq: ∀ x: F, w (q x / x^2) ≤ 1 := by
    intro x
    by_cases hx: x = 0
    · subst hx; simp
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr
      ((Valuation.ne_zero_iff w).mpr (pow_ne_zero 2 hx))), one_mul]
    simpa using hfr.bound x
  have hj: w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hL11: w (subringIdentity D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
  have hL28: w (subringIdentity D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
  unfold natDegreeIdentity
  refine w839035 w _ [jjImpl D δ g h^2, q g / g^2*subringIdentity D h^2,
    q h / h^2*subringIdentity D g^2, subringIdentity D g*subringIdentity D h] (by simp only [List.sum_cons, List.sum_nil]; ring) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rw [Valuation.map_pow]; exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1*size D w δ g h^2 := mul_le_mul' (hq g) (pow_le_pow_left' hL28 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1*size D w δ g h^2 := mul_le_mul' (hq h) (pow_le_pow_left' hL11 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, sq]; exact mul_le_mul' hL11 hL28
theorem w091403 (hA: w851393) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) {a b c: F}
    (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) :
    w (natDegreeIdentity D δ q (-a / b) (-c / b) - natDegreeIdentity D δ q (-a / c) (-b / c)) ≤
      w 2*size D w δ (-a / c) (-b / c)^2 := by
  have hL := hA.2.1 K F D u hu w δ q h2 hap hfr
  have ht: (2: F) ≠ 0 := w933126 (K := K)
  set x := -a / c with hxd
  set y := -b / c with w590547
  set m := -c / b with w424745
  set Z := size D w δ x y with hL5
  have hx0: x ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hc
  have hy0: y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hc
  have hm0: m ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hb
  have hL356: -a / b = x * -m := by rw [hxd, w424745]; field_simp
  have hL203: y*m = 1 := by rw [w590547, w424745]; field_simp
  have hn1: (-1: F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hL76: subringIdentity D (1: F) = 0 := by simp [subringIdentity]
  have hL390: subringIdentity D (-1: F) = 0 := by rw [w878060, hL76]
  have hL337: subringIdentity D m = -subringIdentity D y := by
    have h := w486436 D hy0 hm0
    rw [hL203, hL76] at h
    linear_combination -h
  have hL14: w (subringIdentity D x) ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have hL27: w (subringIdentity D y) ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have hom: w (subringIdentity D m) ≤ Z := by rw [hL337, Valuation.map_neg]; exact hL27
  have hL389: w (subringIdentity D (-m)) ≤ Z := by rw [w878060]; exact hom
  have hL172: w (0: F) ≤ Z := by rw [Valuation.map_zero]; exact zero_le
  have hL133: w (jjImpl D δ x y) ≤ Z := le_max_left _ _
  have hL258: w (jjImpl D δ y x) ≤ Z := by
    rw [w943115, Valuation.map_neg]; exact hL133
  have hL82: D (1: F) = 0 := Derivation.map_one_eq_zero D
  have hL180: D (-1: F) = 0 := by rw [map_neg, hL82, neg_zero]
  have hj1: ∀ h: F, w (jjImpl D δ 1 h) ≤ w (subringIdentity D h) := fun h =>
    w294600 D w δ ht (Valuation.map_one w) hL82 (w901909 w δ hap)
  have hL106: ∀ h: F, w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h) := fun h =>
    w294600 D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) hL180
      (w909194 w δ hap)
  have hL420: w (jjImpl D δ (-m) m) ≤ Z := by
    have h := w719656 D w δ hap ht hn1 hm0 hm0
    rw [neg_one_mul, w159665, sub_zero] at h
    have e: jjImpl D δ (-m) m = (jjImpl D δ (-m) m - jjImpl D δ (-1) m)+jjImpl D δ (-1) m := by ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le (h.trans hom) ((hL106 m).trans hom))
  have hL279: w (jjImpl D δ x m) ≤ Z := by
    have h := w719656 D w δ hap ht hy0 hm0 hx0
    rw [hL203] at h
    rw [w943115, Valuation.map_neg]
    have e: jjImpl D δ m x = jjImpl D δ 1 x - jjImpl D δ y x - (jjImpl D δ 1 x - jjImpl D δ y x - jjImpl D δ m x) := by
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ((hj1 x).trans hL14) hL258)) (h.trans hL14))
  have hs: ∀ {g h: F}, w (jjImpl D δ g h) ≤ Z → w (subringIdentity D g) ≤ Z → w (subringIdentity D h) ≤ Z →
      size D w δ g h ≤ Z := fun h1 h2 h3 => max_le h1 (max_le h2 h3)
  have hsq: ∀ s t: Γ, s ≤ Z → t ≤ Z → w 2*max s t^2 ≤ w 2*Z^2 := fun s t hs ht =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le hs ht) 2)
  have hL201: ∀ s: Γ, s ≤ Z → w 2*s^2 ≤ w 2*Z^2 := fun s hs =>
    mul_le_mul' le_rfl (pow_le_pow_left' hs 2)
  have hL421: size D w δ x m ≤ Z := hs hL279 hL14 hom
  have hL325: size D w δ (-m) m ≤ Z := hs hL420 hL389 hom
  have hL326: size D w δ (-1) m ≤ Z := hs ((hL106 m).trans hom) (by rw [hL390]; exact hL172) hom
  have hL327: size D w δ m m ≤ Z := hs (by rw [w159665]; exact hL172) hom hom
  have hL394: size D w δ y x ≤ Z := hs hL258 hL27 hL14
  have hL348: size D w δ m x ≤ Z := hs (by rw [w943115, Valuation.map_neg]; exact hL279)
    hom hL14
  have hL255: size D w δ 1 x ≤ Z := hs ((hj1 x).trans hL14) (by rw [hL76]; exact hL172) hL14
  have p1 := (hL x m (-m) hx0 hm0 (neg_ne_zero.mpr hm0)).1
  have p2 := (hL (-1) m m hn1 hm0 hm0).1
  have hL293 := (hL x m x hx0 hm0 hx0).2.1
  have hL308 := (hL x m x hx0 hm0 hx0).2.2.1
  have hL257 := (hL y x m hy0 hx0 hm0).1
  have hL276 := (hL 1 x 1 one_ne_zero hx0 one_ne_zero).1
  rw [neg_one_mul] at p2
  rw [hL203] at hL257
  rw [one_mul] at hL276
  have hxm := w956929 D δ q x m
  have hyx := w956929 D δ q y x
  have w503105: w (2: F) ≤ w 2 := le_rfl
  rw [hL356]
  refine w839035 w _
    [natDegreeIdentity D δ q (x * -m) m - natDegreeIdentity D δ q x m - natDegreeIdentity D δ q (-m) m,
     natDegreeIdentity D δ q (-m) m - natDegreeIdentity D δ q (-1) m - natDegreeIdentity D δ q m m,
     natDegreeIdentity D δ q (-1) m - subringIdentity D m^2, natDegreeIdentity D δ q m m - subringIdentity D m^2, 2*subringIdentity D m^2,
     -(natDegreeIdentity D δ q 1 x - natDegreeIdentity D δ q y x - natDegreeIdentity D δ q m x),
     -(natDegreeIdentity D δ q 1 x - natDegreeIdentity D δ q 1 x - natDegreeIdentity D δ q 1 x), -(2*natDegreeIdentity D δ q x y)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination hxm - hyx) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p1.trans (hsq _ _ hL421 hL325)
  · exact p2.trans (hsq _ _ hL326 hL327)
  · exact hL293.trans (hL201 _ hom)
  · exact hL308.trans (hL201 _ hom)
  · rw [Valuation.map_mul, Valuation.map_pow]; exact hL201 _ hom
  · rw [Valuation.map_neg]; exact hL257.trans (hsq _ _ hL394 hL348)
  · rw [Valuation.map_neg]; exact hL276.trans (hsq _ _ hL255 hL255)
  · rw [Valuation.map_neg, Valuation.map_mul]
    exact mul_le_mul' le_rfl (w875437 D w δ q hfr x y)
end w902381
end Arithmetic.LevelSeven
end
end

/- P.M16038 · DirectionalValuations.MaxUniv -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w902381
theorem w664386 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (ht: (2: F) ≠ 0) {g h: F} (hg: g ≠ 0) (hL36: h ≠ 0) :
    w (jjImpl D δ ((-1)*g) ((-1)*h)) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) := by
  have hn1: (-1: F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hL318: (-1)*h ≠ 0 := mul_ne_zero hn1 hL36
  have hL82: D (1: F) = 0 := Derivation.map_one_eq_zero D
  have hL180: D (-1: F) = 0 := by rw [map_neg, hL82, neg_zero]
  have hL106: ∀ k: F, w (jjImpl D δ (-1) k) ≤ w (subringIdentity D k) := fun k =>
    w294600 D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) hL180
      (w909194 w δ hap)
  have hL283: subringIdentity D ((-1)*h) = subringIdentity D h := by rw [neg_one_mul, w878060]
  have e1 := w719656 D w δ hap ht hn1 hg hL318
  have e2 := w719656 D w δ hap ht hn1 hL36 hg
  rw [hL283] at e1
  set M := max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h)))
  have hL11: w (subringIdentity D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hL28: w (subringIdentity D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hj: w (jjImpl D δ g h) ≤ M := le_max_left _ _
  have a1 := w943115 D δ g ((-1)*h)
  have a2 := w943115 D δ h g
  refine w839035 w M
    [jjImpl D δ ((-1)*g) ((-1)*h) - jjImpl D δ (-1) ((-1)*h) - jjImpl D δ g ((-1)*h),
     jjImpl D δ (-1) ((-1)*h),
     -(jjImpl D δ ((-1)*h) g - jjImpl D δ (-1) g - jjImpl D δ h g), -jjImpl D δ (-1) g, jjImpl D δ g h]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl
  · exact e1.trans hL28
  · exact (hL106 _).trans (by rw [hL283]; exact hL28)
  · rw [Valuation.map_neg]; exact e2.trans hL11
  · rw [Valuation.map_neg]; exact (hL106 g).trans hL11
  · exact hj
theorem w226571 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (ht: (2: F) ≠ 0) {g h k: F} (hg: g ≠ 0) (hL36: h ≠ 0) (hk: k ≠ 0) (hgk: g*k = 1) :
    w (jjImpl D δ g h) ≤ max (w (jjImpl D δ k (h*k))) (max (w (subringIdentity D g)) (w (subringIdentity D h))) := by
  have hL82: D (1: F) = 0 := Derivation.map_one_eq_zero D
  have hL76: subringIdentity D (1: F) = 0 := by simp [subringIdentity]
  have hL363: subringIdentity D k = -subringIdentity D g := by
    have h := w486436 D hg hk
    rw [hgk, hL76] at h
    linear_combination -h
  have e1 := w719656 D w δ hap ht hL36 hk hk
  have e2 := w719656 D w δ hap ht hg hk hL36
  rw [w159665, sub_zero] at e1
  rw [hgk] at e2
  have hj1: w (jjImpl D δ 1 h) ≤ w (subringIdentity D h) :=
    w294600 D w δ ht (Valuation.map_one w) hL82 (w901909 w δ hap)
  set M := max (w (jjImpl D δ k (h*k))) (max (w (subringIdentity D g)) (w (subringIdentity D h)))
  have hL11: w (subringIdentity D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hL28: w (subringIdentity D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hL19: w (subringIdentity D k) ≤ M := by rw [hL363, Valuation.map_neg]; exact hL11
  have a1 := w943115 D δ k (h*k)
  have a2 := w943115 D δ k h
  refine w839035 w M
    [jjImpl D δ 1 h, -(jjImpl D δ 1 h - jjImpl D δ g h - jjImpl D δ k h),
     -(jjImpl D δ (h*k) k - jjImpl D δ h k), -jjImpl D δ k (h*k)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  · exact hj1.trans hL28
  · rw [Valuation.map_neg]; exact e2.trans hL28
  · rw [Valuation.map_neg]; exact e1.trans hL19
  · rw [Valuation.map_neg]; exact le_max_left _ _
theorem w207424 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (g h: F) :
    size D w δ g h = size D w δ h g := by
  unfold size
  rw [w943115 D δ g h, Valuation.map_neg, max_comm (w (subringIdentity D g))]
theorem w064741 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hL0: ∀ k, u k ≠ 0)
    (i j: Fin 4): pp D w u i j = pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  rw [w364107 D (hL0 i) (hL0 j), Odd.neg_pow (by decide: Odd 7), mul_neg,
    Valuation.map_neg,
    mul_comm (u j) (u i)]
theorem w974067 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (hL0: ∀ k, v k ≠ 0)
    (hsum: v 0+v 1+v 2+v 3 = 0) (h: CondSuccCondition D w (v ∘ Equiv.swap 2 3)): CondSuccCondition D w v := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0: (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1: (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have w694113: (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  rw [e0, e1] at h2 h3
  rw [w694113] at h3
  refine ⟨?_, h2, ?_⟩
  · have hn: pairedWronskianRatio D w (v ∘ Equiv.swap 2 3) = pairedWronskianRatio D w v := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [w210832, w210832]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        w064741 D w v hL0 3 2]
    rw [← hn, ← w847387 D w v (Equiv.swap 2 3)]
    exact h1
  · have e: v 0+v 1 = -(v 2+v 3) := by linear_combination hsum
    rw [e, Valuation.map_neg] at h3 ⊢
    by_contra hc
    have hL309: w (v 2) ≠ w (v 3) := by
      intro h23
      rw [← h23] at hc
      exact hc h3
    rw [Valuation.map_add_of_distinct_val w hL309] at h3
    exact absurd (le_max_left _ _) (not_le.mpr h3)
theorem w067422 {a b c Z: Γ} (ha: a^7 ≤ Z) (hb: b^7 ≤ Z) (hc: c^7 ≤ Z) :
    max a (max b c)^7 ≤ Z := by
  have hmono: ∀ x y: Γ, x^7 ≤ Z → y^7 ≤ Z → max x y^7 ≤ Z := fun x y hx hy => by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact hy
    · rw [max_eq_left h]; exact hx
  exact hmono _ _ ha (hmono _ _ hb hc)
theorem w504246 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (v: Fin 4 → F)
    (hL0: ∀ k, v k ≠ 0) (hsum: v 0+v 1+v 2+v 3 = 0) (h0: w (v 0) = maxCoordinateValuation w v)
    (hN: ¬ CondSuccCondition D w v) (hn: pairedWronskianRatio D w v < maxWronskianRatio D w v) :
    max (maxWronskianRatio D w v*pairedWronskianRatio D w v) (max ((smallerPairValuationRatio w v*maxWronskianRatio D w v)^2) (matrixIdentityEqToP D w δ v^2))^7 ≤
      maxNonnegative_2 D w δ v ∧ w (v 2) ≤ smallerPairValuationRatio w v*maxCoordinateValuation w v ∧ w (v 3) ≤ smallerPairValuationRatio w v*maxCoordinateValuation w v := by
  set N := maxCoordinateValuation w v with w070265
  set M := max (w (v 2)) (w (v 3)) with w588167
  have hw: ∀ k, w (v k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hL0 k)
  have hL10: N ≠ 0 := by rw [← h0]; exact hw 0
  have hM: M ≤ N := max_le (w046069 w v 2) (w046069 w v 3)
  have hmax: max (w (v 0)) (w (v 1)) = N := by rw [h0]; exact max_eq_left (w046069 w v 1)
  have hL13: smallerPairValuationRatio w v = M / N := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [hmax, min_eq_right hM]
  have hL124: smallerPairValuationRatio w v*N = M := by rw [hL13]; exact div_mul_cancel₀ M hL10
  have e: v 0+v 1 = -(v 2+v 3) := by linear_combination hsum
  have hL319: w (v 0+v 1) = M := by
    apply le_antisymm
    · rw [e, Valuation.map_neg]; exact Valuation.map_add w _ _
    by_contra hlt
    push Not at hlt
    apply hN
    have hL224: w (v 0+v 1) < w (v 0) := by rw [h0]; exact lt_of_lt_of_le hlt hM
    have h1: w (v 0+v 1) < w (v 1) := by
      have hL33: w (v 0) ≤ max (w (v 0+v 1)) (w (v 1)) := by
        have := Valuation.map_sub w (v 0+v 1) (v 1)
        rwa [add_sub_cancel_right] at this
      rcases le_max_iff.mp hL33 with h | h
      · exact absurd h (not_le.mpr hL224)
      · exact lt_of_lt_of_le hL224 h
    refine ⟨hn, h1, ?_⟩
    by_contra h3
    push Not at h3
    have h32: w (v 3) < w (v 2) := by
      have hL146: w (v 3) < M := lt_of_le_of_lt h3 hlt
      rcases le_total (w (v 2)) (w (v 3)) with h | h
      · rw [w588167, max_eq_right h] at hL146; exact absurd hL146 (lt_irrefl _)
      · exact lt_of_le_of_ne h (fun h' => by rw [w588167, h', max_self] at hL146; exact lt_irrefl _ hL146)
    have hL286: w (v 2+v 3) = M := by
      rw [Valuation.map_add_of_distinct_val w (ne_of_gt h32)]
    rw [e, Valuation.map_neg, hL286] at hlt
    exact lt_irrefl _ hlt
  have hL188: M ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 2)) (le_max_left _ _))
  have hL55: smallerPairValuationRatio w v ≠ 0 := by
    intro h
    rw [h, zero_mul] at hL124
    exact hL188 hL124.symm
  have hjs: maxNonnegative D w δ v = matrixIdentityEqToP D w δ v := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_neg hN, if_pos h0]
  refine ⟨w067422 ?_ ?_ ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · have hL43: ((w (v 0+v 1) / N)^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5)^7 =
        ((smallerPairValuationRatio w v*maxWronskianRatio D w v)^2)^7 := by
      congr 1
      rw [hL319, ← hL13, mul_pow, show smallerPairValuationRatio w v^7 = smallerPairValuationRatio w v^5*smallerPairValuationRatio w v^2 by rw [← pow_add],
        mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 5 hL55)]
    rw [← hL43]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [← pow_mul, ← hjs]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [hL124]; exact le_max_left _ _
  · rw [hL124]; exact le_max_right _ _
theorem w555347 (N p: Γ): (N*N)^2*(p*N^2)^2 = p^2*N^8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N^8 = N^2*N^2*N^4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]
theorem w868911 (N s e: Γ) :
    (N*(s*N))^2*(e*N^2)^2 = (s*e)^2*N^8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N^8 = N^2*N^2*N^4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]
theorem w066593 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (a b c d: Fin 4)
    (hP: ∏ i, v i = v c*v d*(v a*v b)) (hL10: maxCoordinateValuation w v ≠ 0) :
    w (∏ i, v i)^2*w (subringIdentity D (v a / v b))^14 =
      (w (v c)*w (v d))^2*(pp D w v a b*maxCoordinateValuation w v^2)^2 := by
  have hpp: pp D w v a b*maxCoordinateValuation w v^2 = w (v a*v b*subringIdentity D (v a / v b)^7) := by
    unfold Arithmetic.LevelSeven.pp
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hL10)
  have e: (∏ i, v i)^2*subringIdentity D (v a / v b)^14 =
      (v c*v d)^2*(v a*v b*subringIdentity D (v a / v b)^7)^2 := by
    rw [hP]; ring
  rw [hpp, ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_pow,
    ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_mul, e]
theorem w962427 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (v: Fin 4 → F)
    (hL0: ∀ k, v k ≠ 0) (h2: w (v 2) ≤ smallerPairValuationRatio w v*maxCoordinateValuation w v) (h3: w (v 3) ≤ smallerPairValuationRatio w v*maxCoordinateValuation w v) :
    w (∏ i, v i)^2*max (w (jjImpl D δ (v 1 / v 3) (v 2 / v 3))) (max (w (subringIdentity D (v 1 / v 2)))
      (max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 2 / v 3)))))^14 ≤
      max (maxWronskianRatio D w v*pairedWronskianRatio D w v) (max ((smallerPairValuationRatio w v*maxWronskianRatio D w v)^2) (matrixIdentityEqToP D w δ v^2))*maxCoordinateValuation w v^8 := by
  set N := maxCoordinateValuation w v with w070265
  set T := max (maxWronskianRatio D w v*pairedWronskianRatio D w v) (max ((smallerPairValuationRatio w v*maxWronskianRatio D w v)^2) (matrixIdentityEqToP D w δ v^2))
  have hL10: N ≠ 0 := by
    intro h
    have := w046069 w v 0
    rw [← w070265, h, le_zero_iff, Valuation.zero_iff] at this
    exact hL0 0 this
  have hL155: ∀ k, w (v k) ≤ N := fun k => w046069 w v k
  have hep: ∀ a b, pp D w v a b ≤ maxWronskianRatio D w v := fun a b => by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  have hL93: maxWronskianRatio D w v*pairedWronskianRatio D w v ≤ T := le_max_left _ _
  have hL79: (smallerPairValuationRatio w v*maxWronskianRatio D w v)^2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hL416: matrixIdentityEqToP D w δ v^2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hP := Fin.prod_univ_four v
  have hL9: w (∏ i, v i)^2*w (jjImpl D δ (v 1 / v 3) (v 2 / v 3))^14 ≤ T*N^8 := by
    have hjk: matrixIdentityEqToP D w δ v*N^4 = w ((∏ i, v i)*jjImpl D δ (v 1 / v 3) (v 2 / v 3)^7) := by
      unfold Arithmetic.LevelSeven.matrixIdentityEqToP
      exact div_mul_cancel₀ _ (pow_ne_zero 4 hL10)
    have e: w (∏ i, v i)^2*w (jjImpl D δ (v 1 / v 3) (v 2 / v 3))^14 =
        matrixIdentityEqToP D w δ v^2*N^8 := by
      rw [show N^8 = (N^4)^2 by rw [← pow_mul], ← mul_pow, hjk, Valuation.map_mul,
        Valuation.map_pow, mul_pow, ← pow_mul]
    rw [e]
    exact mul_le_mul' hL416 le_rfl
  have hL429: w (∏ i, v i)^2*w (subringIdentity D (v 2 / v 3))^14 ≤ T*N^8 := by
    rw [w066593 D w v 2 3 0 1 (by rw [hP]; ring) hL10]
    have hnn: pp D w v 2 3 ≤ pairedWronskianRatio D w v := le_max_right _ _
    calc _ ≤ (N*N)^2*(pp D w v 2 3*N^2)^2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (hL155 0) (hL155 1)) 2) le_rfl
      _ = pp D w v 2 3^2*N^8 := w555347 N _
      _ ≤ T*N^8 := mul_le_mul' ((sq (pp D w v 2 3)).le.trans
          ((mul_le_mul' (hep 2 3) hnn).trans hL93)) le_rfl
  have hL430: w (∏ i, v i)^2*w (subringIdentity D (v 1 / v 3))^14 ≤ T*N^8 := by
    rw [w066593 D w v 1 3 0 2 (by rw [hP]; ring) hL10]
    calc _ ≤ (N*(smallerPairValuationRatio w v*N))^2*(maxWronskianRatio D w v*N^2)^2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (hL155 0) h2) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 3) le_rfl) 2)
      _ = (smallerPairValuationRatio w v*maxWronskianRatio D w v)^2*N^8 := w868911 N _ _
      _ ≤ T*N^8 := mul_le_mul' hL79 le_rfl
  have hL428: w (∏ i, v i)^2*w (subringIdentity D (v 1 / v 2))^14 ≤ T*N^8 := by
    rw [w066593 D w v 1 2 0 3 (by rw [hP]; ring) hL10]
    calc _ ≤ (N*(smallerPairValuationRatio w v*N))^2*(maxWronskianRatio D w v*N^2)^2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (hL155 0) h3) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 2) le_rfl) 2)
      _ = (smallerPairValuationRatio w v*maxWronskianRatio D w v)^2*N^8 := w868911 N _ _
      _ ≤ T*N^8 := mul_le_mul' hL79 le_rfl
  rcases max_choice (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 2 / v 3))) with h | h <;> rw [h] <;>
    rcases max_choice (w (subringIdentity D (v 1 / v 2))) _ with h' | h' <;> rw [h'] <;>
    rcases max_choice (w (jjImpl D δ (v 1 / v 3) (v 2 / v 3))) _ with h'' | h'' <;> rw [h''] <;>
    assumption
theorem w224025 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (d: F)
    {Z w048350 T R: Γ} (hL10: maxCoordinateValuation w u ≠ 0) (h0: w (u 0) = maxCoordinateValuation w u) (hd: w d ≤ w 2*Z^2)
    (hL5: Z ≤ w048350) (hG: w (∏ i, u i)^2*w048350^14 ≤ T*maxCoordinateValuation w u^8) (hT: T^7 ≤ R) :
    isUnitIffEval w u (d / u 0) ≤ w 2^49*R := by
  have e: (∏ i, u i)^2*(d / u 0)^7 / u 0 = (∏ i, u i)^2*d^7 / u 0^8 := by ring
  unfold Arithmetic.LevelSeven.isUnitIffEval
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, h0]
  have hX: w (∏ i, u i)^2*w d^7 / maxCoordinateValuation w u^8 ≤ w 2^7*T := by
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 hL10))]
    calc w (∏ i, u i)^2*w d^7 ≤ w (∏ i, u i)^2*(w 2*w048350^2)^7 :=
          mul_le_mul' le_rfl (pow_le_pow_left'
            (hd.trans (mul_le_mul' le_rfl (pow_le_pow_left' hL5 2))) 7)
      _ = w 2^7*(w (∏ i, u i)^2*w048350^14) := by
          simp only [mul_pow, ← pow_mul, Nat.reduceMul]; exact mul_left_comm _ _ _
      _ ≤ w 2^7*(T*maxCoordinateValuation w u^8) := mul_le_mul' le_rfl hG
      _ = w 2^7*T*maxCoordinateValuation w u^8 := (mul_assoc _ _ _).symm
  calc (w (∏ i, u i)^2*w d^7 / maxCoordinateValuation w u^8)^7 ≤ (w 2^7*T)^7 := pow_le_pow_left' hX 7
    _ = w 2^49*T^7 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    _ ≤ w 2^49*R := mul_le_mul' le_rfl hT
theorem w241626 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (ht: (2: F) ≠ 0) {a b c: F} (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) :
    size D w δ (-a / c) (-b / c) ≤
      max (w (jjImpl D δ (a / c) (b / c))) (max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c)))) := by
  have hL425: -a / c = (-1)*(a / c) := by ring
  have hL406: -b / c = (-1)*(b / c) := by ring
  unfold size
  rw [hL425, hL406, neg_one_mul, neg_one_mul, w878060, w878060, ← neg_one_mul,
    ← neg_one_mul (b / c)]
  exact max_le (w664386 D w δ hap ht (div_ne_zero ha hc) (div_ne_zero hb hc))
    (max_le_max (le_refl _) (le_refl _) |>.trans (le_max_right _ _))
theorem w750451: w851393 → v652425 → Val fun D u w δ q => ∀ i, pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u →
    (∀ j, ¬ CondSuccCondition D w (toFunInvFun j u)) → w (u 0) = maxCoordinateValuation w u →
    ∀ (σ: Equiv.Perm (Fin 4)) E E', σ 0 = 0 → GamEquivCondition D w δ q u E → GamEquivCondition D w δ q (u ∘ σ) E' →
      isUnitIffEval w u (E - E') ≤ w 2^49*maxNonnegative_2 D w δ (toFunInvFun i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE hL32
  have ht: (2: F) ≠ 0 := w933126 (K := K)
  have hL0: ∀ k, u k ≠ 0 := hu.ne
  have hL10: maxCoordinateValuation w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hL0 0)
  have hL81: E = prodMemF D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd (by rw [w944059]; exact hN) (hnn 0)
    · exact h
    · exact absurd h0 (ne_of_lt h)
  have hcases: ∀ τ: Equiv.Perm (Fin 4), τ 0 = 0 → τ = 1 ∨ τ = Equiv.swap 2 3 ∨
      τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2*Equiv.swap 2 3 ∨ τ = Equiv.swap 1 3 ∨
      τ = Equiv.swap 1 3*Equiv.swap 2 3 := by decide
  have hL240: ∀ τ: Equiv.Perm (Fin 4),
      (u ∘ τ) 0+(u ∘ τ) 1+(u ∘ τ) 2+(u ∘ τ) 3 = 0 := by
    intro τ
    have := (w274894 D u hu τ).eq
    rwa [Fin.sum_univ_four] at this
  have hL173: ∀ τ: Equiv.Perm (Fin 4), ∀ k, (u ∘ τ) k ≠ 0 := fun τ k => hL0 (τ k)
  have t1: toFunInvFun 1 u = u ∘ Equiv.swap 1 2 := rfl
  have t2: toFunInvFun 2 u = u ∘ Equiv.swap 1 3 := rfl
  have hL388: ¬ CondSuccCondition D w (u ∘ σ) := by
    have hL166: ∀ τ: Equiv.Perm (Fin 4), ¬ CondSuccCondition D w (u ∘ τ) →
        ¬ CondSuccCondition D w (u ∘ ⇑(τ*Equiv.swap 2 3: Equiv.Perm (Fin 4))) := by
      intro τ h hN
      have e: u ∘ ⇑(τ*Equiv.swap 2 3: Equiv.Perm (Fin 4)) = (u ∘ τ) ∘ Equiv.swap 2 3 := rfl
      rw [e] at hN
      exact h (w974067 D w (u ∘ τ) (hL173 τ) (hL240 τ) hN)
    have n0: ¬ CondSuccCondition D w (u ∘ (1: Equiv.Perm (Fin 4))) := by
      have := hnn 0
      rwa [w944059] at this
    have n1: ¬ CondSuccCondition D w (u ∘ Equiv.swap 1 2) := by rw [← t1]; exact hnn 1
    have w570428: ¬ CondSuccCondition D w (u ∘ Equiv.swap 1 3) := by rw [← t2]; exact hnn 2
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0
    · have := hL166 1 n0
      rwa [one_mul] at this
    · exact n1
    · exact hL166 _ n1
    · exact w570428
    · exact hL166 _ w570428
  have hL278: (u ∘ σ) 0 = u 0 := by simp [hσ]
  have hL289: E' = prodMemF D δ q (u ∘ σ) / u 0 := by
    rcases hL32 with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd hN hL388
    · rw [h, hL278]
    · rw [hL278, w641135] at h
      exact absurd h0 (ne_of_lt h)
  have hL154: w (natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) - natDegreeIdentity D δ q (-u 1 / u 2) (-u 3 / u 2)) ≤
      w 2*size D w δ (-u 1 / u 3) (-u 2 / u 3)^2 := by
    rw [Valuation.map_sub_swap]
    exact w091403 hA D u hu w δ q h2 hap hfr (hL0 1) (hL0 2) (hL0 3)
  have hL251: w (natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) - natDegreeIdentity D δ q (-u 2 / u 1) (-u 3 / u 1)) ≤
      w 2*size D w δ (-u 1 / u 3) (-u 2 / u 3)^2 := by
    rw [Valuation.map_sub_swap, w956929 D δ q (-u 1 / u 3),
      w207424 D w δ (-u 1 / u 3)]
    exact w091403 hA D u hu w δ q h2 hap hfr (hL0 2) (hL0 1) (hL0 3)
  have hL249: w (0: F) ≤ w 2*size D w δ (-u 1 / u 3) (-u 2 / u 3)^2 := by
    rw [Valuation.map_zero]; exact zero_le
  have hdiff: w (prodMemF D δ q u - prodMemF D δ q (u ∘ σ)) ≤
      w 2*size D w δ (-u 1 / u 3) (-u 2 / u 3)^2 := by
    have hL342: ∀ τ: Equiv.Perm (Fin 4), prodMemF D δ q (u ∘ τ) =
        natDegreeIdentity D δ q (-u (τ 1) / u (τ 3)) (-u (τ 2) / u (τ 3)) := fun τ => rfl
    have hL345: prodMemF D δ q u = natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
    rw [hL342 σ, hL345]
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Equiv.Perm.one_apply, sub_self]; exact hL249
    · rw [show (Equiv.swap 2 3: Equiv.Perm (Fin 4)) 1 = 1 by decide,
        show (Equiv.swap 2 3: Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 2 3: Equiv.Perm (Fin 4)) 3 = 2 by decide]
      exact hL154
    · rw [show (Equiv.swap 1 2: Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2: Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 2: Equiv.Perm (Fin 4)) 3 = 3 by decide,
        w956929 D δ q (-u 2 / u 3), sub_self]
      exact hL249
    · rw [show (Equiv.swap 1 2*Equiv.swap 2 3: Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2*Equiv.swap 2 3: Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 1 2*Equiv.swap 2 3: Equiv.Perm (Fin 4)) 3 = 1 by decide]
      exact hL251
    · rw [show (Equiv.swap 1 3: Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3: Equiv.Perm (Fin 4)) 2 = 2 by decide,
        show (Equiv.swap 1 3: Equiv.Perm (Fin 4)) 3 = 1 by decide,
        w956929 D δ q (-u 3 / u 1)]
      exact hL251
    · rw [show (Equiv.swap 1 3*Equiv.swap 2 3: Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3*Equiv.swap 2 3: Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 3*Equiv.swap 2 3: Equiv.Perm (Fin 4)) 3 = 2 by decide,
        w956929 D δ q (-u 3 / u 2)]
      exact hL154
  have hd' : E - E' = (prodMemF D δ q u - prodMemF D δ q (u ∘ σ)) / u 0 := by rw [hL81, hL289, sub_div]
  have hL33: (toFunInvFun i u) 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have hL31: maxCoordinateValuation w (toFunInvFun i u) = maxCoordinateValuation w u := w641135 w u _
  have hL69: maxWronskianRatio D w (toFunInvFun i u) = maxWronskianRatio D w u := w847387 D w u _
  have hL54: ∏ k, (toFunInvFun i u) k = ∏ k, u k := Equiv.prod_comp _ u
  have hz := w504246 D w δ (toFunInvFun i u) (hL173 _) (hL240 _) (by rw [hL33, hL31]; exact h0)
    (hnn i) (by rw [hL69]; exact hi)
  have hG := w962427 D w δ (toFunInvFun i u) (hL173 _) hz.2.1 hz.2.2
  rw [hL54, hL31] at hG
  rw [hd']
  refine w224025 w u _ hL10 h0 hdiff ?_ hG hz.1
  refine (w241626 D w δ hap ht (hL0 1) (hL0 2) (hL0 3)).trans ?_
  have key: ∀ j: Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases key i with rfl | rfl | rfl
  · show _ ≤ max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))) (max (w (subringIdentity D (u 1 / u 2)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))))
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (jjImpl D δ (u 2 / u 3) (u 1 / u 3))) (max (w (subringIdentity D (u 2 / u 1)))
      (max (w (subringIdentity D (u 2 / u 3))) (w (subringIdentity D (u 1 / u 3)))))
    rw [w943115 D δ (u 2 / u 3), Valuation.map_neg, max_comm (w (subringIdentity D (u 2 / u 3)))]
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (jjImpl D δ (u 3 / u 1) (u 2 / u 1))) (max (w (subringIdentity D (u 3 / u 2)))
      (max (w (subringIdentity D (u 3 / u 1))) (w (subringIdentity D (u 2 / u 1)))))
    have hk: u 1 / u 3*(u 3 / u 1) = 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), div_self (mul_ne_zero (hL0 1) (hL0 3))]
    have hhk: u 2 / u 3*(u 3 / u 1) = u 2 / u 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), mul_div_mul_right _ _ (hL0 3)]
    have hj := w226571 D w δ hap ht (div_ne_zero (hL0 1) (hL0 3))
      (div_ne_zero (hL0 2) (hL0 3)) (div_ne_zero (hL0 3) (hL0 1)) hk
    rw [hhk] at hj
    have hL2: w (subringIdentity D (u 1 / u 3)) = w (subringIdentity D (u 3 / u 1)) := by
      rw [w364107 D (hL0 1) (hL0 3), Valuation.map_neg]
    have hL6: w (subringIdentity D (u 2 / u 3)) ≤ max (w (subringIdentity D (u 2 / u 1))) (w (subringIdentity D (u 3 / u 1))) := by
      have e := w486436 D (div_ne_zero (hL0 2) (hL0 1)) (div_ne_zero (hL0 1) (hL0 3))
      rw [show u 2 / u 1*(u 1 / u 3) = u 2 / u 3 by
        rw [div_mul_div_comm, mul_comm (u 2) (u 1), mul_div_mul_left _ _ (hL0 1)]] at e
      rw [e, ← hL2]
      exact Valuation.map_add w _ _
    set w048350 := max (w (jjImpl D δ (u 3 / u 1) (u 2 / u 1))) (max (w (subringIdentity D (u 3 / u 2)))
      (max (w (subringIdentity D (u 3 / u 1))) (w (subringIdentity D (u 2 / u 1)))))
    have hL9: w (jjImpl D δ (u 3 / u 1) (u 2 / u 1)) ≤ w048350 := le_max_left _ _
    have h31: w (subringIdentity D (u 3 / u 1)) ≤ w048350 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h21: w (subringIdentity D (u 2 / u 1)) ≤ w048350 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h13: w (subringIdentity D (u 1 / u 3)) ≤ w048350 := hL2 ▸ h31
    have h23: w (subringIdentity D (u 2 / u 3)) ≤ w048350 := hL6.trans (max_le h21 h31)
    exact max_le (hj.trans (max_le hL9 (max_le h13 h23))) (max_le h13 h23)
theorem w423579 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {a c: F} (ha: a ≠ 0) (hc: c ≠ 0) :
    subringIdentity D (a / c) = D a / a - D c / c := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w888038 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {a b c d: F} (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) (hd: d ≠ 0)
    (hs: a+b+c+d = 0) (hD: D a+D b+D c+D d = 0) :
    (a+b)*subringIdentity D (a / c) = b*subringIdentity D (a / b) - d*subringIdentity D (d / c) := by
  rw [w423579 D ha hc, w423579 D ha hb, w423579 D hd hc]
  field_simp
  linear_combination (a*c)*hD - (a*D c)*hs
theorem w101387 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {a b c d: F} (ha: a ≠ 0) (hb: b ≠ 0)
    (hc: c ≠ 0) (hd: d ≠ 0) (hs: a+b+c+d = 0) (hab: a+b ≠ 0) (M: Γ)
    (hM: w (a+b) = M) (haM: w a ≤ M) (hL151: w b ≤ M) (hcM: w c ≤ M) (hL431: w d ≤ M) :
    w (a*c*subringIdentity D (a / c)^7) ≤
      max (w (a*b*subringIdentity D (a / b)^7)) (w (c*d*subringIdentity D (c / d)^7)) := by
  have hD: D a+D b+D c+D d = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have w759487 := congrArg w (w888038 D ha hb hc hd hs hD)
  have hL188: 0 < M := by rw [← hM]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hab)
  have key: M*w (subringIdentity D (a / c)) ≤ max (w b*w (subringIdentity D (a / b))) (w d*w (subringIdentity D (d / c))) := by
    rw [← hM, ← Valuation.map_mul, w759487, ← Valuation.map_mul, ← Valuation.map_mul]
    exact Valuation.map_sub _ _ _
  have hL5: w (subringIdentity D (c / d)) = w (subringIdentity D (d / c)) := by
    rw [w423579 D hc hd, w423579 D hd hc, ← Valuation.map_neg]
    congr 1
    ring
  have e: ∀ x y z: F, w (x*y*z^7) = w x*w y*w z^7 := fun x y z => by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  rw [e, e, e, hL5]
  refine le_of_mul_le_mul_right (a := M^7) ?_ (pow_pos hL188 7)
  rcases le_max_iff.1 key with h | h
  · calc w a*w c*w (subringIdentity D (a / c))^7*M^7
          = w a*w c*(M*w (subringIdentity D (a / c)))^7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a*w c*(w b*w (subringIdentity D (a / b)))^7 := by gcongr
      _ = w a*w b*w (subringIdentity D (a / b))^7*(w c*w b^6) := by
            rw [mul_pow, pow_succ' (w b) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a*w b*w (subringIdentity D (a / b))^7*(M*M^6) := by gcongr
      _ ≤ max (w a*w b*w (subringIdentity D (a / b))^7) (w c*w d*w (subringIdentity D (d / c))^7)*M^7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_left _ _
  · calc w a*w c*w (subringIdentity D (a / c))^7*M^7
          = w a*w c*(M*w (subringIdentity D (a / c)))^7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a*w c*(w d*w (subringIdentity D (d / c)))^7 := by gcongr
      _ = w c*w d*w (subringIdentity D (d / c))^7*(w a*w d^6) := by
            rw [mul_pow, pow_succ' (w d) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w c*w d*w (subringIdentity D (d / c))^7*(M*M^6) := by gcongr
      _ ≤ max (w a*w b*w (subringIdentity D (a / b))^7) (w c*w d*w (subringIdentity D (d / c))^7)*M^7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_right _ _
theorem w977133 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {a b: F} (ha: a ≠ 0) (hb: b ≠ 0) :
    w (b*a*subringIdentity D (b / a)^7) = w (a*b*subringIdentity D (a / b)^7) := by
  have h: b*a*subringIdentity D (b / a)^7 = -(a*b*subringIdentity D (a / b)^7) := by
    rw [w423579 D hb ha, w423579 D ha hb]
    ring
  rw [h, Valuation.map_neg]
theorem w508946 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0)
    (i j: Fin 4): pp D w v j i = pp D w v i j := by
  unfold Arithmetic.LevelSeven.pp
  rw [w977133 D w (w573381 i) (w573381 j)]
theorem w112534 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0)
    (i: Fin 4): pp D w v i i = 0 := by
  unfold Arithmetic.LevelSeven.pp subringIdentity
  simp [div_self (w573381 i)]
theorem w840144 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v)
    (hM: w (v 0+v 1) = maxCoordinateValuation w v): maxWronskianRatio D w v ≤ pairedWronskianRatio D w v := by
  have hs: v 0+v 1+v 2+v 3 = 0 := by rw [← w573381.eq, Fin.sum_univ_four]
  have hM' : w (v 2+v 3) = maxCoordinateValuation w v := by
    rw [show v 2+v 3 = -(v 0+v 1) by linear_combination hs, Valuation.map_neg, hM]
  have hle := w046069 w v
  have hL0 := w573381.ne
  have cr: ∀ a b c d: Fin 4, v a+v b+v c+v d = 0 → v a+v b ≠ 0 →
      w (v a+v b) = maxCoordinateValuation w v → pp D w v a c ≤ max (pp D w v a b) (pp D w v c d) := by
    intro a b c d hs' hab w384687
    unfold Arithmetic.LevelSeven.pp
    have := w101387 D w (hL0 a) (hL0 b) (hL0 c) (hL0 d) hs' hab _ w384687
      (hle a) (hle b) (hle c) (hle d)
    have hL72: ∀ x y n: Γ, x ≤ y → x / n ≤ y / n := fun x y n h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
    rcases le_max_iff.1 this with h | h
    · exact le_max_of_le_left (hL72 _ _ _ h)
    · exact le_max_of_le_right (hL72 _ _ _ h)
  have hL44: pp D w v 0 1 ≤ pairedWronskianRatio D w v := le_max_left _ _
  have hL49: pp D w v 2 3 ≤ pairedWronskianRatio D w v := le_max_right _ _
  have hL98: pp D w v 1 0 ≤ pairedWronskianRatio D w v := (w508946 D w v hL0 0 1).le.trans hL44
  have hL121: pp D w v 3 2 ≤ pairedWronskianRatio D w v := (w508946 D w v hL0 2 3).le.trans hL49
  have hL22: v 0+v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have hL228: v 1+v 0 ≠ 0 := w573381.off 1 0 (by decide)
  have hL6: v 2+v 3 ≠ 0 := w573381.off 2 3 (by decide)
  have hL211: v 3+v 2 ≠ 0 := w573381.off 3 2 (by decide)
  have hL260: w (v 1+v 0) = maxCoordinateValuation w v := by rw [add_comm]; exact hM
  have hL252: w (v 3+v 2) = maxCoordinateValuation w v := by rw [add_comm]; exact hM'
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (le_of_eq (w112534 D w v hL0 _)).trans zero_le
    | exact hL44 | exact hL98 | exact hL49 | exact hL121
    | exact (cr 0 1 2 3 (by linear_combination hs) hL22 hM).trans (max_le hL44 hL49)
    | exact (cr 0 1 3 2 (by linear_combination hs) hL22 hM).trans (max_le hL44 hL121)
    | exact (cr 1 0 2 3 (by linear_combination hs) hL228 hL260).trans (max_le hL98 hL49)
    | exact (cr 1 0 3 2 (by linear_combination hs) hL228 hL260).trans (max_le hL98 hL121)
    | exact (cr 2 3 0 1 (by linear_combination hs) hL6 hM').trans (max_le hL49 hL44)
    | exact (cr 2 3 1 0 (by linear_combination hs) hL6 hM').trans (max_le hL49 hL98)
    | exact (cr 3 2 0 1 (by linear_combination hs) hL211 hL252).trans (max_le hL121 hL44)
    | exact (cr 3 2 1 0 (by linear_combination hs) hL211 hL252).trans (max_le hL121 hL98)
theorem w538697: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = Equiv.swap 2 3 ∨
    ((σ 1 = 2 ∨ σ 1 = 3) ∧ (σ 2 = 1 ∨ σ 3 = 1)) := by
  decide
namespace w770290
theorem w205768 {F: Type} [Field F] (w: Valuation F Γ) (x y c: F) (hc: c ≠ 0)
    (h: w (x*c) ≤ w (y*c)): w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h
theorem w397394 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) :
    (∀ g h, jjImpl D δ h g = -jjImpl D δ g h) ∧ (∀ g, jjImpl D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h)) ∧
    (∀ h, h ≠ 0 → w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1+g)*jjImpl D δ (1+g) h - g*jjImpl D δ g h) ≤ w (subringIdentity D h)) := by
  obtain ⟨hL18, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at hL18 hmul
  have h0: δ 0 = 0 := by
    have := hL18 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1: w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1: w (δ (-1)) ≤ w 2 := by
    have e: δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (hL18 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg: ∀ h, h ≠ 0 → w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h) := by
    intro h hh
    refine w205768 w _ _ 2 h2 ?_
    have e: jjImpl D δ (-1) h*2 = -δ (-1)*subringIdentity D h := by
      simp only [jjImpl, symbol, subringIdentity, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (subringIdentity D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [jjImpl, symbol]
    ring
  · simp [jjImpl, symbol]
  · refine w205768 w _ _ (2*(g*g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e: (jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h)*(2*(g*g')) =
        subringIdentity D h*(δ (g*g') - g*δ g' - g' * δ g) := by
      simp only [jjImpl, symbol, subringIdentity, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1: 1+g = 0
    · have eg: g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine w205768 w _ _ 2 h2 ?_
      have e: ((1+g)*jjImpl D δ (1+g) h - g*jjImpl D δ g h)*2 =
          (δ (1+g) - δ g)*subringIdentity D h := by
        simp only [jjImpl, symbol, subringIdentity, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (subringIdentity D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2: δ (1+g) - δ g = (δ (1+g) - δ 1 - δ g)+δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (hL18 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]
end w770290
end w902381
end Arithmetic.LevelSeven
end
end
end
