import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M70357 · DirectionalValuations.DirSymbol -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w187349
theorem v171196 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_le_coe]
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
section
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
  (u: Fin 4 → F) (S: DualNumberInProof 2 K F D)
theorem w033940 (g: F) (h: ∀ d, v739766 u S d ≤ primrecSucc (S.w d g)): Sub u S :=
  ⟨fun d => primrecSucc (S.w d g), S.fin g, h, (S.sum g).le⟩
theorem w899637 (d: S.Dir) {a b: F} (h: S.finsuppStrictBound a < S.finsuppStrictBound b): S.w d a < S.w d b := by
  have hb: b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha: a = 0
  · subst ha
    simpa [pos_iff_ne_zero] using hb
  have ha0: S.finsuppStrictBound a ≠ 0 := by simpa using ha
  have hL35: S.finsuppStrictBound b ≠ 0 := by simpa using hb
  have hlg: logLeNatAbs (S.finsuppStrictBound a) < logLeNatAbs (S.finsuppStrictBound b) := by
    have := (v171196 hL35 ha0).not.mp (not_le.mpr h)
    rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero] at this
    simp only [le_refl, and_true, not_or, not_lt] at this
    exact lt_of_le_of_ne this.1 fun e => this.2 e.symm
  rw [← S.size d, ← S.size d] at hlg
  refine lt_of_not_ge fun hle => ?_
  rcases (v171196 (by simpa using hb) (by simpa using ha)).mp hle with h1 | ⟨h1, _⟩
  · exact absurd h1 (not_lt.mpr hlg.le)
  · exact absurd h1 hlg.ne'
theorem w161788 (d: S.Dir) (g: F) (hg: g ≠ 0)
    (hR: dEqAdd D (S.w d) (S.δ d) u ≠ 0) (hlg: logLeNatAbs (S.w d g) = logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u))
    (hle: S.w d g ≤ dEqAdd D (S.w d) (S.δ d) u): v739766 u S d ≤ primrecSucc (S.w d g) := by
  rcases (v171196 (by simpa using hg) hR).mp hle with h | ⟨_, h⟩
  · exact absurd hlg h.ne
  · exact h
theorem w280035 (d: S.Dir): S.w d 2 < 1 := by
  have := w899637 S d (a := 2) (b := 1) (by simpa using S.small)
  simpa using this
theorem w122812 (hR: ∀ d, dEqAdd D (S.w d) (S.δ d) u ≠ 0)
    (hC: ∀ d, logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u))
    (g: F) (hg: g ≠ 0) (hg0: logLeNatAbs (S.finsuppStrictBound g) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u))
    (hle: ∀ d, S.w d g ≤ dEqAdd D (S.w d) (S.δ d) u): Sub u S :=
  w033940 u S g fun d => w161788 u S d g hg (hR d) (by rw [S.size, hg0, hC]) (hle d)
end
theorem w802239 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (g: F) (h: ∀ d, 0 ≤ primrecSucc (S.w d g)) (d: S.Dir): primrecSucc (S.w d g) = 0 := by
  have hs := S.sum g
  have hf: (Function.support fun d => primrecSucc (S.w d g)).Finite := S.fin g
  rw [finsum_eq_sum _ hf] at hs
  by_contra hL0
  have hd: d ∈ hf.toFinset := by simpa using hL0
  have h1 := Finset.single_le_sum (fun i _ => h i) hd
  have hpos: 0 < primrecSucc (S.w d g) := lt_of_le_of_ne (h d) (Ne.symm hL0)
  omega
def V {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (η: F): Γ :=
  w η^98*(w (u 0+u 1)*w (u 0+u 2)*w (u 0+u 3))^28 *
    max (w (u 0+u 1)) (max (w (u 0+u 2)) (w (u 0+u 3)))^14
def w334975 {F: Type} [Field F] (u: Fin 4 → F) (η: F) (m: Fin 4): F :=
  η^98*((u 0+u 1)*(u 0+u 2)*(u 0+u 3))^28*(u 0+u m)^14
def DepTauCardDepData {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (η: F): Prop :=
  (∀ k: Fin 4, k ≠ 0 → w (u 0+u k) = maxCoordinateValuation w u) ∧
  (∀ k l: Fin 4, k ≠ l → w (u k) = maxCoordinateValuation w u → w (u l) = maxCoordinateValuation w u →
    w (subringIdentity D (u k / u l) - η*(u k+u l)) < w (η*(u k+u l))) ∧
  (∀ k l: Fin 4, k ≠ l → (w (u k) < maxCoordinateValuation w u ∨ w (u l) < maxCoordinateValuation w u) → pp D w u k l < maxWronskianRatio D w u)
def v721114 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (S: DualNumberInProof 2 K F D) (q: S.Dir → F → F) (u: Fin 4 → F) (η: F): Prop :=
  (∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u) → ∀ (σ: Perm (Fin 4)) (d: S.Dir),
    S.finsuppStrictBound (prodMemF D (S.δ d) (q d) (u ∘ σ)) < S.finsuppStrictBound (η*u 0)^2
theorem w011131 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hA: IsHomogeneousSubalgebraCondition 2 w δ): w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e: δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this
theorem w221473 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hA: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero, le_zero_iff] at this
  exact (Valuation.zero_iff w).mp this
theorem w046819 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hA: IsHomogeneousSubalgebraCondition 2 w δ): w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, w221473 hA, Valuation.map_neg, map_one, max_self,
    mul_one] at h
  have e: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (w011131 hA))
theorem w008712 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    jjImpl D δ g h = (δ g / g*subringIdentity D h - δ h / h*subringIdentity D g) / 2 := by
  unfold jjImpl symbol subringIdentity
  field_simp
theorem w079390 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w752262 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {g h: F} (hg: g ≠ 0) (hh: h ≠ 0): subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w690046 {F: Type} [Field F] {w: Valuation F Γ} (hL4: w 2 ≠ 0) {e x: F}
    (he: w e ≤ w 2): w (e / 2*x) ≤ w x := by
  rw [map_mul, map_div₀]
  exact mul_le_of_le_one_left zero_le ((div_le_one₀ (zero_lt_iff.mpr hL4)).mpr he)
theorem w689922 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hA: IsHomogeneousSubalgebraCondition 2 w δ) {A: F} (hL5: A ≠ 0): w (δ (-A) / (-A) - δ A / A) ≤ w 2 := by
  have h := hA.mul (-1) A
  simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
  have e: δ (-A) / (-A) - δ A / A =
      -((δ (-A) - -1*δ A - A*δ (-1))+A*δ (-1)) / A := by
    field_simp
    ring
  have hA' : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hL5
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hA')]
  refine (Valuation.map_add _ _ _).trans (max_le (by simpa [mul_comm] using h) ?_)
  rw [map_mul, mul_comm (w 2)]
  exact mul_le_mul_of_nonneg_left (w046819 hA) zero_le
theorem w781557 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hA: IsHomogeneousSubalgebraCondition 2 w δ) {A B: F} (hL5: A ≠ 0) (hB0: B ≠ 0) :
    w (δ (B / A) / (B / A) - (δ B / B - δ A / A)) ≤ w 2 := by
  have h := hA.mul (B / A) A
  rw [div_mul_cancel₀ B hL5, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr hL5)] at h
  have e: δ (B / A) / (B / A) - (δ B / B - δ A / A) =
      -(δ B - B / A*δ A - A*δ (B / A)) / B := by
    field_simp
    ring
  have hB' : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB0
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hB')]
  exact h
theorem w674579 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hA: IsHomogeneousSubalgebraCondition 2 w δ) {A: F} (hL5: A ≠ 0): w (δ (1 / A) / (1 / A)+δ A / A) ≤ w 2 := by
  have h := hA.mul (1 / A) A
  rw [div_mul_cancel₀ 1 hL5, map_div₀, map_one,
    div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr hL5), mul_one] at h
  have e: δ (1 / A) / (1 / A)+δ A / A = δ 1 - (δ 1 - 1 / A*δ A - A*δ (1 / A)) := by
    field_simp
    ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (w011131 hA) h)
theorem w746550 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hL4: w 2 ≠ 0)
    {A B: F} (hL5: A ≠ 0) (hB0: B ≠ 0) :
    w (jjImpl D δ (-A) (-B) - jjImpl D δ A B) ≤ max (w (subringIdentity D A)) (w (subringIdentity D B)) := by
  have e: jjImpl D δ (-A) (-B) - jjImpl D δ A B =
      (δ (-A) / (-A) - δ A / A) / 2*subringIdentity D B - (δ (-B) / (-B) - δ B / B) / 2*subringIdentity D A := by
    rw [w008712 D δ (neg_ne_zero.mpr hL5) (neg_ne_zero.mpr hB0),
      w008712 D δ hL5 hB0,
      w079390, w079390]
    ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · exact (w690046 hL4 (w689922 hA hL5)).trans (le_max_right _ _)
  · exact (w690046 hL4 (w689922 hA hB0)).trans (le_max_left _ _)
theorem w680209 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g h: F): jjImpl D δ h g = -jjImpl D δ g h := by
  unfold jjImpl symbol
  rw [mul_comm h g]
  ring
theorem w941026 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hL4: w 2 ≠ 0)
    {A B: F} (hL5: A ≠ 0) (hB0: B ≠ 0) :
    w (jjImpl D δ (B / A) (1 / A) - jjImpl D δ A B) ≤ max (w (subringIdentity D A)) (w (subringIdentity D B)) := by
  have hBA: B / A ≠ 0 := div_ne_zero hB0 hL5
  have hL251: 1 / A ≠ 0 := one_div_ne_zero hL5
  have e: jjImpl D δ (B / A) (1 / A) - jjImpl D δ A B =
      -((δ (B / A) / (B / A) - (δ B / B - δ A / A)) / 2*subringIdentity D A)
        - (δ (1 / A) / (1 / A)+δ A / A) / 2*subringIdentity D B
        + (δ (1 / A) / (1 / A)+δ A / A) / 2*subringIdentity D A := by
    rw [w008712 D δ hBA hL251, w008712 D δ hL5 hB0,
      w752262 D hB0 hL5, w752262 D one_ne_zero hL5]
    have: subringIdentity D 1 = 0 := by simp [subringIdentity]
    rw [this]
    ring
  rw [e]
  have t1 := w690046 (x := subringIdentity D A) hL4 (w781557 hA hL5 hB0)
  have t2 := w690046 (x := subringIdentity D B) hL4 (w674579 hA hL5)
  have w823203 := w690046 (x := subringIdentity D A) hL4 (w674579 hA hL5)
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ?_ ?_)) ?_)
  · rw [Valuation.map_neg]
    exact t1.trans (le_max_left _ _)
  · exact t2.trans (le_max_right _ _)
  · exact w823203.trans (le_max_left _ _)
theorem w421708 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hL4: w 2 ≠ 0)
    {a b c: F} (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) :
    w (jjImpl D δ (b / a) (c / a) - jjImpl D δ (a / c) (b / c)) ≤
      max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c))) := by
  have h := w941026 D hA hL4 (div_ne_zero ha hc) (div_ne_zero hb hc)
  have e1: b / c / (a / c) = b / a := by field_simp
  have e2: 1 / (a / c) = c / a := by field_simp
  rwa [e1, e2] at h
theorem w460946 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ q: F → F} (hA: IsHomogeneousSubalgebraCondition 2 w δ)
    (hF: BoundMaxOfFnData w δ q) (hL4: w 2 ≠ 0) {A B: F} (hL5: A ≠ 0) (hB0: B ≠ 0)
    (hL84: w (subringIdentity D A) < w (jjImpl D δ A B)) (hL108: w (subringIdentity D B) < w (jjImpl D δ A B)) :
    w (natDegreeIdentity D δ q (-A) (-B)) = w (jjImpl D δ A B)^2 := by
  have hj: w (jjImpl D δ (-A) (-B)) = w (jjImpl D δ A B) := by
    have h := w746550 D hA hL4 hL5 hB0
    have hlt: w (jjImpl D δ (-A) (-B) - jjImpl D δ A B) < w (jjImpl D δ A B) := h.trans_lt (max_lt hL84 hL108)
    have: jjImpl D δ (-A) (-B) = jjImpl D δ A B+(jjImpl D δ (-A) (-B) - jjImpl D δ A B) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ hlt]
  have hq: ∀ g: F, g ≠ 0 → w (q g / g^2) ≤ 1 := by
    intro g hg
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hg)))).mpr
      (hF.bound g)
  have hL132: ∀ x: F, w x < w (jjImpl D δ A B) → w x^2 < w (jjImpl D δ A B)^2 := fun x hx =>
    pow_lt_pow_left₀ hx zero_le two_ne_zero
  unfold natDegreeIdentity
  rw [w079390, w079390, add_assoc, add_assoc,
    Valuation.map_add_eq_of_lt_left, map_pow, hj]
  rw [map_pow, hj]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr hL5))).trans_lt (hL132 _ hL108)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr hB0))).trans_lt (hL132 _ hL84)
  · rw [map_mul, sq]
    exact mul_lt_mul'' hL84 hL108 zero_le zero_le
theorem w136269 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (g h: F): w (jjImpl D δ h g) = w (jjImpl D δ g h) := by
  rw [w680209, Valuation.map_neg]
theorem w155018 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hL4: w 2 ≠ 0)
    {a b c: F} (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0)
    (hL234: w (subringIdentity D (a / c)) < w (jjImpl D δ (a / c) (b / c)))
    (hL298: w (subringIdentity D (b / c)) < w (jjImpl D δ (a / c) (b / c))) :
    w (jjImpl D δ (b / a) (c / a)) = w (jjImpl D δ (a / c) (b / c)) := by
  have hlt := (w421708 D hA hL4 ha hb hc).trans_lt (max_lt hL234 hL298)
  have: jjImpl D δ (b / a) (c / a) =
      jjImpl D δ (a / c) (b / c)+(jjImpl D δ (b / a) (c / a) - jjImpl D δ (a / c) (b / c)) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ hlt]
theorem w458085 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hL4: w 2 ≠ 0)
    {u: Fin 4 → F} (hL0: ∀ i, u i ≠ 0) {x y z: Fin 4} (hxy: x ≠ y) (hxz: x ≠ z) (hyz: y ≠ z)
    (hom: ∀ i j, i ≠ j → w (subringIdentity D (u i / u j)) < w (jjImpl D δ (u x / u z) (u y / u z)))
    {x' y' z' : Fin 4} (hx' : x' = x ∨ x' = y ∨ x' = z) (hy' : y' = x ∨ y' = y ∨ y' = z)
    (hz' : z' = x ∨ z' = y ∨ z' = z) (h1: x' ≠ y') (h2: x' ≠ z') (h3: y' ≠ z') :
    w (jjImpl D δ (u x' / u z') (u y' / u z')) = w (jjImpl D δ (u x / u z) (u y / u z)) := by
  have c1: w (jjImpl D δ (u y / u x) (u z / u x)) = w (jjImpl D δ (u x / u z) (u y / u z)) :=
    w155018 D hA hL4 (hL0 x) (hL0 y) (hL0 z) (hom x z hxz) (hom y z hyz)
  have c2: w (jjImpl D δ (u z / u y) (u x / u y)) = w (jjImpl D δ (u x / u z) (u y / u z)) :=
    (w155018 D hA hL4 (hL0 y) (hL0 z) (hL0 x) (by rw [c1]; exact hom y x hxy.symm)
      (by rw [c1]; exact hom z x hxz.symm)).trans c1
  have s0: w (jjImpl D δ (u y / u z) (u x / u z)) = w (jjImpl D δ (u x / u z) (u y / u z)) :=
    w136269 D w δ _ _
  have s1: w (jjImpl D δ (u x / u y) (u z / u y)) = w (jjImpl D δ (u x / u z) (u y / u z)) :=
    (w136269 D w δ _ _).trans c2
  have s2: w (jjImpl D δ (u z / u x) (u y / u x)) = w (jjImpl D δ (u x / u z) (u y / u z)) :=
    (w136269 D w δ _ _).trans c1
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
    rcases hz' with rfl | rfl | rfl <;>
    first | rfl | exact s0 | exact c1 | exact c2 | exact s1 | exact s2 | contradiction
theorem w810784 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (G: F)
    (h: maxWronskianRatio D w u < w ((∏ i, u i)*G^7) / maxCoordinateValuation w u^4) :
    ∀ i j, i ≠ j → w (subringIdentity D (u i / u j)) < w G := by
  intro i j hij
  by_contra hle
  rw [not_lt] at hle
  have hn: 0 < maxCoordinateValuation w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hL0 i)))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))
  have hpp: pp D w u i j ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hP: w (∏ i, u i) ≤ w (u i)*w (u j)*maxCoordinateValuation w u^2 := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have := Finset.prod_le_pow_card ((Finset.univ.erase i).erase j) (fun i => w (u i)) (maxCoordinateValuation w u)
      (fun x _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ x))
    rwa [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
  have h1: w ((∏ i, u i)*G^7) / maxCoordinateValuation w u^4 ≤
      w (u i)*w (u j)*maxCoordinateValuation w u^2*w (subringIdentity D (u i / u j))^7 / maxCoordinateValuation w u^4 := by
    rw [map_mul, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' hP (pow_le_pow_left₀ zero_le hle 7)) zero_le
  have h2: w (u i)*w (u j)*maxCoordinateValuation w u^2*w (subringIdentity D (u i / u j))^7 / maxCoordinateValuation w u^4 =
      pp D w u i j := by
    have := hn.ne'
    unfold pp
    rw [map_mul, map_mul, map_pow]
    field_simp
  exact absurd (hpp.trans_lt (h.trans_le (h1.trans h2.le))) (lt_irrefl _)
theorem w289055 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    {f: Fin 4 → Fin 4} (hf: Function.Bijective f): maxCoordinateValuation w (u ∘ f) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (f i))
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨i', rfl⟩ := hf.2 i
    exact Finset.le_sup (f := fun i => w ((u ∘ f) i)) (Finset.mem_univ i')
theorem w110595 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) {f: Fin 4 → Fin 4}
    (hf: Function.Bijective f): SubMatrixRelEqCases D (u ∘ f) where
  eq := by
    rw [← hu.eq]
    exact hf.sum_comp u
  ne := fun i => hu.ne (f i)
  off := fun i j hij => hu.off (f i) (f j) (hf.1.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    obtain ⟨i', rfl⟩ := hf.2 i
    obtain ⟨j', rfl⟩ := hf.2 j
    exact ⟨i', j', h⟩
theorem w427418 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) {f: Fin 4 → Fin 4}
    (hf: Function.Bijective f) (a b: Fin 4): pp D w (u ∘ f) a b = pp D w u (f a) (f b) := by
  unfold pp
  rw [w289055 w u hf]
  rfl
theorem w207317 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hL0: ∀ i, u i ≠ 0)
    (a b: Fin 4): pp D w u a b = pp D w u b a := by
  unfold pp
  have e: subringIdentity D (u b / u a) = -subringIdentity D (u a / u b) := by
    rw [w752262 D (hL0 b) (hL0 a), w752262 D (hL0 a) (hL0 b)]
    ring
  rw [e, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u b)]
theorem w841393 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) {f: Fin 4 → Fin 4}
    (hf: Function.Bijective f): maxWronskianRatio D w (u ∘ f) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w427418 D w u hf]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (f c.1, f c.2))
  · refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, ha⟩ := hf.2 c.1
    obtain ⟨b, hb⟩ := hf.2 c.2
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ f) c.1 c.2)
      (Finset.mem_univ (a, b))
    refine le_trans (le_of_eq ?_) this
    show pp D w u c.1 c.2 = pp D w (u ∘ f) a b
    rw [w427418 D w u hf, ha, hb]
theorem w498841 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) {f: Fin 4 → Fin 4}
    (hf: Function.Bijective f) :
    pairedWronskianRatio D w (u ∘ f) = max (pp D w u (f 0) (f 1)) (pp D w u (f 2) (f 3)) := by
  unfold pairedWronskianRatio
  rw [w427418 D w u hf, w427418 D w u hf]
theorem w052914: ∀ a b c d: Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
    (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 1 ∧ d = 2) ∨ (c = 2 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
theorem w024964 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hL0: ∀ i, u i ≠ 0)
    (hL3: ¬ NonnegativeMaxNonnegativeCondition D w u) (π: Perm (Fin 4)): ¬ pairedWronskianRatio D w (u ∘ π) < maxWronskianRatio D w u := by
  intro hlt
  have inj := π.injective
  have hj := w052914 (π 0) (π 1) (π 2) (π 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide))
  rw [w498841 D w u π.bijective] at hlt
  have hL164: ∀ a b x y: Fin 4, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
      pp D w u a b = pp D w u x y := by
    rintro a b x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact w207317 D w hL0 _ _
  have t0: pairedWronskianRatio D w (toFunInvFun 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [show toFunInvFun 0 u = u ∘ swap (1: Fin 4) 1 from rfl,
      w498841 D w u (swap (1: Fin 4) 1).bijective]
    simp
  have t1: pairedWronskianRatio D w (toFunInvFun 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [show toFunInvFun 1 u = u ∘ swap (1: Fin 4) 2 from rfl,
      w498841 D w u (swap (1: Fin 4) 2).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne]
  have t2: pairedWronskianRatio D w (toFunInvFun 2 u) = max (pp D w u 0 3) (pp D w u 1 2) := by
    rw [show toFunInvFun 2 u = u ∘ swap (1: Fin 4) 3 from rfl,
      w498841 D w u (swap (1: Fin 4) 3).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne, w207317 D w hL0 2 1]
  apply hL3
  rcases hj with ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ <;>
    rw [hL164 _ _ _ _ hab, hL164 _ _ _ _ hcd] at hlt
  · exact ⟨0, by rw [t0]; exact hlt⟩
  · exact ⟨0, by rw [t0, max_comm]; exact hlt⟩
  · exact ⟨1, by rw [t1]; exact hlt⟩
  · exact ⟨1, by rw [t1, max_comm]; exact hlt⟩
  · exact ⟨2, by rw [t2]; exact hlt⟩
  · exact ⟨2, by rw [t2, max_comm]; exact hlt⟩
theorem w538231 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (l: Fin 4)
    (hl: w (u l) = maxCoordinateValuation w u): ∃ m, m ≠ l ∧ w (u m) = maxCoordinateValuation w u := by
  by_contra h
  push Not at h
  have hlt: ∀ m ∈ Finset.univ.erase l, w (u m) < maxCoordinateValuation w u := by
    intro m hm
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m))
      (h m (Finset.ne_of_mem_erase hm))
  have e: u l = -∑ i ∈ Finset.univ.erase l, u i := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    exact hu.eq
  have h0: maxCoordinateValuation w u ≠ 0 := by
    rw [← hl]
    exact (Valuation.ne_zero_iff w).mpr (hu.ne l)
  have := Valuation.map_sum_lt w h0 hlt
  rw [← Valuation.map_neg, ← e, hl] at this
  exact lt_irrefl _ this
theorem w640558: ∀ k l m: Fin 4, ∃ x, x ≠ k ∧ x ≠ l ∧ x ≠ m := by
  decide
theorem w360760 (σ: Perm (Fin 4)) (y: Fin 4) (hy: y ≠ σ 0) :
    y = σ 1 ∨ y = σ 2 ∨ y = σ 3 := by
  obtain ⟨i, rfl⟩ := σ.surjective y
  fin_cases i <;> simp_all
theorem w611684 {l k x m: Fin 4} (h1: l ≠ k) (h2: l ≠ x) (h3: l ≠ m) (h4: k ≠ x)
    (h5: k ≠ m) (hL16: x ≠ m): Function.Injective ![l, k, x, m] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all
theorem w961014 (hL: Loc) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hw: ∀ g, primrecSucc (w g) = 0)
    (hL10: SubmoduleCondition D w δ q u) (hL3: ¬ NonnegativeMaxNonnegativeCondition D w u) (hO: ¬ ArithmeticLevelSevenCondition w u) :
    ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u := by
  obtain ⟨⟨-, -, hL225, -⟩, -⟩ := hL
  have hL0 := hu.ne
  have hL4: w 2 ≠ 0 := by
    have h: algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    exact (Valuation.ne_zero_iff w).mpr (by rw [← map_ofNat (algebraMap K F) 2]; exact h)
  let J: Fin 4 → F := fun k => jjImpl D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
    ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)
  have hjk: ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) = w ((∏ i, u i)*J k^7) / maxCoordinateValuation w u^4 := by
    intro k
    have hp: ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
    unfold matrixIdentityEqToP
    rw [w289055 w u (swap 0 k).bijective, hp]
  have hL30: maxCoordinateValuation w u ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hL0 0))) ?_)
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  by_contra hcon
  push Not at hcon
  obtain ⟨hL232, w532320⟩ := hcon
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => matrixIdentityEqToP D w δ (u ∘ swap 0 k)) Finset.univ_nonempty
  have hL149: maxWronskianRatio D w u < matrixIdentityEqToP D w δ (u ∘ swap 0 k) := w532320.trans_le (hk hL232 (Finset.mem_univ _))
  have hom := w810784 D w u hL0 (J k) (by rw [← hjk]; exact hL149)
  by_cases hL1: w (u k) = maxCoordinateValuation w u
  · have hL267: (swap (0: Fin 4) k) 0 = k := swap_apply_left 0 k
    have h0: w ((u ∘ swap 0 k) 0) = maxCoordinateValuation w u := by simpa [hL267] using hL1
    have hIs: GamEquivCondition D w δ q (u ∘ swap 0 k) (prodMemF D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) := by
      refine Or.inr ⟨fun i hN => ?_, Or.inl ⟨?_, rfl⟩⟩
      · have := hN.1
        rw [show toFunInvFun i (u ∘ swap 0 k) = u ∘ ((swap (1: Fin 4) i.succ).trans (swap 0 k)) from rfl,
          w841393 D w u ((swap (1: Fin 4) i.succ).trans (swap 0 k)).bijective] at this
        exact w024964 D w hL0 hL3 _ this
      · rw [w289055 w u (swap 0 k).bijective]
        exact h0
    have hL38 := hL10 (swap 0 k) _ hIs
    have hL31: dEqAdd D w δ u = matrixIdentityEqToP D w δ (u ∘ swap 0 k)^14 := by
      rw [dEqAdd, dif_neg hL3]
      congr 1
      apply le_antisymm
      · exact max_le hL149.le (Finset.sup_le fun l _ => hk l (Finset.mem_univ l))
      · exact le_max_of_le_right
          (Finset.le_sup (f := fun l => matrixIdentityEqToP D w δ (u ∘ swap 0 l)) (Finset.mem_univ k))
    have hL220: w (prodMemF D δ q (u ∘ swap 0 k)) = w (J k)^2 := by
      unfold prodMemF
      rw [neg_div, neg_div]
      exact w460946 D hA hF hL4 (div_ne_zero (hL0 _) (hL0 _))
        (div_ne_zero (hL0 _) (hL0 _)) (hom _ _ ((swap 0 k).injective.ne (by decide)))
        (hom _ _ ((swap 0 k).injective.ne (by decide)))
    have hL208: isUnitIffEval w (u ∘ swap 0 k) (prodMemF D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) =
        matrixIdentityEqToP D w δ (u ∘ swap 0 k)^14 := by
      have hp: ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
      rw [hjk k]
      unfold isUnitIffEval
      rw [hp]
      simp only [map_div₀, map_mul, map_pow]
      rw [hL220, h0]
      field_simp
    rw [hL31, hL208] at hL38
    exact lt_irrefl _ hL38
  · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hl' : w (u l) = maxCoordinateValuation w u := hl.symm
    obtain ⟨m, hml, hm⟩ := w538231 hu w l hl'
    have hlk: l ≠ k := fun h => hL1 (h ▸ hl')
    have hL80: m ≠ k := fun h => hL1 (h ▸ hm)
    obtain ⟨x, hxk, hxl, hxm⟩ := w640558 k l m
    have hfi := w611684 hlk hxl.symm hml.symm hxk.symm hL80.symm hxm
    have hf: Function.Bijective ![l, k, x, m] := Finite.injective_iff_bijective.mp hfi
    have cover: ∀ y, y ≠ l → y = k ∨ y = x ∨ y = m := by
      intro y hy
      obtain ⟨i, rfl⟩ := hf.2 y
      fin_cases i <;> simp_all
    have hK: w (u k*jjImpl D δ (u k / u m) (u x / u m)+u l*jjImpl D δ (u l / u m) (u x / u m)) ≤
        w (u m*subringIdentity D (u x / u m)) :=
      (hL225 K F D (u ∘ ![l, k, x, m]) (w110595 hu hf) w δ q h2 hA hF
        (by rw [w289055 w u hf]; exact hm)).1
    have hV: w (jjImpl D δ (u l / u m) (u x / u m)) = w (J k) :=
      w458085 D hA hL4 hL0 (x := (swap 0 k) 1) (y := (swap 0 k) 2) (z := (swap 0 k) 3)
        ((swap 0 k).injective.ne (by decide)) ((swap 0 k).injective.ne (by decide))
        ((swap 0 k).injective.ne (by decide)) hom
        (w360760 (swap 0 k) l (by rw [swap_apply_left]; exact hlk))
        (w360760 (swap 0 k) x (by rw [swap_apply_left]; exact hxk))
        (w360760 (swap 0 k) m (by rw [swap_apply_left]; exact hL80))
        hxl.symm hml.symm hxm
    have hV0: 0 < w (J k) := lt_of_le_of_lt zero_le (hom l m hml.symm)
    have hlt: w (u m*subringIdentity D (u x / u m)) < w (u l*jjImpl D δ (u l / u m) (u x / u m)) := by
      rw [map_mul, map_mul, hm, hl', hV]
      exact mul_lt_mul_of_pos_left (hom x m hxm) (zero_lt_iff.mpr hL30)
    have heq: w (u k*jjImpl D δ (u k / u m) (u x / u m)) =
        w (u l*jjImpl D δ (u l / u m) (u x / u m)) := by
      have h1 := hK.trans_lt hlt
      have e: u k*jjImpl D δ (u k / u m) (u x / u m) = -(u l*jjImpl D δ (u l / u m) (u x / u m)) +
          (u k*jjImpl D δ (u k / u m) (u x / u m)+u l*jjImpl D δ (u l / u m) (u x / u m)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
    have hWV: w (J k) < w (jjImpl D δ (u k / u m) (u x / u m)) := by
      by_contra hle
      rw [not_lt] at hle
      have hk' : w (u k) < maxCoordinateValuation w u :=
        lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)) hL1
      rw [map_mul, map_mul, hl', hV] at heq
      have := (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (mul_lt_mul_of_pos_right hk' hV0)
      rw [heq] at this
      exact lt_irrefl _ this
    have hom' : ∀ i j, i ≠ j → w (subringIdentity D (u i / u j)) <
        w (jjImpl D δ (u k / u m) (u x / u m)) := fun i j h => (hom i j h).trans hWV
    have hL90: ∀ i: Fin 4, i ≠ 0 → (swap 0 l) i ≠ l := fun i hi => by
      rw [← swap_apply_left (0: Fin 4) l]
      exact (swap 0 l).injective.ne hi
    have hL180: w (J l) = w (jjImpl D δ (u k / u m) (u x / u m)) :=
      w458085 D hA hL4 hL0 hxk.symm hL80.symm hxm hom'
        (cover _ (hL90 _ (by decide)))
        (cover _ (hL90 _ (by decide)))
        (cover _ (hL90 _ (by decide)))
        ((swap 0 l).injective.ne (by decide)) ((swap 0 l).injective.ne (by decide))
        ((swap 0 l).injective.ne (by decide))
    have hP: 0 < w (∏ i, u i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => hL0 i))
    have hL240: matrixIdentityEqToP D w δ (u ∘ swap 0 k) < matrixIdentityEqToP D w δ (u ∘ swap 0 l) := by
      rw [hjk, hjk, map_mul, map_mul, map_pow, map_pow, hL180, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hWV zero_le (by norm_num)) hP)
        (zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 4 hL30)))
    exact absurd (hk l (Finset.mem_univ l)) (not_le.mpr hL240)
theorem w588478 {F: Type} [Field F] (w: Valuation F Γ) (h2: w 2 < 1) {x: F}
    {g: Γ} (hx: w x ≤ g) (hg: g ≠ 0): w (2*x) < g := by
  rw [map_mul]
  calc w 2*w x ≤ w 2*g := mul_le_mul_of_nonneg_left hx zero_le
    _ < g := mul_lt_of_lt_one_left (zero_lt_iff.mpr hg) h2
theorem w491054 {a b c: Γ} (h: a*b < a*c): b < c :=
  lt_of_mul_lt_mul_left h zero_le
theorem w170860 {F: Type} [Field F] (w: Valuation F Γ) (h2: w 2 < 1)
    (V: Fin 4 → F) (N: Γ) (hN: N ≠ 0) (hV: ∀ i, w (V i) = N)
    (hs: V 0+V 1+V 2+V 3 = 0) (hL6: w (V 0+V 1) < N) (hL8: w (V 0+V 2) < N)
    (h12: w (V 1+V 2) < N): ∀ i j, w (V i+V j) < N := by
  have hii: ∀ i, w (V i+V i) < N := fun i => by
    rw [← two_mul]; exact w588478 w h2 (hV i).le hN
  have hL9: w (V 0+V 3) < N := by
    rw [show V 0+V 3 = -(V 1+V 2) by linear_combination hs, Valuation.map_neg]; exact h12
  have h13: w (V 1+V 3) < N := by
    rw [show V 1+V 3 = -(V 0+V 2) by linear_combination hs, Valuation.map_neg]; exact hL8
  have h23: w (V 2+V 3) < N := by
    rw [show V 2+V 3 = -(V 0+V 1) by linear_combination hs, Valuation.map_neg]; exact hL6
  have hL107: w (V 1+V 0) < N := by rw [add_comm]; exact hL6
  have hL4: w (V 2+V 0) < N := by rw [add_comm]; exact hL8
  have hL103: w (V 3+V 0) < N := by rw [add_comm]; exact hL9
  have h21: w (V 2+V 1) < N := by rw [add_comm]; exact h12
  have h31: w (V 3+V 1) < N := by rw [add_comm]; exact h13
  have h32: w (V 3+V 2) < N := by rw [add_comm]; exact h23
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hii _ | assumption
theorem w588941 {F: Type} [Field F] (w: Valuation F Γ) (h2: w 2 < 1)
    (V P: Fin 4 → F) (N ε: Γ) (hN: N ≠ 0) (hε: ε ≠ 0) (hV: ∀ i, w (V i) = N)
    (hs: V 0+V 1+V 2+V 3 = 0) (hL48: P 3 = 0)
    (hR1: V 0*P 0+V 1*P 1+V 2*P 2 = 0)
    (hp0: w (P 0) = ε) (hp: ∀ i, w (P i) ≤ ε) (hL40: w (P 1 - P 2+P 0) < ε)
    (hL184: ε ≤ max (w (P 0 - P 1)) (w (P 2 - P 3)))
    (hZ2: ε ≤ max (w (P 0 - P 2)) (w (P 1 - P 3)))
    (hO: ∃ i j, ¬ w (V i+V j) < N) :
    ∃ η, ∀ k l, k ≠ l → w (V k+V l) = N ∧
      w ((P k - P l) - η*(V k+V l)) < w (η*(V k+V l)) := by
  have hL93: N*ε ≠ 0 := mul_ne_zero hN hε
  have hε0: 0 < ε := zero_lt_iff.mpr hε
  have hL98: 0 < N := zero_lt_iff.mpr hN
  have hle: ∀ i j, w (V i+V j) ≤ N := fun i j =>
    Valuation.map_add_le w (hV i).le (hV j).le
  set e := P 1 - P 2+P 0 with he
  have hX: w ((V 1+V 2)*P 2+(V 0+V 1)*P 0) < N*ε := by
    rw [show (V 1+V 2)*P 2+(V 0+V 1)*P 0 = 2*(V 1*P 0) - V 1*e by
      rw [he]; linear_combination hR1]
    refine Valuation.map_sub_lt w (w588478 w h2 ?_ hL93) ?_
    · rw [map_mul, hV, hp0]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left hL40 hL98
  have hL14: ∀ a b: F, w a < N → w b ≤ ε → w (a*b) < N*ε := fun a b ha hb => by
    rw [map_mul]
    calc w a*w b ≤ w a*ε := mul_le_mul_of_nonneg_left hb zero_le
      _ < N*ε := mul_lt_mul_of_pos_right ha hε0
  have hL1: ∀ a b: F, w a = N → w (a*b) < N*ε → w b < ε := fun a b ha h => by
    rw [map_mul, ha] at h; exact w491054 h
  have h12: w (V 1+V 2) = N := by
    refine le_antisymm (hle 1 2) (not_lt.mp fun h12 => ?_)
    have hL6: w (V 0+V 1) < N := by
      have: w ((V 0+V 1)*P 0) < N*ε := by
        rw [show (V 0+V 1)*P 0 =
          ((V 1+V 2)*P 2+(V 0+V 1)*P 0) - (V 1+V 2)*P 2 by ring]
        exact Valuation.map_sub_lt w hX (hL14 _ _ h12 (hp 2))
      rw [map_mul, hp0] at this
      exact lt_of_mul_lt_mul_right this hε0.le
    have hL8: w (V 0+V 2) < N := by
      rw [show V 0+V 2 = (V 0+V 1) - (V 1+V 2)+2*V 2 by ring]
      exact Valuation.map_add_lt w (Valuation.map_sub_lt w hL6 h12)
        (w588478 w h2 (hV 2).le hN)
    obtain ⟨i, j, hij⟩ := hO
    exact hij (w170860 w h2 V N hN hV hs hL6 hL8 h12 i j)
  have hL8: w (V 0+V 2) = N := by
    refine le_antisymm (hle 0 2) (not_lt.mp fun hL8 => ?_)
    have hL64: w (P 2+P 0) < ε := by
      refine hL1 (V 1+V 2) _ h12 ?_
      rw [show (V 1+V 2)*(P 2+P 0) = ((V 1+V 2)*P 2+(V 0+V 1)*P 0)
        - (V 0+V 2)*P 0+2*(V 2*P 0) by ring]
      refine Valuation.map_add_lt w (Valuation.map_sub_lt w hX (hL14 _ _ hL8 (hp 0))) ?_
      exact w588478 w h2 (by rw [map_mul, hV, hp0]) hL93
    have ha: w (P 0 - P 2) < ε := by
      rw [show P 0 - P 2 = (P 2+P 0) - 2*P 2 by ring]
      exact Valuation.map_sub_lt w hL64 (w588478 w h2 (hp 2) hε)
    have hb: w (P 1 - P 3) < ε := by
      rw [hL48, sub_zero, show P 1 = e+(P 2+P 0) - 2*P 0 by rw [he]; ring]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w hL40 hL64)
        (w588478 w h2 (hp 0) hε)
    exact absurd hZ2 (not_le.mpr (max_lt ha hb))
  have hL6: w (V 0+V 1) = N := by
    refine le_antisymm (hle 0 1) (not_lt.mp fun hL6 => ?_)
    have hb: w (P 2) < ε := by
      refine hL1 (V 1+V 2) _ h12 ?_
      rw [show (V 1+V 2)*P 2 =
        ((V 1+V 2)*P 2+(V 0+V 1)*P 0) - (V 0+V 1)*P 0 by ring]
      exact Valuation.map_sub_lt w hX (hL14 _ _ hL6 (hp 0))
    have ha: w (P 0 - P 1) < ε := by
      rw [show P 0 - P 1 = 2*P 0 - e - P 2 by rw [he]; ring]
      exact Valuation.map_sub_lt w
        (Valuation.map_sub_lt w (w588478 w h2 (hp 0) hε) hL40) hb
    exact absurd hL184 (not_le.mpr (max_lt ha (by rw [hL48, sub_zero]; exact hb)))
  have hL9: w (V 0+V 3) = N := by
    rw [show V 0+V 3 = -(V 1+V 2) by linear_combination hs, Valuation.map_neg, h12]
  have h13: w (V 1+V 3) = N := by
    rw [show V 1+V 3 = -(V 0+V 2) by linear_combination hs, Valuation.map_neg, hL8]
  have h23: w (V 2+V 3) = N := by
    rw [show V 2+V 3 = -(V 0+V 1) by linear_combination hs, Valuation.map_neg, hL6]
  have hL266: V 0+V 3 ≠ 0 := by
    intro h; rw [h, map_zero] at hL9; exact hN hL9.symm
  refine ⟨P 0 / (V 0+V 3), ?_⟩
  set η := P 0 / (V 0+V 3) with w978582
  have hL97: P 0 = η*(V 0+V 3) := by rw [w978582, div_mul_cancel₀ _ hL266]
  have hL102: w η*N = ε := by rw [w978582, map_div₀, hL9, hp0, div_mul_cancel₀ _ hN]
  have hL105: ∀ x: F, w x = N → w (2*(η*x)) < ε := fun x hx =>
    w588478 w h2 (by rw [map_mul, hx, hL102]) hε
  have hL116: w ((P 2 - η*(V 2+V 3)) - (P 1 - η*(V 1+V 3))) < ε := by
    rw [show (P 2 - η*(V 2+V 3)) - (P 1 - η*(V 1+V 3)) = -(2*(η*V 2)) - e by
      rw [he]; linear_combination hL97+η*hs]
    exact Valuation.map_sub_lt w (by rw [Valuation.map_neg]; exact hL105 _ (hV 2)) hL40
  have hQ: w (V 0*V 1+V 0*V 2+V 1*V 2) ≤ N*N := by
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_ <;>
      rw [map_mul, hV, hV]
  have hL118: w (P 1 - η*(V 1+V 3)) < ε := by
    refine hL1 (V 1+V 2) _ h12 ?_
    rw [show (V 1+V 2)*(P 1 - η*(V 1+V 3)) =
      2*(η*(V 0*V 1+V 0*V 2+V 1*V 2))
        - V 2*((P 2 - η*(V 2+V 3)) - (P 1 - η*(V 1+V 3))) by
      linear_combination hR1 - V 0*hL97 - η*(V 0+V 1+V 2)*hs]
    refine Valuation.map_sub_lt w (w588478 w h2 ?_ hL93) ?_
    · rw [map_mul]
      calc w η*w (V 0*V 1+V 0*V 2+V 1*V 2) ≤ w η*(N*N) :=
            mul_le_mul_of_nonneg_left hQ zero_le
        _ = N*ε := by rw [← mul_assoc, hL102, mul_comm]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left hL116 hL98
  have hL236: w (P 2 - η*(V 2+V 3)) < ε := by
    rw [show P 2 - η*(V 2+V 3) = (P 1 - η*(V 1+V 3)) +
      ((P 2 - η*(V 2+V 3)) - (P 1 - η*(V 1+V 3))) by ring]
    exact Valuation.map_add_lt w hL118 hL116
  have hd: ∀ k, w (P k - η*(V k+V 3)) < ε := by
    intro k
    fin_cases k
    · show w (P 0 - η*(V 0+V 3)) < ε
      rw [← hL97, sub_self, map_zero]; exact hε0
    · exact hL118
    · exact hL236
    · show w (P 3 - η*(V 3+V 3)) < ε
      rw [hL48, zero_sub, Valuation.map_neg, ← two_mul, mul_left_comm]
      exact hL105 _ (hV 3)
  have hsum: ∀ k l, k ≠ l → w (V k+V l) = N := by
    have hL107: w (V 1+V 0) = N := by rw [add_comm]; exact hL6
    have hL4: w (V 2+V 0) = N := by rw [add_comm]; exact hL8
    have hL103: w (V 3+V 0) = N := by rw [add_comm]; exact hL9
    have h21: w (V 2+V 1) = N := by rw [add_comm]; exact h12
    have h31: w (V 3+V 1) = N := by rw [add_comm]; exact h13
    have h32: w (V 3+V 2) = N := by rw [add_comm]; exact h23
    intro k l hL2
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hL2 | assumption
  intro k l hL2
  refine ⟨hsum k l hL2, ?_⟩
  rw [map_mul, hsum k l hL2, hL102]
  rw [show (P k - P l) - η*(V k+V l) = (P k - η*(V k+V 3)) - (P l - η*(V l+V 3))
    - 2*(η*V l) by ring]
  exact Valuation.map_sub_lt w (Valuation.map_sub_lt w (hd k) (hd l)) (hL105 _ (hV l))
theorem w257385 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul]
  field_simp
theorem w443901 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) (N: Γ)
    (w573381: ∀ i, w (v i) = N): maxCoordinateValuation w v = N := by
  simp only [maxCoordinateValuation, w573381]; exact Finset.sup_const Finset.univ_nonempty N
theorem w940514 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (N: Γ) (hN: N ≠ 0) (w573381: ∀ i, w (v i) = N)
    (i j: Fin 4): pp D w v i j = w (subringIdentity D (v i / v j))^7 := by
  rw [pp, w443901 w v N w573381, map_mul, map_mul, w573381, w573381, Valuation.map_pow, sq,
    mul_div_cancel_left₀ _ (mul_ne_zero hN hN)]
theorem w711141 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (v: Fin 4 → F) (N: Γ) (hN: N ≠ 0)
    (w573381: ∀ i, w (v i) = N): matrixIdentityEqToP D w δ v = w (jjImpl D δ (v 1 / v 3) (v 2 / v 3))^7 := by
  rw [matrixIdentityEqToP, w443901 w v N w573381, map_mul, map_prod, Valuation.map_pow]
  simp only [w573381, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hN)
theorem w557789 {ε a b: Γ} (h: ε ≤ max a b): ε^7 ≤ max (a^7) (b^7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 7)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 7)
theorem w995912 {F: Type} [Field F] (w: Valuation F Γ) (h2: w 2 < 1) {M g: Γ}
    (hM: M ≤ g) (hg: g ≠ 0): w 2*M^2 < g^2 :=
  calc w 2*M^2 ≤ w 2*g^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hM 2) zero_le
    _ < g^2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hg)) h2
theorem w981961 {ε: Γ} (W: Fin 4 → Fin 4 → Γ) (hL107: W 1 0 = W 0 1)
    (hL4: W 2 0 = W 0 2) (hL103: W 3 0 = W 0 3) (h21: W 2 1 = W 1 2) (h31: W 3 1 = W 1 3)
    (h32: W 3 2 = W 2 3) (t0: ε ≤ W 0 1 ∨ ε ≤ W 2 3) (t1: ε ≤ W 0 2 ∨ ε ≤ W 1 3)
    (t2: ε ≤ W 0 3 ∨ ε ≤ W 1 2) (a b c d: Fin 4) (hab: a ≠ b) (hac: a ≠ c) (hL305: a ≠ d)
    (hbc: b ≠ c) (hL306: b ≠ d) (hcd: c ≠ d): ε ≤ W a b ∨ ε ≤ W c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (try simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq,
      not_true_eq_false, hL107, hL4, hL103, h21, h31, h32] at *) <;> tauto
theorem w169296 (hL: Loc) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u)
    (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q)
    (N ε: Γ) (hN: N ≠ 0) (hε: ε ≠ 0) (hL1: ∀ k, w (u k) = N)
    (hmax: ∀ i j, w (subringIdentity D (u i / u j)) ≤ ε)
    (hL69: ∀ i j, i ≠ 3 → j ≠ 3 → w (jjImpl D δ (u i / u 3) (u j / u 3)) ≤ ε)
    (hL67: ∀ σ: Perm (Fin 4), w (prodMemF D δ q (u ∘ σ)) < ε^2) (σ: Perm (Fin 4))
    (hL52: σ 3 = 3) (hσ2: w (subringIdentity D (u (σ 2) / u 3)) = ε) :
    w (subringIdentity D (u (σ 0) / u (σ 1))+subringIdentity D (u (σ 2) / u 3)) < ε := by
  have w573381: ∀ i, w ((u ∘ σ) i) = N := fun i => hL1 _
  have hL178: SubMatrixRelEqCases D (u ∘ σ) := by
    refine ⟨(Equiv.sum_comp σ u).trans hu.eq, fun i => hu.ne _,
      fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
  have hK := (hL.1.2.2.1 K F D (u ∘ σ) hL178 w δ q h2 hA hF
    (by rw [w443901 w _ N w573381]; exact w573381 3)).2
  have hL0: ∀ x: Fin 4, x ≠ 3 → σ x ≠ 3 := fun x hx h =>
    hx (σ.injective (h.trans hL52.symm))
  have hs1: size D w δ ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, hL52]
    exact max_le (hL69 _ _ (hL0 1 (by decide)) (hL0 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hs0: size D w δ ((u ∘ σ) 0 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, hL52]
    exact max_le (hL69 _ _ (hL0 0 (by decide)) (hL0 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hK2 := lt_of_le_of_lt hK (w995912 w h2 (max_le (max_le
    (by rw [w573381]; exact mul_le_mul_of_nonneg_left hs1 zero_le)
    (by rw [w573381]; exact mul_le_mul_of_nonneg_left hs0 zero_le))
    (by rw [map_mul, w573381]; exact mul_le_mul_of_nonneg_left (hmax _ _) zero_le))
    (mul_ne_zero hN hε))
  have hA' : w (prodMemF D δ q (u ∘ σ)) < ε^2 := hL67 σ
  have hB' : w (prodMemF D δ q ((u ∘ σ) ∘ swap 0 1)) < ε^2 := by
    have e: (u ∘ σ) ∘ swap 0 1 = u ∘ ⇑(σ*swap (0: Fin 4) 1: Perm (Fin 4)) := by
      rw [Perm.coe_mul]; rfl
    rw [e]; exact hL67 _
  have hsq: ∀ (x: F) (y: F), w x = N → w y < ε^2 → w (x^2*y) < (N*ε)^2 :=
    fun x y hx hy => by
      rw [map_mul, Valuation.map_pow, hx, mul_pow]
      exact mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr (pow_ne_zero 2 hN))
  have hlt := Valuation.map_sub_lt w (Valuation.map_add_lt w (hsq _ _ (w573381 1) hA')
    (hsq _ _ (w573381 0) hB')) hK2
  rw [sub_sub_cancel] at hlt
  have hom: w (subringIdentity D ((u ∘ σ) 2 / (u ∘ σ) 3)) = ε := by
    simp only [Function.comp_apply, hL52]; exact hσ2
  have hg: gam D (u ∘ σ) = subringIdentity D (u (σ 0) / u (σ 1))+subringIdentity D (u (σ 2) / u 3) := by
    simp only [gam, Function.comp_apply, hL52]
  rw [map_mul, map_mul, map_mul, w573381, w573381, hom, hg,
    show (N*ε)^2 = N*N*ε*ε by rw [mul_pow, sq, sq, ← mul_assoc]] at hlt
  exact w491054 hlt
theorem w670260 (hL: Loc) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hw: ∀ g, primrecSucc (w g) = 0)
    (hL10: SubmoduleCondition D w δ q u) (hL3: ¬ NonnegativeMaxNonnegativeCondition D w u) (hO: ¬ ArithmeticLevelSevenCondition w u)
    (hL7: ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u) (hL1: ∀ k, w (u k) = maxCoordinateValuation w u) :
    ∃ η, DepTauCardDepData D w u η := by
  set N := maxCoordinateValuation w u with w902749
  have hN: N ≠ 0 := by rw [← hL1 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hL98: 0 < N := zero_lt_iff.mpr hN
  have w902724: ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i) - subringIdentity D (u j) := fun i j =>
    w257385 D (hu.ne i) (hu.ne j)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => w (subringIdentity D (u i / u 3))) Finset.univ_nonempty
  set ε := w (subringIdentity D (u m / u 3)) with w262948
  have hmax: ∀ i j, w (subringIdentity D (u i / u j)) ≤ ε := by
    intro i j
    rw [show subringIdentity D (u i / u j) = subringIdentity D (u i / u 3) - subringIdentity D (u j / u 3) by
      rw [w902724, w902724, w902724]; ring]
    exact Valuation.map_sub_le w (hm i (Finset.mem_univ _)) (hm j (Finset.mem_univ _))
  have hL62: ∀ σ: Perm (Fin 4), ∀ i, w ((u ∘ σ) i) = N := fun σ i => hL1 _
  have hpp: ∀ v: Fin 4 → F, (∀ i, w (v i) = N) →
      ∀ i j, pp D w v i j = w (subringIdentity D (v i / v j))^7 :=
    fun v w573381 => w940514 D w v N hN w573381
  have hL124: ∀ σ: Perm (Fin 4), maxWronskianRatio D w (u ∘ σ) ≤ ε^7 := fun σ =>
    Finset.sup_le fun c _ => by
      rw [hpp _ (hL62 σ)]; exact pow_le_pow_left₀ zero_le (hmax _ _) 7
  have hep: maxWronskianRatio D w u = ε^7 := by
    apply le_antisymm (hL124 1)
    rw [w262948, ← hpp u hL1 m 3]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (m, 3))
  have hL31: dEqAdd D w δ u = (ε^7)^14 := by
    unfold dEqAdd; rw [dif_neg hL3, max_eq_left (Finset.sup_le fun k _ => hL7 k), hep]
  have hε: ε ≠ 0 := by
    intro h
    have := (hL.2.1 K F D u hu w δ q h2 hA hF).1
    rw [hL31, h] at this; simp at this
  have hε0: 0 < ε := zero_lt_iff.mpr hε
  have hL239: ∀ i: Fin 3, ε ≤ max (w (subringIdentity D (u (swap 1 i.succ 0) / u (swap 1 i.succ 1))))
      (w (subringIdentity D (u (swap 1 i.succ 2) / u (swap 1 i.succ 3)))) := by
    intro i
    have h := not_lt.mp fun h => hL3 ⟨i, h⟩
    have w573381: ∀ j, w (toFunInvFun i u j) = N := fun j => hL1 _
    rw [pairedWronskianRatio, hpp _ w573381, hpp _ w573381, hep] at h
    by_contra hc
    push Not at hc
    have := max_lt
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hc) zero_le (by norm_num: 7 ≠ 0))
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hc) zero_le (by norm_num: 7 ≠ 0))
    exact absurd h (not_le.mpr this)
  have hL24: ∀ a b, w (subringIdentity D (u a / u b)) = w (subringIdentity D (u b / u a)) := fun a b => by
    rw [w902724, w902724, Valuation.map_sub_swap]
  have hL91: ∀ (i: Fin 3) (a b c d: Fin 4), swap 1 i.succ 0 = a → swap 1 i.succ 1 = b →
      swap 1 i.succ 2 = c → swap 1 i.succ 3 = d →
      ε ≤ w (subringIdentity D (u a / u b)) ∨ ε ≤ w (subringIdentity D (u c / u d)) := by
    intro i a b c d ha hb hc hd
    have := hL239 i
    rw [ha, hb, hc, hd] at this
    exact le_max_iff.mp this
  have hL20: ∀ a b c d: Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (subringIdentity D (u a / u b))) (w (subringIdentity D (u c / u d))) := fun a b c d h1 h2 h3 h4 h5 hL16 =>
    le_max_iff.mpr (w981961 (fun a b => w (subringIdentity D (u a / u b))) (hL24 1 0) (hL24 2 0)
      (hL24 3 0) (hL24 2 1) (hL24 3 1) (hL24 3 2) (hL91 0 0 1 2 3 (by decide) (by decide)
        (by decide) (by decide))
      (hL91 1 0 2 1 3 (by decide) (by decide) (by decide) (by decide))
      (by
        have h := hL91 2 0 3 2 1 (by decide) (by decide) (by decide) (by decide)
        rwa [hL24 2 1] at h)
      a b c d h1 h2 h3 h4 h5 hL16)
  have hL272: ∀ σ: Perm (Fin 4), ∀ i: Fin 3, ¬ CondSuccCondition D w (toFunInvFun i (u ∘ σ)) := by
    intro σ i w271105
    have w573381: ∀ j, w (toFunInvFun i (u ∘ σ) j) = N := fun j => hL1 _
    have h1 := w271105.1
    rw [pairedWronskianRatio, hpp _ w573381, hpp _ w573381] at h1
    have h2' : maxWronskianRatio D w (toFunInvFun i (u ∘ σ)) ≤ ε^7 := hL124 ((swap 1 i.succ).trans σ)
    set π: Perm (Fin 4) := (swap 1 i.succ).trans σ with hπ
    have hp := hL20 (π 0) (π 1) (π 2) (π 3) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
    exact absurd (h1.trans_le h2') (not_lt.mpr (w557789 hp))
  have hL67: ∀ σ: Perm (Fin 4), w (prodMemF D δ q (u ∘ σ)) < ε^2 := by
    intro σ
    have hL38 := hL10 σ (prodMemF D δ q (u ∘ σ) / (u ∘ σ) 0)
      (Or.inr ⟨hL272 σ, Or.inl ⟨by rw [w443901 w _ N (hL62 σ)]; exact hL62 σ 0, rfl⟩⟩)
    have hx: w ((∏ i, (u ∘ σ) i)^2*(prodMemF D δ q (u ∘ σ) / (u ∘ σ) 0)^7 / (u ∘ σ) 0)
        = w (prodMemF D δ q (u ∘ σ))^7 := by
      rw [map_div₀, map_mul, Valuation.map_pow, Valuation.map_pow, map_prod, map_div₀]
      simp only [hL62 σ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
    have e1: (w (prodMemF D δ q (u ∘ σ))^7)^7 = w (prodMemF D δ q (u ∘ σ))^49 := by
      rw [← pow_mul]
    have e2: (ε^7)^14 = (ε^2)^49 := by rw [← pow_mul, ← pow_mul]
    rw [hL31, isUnitIffEval, hx, e1, e2] at hL38
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hL38
  have hL101: ∀ k, w (jjImpl D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ ε := by
    intro k
    have h := hL7 k
    rw [w711141 D w δ (u ∘ swap 0 k) N hN (fun i => hL1 _), hep] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hL96: ∀ g h, jjImpl D δ h g = - jjImpl D δ g h := by
    intro g h; simp only [jjImpl, symbol]; ring
  have hL69: ∀ i j, i ≠ 3 → j ≠ 3 → w (jjImpl D δ (u i / u 3) (u j / u 3)) ≤ ε := by
    have a0: w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ≤ ε := hL101 0 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a1: w (jjImpl D δ (u 0 / u 3) (u 2 / u 3)) ≤ ε := hL101 1 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a2: w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ ε := hL101 2 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have hL89: w (jjImpl D δ (u 2 / u 3) (u 1 / u 3)) ≤ ε := by rwa [hL96, Valuation.map_neg]
    have w747348: w (jjImpl D δ (u 2 / u 3) (u 0 / u 3)) ≤ ε := by rwa [hL96, Valuation.map_neg]
    have hL252: w (jjImpl D δ (u 0 / u 3) (u 1 / u 3)) ≤ ε := by rwa [hL96, Valuation.map_neg]
    have hd: ∀ g, w (jjImpl D δ g g) ≤ ε := fun g => by simp [jjImpl, symbol]
    have d0 := hd (u 0 / u 3)
    have d1 := hd (u 1 / u 3)
    have d2 := hd (u 2 / u 3)
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first | assumption | (simp at hi; done) | (simp at hj; done)
  have hL85 := w169296 hL D u hu w δ q h2 hA hF N ε hN hε hL1 hmax hL69 hL67
  have hL183: m ≠ 3 := by
    rintro rfl; apply hε; rw [w262948, div_self (hu.ne 3)]; simp [subringIdentity]
  obtain ⟨τ, w363802, w551961, hL37⟩ : ∃ τ: Perm (Fin 4), τ 3 = 3 ∧ τ 0 = m ∧ ∀ x, τ (τ x) = x :=
    ⟨swap 0 m, swap_apply_of_ne_of_ne (by decide) (Ne.symm hL183), swap_apply_left 0 m,
      swap_apply_self 0 m⟩
  have hL199: ∀ i, w ((u ∘ τ) i) = N := fun i => hL1 _
  have hs: (u ∘ τ) 0+(u ∘ τ) 1+(u ∘ τ) 2+(u ∘ τ) 3 = 0 := by
    rw [← Fin.sum_univ_four]; exact (Equiv.sum_comp τ u).trans hu.eq
  have hL60: ∀ k, subringIdentity D ((u ∘ τ) k / (u ∘ τ) 3) = subringIdentity D ((u ∘ τ) k) - subringIdentity D ((u ∘ τ) 3) :=
    fun k => w902724 (τ k) (τ 3)
  have hL48: subringIdentity D ((u ∘ τ) 3 / (u ∘ τ) 3) = 0 := by rw [hL60, sub_self]
  have hR1: (u ∘ τ) 0*subringIdentity D ((u ∘ τ) 0 / (u ∘ τ) 3)+(u ∘ τ) 1*subringIdentity D ((u ∘ τ) 1 / (u ∘ τ) 3)
      + (u ∘ τ) 2*subringIdentity D ((u ∘ τ) 2 / (u ∘ τ) 3) = 0 := by
    have hL72: ∀ k, (u ∘ τ) k*subringIdentity D ((u ∘ τ) k) = D ((u ∘ τ) k) := fun k => by
      rw [subringIdentity, mul_div_cancel₀ _ (show (u ∘ τ) k ≠ 0 from hu.ne _)]
    have hD: D ((u ∘ τ) 0)+D ((u ∘ τ) 1)+D ((u ∘ τ) 2)+D ((u ∘ τ) 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    rw [hL60, hL60, hL60]
    linear_combination hL72 0+hL72 1+hL72 2+hD - subringIdentity D ((u ∘ τ) 3)*hs+hL72 3
  have hp0: w (subringIdentity D ((u ∘ τ) 0 / (u ∘ τ) 3)) = ε := by
    simp only [Function.comp_apply, w551961, w363802]
    exact w262948.symm
  have hL40: w (subringIdentity D ((u ∘ τ) 1 / (u ∘ τ) 3) - subringIdentity D ((u ∘ τ) 2 / (u ∘ τ) 3)
      + subringIdentity D ((u ∘ τ) 0 / (u ∘ τ) 3)) < ε := by
    have hL284: (swap (0: Fin 4) 1*swap 1 2: Perm (Fin 4)) 0 = 1 := by decide
    have hL215: (swap (0: Fin 4) 1*swap 1 2: Perm (Fin 4)) 1 = 2 := by decide
    have hL140: (swap (0: Fin 4) 1*swap 1 2: Perm (Fin 4)) 2 = 0 := by decide
    have hL189: (swap (0: Fin 4) 1*swap 1 2: Perm (Fin 4)) 3 = 3 := by decide
    have h := hL85 (τ*(swap 0 1*swap 1 2)) (by rw [Perm.mul_apply, hL189, w363802])
      (by rw [Perm.mul_apply, hL140, w551961])
    simp only [Perm.mul_apply, hL284, hL215, hL140, w551961] at h
    have e: subringIdentity D ((u ∘ τ) 1 / (u ∘ τ) 3) - subringIdentity D ((u ∘ τ) 2 / (u ∘ τ) 3)
        + subringIdentity D ((u ∘ τ) 0 / (u ∘ τ) 3) = subringIdentity D (u (τ 1) / u (τ 2))+subringIdentity D (u m / u 3) := by
      simp only [Function.comp_apply, w551961, w363802, w902724]; ring
    rw [e]; exact h
  have hZ' : ∀ a b c d: Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (subringIdentity D ((u ∘ τ) a / (u ∘ τ) 3) - subringIdentity D ((u ∘ τ) b / (u ∘ τ) 3)))
        (w (subringIdentity D ((u ∘ τ) c / (u ∘ τ) 3) - subringIdentity D ((u ∘ τ) d / (u ∘ τ) 3))) := by
    intro a b c d h1 h2 h3 h4 h5 hL16
    have := hL20 (τ a) (τ b) (τ c) (τ d) (τ.injective.ne h1) (τ.injective.ne h2)
      (τ.injective.ne h3) (τ.injective.ne h4) (τ.injective.ne h5) (τ.injective.ne hL16)
    simp only [Function.comp_apply, w902724] at this ⊢
    simpa only [sub_sub_sub_cancel_right] using this
  have hL238: ∃ i j, ¬ w ((u ∘ τ) i+(u ∘ τ) j) < N := by
    by_contra hc
    push Not at hc
    apply hO
    intro i j
    have := hc (τ i) (τ j)
    simpa only [Function.comp_apply, hL37] using this
  obtain ⟨η, hη⟩ := w588941 w h2 (u ∘ τ) (fun k => subringIdentity D ((u ∘ τ) k / (u ∘ τ) 3)) N ε
    hN hε hL199 hs hL48 hR1 hp0 (fun i => hmax _ _) hL40
    (hZ' 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hZ' 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hL238
  refine ⟨η, ?_⟩
  unfold DepTauCardDepData
  refine ⟨fun k hk => ?_, fun k l hL2 _ _ => ?_, fun k l _ h => ?_⟩
  · have := (hη (τ 0) (τ k) (τ.injective.ne (Ne.symm hk))).1
    simpa only [Function.comp_apply, hL37] using this
  · have := (hη (τ k) (τ l) (τ.injective.ne hL2)).2
    simp only [Function.comp_apply, hL37] at this
    rwa [w902724 k, w902724 l, sub_sub_sub_cancel_right, ← w902724 k l] at this
  · exfalso
    rcases h with h | h <;> exact absurd (hL1 _) (ne_of_lt h)
theorem w038667 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (k l: Fin 4): pp D w u k l = pp D w u l k := by
  have h: subringIdentity D (u l / u k) = -subringIdentity D (u k / u l) := by
    have hk := hu k
    have hl := hu l
    simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring
  rw [pp, pp, h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u k) (u l)]
theorem w862267 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hsum: ∑ i, u i = 0) (a: Fin 4) (hL1: ∀ k, k ≠ a → w (u k) = maxCoordinateValuation w u)
    (ha: w (u a) < maxCoordinateValuation w u) (k: Fin 4) (hk: k ≠ 0): w (u 0+u k) = maxCoordinateValuation w u := by
  have h4: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have key: ∀ x y, w x < maxCoordinateValuation w u → w y = maxCoordinateValuation w u → w (x+y) = maxCoordinateValuation w u := fun x y hx hy =>
    (w.map_add_eq_of_lt_right (hy ▸ hx)).trans hy
  have hL95: ∀ x y z, x = -(y+z) → w y < maxCoordinateValuation w u → w z = maxCoordinateValuation w u → w x = maxCoordinateValuation w u := by
    intro x y z h hy hz
    rw [h, Valuation.map_neg]
    exact key y z hy hz
  have hL154: ∀ k: Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hL154 k with rfl | rfl | rfl | rfl <;> rcases hL154 a with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hk
    | exact key _ _ ha (hL1 _ (by decide))
    | (rw [add_comm]; exact key _ _ ha (hL1 _ (by decide)))
    | exact hL95 _ _ (u 3) (by linear_combination h4) ha (hL1 3 (by decide))
    | exact hL95 _ _ (u 2) (by linear_combination h4) ha (hL1 2 (by decide))
    | exact hL95 _ _ (u 1) (by linear_combination h4) ha (hL1 1 (by decide))
theorem w535606 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (h2: w 2 < 1) (x: Fin 4 → F) (N: Γ)
    (hx: x 0+x 1+x 2+x 3 = 0) (hL0: ∀ i, x i ≠ 0)
    (h0: w (x 0) < N) (h1: w (x 1) = N) (h2' : w (x 2) = N) (h3: w (x 3) = N)
    (hM: subringIdentity D (x 1 / x 2) ≠ 0)
    (hp: w (x 0*subringIdentity D (x 0 / x 3)) < N*w (subringIdentity D (x 1 / x 2))) :
    ∀ i j: Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      w (subringIdentity D (x i / x j) - subringIdentity D (x 1 / x 2) / (x 1+x 2)*(x i+x j)) <
        w (subringIdentity D (x 1 / x 2) / (x 1+x 2)*(x i+x j)) := by
  set f: Fin 4 → F := fun i => D (x i) / x i with w388461
  have hom: ∀ i j, subringIdentity D (x i / x j) = f i - f j := by
    intro i j
    have hi := hL0 i
    have hj := hL0 j
    simp only [subringIdentity, w388461, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf: ∀ i, x i*f i = D (x i) := fun i => by
    simp only [w388461]
    field_simp [hL0 i]
  have hf: x 0*f 0+x 1*f 1+x 2*f 2+x 3*f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN: N ≠ 0 := by
    rw [← h1]
    simpa using hL0 1
  have hL17: 0 < N := pos_iff_ne_zero.mpr hN
  simp only [hom] at hM hp
  have hL167: 0 < w (f 1 - f 2) := pos_iff_ne_zero.mpr (by simpa using hM)
  have hNM: 0 < N*w (f 1 - f 2) := mul_pos hL17 hL167
  have hL18: ∀ g, w g ≤ N*w (f 1 - f 2) → w (2*g) < N*w (f 1 - f 2) := by
    intro g hg
    rw [map_mul]
    calc w 2*w g ≤ w 2*(N*w (f 1 - f 2)) := by gcongr
      _ < 1*(N*w (f 1 - f 2)) := mul_lt_mul_of_pos_right h2 hNM
      _ = _ := one_mul _
  have hsum: ∀ y z, w y = N → w z < N → w (y+z) = N := fun y z hy hz =>
    (w.map_add_eq_of_lt_left (hy ▸ hz)).trans hy
  have hs: ∀ i j y z, x i+x j = -(y+z) → w y = N → w z < N → w (x i+x j) = N := by
    intro i j y z h hy hz
    rw [h, Valuation.map_neg]
    exact hsum y z hy hz
  have h12: w (x 1+x 2) = N := hs 1 2 (x 3) (x 0) (by linear_combination hx) h3 h0
  have h13: w (x 1+x 3) = N := hs 1 3 (x 2) (x 0) (by linear_combination hx) h2' h0
  have h23: w (x 2+x 3) = N := hs 2 3 (x 1) (x 0) (by linear_combination hx) h1 h0
  have hL303: x 1+x 2 ≠ 0 := by
    intro h
    rw [h, map_zero] at h12
    exact hN h12.symm
  have hL92: ∀ a b, w a < N*w (f 1 - f 2) → w b < N*w (f 1 - f 2) →
      w (a - b) < N*w (f 1 - f 2) := fun a b ha hb => by
    rw [sub_eq_add_neg]
    exact w.map_add_lt ha (by rwa [Valuation.map_neg])
  have hL166: ∀ a b, w a < N*w (f 1 - f 2) → w b < N*w (f 1 - f 2) →
      w (a+b) < N*w (f 1 - f 2) := fun a b ha hb => w.map_add_lt ha hb
  have hA: w (x 0*(f 1 - f 2) - x 0*(f 0 - f 3)) < N*w (f 1 - f 2) := by
    refine hL92 _ _ ?_ hp
    rw [map_mul]
    exact mul_lt_mul_of_pos_right h0 hL167
  have hle: ∀ y, w y = N → w ((f 1 - f 2)*y) ≤ N*w (f 1 - f 2) := fun y hy => by
    rw [map_mul, hy, mul_comm]
  have hL135: w (x 2*(f 1 - f 2)) ≤ N*w (f 1 - f 2) := by
    rw [mul_comm]
    exact hle _ h2'
  have key: ∀ i j, w (x i+x j) = N → ∀ E, (f i - f j)*(x 1+x 2) -
      (f 1 - f 2)*(x i+x j) = E → w E < N*w (f 1 - f 2) →
      w (f i - f j - (f 1 - f 2) / (x 1+x 2)*(x i+x j)) <
        w ((f 1 - f 2) / (x 1+x 2)*(x i+x j)) := by
    intro i j hij E hE w076789
    have hT: f i - f j - (f 1 - f 2) / (x 1+x 2)*(x i+x j) = E / (x 1+x 2) := by
      rw [← hE]
      field_simp
    rw [hT, map_div₀, map_mul, map_div₀, h12, hij, div_mul_cancel₀ _ hN, div_lt_iff₀ hL17,
      mul_comm]
    exact w076789
  have hc: ∀ i: Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j hi hj hij
  simp only [hom]
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hij | skip
  ·
    refine key 1 2 h12 0 (by ring) ?_
    rw [map_zero]
    exact hNM
  ·
    refine key 1 3 h13 _ (by linear_combination hf+(-f 1+f 2 - f 3)*hx)
      (hL166 _ _ hA (hL18 _ hL135))
  ·
    have e: x 2+x 1 = x 1+x 2 := add_comm _ _
    refine key 2 1 (e ▸ h12) (-(2*((f 1 - f 2)*(x 1+x 2)))) (by ring) ?_
    rw [Valuation.map_neg]
    exact hL18 _ (hle _ h12)
  ·
    exact key 2 3 h23 _ (by linear_combination hf+(-f 1+f 2 - f 3)*hx) hA
  ·
    have e: x 3+x 1 = x 1+x 3 := add_comm _ _
    refine key 3 1 (e ▸ h13)
      (-(x 0*(f 1 - f 2) - x 0*(f 0 - f 3)+2*(x 2*(f 1 - f 2))) -
        2*((f 1 - f 2)*(x 1+x 3)))
      (by linear_combination -hf+(f 1 - f 2+f 3)*hx) ?_
    refine hL92 _ _ ?_ (hL18 _ (hle _ h13))
    rw [Valuation.map_neg]
    exact hL166 _ _ hA (hL18 _ hL135)
  ·
    have e: x 3+x 2 = x 2+x 3 := add_comm _ _
    refine key 3 2 (e ▸ h23)
      (-(x 0*(f 1 - f 2) - x 0*(f 0 - f 3)) - 2*((f 1 - f 2)*(x 2+x 3)))
      (by linear_combination -hf+(f 1 - f 2+f 3)*hx) ?_
    refine hL92 _ _ ?_ (hL18 _ (hle _ h23))
    rw [Valuation.map_neg]
    exact hA
theorem w334902 {s X N M: Γ} (hs: s < N) (h: s*X^7 < N*M^7) :
    s*X < N*M := by
  by_contra hc
  rw [not_lt] at hc
  have hN: 0 < N := lt_of_le_of_lt zero_le hs
  have h1: (N*M)^7 ≤ s^6*(s*X^7) := by
    calc (N*M)^7 ≤ (s*X)^7 := pow_le_pow_left' hc 7
      _ = s^6*(s*X^7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2: s^6*(s*X^7) ≤ N^6*(s*X^7) :=
    mul_le_mul' (pow_le_pow_left' hs.le 6) le_rfl
  have h3: N^6*(s*X^7) < N^6*(N*M^7) := mul_lt_mul_of_pos_left h (pow_pos hN 6)
  have h4: N^6*(N*M^7) = (N*M)^7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
  exact lt_irrefl _ (h4 ▸ h1.trans_lt (h2.trans_lt h3))
theorem w699026: ∀ a b c d x: Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → x = a ∨ x = b ∨ x = c ∨ x = d := by
  decide
theorem w961972: ∀ a: Fin 4, ∃ b c: Fin 4, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  decide
theorem w493551: ∀ a b c: Fin 4, b ≠ a → c ≠ a → b ≠ c →
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide
theorem w223889 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (k: Fin 4) :
    pp D w u k k = 0 := by
  simp [pp, subringIdentity, div_self (hu k)]
theorem w249310 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (h2: w 2 < 1) (a: Fin 4)
    (hL1: ∀ k, k ≠ a → w (u k) = maxCoordinateValuation w u) (ha: w (u a) < maxCoordinateValuation w u)
    (hp: ∀ j, j ≠ a → pp D w u a j < maxWronskianRatio D w u) :
    ∃ η, ∀ k l: Fin 4, k ≠ l → w (u k) = maxCoordinateValuation w u → w (u l) = maxCoordinateValuation w u →
      w (subringIdentity D (u k / u l) - η*(u k+u l)) < w (η*(u k+u l)) := by
  have hL0 := hu.ne
  have hN: maxCoordinateValuation w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le ha)
  have hL17: 0 < maxCoordinateValuation w u := pos_iff_ne_zero.mpr hN
  have hsn: (Finset.univ.filter fun p: Fin 4 × Fin 4 =>
      p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2).Nonempty := by
    obtain ⟨hL89, c0, h1, h2, h3⟩ := w961972 a
    exact ⟨(hL89, c0), by simp [h1, h2, h3]⟩
  obtain ⟨⟨b, c⟩, hbc, hmax⟩ := Finset.exists_max_image _
    (fun p: Fin 4 × Fin 4 => w (subringIdentity D (u p.1 / u p.2))) hsn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbc hmax
  obtain ⟨hba, hca, hbc⟩ := hbc
  obtain ⟨d, hda, hdb, hdc⟩ := w493551 a b c hba hca hbc
  have hep: 0 < maxWronskianRatio D w u := by
    obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
    have hL43: subringIdentity D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hL0 i) (hL0 j))
    have hpp: pp D w u i j ≠ 0 := by
      rw [pp]
      exact div_ne_zero ((w.ne_zero_iff).mpr
        (mul_ne_zero (mul_ne_zero (hL0 i) (hL0 j)) (pow_ne_zero 7 hL43))) (pow_ne_zero 2 hN)
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
      (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hij' : maxWronskianRatio D w u = pp D w u i j := hij
  have hia: i ≠ a := by
    rintro rfl
    by_cases hj: j = i
    · subst hj
      rw [w223889 D w u hL0] at hij'
      exact hep.ne' hij'
    · exact (hp j hj).ne hij'.symm
  have hL119: j ≠ a := by
    rintro rfl
    rw [w038667 D w u hL0] at hij'
    exact (hp i hia).ne hij'.symm
  have hii: i ≠ j := by
    rintro rfl
    rw [w223889 D w u hL0] at hij'
    exact hep.ne' hij'
  have hfp: ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (subringIdentity D (u k / u l))^7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, hL1 k hk, hL1 l hl, ← pow_two, mul_div_cancel_left₀ _
      (pow_ne_zero 2 hN)]
  have hle: maxWronskianRatio D w u ≤ w (subringIdentity D (u b / u c))^7 := by
    rw [hij', hfp i j hia hL119]
    exact pow_le_pow_left' (hmax (i, j) ⟨hia, hL119, hii⟩) 7
  have hM: subringIdentity D (u b / u c) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num)] at hle
    exact hep.ne' (le_antisymm hle zero_le)
  have hsum: u a+u b+u c+u d = 0 := by
    have hU: (Finset.univ: Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact w699026 a b c d x hba hca hda hbc hdb.symm hdc.symm
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hba.symm, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hbc, hdb.symm]), Finset.sum_insert (by simp [hdc.symm]),
      Finset.sum_singleton] at this
    linear_combination this
  have hpd: w (u a*subringIdentity D (u a / u d)) < maxCoordinateValuation w u*w (subringIdentity D (u b / u c)) := by
    have h1 := (hp d hda).trans_le hle
    rw [pp, map_mul, map_mul, map_pow, hL1 d hda, div_lt_iff₀ (pow_pos hL17 2)] at h1
    rw [map_mul]
    refine w334902 ha ?_
    refine (mul_lt_mul_iff_of_pos_right hL17).mp ?_
    calc w (u a)*w (subringIdentity D (u a / u d))^7*maxCoordinateValuation w u
        = w (u a)*maxCoordinateValuation w u*w (subringIdentity D (u a / u d))^7 := by
          ac_rfl
      _ < w (subringIdentity D (u b / u c))^7*maxCoordinateValuation w u^2 := h1
      _ = maxCoordinateValuation w u*w (subringIdentity D (u b / u c))^7*maxCoordinateValuation w u := by
          rw [pow_two]
          ac_rfl
  have core := w535606 D w h2 ![u a, u b, u c, u d] (maxCoordinateValuation w u) hsum
    (fun i => by fin_cases i <;> simp [hL0]) ha (hL1 b hba) (hL1 c hca) (hL1 d hda)
    hM hpd
  refine ⟨subringIdentity D (u b / u c) / (u b+u c), fun k l hL2 hk hl => ?_⟩
  have hka: k ≠ a := fun h => (h ▸ ha).ne hk
  have hla: l ≠ a := fun h => (h ▸ ha).ne hl
  rcases w699026 a b c d k hba hca hda hbc hdb.symm hdc.symm with hk | hk | hk | hk <;>
    rcases w699026 a b c d l hba hca hda hbc hdb.symm hdc.symm with
      hl | hl | hl | hl <;>
    first
    | exact absurd hk hka
    | exact absurd hl hla
    | exact absurd (hk.trans hl.symm) hL2
    | (rw [hk, hl]; simpa using core 1 2 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 1 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 2 (by decide) (by decide) (by decide))
theorem w183778 {s N Y Z: Γ} (hs: s < N) (hL3: 0 < s*Z^7)
    (h: N*Y ≤ s*Z): N*Y^7 < s*Z^7 := by
  have hN: 0 < N := lt_of_le_of_lt zero_le hs
  have hL16: s^6 < N^6 := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mpr hs
  have h1: N^6*(N*Y^7) ≤ s^6*(s*Z^7) := by
    calc N^6*(N*Y^7) = (N*Y)^7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
      _ ≤ (s*Z)^7 := pow_le_pow_left' h 7
      _ = s^6*(s*Z^7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2: s^6*(s*Z^7) < N^6*(s*Z^7) := mul_lt_mul_of_pos_right hL16 hL3
  exact lt_of_mul_lt_mul_left (h1.trans_lt h2) zero_le
theorem w167692 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (x: Fin 4 → F) (N E: Γ)
    (hx: x 0+x 1+x 2+x 3 = 0) (hL0: ∀ i, x i ≠ 0)
    (h0: w (x 0) < N) (h1: w (x 1) < N) (h2: w (x 2) = N) (h3: w (x 3) = N)
    (hE: 0 < E) (hle: ∀ i j, w (x i*x j*subringIdentity D (x i / x j)^7) ≤ E*N^2) :
    w (x 0*x 1*subringIdentity D (x 0 / x 1)^7) < E*N^2 ∧
      w (x 2*x 3*subringIdentity D (x 2 / x 3)^7) < E*N^2 := by
  set f: Fin 4 → F := fun i => D (x i) / x i with w388461
  have hom: ∀ i j, subringIdentity D (x i / x j) = f i - f j := by
    intro i j
    have hi := hL0 i
    have hj := hL0 j
    simp only [subringIdentity, w388461, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf: ∀ i, x i*f i = D (x i) := fun i => by
    simp only [w388461]
    field_simp [hL0 i]
  have hf: x 0*f 0+x 1*f 1+x 2*f 2+x 3*f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN: 0 < N := lt_of_le_of_lt zero_le h0
  have hL147: 0 < E*N^2 := mul_pos hE (pow_pos hN 2)
  have hrel: x 3*(f 3 - f 2) = -(x 0*(f 0 - f 2)+x 1*(f 1 - f 2)) := by
    linear_combination hf - f 2*hx
  have hL123: ∀ t: Fin 4, w (x t*x 2*subringIdentity D (x t / x 2)^7) =
      w (x t)*N*w (f t - f 2)^7 := fun t => by
    rw [hom, map_mul, map_mul, map_pow, h2]
  simp only [hom] at hle ⊢
  constructor
  ·
    have hsub: f 0 - f 1 = (f 0 - f 2) - (f 1 - f 2) := by ring
    have hL28: w (f 0 - f 1) ≤ max (w (f 0 - f 2)) (w (f 1 - f 2)) := by
      rw [hsub, sub_eq_add_neg]
      refine (w.map_add _ _).trans ?_
      rw [Valuation.map_neg]
    have key: ∀ t s: Fin 4, w (x t) < N → w (x s) < N → w (x 0)*w (x 1) = w (x t)*w (x s) →
        w (f 0 - f 1) ≤ w (f t - f 2) →
        w (x 0*x 1*(f 0 - f 1)^7) < E*N^2 := by
      intro t s ht hs he hft
      rw [map_mul, map_mul, map_pow, he]
      by_cases hz: w (x t)*w (f t - f 2)^7 = 0
      · have: w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · exact absurd h (by simpa using hL0 t)
          · exact pow_eq_zero_iff (by norm_num) |>.mp h
        have hL290: w (f 0 - f 1) = 0 := le_antisymm (hft.trans this.le) zero_le
        rw [hL290, zero_pow (by norm_num), mul_zero]
        exact hL147
      calc w (x t)*w (x s)*w (f 0 - f 1)^7 ≤ w (x t)*w (x s)*w (f t - f 2)^7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hft 7)
        _ = w (x s)*(w (x t)*w (f t - f 2)^7) := by ac_rfl
        _ < N*(w (x t)*w (f t - f 2)^7) :=
            mul_lt_mul_of_pos_right hs (pos_iff_ne_zero.mpr hz)
        _ = w (x t)*N*w (f t - f 2)^7 := by ac_rfl
        _ ≤ E*N^2 := (hL123 t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (f 0 - f 2)) (w (f 1 - f 2)) with h | h
    · exact key 1 0 h1 h0 (mul_comm _ _) (hL28.trans (max_le h le_rfl))
    · exact key 0 1 h0 h1 rfl (hL28.trans (max_le le_rfl h))
  ·
    have hL28: w (x 3*(f 3 - f 2)) ≤
        max (w (x 0*(f 0 - f 2))) (w (x 1*(f 1 - f 2))) := by
      rw [hrel, Valuation.map_neg]
      exact w.map_add _ _
    have h23: w (x 2*x 3*(f 2 - f 3)^7) = N*(N*w (f 3 - f 2)^7) := by
      rw [map_mul, map_mul, map_pow, h2, h3, ← Valuation.map_neg, neg_sub, mul_assoc]
    have key: ∀ t: Fin 4, w (x t) < N → w (x 3*(f 3 - f 2)) ≤ w (x t*(f t - f 2)) →
        w (x 2*x 3*(f 2 - f 3)^7) < E*N^2 := by
      intro t ht hle'
      rw [map_mul, map_mul, h3] at hle'
      rw [h23]
      by_cases hz: w (x t)*w (f t - f 2)^7 = 0
      · have hz' : w (x t)*w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · rw [h, zero_mul]
          · rw [pow_eq_zero_iff (by norm_num) |>.mp h, mul_zero]
        have: w (f 3 - f 2) = 0 := by
          rw [hz'] at hle'
          rcases mul_eq_zero.mp (le_antisymm hle' zero_le) with h | h
          · exact absurd h hN.ne'
          · exact h
        rw [this, zero_pow (by norm_num), mul_zero, mul_zero]
        exact hL147
      have hs := w183778 ht (pos_iff_ne_zero.mpr hz) hle'
      calc N*(N*w (f 3 - f 2)^7) < N*(w (x t)*w (f t - f 2)^7) :=
            mul_lt_mul_of_pos_left hs hN
        _ = w (x t)*N*w (f t - f 2)^7 := by ac_rfl
        _ ≤ E*N^2 := (hL123 t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (x 0*(f 0 - f 2))) (w (x 1*(f 1 - f 2))) with h | h
    · exact key 1 h1 (hL28.trans (max_le h le_rfl))
    · exact key 0 h0 (hL28.trans (max_le le_rfl h))
theorem w588742 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun j => w (u j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))
theorem w180688 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 3) (x y: Fin 4) :
    pp D w (toFunInvFun i u) x y = pp D w u (swap 1 i.succ x) (swap 1 i.succ y) := by
  unfold toFunInvFun
  rw [pp, w588742]
  rfl
theorem w085490 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) :
    0 < maxWronskianRatio D w u := by
  have hL0 := hu.ne
  have hN: maxCoordinateValuation w u ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [show Finset.univ.sup (fun i => w (u i)) = maxCoordinateValuation w u from rfl, h] at this
    exact (w.ne_zero_iff.mpr (hL0 0)) (le_antisymm this zero_le)
  obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
  have hL43: subringIdentity D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hL0 i) (hL0 j))
  have hpp: pp D w u i j ≠ 0 := by
    rw [pp]
    exact div_ne_zero ((w.ne_zero_iff).mpr
      (mul_ne_zero (mul_ne_zero (hL0 i) (hL0 j)) (pow_ne_zero 7 hL43))) (pow_ne_zero 2 hN)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
theorem w322886: ∀ a b: Fin 4, a ≠ b → ∃ c d: Fin 4, c ≠ a ∧ d ≠ a ∧ c ≠ b ∧
    d ≠ b ∧ c ≠ d := by
  decide
theorem w567757: ∀ a b c d: Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → ∃ i: Fin 3,
      (swap 1 i.succ 0 = a ∧ swap 1 i.succ 1 = b ∨ swap 1 i.succ 0 = b ∧ swap 1 i.succ 1 = a ∨
        swap 1 i.succ 0 = c ∧ swap 1 i.succ 1 = d ∨ swap 1 i.succ 0 = d ∧ swap 1 i.succ 1 = c) ∧
      (swap 1 i.succ 2 = a ∧ swap 1 i.succ 3 = b ∨ swap 1 i.succ 2 = b ∧ swap 1 i.succ 3 = a ∨
        swap 1 i.succ 2 = c ∧ swap 1 i.succ 3 = d ∨ swap 1 i.succ 2 = d ∧ swap 1 i.succ 3 = c) := by
  decide
theorem w813853 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (hL3: ¬ NonnegativeMaxNonnegativeCondition D w u) {a b: Fin 4}
    (hab: a ≠ b) (ha: w (u a) < maxCoordinateValuation w u) (hb: w (u b) < maxCoordinateValuation w u): False := by
  have hL0 := hu.ne
  have hL17: 0 < maxCoordinateValuation w u := lt_of_le_of_lt zero_le ha
  have hle: ∀ k, w (u k) ≤ maxCoordinateValuation w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨c, d, hca, hda, hcb, hdb, hcd⟩ := w322886 a b hab
  have hsum: u a+u b+u c+u d = 0 := by
    have hU: (Finset.univ: Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact w699026 a b c d x hab.symm hca hda hcb.symm hdb.symm hcd
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hab, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hcb.symm, hdb.symm]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton] at this
    linear_combination this
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hm' : maxCoordinateValuation w u = w (u m) := hm
  have hL32: ¬ (w (u c) < maxCoordinateValuation w u ∧ w (u d) < maxCoordinateValuation w u) := by
    rintro ⟨hc, hd⟩
    rcases w699026 a b c d m hab.symm hca hda hcb.symm hdb.symm hcd with
      rfl | rfl | rfl | rfl
    · exact ha.ne hm'.symm
    · exact hb.ne hm'.symm
    · exact hc.ne hm'.symm
    · exact hd.ne hm'.symm
  have hc: w (u c) = maxCoordinateValuation w u := by
    refine le_antisymm (hle c) (not_lt.mp fun hc => hL32 ⟨hc, ?_⟩)
    have e: u d = -(u a+u b+u c) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hc
  have hd: w (u d) = maxCoordinateValuation w u := by
    refine le_antisymm (hle d) (not_lt.mp fun hd => hL32 ⟨?_, hd⟩)
    have e: u c = -(u a+u b+u d) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hd
  have hep := w085490 D u hu w
  have hL233: ∀ p q: Fin 4, w (u p*u q*subringIdentity D (u p / u q)^7) ≤ maxWronskianRatio D w u*maxCoordinateValuation w u^2 :=
    fun p q => (div_le_iff₀ (pow_pos hL17 2)).mp
      (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (p, q)))
  obtain ⟨hAB, hCD⟩ := w167692 D w (u ∘ ![a, b, c, d]) (maxCoordinateValuation w u) (maxWronskianRatio D w u)
    (by simpa using hsum) (fun i => hL0 _) (by simpa using ha) (by simpa using hb)
    (by simpa using hc) (by simpa using hd) hep (fun i j => hL233 _ _)
  have hAB' : pp D w u a b < maxWronskianRatio D w u := by
    rw [pp, div_lt_iff₀ (pow_pos hL17 2)]
    simpa using hAB
  have hL129: pp D w u c d < maxWronskianRatio D w u := by
    rw [pp, div_lt_iff₀ (pow_pos hL17 2)]
    simpa using hCD
  have hP: ∀ x y: Fin 4, (x = a ∧ y = b ∨ x = b ∧ y = a ∨ x = c ∧ y = d ∨ x = d ∧ y = c) →
      pp D w u x y < maxWronskianRatio D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hAB'
    · rw [w038667 D w u hL0]
      exact hAB'
    · exact hL129
    · rw [w038667 D w u hL0]
      exact hL129
  obtain ⟨i, hL6, h23⟩ := w567757 a b c d hab.symm hca hda hcb.symm hdb.symm hcd
  refine hL3 ⟨i, ?_⟩
  show max (pp D w (toFunInvFun i u) 0 1) (pp D w (toFunInvFun i u) 2 3) < maxWronskianRatio D w u
  rw [w180688, w180688]
  exact max_lt (hP _ _ hL6) (hP _ _ h23)
theorem w387761 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (ρ: Perm (Fin 4)) (x y: Fin 4) :
    pp D w (u ∘ ρ) x y = pp D w u (ρ x) (ρ y) := by
  rw [pp, w588742]
  rfl
theorem w271395 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (ρ: Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ ρ) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w387761]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [w387761] using this
theorem w934227 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (hL3: ¬ NonnegativeMaxNonnegativeCondition D w u) (ρ: Perm (Fin 4)): ¬ pairedWronskianRatio D w (u ∘ ρ) < maxWronskianRatio D w u := by
  intro h
  have hL0 := hu.ne
  have hL6: pp D w u (ρ 0) (ρ 1) < maxWronskianRatio D w u :=
    lt_of_le_of_lt (by rw [← w387761]; exact le_max_left _ _) h
  have h23: pp D w u (ρ 2) (ρ 3) < maxWronskianRatio D w u :=
    lt_of_le_of_lt (by rw [← w387761]; exact le_max_right _ _) h
  have hP: ∀ x y: Fin 4, (x = ρ 0 ∧ y = ρ 1 ∨ x = ρ 1 ∧ y = ρ 0 ∨ x = ρ 2 ∧ y = ρ 3 ∨
      x = ρ 3 ∧ y = ρ 2) → pp D w u x y < maxWronskianRatio D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hL6
    · rw [w038667 D w u hL0]
      exact hL6
    · exact h23
    · rw [w038667 D w u hL0]
      exact h23
  have hinj: ∀ x y: Fin 4, x ≠ y → ρ x ≠ ρ y := fun x y h => ρ.injective.ne h
  obtain ⟨i, w791923, hL70⟩ := w567757 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (hinj 1 0 (by decide))
    (hinj 2 0 (by decide)) (hinj 3 0 (by decide)) (hinj 1 2 (by decide)) (hinj 1 3 (by decide))
    (hinj 2 3 (by decide))
  refine hL3 ⟨i, ?_⟩
  show max (pp D w (toFunInvFun i u) 0 1) (pp D w (toFunInvFun i u) 2 3) < maxWronskianRatio D w u
  rw [w180688, w180688]
  exact max_lt (hP _ _ w791923) (hP _ _ hL70)
theorem w167191 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (w: Valuation F Γ) (δ: F → F)
    (hL3: ¬ NonnegativeMaxNonnegativeCondition D w u) (hL7: ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u) :
    dEqAdd D w δ u = maxWronskianRatio D w u^14 := by
  unfold dEqAdd
  rw [dif_neg hL3, max_eq_left (Finset.sup_le fun k _ => hL7 k)]
theorem w122689 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (hL10: SubmoduleCondition D w δ q u) (hL3: ¬ NonnegativeMaxNonnegativeCondition D w u) (hL7: ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u)
    (σ: Perm (Fin 4)) (hσ: w (u (σ 0)) = maxCoordinateValuation w u) :
    w ((∏ i, u i)^2*prodMemF D δ q (u ∘ σ)^7) < maxWronskianRatio D w u^2*maxCoordinateValuation w u^8 := by
  have hL0 := hu.ne
  have hN: 0 < maxCoordinateValuation w u := by
    rw [← hσ]
    exact pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hL0 _))
  have hIs: GamEquivCondition D w δ q (u ∘ σ) (prodMemF D δ q (u ∘ σ) / (u ∘ σ) 0) := by
    refine Or.inr ⟨fun i hN' => ?_, Or.inl ⟨by rw [w588742]; exact hσ, rfl⟩⟩
    have h1 := hN'.1
    have e: toFunInvFun i (u ∘ σ) = u ∘ ⇑(σ*swap 1 i.succ) := rfl
    rw [e, w271395] at h1
    exact w934227 D u hu w hL3 _ h1
  have hl := hL10 σ _ hIs
  rw [w167191 D u w δ hL3 hL7, isUnitIffEval, show maxWronskianRatio D w u^14 = (maxWronskianRatio D w u^2)^7 by
    rw [← pow_mul]] at hl
  have hl' := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hl
  have hL14: ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hL14] at hl'
  have hu0: w ((u ∘ σ) 0) = maxCoordinateValuation w u := hσ
  have e2: (∏ i, u i)^2*(prodMemF D δ q (u ∘ σ) / (u ∘ σ) 0)^7 / (u ∘ σ) 0 =
      (∏ i, u i)^2*prodMemF D δ q (u ∘ σ)^7 / (u ∘ σ) 0^8 := by
    have := hL0 (σ 0)
    simp only [Function.comp_apply]
    field_simp
  rw [e2, map_div₀, map_pow, hu0, div_lt_iff₀ (pow_pos hN 8)] at hl'
  exact hl'
def w586429 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (A B C: F): F :=
  δ A / A*subringIdentity D B - δ B / B*subringIdentity D A+δ B / B*subringIdentity D C - δ C / C*subringIdentity D B +
    δ C / C*subringIdentity D A - δ A / A*subringIdentity D C
theorem w936398 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (h2: w 2 ≠ 0)
    {A B C: F} (hL5: A ≠ 0) (hB0: B ≠ 0) (hL73: C ≠ 0) :
    w (jjImpl D δ (A / C) (B / C) - w586429 D δ A B C / 2) ≤
      max (w (subringIdentity D (A / C))) (w (subringIdentity D (B / C))) := by
  have hL4: (2: F) ≠ 0 := fun h => h2 (by rw [h, map_zero])
  set hL27 := δ A - A / C*δ C - C*δ (A / C) with w521698
  set E2 := δ B - B / C*δ C - C*δ (B / C) with w923551
  have hL66: w hL27 ≤ w 2*w A := by
    have := hA.mul (A / C) C
    rw [div_mul_cancel₀ A hL73, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr hL73)] at this
    simpa [w521698] using this
  have hL58: w E2 ≤ w 2*w B := by
    have := hA.mul (B / C) C
    rw [div_mul_cancel₀ B hL73, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr hL73)] at this
    simpa [w923551] using this
  have w759487: jjImpl D δ (A / C) (B / C) - w586429 D δ A B C / 2 =
      (-(hL27 / A)*subringIdentity D (B / C)+E2 / B*subringIdentity D (A / C)) / 2 := by
    have hL192: δ (A / C) = (δ A - A / C*δ C - hL27) / C := by
      rw [w521698]
      field_simp
      ring
    have hL254: δ (B / C) = (δ B - B / C*δ C - E2) / C := by
      rw [w923551]
      field_simp
      ring
    simp only [jjImpl, symbol, w586429, subringIdentity, Derivation.leibniz_div, smul_eq_mul, hL192, hL254]
    field_simp
    ring
  rw [w759487, map_div₀, div_le_iff₀ (pos_iff_ne_zero.mpr h2)]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, map_div₀]
    calc w hL27 / w A*w (subringIdentity D (B / C)) ≤ w 2*w (subringIdentity D (B / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr hL5))]
          exact hL66
      _ ≤ max (w (subringIdentity D (A / C))) (w (subringIdentity D (B / C)))*w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_right _ _
  · rw [map_mul, map_div₀]
    calc w E2 / w B*w (subringIdentity D (A / C)) ≤ w 2*w (subringIdentity D (A / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr hB0))]
          exact hL58
      _ ≤ max (w (subringIdentity D (A / C))) (w (subringIdentity D (B / C)))*w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_left _ _
theorem w444195: ∀ m p a j: Fin 4, p ≠ m → a ≠ m → j ≠ m → p ≠ a → p ≠ j →
    a ≠ j →
    (swap 0 m 1 = p ∧ swap 0 m 2 = a ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = j ∧ swap 0 m 3 = p) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = p ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = p ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = p ∧ swap 0 m 2 = j ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = a ∧ swap 0 m 3 = p) := by
  decide
theorem w710390 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (h2: w 2 ≠ 0)
    (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (Ω: Γ) (hL46: ∀ x y, w (subringIdentity D (u x / u y)) ≤ Ω)
    (m p a j: Fin 4) (hL243: p ≠ m) (ham: a ≠ m) (hjm: j ≠ m) (hpa: p ≠ a) (hpj: p ≠ j)
    (haj: a ≠ j)
    (hjk: w (jjImpl D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω) :
    w (jjImpl D δ (u p / u j) (u a / u j)) ≤ Ω := by
  have hL191: ∀ A B C: Fin 4, w (jjImpl D δ (u A / u C) (u B / u C)) ≤ Ω →
      w (w586429 D δ (u A) (u B) (u C) / 2) ≤ Ω := by
    intro A B C hj
    have hn := w936398 D w δ hA h2 (hL0 A) (hL0 B) (hL0 C)
    have e: w586429 D δ (u A) (u B) (u C) / 2 = jjImpl D δ (u A / u C) (u B / u C) -
        (jjImpl D δ (u A / u C) (u B / u C) - w586429 D δ (u A) (u B) (u C) / 2) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le hj (hn.trans (max_le (hL46 _ _) (hL46 _ _))))
  have hw: ∀ x: F, w (-x / 2) = w (x / 2) := fun x => by rw [neg_div, Valuation.map_neg]
  have hΦ: w (w586429 D δ (u p) (u a) (u j) / 2) ≤ Ω := by
    rcases w444195 m p a j hL243 ham hjm hpa hpj haj with
      ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ |
        ⟨h1, h2', h3⟩ <;>
      rw [h1, h2', h3] at hjk <;> have hh := hL191 _ _ _ hjk
    · exact hh
    · rwa [show w586429 D δ (u a) (u j) (u p) = w586429 D δ (u p) (u a) (u j) by
        unfold w586429; ring] at hh
    · rwa [show w586429 D δ (u j) (u p) (u a) = w586429 D δ (u p) (u a) (u j) by
        unfold w586429; ring] at hh
    · rwa [show w586429 D δ (u a) (u p) (u j) = -w586429 D δ (u p) (u a) (u j) by
        unfold w586429; ring, hw] at hh
    · rwa [show w586429 D δ (u p) (u j) (u a) = -w586429 D δ (u p) (u a) (u j) by
        unfold w586429; ring, hw] at hh
    · rwa [show w586429 D δ (u j) (u a) (u p) = -w586429 D δ (u p) (u a) (u j) by
        unfold w586429; ring, hw] at hh
  have hn := w936398 D w δ hA h2 (hL0 p) (hL0 a) (hL0 j)
  have e: jjImpl D δ (u p / u j) (u a / u j) = w586429 D δ (u p) (u a) (u j) / 2 +
      (jjImpl D δ (u p / u j) (u a / u j) - w586429 D δ (u p) (u a) (u j) / 2) := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le hΦ (hn.trans (max_le (hL46 _ _) (hL46 _ _))))
theorem w953208 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (h / g) = -subringIdentity D (g / h) := by
  simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring
theorem w448196 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (σ: Perm (Fin 4)) :
    SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne _
  off i j h := hu.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w103162: ∀ k l a j: Fin 4, k ≠ l → k ≠ a → k ≠ j → l ≠ a → l ≠ j → a ≠ j →
    ∀ x y: Fin 4, ![k, l, a, j] x = ![k, l, a, j] y → x = y := by
  intro k l a j h1 h2 h3 h4 h5 hL16 x y hxy
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at hxy ⊢ <;>
    first | rfl | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_›
theorem w498284 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (a: Fin 4)
    (hL1: ∀ k, k ≠ a → w (u k) = maxCoordinateValuation w u): w (∏ i, u i) = w (u a)*maxCoordinateValuation w u^3 := by
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  congr 1
  rw [Finset.prod_congr rfl fun k hk => hL1 k (Finset.ne_of_mem_erase hk), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
theorem w834246 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (v: Fin 4 → F) (N Ω: Γ)
    (h2: w 2 < 1) (hN: 0 < N) (hL46: 0 < Ω)
    (h0: w (v 0) = N) (h1: w (v 1) = N) (h3: w (v 3) = N)
    (hL44: w (subringIdentity D (v 2 / v 3)) = Ω) (hL197: w (subringIdentity D (v 0 / v 1)) < Ω)
    (hL286: w (subringIdentity D (v 1 / v 3)) ≤ Ω) (hL264: w (subringIdentity D (v 0 / v 3)) ≤ Ω)
    (hj1: w (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) ≤ Ω) (hj0: w (jjImpl D δ (v 0 / v 3) (v 2 / v 3)) ≤ Ω)
    (hL229: w (prodMemF D δ q v) < Ω^2) (hL275: w (prodMemF D δ q (v ∘ swap 0 1)) < Ω^2)
    (hK: w (v 1^2*prodMemF D δ q v+v 0^2*prodMemF D δ q (v ∘ swap 0 1) -
        v 0*v 1*subringIdentity D (v 2 / v 3)*gam D v) ≤
      w 2*max (max (w (v 1)*size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0)*size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3*subringIdentity D (v 2 / v 3)))^2) :
    False := by
  have hL85: w (gam D v) = Ω := by
    unfold gam
    rw [w.map_add_eq_of_lt_right (hL197.trans_eq hL44.symm), hL44]
  have hP: w (v 0*v 1*subringIdentity D (v 2 / v 3)*gam D v) = (N*Ω)^2 := by
    rw [map_mul, map_mul, map_mul, h0, h1, hL44, hL85, pow_two]
    ac_rfl
  have hX1: w (v 1^2*prodMemF D δ q v) < (N*Ω)^2 := by
    rw [map_mul, map_pow, h1, mul_pow]
    exact mul_lt_mul_of_pos_left hL229 (pow_pos hN 2)
  have hL296: w (v 0^2*prodMemF D δ q (v ∘ swap 0 1)) < (N*Ω)^2 := by
    rw [map_mul, map_pow, h0, mul_pow]
    exact mul_lt_mul_of_pos_left hL275 (pow_pos hN 2)
  have hLHS: w (v 1^2*prodMemF D δ q v+v 0^2*prodMemF D δ q (v ∘ swap 0 1) -
      v 0*v 1*subringIdentity D (v 2 / v 3)*gam D v) = (N*Ω)^2 := by
    rw [Valuation.map_sub_eq_of_lt_right _ ((w.map_add_lt hX1 hL296).trans_eq hP.symm), hP]
  have hs1: size D w δ (v 1 / v 3) (v 2 / v 3) ≤ Ω := max_le hj1 (max_le hL286 hL44.le)
  have hs0: size D w δ (v 0 / v 3) (v 2 / v 3) ≤ Ω := max_le hj0 (max_le hL264 hL44.le)
  have hM: max (max (w (v 1)*size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0)*size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3*subringIdentity D (v 2 / v 3))) ≤ N*Ω := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [h1]
      exact mul_le_mul' le_rfl hs1
    · rw [h0]
      exact mul_le_mul' le_rfl hs0
    · rw [map_mul, h3, hL44]
  have hlt: w 2*max (max (w (v 1)*size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0)*size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3*subringIdentity D (v 2 / v 3)))^2 <
      (N*Ω)^2 :=
    calc _ ≤ w 2*(N*Ω)^2 := mul_le_mul' le_rfl (pow_le_pow_left' hM 2)
      _ < 1*(N*Ω)^2 := mul_lt_mul_of_pos_right h2 (pow_pos (mul_pos hN hL46) 2)
      _ = (N*Ω)^2 := one_mul _
  rw [hLHS] at hK
  exact absurd hK (not_le.mpr hlt)
theorem w680157 (hL: Loc) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u)
    (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q)
    (hL10: SubmoduleCondition D w δ q u) (hL3: ¬ NonnegativeMaxNonnegativeCondition D w u)
    (hL7: ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u) (a: Fin 4)
    (hL1: ∀ k, k ≠ a → w (u k) = maxCoordinateValuation w u) (ha: w (u a) < maxCoordinateValuation w u) (j: Fin 4)
    (hj: j ≠ a): pp D w u a j < maxWronskianRatio D w u := by
  have hL0 := hu.ne
  have hN: 0 < maxCoordinateValuation w u := lt_of_le_of_lt zero_le ha
  have hep := w085490 D u hu w
  have hua: 0 < w (u a) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hL0 a))
  have hL61: (2: F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero: (2: K) ≠ 0)
    rwa [map_ofNat] at this
  have hL65: w 2 ≠ 0 := (w.ne_zero_iff).mpr hL61
  obtain ⟨maxNonnegative, hjs, hL75⟩ := (Finset.univ.filter fun i: Fin 4 => i ≠ a).exists_max_image
    (fun i => w (subringIdentity D (u a / u i))) ⟨j, by simp [hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjs hL75
  have hmono: ∀ i, i ≠ a → pp D w u a i ≤ pp D w u a maxNonnegative := by
    intro i hi
    rw [pp, pp, div_le_iff₀ (pow_pos hN 2), div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hL1 i hi, hL1 maxNonnegative hjs]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (hL75 i hi) 7)
  refine lt_of_le_of_lt (hmono j hj) ?_
  by_contra hcon
  rw [not_lt] at hcon
  set Ω := w (subringIdentity D (u a / u maxNonnegative)) with w960449
  have hE: maxWronskianRatio D w u*maxCoordinateValuation w u ≤ w (u a)*Ω^7 := by
    have h1 := hcon
    rw [pp, le_div_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow, hL1 maxNonnegative hjs] at h1
    refine le_of_mul_le_mul_right ?_ hN
    calc maxWronskianRatio D w u*maxCoordinateValuation w u*maxCoordinateValuation w u = maxWronskianRatio D w u*maxCoordinateValuation w u^2 := by rw [pow_two, mul_assoc]
      _ ≤ w (u a)*maxCoordinateValuation w u*Ω^7 := h1
      _ = w (u a)*Ω^7*maxCoordinateValuation w u := by ac_rfl
  have hL139: 0 < Ω := by
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_pow (by norm_num), mul_zero] at hE
    exact (mul_pos hep hN).ne' (le_antisymm hE zero_le)
  have hfp: ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (subringIdentity D (u k / u l))^7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, hL1 k hk, hL1 l hl, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  have hL117: ∀ k l, k ≠ a → l ≠ a → w (subringIdentity D (u k / u l)) < Ω := by
    intro k l hk hl
    have h1: w (subringIdentity D (u k / u l))^7*maxCoordinateValuation w u < Ω^7*maxCoordinateValuation w u := by
      calc w (subringIdentity D (u k / u l))^7*maxCoordinateValuation w u ≤ maxWronskianRatio D w u*maxCoordinateValuation w u := by
            rw [← hfp k l hk hl]
            exact mul_le_mul' (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
              (Finset.mem_univ (k, l))) le_rfl
        _ ≤ w (u a)*Ω^7 := hE
        _ < maxCoordinateValuation w u*Ω^7 := mul_lt_mul_of_pos_right ha (pow_pos hL139 7)
        _ = Ω^7*maxCoordinateValuation w u := mul_comm _ _
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h1 zero_le)
  have hL71: ∀ x y, w (subringIdentity D (u x / u y)) ≤ Ω := by
    intro x y
    by_cases hx: x = a
    · by_cases hy: y = a
      · rw [hx, hy]
        simp [subringIdentity, div_self (hL0 a)]
      · rw [hx]
        exact hL75 y hy
    · by_cases hy: y = a
      · rw [hy, w953208 D (hL0 a) (hL0 x), Valuation.map_neg]
        exact hL75 x hx
      · exact (hL117 x y hx hy).le
  obtain ⟨k, l, hka, hla, hkj, hlj, hL2⟩ := w322886 a maxNonnegative (Ne.symm hjs)
  have hL14 := w498284 w u a hL1
  have hL160: ∀ m, m ≠ a →
      w (jjImpl D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω := by
    intro m hm
    have h1 := hL7 m
    rw [matrixIdentityEqToP, w588742, div_le_iff₀ (pow_pos hN 4), map_mul, map_pow,
      show ∏ i, (u ∘ swap 0 m) i = ∏ i, u i from Equiv.prod_comp _ u, hL14] at h1
    have h2' : w (jjImpl D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3)))^7 *
        (w (u a)*maxCoordinateValuation w u^3) ≤ Ω^7*(w (u a)*maxCoordinateValuation w u^3) := by
      calc _ = w (u a)*maxCoordinateValuation w u^3 *
            w (jjImpl D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3)))^7 :=
            mul_comm _ _
        _ ≤ maxWronskianRatio D w u*maxCoordinateValuation w u^4 := h1
        _ = maxWronskianRatio D w u*maxCoordinateValuation w u*maxCoordinateValuation w u^3 := by rw [pow_succ' _ 3, mul_assoc]
        _ ≤ w (u a)*Ω^7*maxCoordinateValuation w u^3 := mul_le_mul' hE le_rfl
        _ = Ω^7*(w (u a)*maxCoordinateValuation w u^3) := by ac_rfl
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (le_of_mul_le_mul_right h2' (mul_pos hua (pow_pos hN 3)))
  have hjl := w710390 D w δ hA hL65 u hL0 Ω hL71 k l a maxNonnegative hL2.symm hka.symm
    hkj.symm hla hlj (Ne.symm hjs) (hL160 k hka)
  have hjk := w710390 D w δ hA hL65 u hL0 Ω hL71 l k a maxNonnegative hL2 hla.symm
    hlj.symm hka hkj (Ne.symm hjs) (hL160 l hla)
  have hL143: ∀ σ: Perm (Fin 4), w (u (σ 0)) = maxCoordinateValuation w u → w (prodMemF D δ q (u ∘ σ)) < Ω^2 := by
    intro σ hσ
    have h1 := w122689 D u hu w δ q hL10 hL3 hL7 σ hσ
    rw [map_mul, map_pow, map_pow, hL14] at h1
    have h3: w (prodMemF D δ q (u ∘ σ))^7*(w (u a)*maxCoordinateValuation w u^3)^2 <
        (Ω^2)^7*(w (u a)*maxCoordinateValuation w u^3)^2 := by
      calc _ = (w (u a)*maxCoordinateValuation w u^3)^2*w (prodMemF D δ q (u ∘ σ))^7 := mul_comm _ _
        _ < maxWronskianRatio D w u^2*maxCoordinateValuation w u^8 := h1
        _ = (maxWronskianRatio D w u*maxCoordinateValuation w u^4)^2 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w (u a)*Ω^7*maxCoordinateValuation w u^3)^2 := by
            refine pow_le_pow_left' ?_ 2
            calc maxWronskianRatio D w u*maxCoordinateValuation w u^4 = maxWronskianRatio D w u*maxCoordinateValuation w u*maxCoordinateValuation w u^3 := by
                  rw [pow_succ' _ 3, mul_assoc]
              _ ≤ w (u a)*Ω^7*maxCoordinateValuation w u^3 := mul_le_mul' hE le_rfl
        _ = (Ω^2)^7*(w (u a)*maxCoordinateValuation w u^3)^2 := by
            rw [pow_right_comm, ← mul_pow]
            congr 1
            ac_rfl
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h3 zero_le)
  have hi1 := w103162 k l a maxNonnegative hL2 hka hkj hla hlj (Ne.symm hjs)
  have hL213 := w103162 l k a maxNonnegative hL2.symm hla hlj hka hkj (Ne.symm hjs)
  set σ1 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi1) with hσ1
  set σ2 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hL213) with hσ2
  have e0: (u ∘ σ1) 0 = u k := rfl
  have e1: (u ∘ σ1) 1 = u l := rfl
  have e2: (u ∘ σ1) 2 = u a := rfl
  have w694113: (u ∘ σ1) 3 = u maxNonnegative := rfl
  have hL126: (u ∘ σ1) ∘ swap 0 1 = u ∘ σ2 := by
    funext i
    fin_cases i <;> rfl
  have hK := (hL.1.2.2.1 K F D (u ∘ σ1) (w448196 D u hu σ1) w δ q h2 hA hF
    (by rw [w588742, w694113]; exact hL1 maxNonnegative hjs)).2
  rw [hL126] at hK
  refine w834246 D w δ q (u ∘ σ1) (maxCoordinateValuation w u) Ω h2 hN hL139
    (by rw [e0]; exact hL1 k hka) (by rw [e1]; exact hL1 l hla) (by rw [w694113]; exact hL1 maxNonnegative hjs)
    (by rw [e2, w694113]) (by rw [e0, e1]; exact hL117 k l hka hla) (by rw [e1, w694113]; exact hL71 _ _)
    (by rw [e0, w694113]; exact hL71 _ _) (by rw [e1, e2, w694113]; exact hjl)
    (by rw [e0, e2, w694113]; exact hjk) (hL143 σ1 (hL1 k hka)) ?_ hK
  rw [hL126]
  exact hL143 σ2 (hL1 l hla)
theorem w071515 (hL: Loc) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hw: ∀ g, primrecSucc (w g) = 0)
    (hL10: SubmoduleCondition D w δ q u) (hL3: ¬ NonnegativeMaxNonnegativeCondition D w u) (hO: ¬ ArithmeticLevelSevenCondition w u)
    (hL7: ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u) (hL270: ¬ ∀ k, w (u k) = maxCoordinateValuation w u) :
    ∃ η, DepTauCardDepData D w u η := by
  have hle: ∀ k, w (u k) ≤ maxCoordinateValuation w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨a, ha⟩ : ∃ a, w (u a) < maxCoordinateValuation w u := by
    by_contra h
    push Not at h
    exact hL270 fun k => le_antisymm (hle k) (h k)
  have hL1: ∀ k, k ≠ a → w (u k) = maxCoordinateValuation w u := fun k hk =>
    le_antisymm (hle k) (not_lt.mp fun hk' => w813853 D u hu w hL3 hk hk' ha)
  have hp := w680157 hL D u hu w δ q h2 hA hF hL10 hL3 hL7 a hL1 ha
  obtain ⟨η, hη⟩ := w249310 D u hu w h2 a hL1 ha hp
  refine ⟨η, fun k hk => w862267 w u hu.eq a hL1 ha k hk, hη, ?_⟩
  intro k l hL2 hL195
  have hka: k = a ∨ l = a := by
    rcases hL195 with h | h
    · exact Or.inl (by_contra fun h' => h.ne (hL1 k h'))
    · exact Or.inr (by_contra fun h' => h.ne (hL1 l h'))
  rcases hka with rfl | rfl
  · exact hp l (Ne.symm hL2)
  · rw [w038667 D w u hu.ne]
    exact hp k hL2
theorem w146645 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hA: IsHomogeneousSubalgebraCondition 2 w δ): w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0: δ 0 = 0 := by
    have h := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)
  have h1: w (δ 1) ≤ w 2 := by
    have h := hA.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h1, ?_⟩
  have h := hA.add 1 (-1)
  rw [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1
theorem w197752 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hA: IsHomogeneousSubalgebraCondition 2 w δ) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    w (δ (g*h) / (g*h) - δ g / g - δ h / h) ≤ w 2 := by
  have e: δ (g*h) / (g*h) - δ g / g - δ h / h =
      (δ (g*h) - g*δ h - h*δ g) / (g*h) := by
    field_simp
    ring
  have hA' := hA.mul g h
  rw [Nat.cast_ofNat] at hA'
  have hpos: 0 < w (g*h) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh))
  rw [e, map_div₀, div_le_iff₀ hpos, map_mul]
  exact hA'
theorem w412076 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hA: IsHomogeneousSubalgebraCondition 2 w δ) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0)
    {m: Γ} (hL28: w (subringIdentity D x) ≤ m) (hL241: w (subringIdentity D y) ≤ m) :
    w (symbol D δ (-x) (-y) - symbol D δ x y) ≤ w 2*m := by
  have e: symbol D δ (-x) (-y) - symbol D δ x y =
      (δ (-1*x) / (-1*x) - δ x / x)*subringIdentity D y -
        (δ (-1*y) / (-1*y) - δ y / y)*subringIdentity D x := by
    simp only [symbol, subringIdentity, neg_one_mul, map_neg]
    field_simp
    ring
  have hl: ∀ z: F, z ≠ 0 → w (δ (-1*z) / (-1*z) - δ z / z) ≤ w 2 := by
    intro z hz
    have h1 := w197752 hA (neg_ne_zero.mpr one_ne_zero) hz
    have h2: w (δ (-1) / (-1)) ≤ w 2 := by
      rw [div_neg, div_one, Valuation.map_neg]
      exact (w146645 hA).2
    have e2: δ (-1*z) / (-1*z) - δ z / z =
        (δ (-1*z) / (-1*z) - δ (-1) / (-1) - δ z / z)+δ (-1) / (-1) := by ring
    rw [e2]
    exact Valuation.map_add_le w h1 h2
  rw [e]
  refine Valuation.map_sub_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' (hl x hx) hL241
  · rw [map_mul]
    exact mul_le_mul' (hl y hy) hL28
theorem w928067 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hA: IsHomogeneousSubalgebraCondition 2 w δ) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0)
    {m: Γ} (hL28: w (subringIdentity D x) ≤ m) (hL273: w (subringIdentity D (y / x)) ≤ m) :
    w (symbol D δ (y / x) (1 / x) - symbol D δ x y) ≤ w 2*m := by
  have e: symbol D δ (y / x) (1 / x) - symbol D δ x y =
      -((δ (y / x) / (y / x) - (δ y / y - δ x / x))*subringIdentity D x +
        (δ (1 / x) / (1 / x)+δ x / x)*subringIdentity D (y / x)) := by
    simp only [symbol, subringIdentity, Derivation.leibniz_div, Derivation.map_one_eq_zero, smul_eq_mul]
    field_simp
    ring
  have ha: w (δ (y / x) / (y / x) - (δ y / y - δ x / x)) ≤ w 2 := by
    have h1 := w197752 hA (div_ne_zero hy hx) hx
    rw [div_mul_cancel₀ y hx] at h1
    have e1: δ (y / x) / (y / x) - (δ y / y - δ x / x) =
        -(δ y / y - δ (y / x) / (y / x) - δ x / x) := by ring
    rw [e1, Valuation.map_neg]
    exact h1
  have hb: w (δ (1 / x) / (1 / x)+δ x / x) ≤ w 2 := by
    have h1 := w197752 hA (one_div_ne_zero hx) hx
    rw [one_div_mul_cancel hx] at h1
    have h2: w (δ 1 / 1) ≤ w 2 := by
      rw [div_one]
      exact (w146645 hA).1
    have e1: δ (1 / x) / (1 / x)+δ x / x =
        δ 1 / 1 - (δ 1 / 1 - δ (1 / x) / (1 / x) - δ x / x) := by
      ring
    rw [e1]
    exact Valuation.map_sub_le w h2 h1
  rw [e, Valuation.map_neg]
  refine Valuation.map_add_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' ha hL28
  · rw [map_mul]
    exact mul_le_mul' hb hL273
theorem w898463 {F: Type} [Field F] {w: Valuation F Γ} (h2: (2: F) ≠ 0) {a b: F}
    {m: Γ} (h: w (a - b) ≤ w 2*m): w (a / 2 - b / 2) ≤ m := by
  have hpos: 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)
  rw [← sub_div, map_div₀, div_le_iff₀ hpos, mul_comm]
  exact h
theorem w365826 {P: Fin 4 → Fin 4 → Fin 4 → Prop}
    (hs: ∀ a b c, P a b c → P b a c)
    (hc: ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c → P b c a)
    (h0: P 1 2 3) (h1: P 0 2 3) (h2: P 1 0 3) (h3: P 1 2 0) :
    ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c := by
  have w042391: ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c →
      P b a c ∧ P b c a ∧ P c a b ∧ P a c b ∧ P c b a := by
    intro a b c hab hbc hac h
    have w456038 := hc a b c hab hbc hac h
    have w475049 := hc b c a hbc hac.symm hab.symm w456038
    exact ⟨hs a b c h, w456038, w475049, hs c a b w475049, hs b c a w456038⟩
  obtain ⟨a0, hL89, c0, d0, e0⟩ := w042391 1 2 3 (by decide) (by decide) (by decide) h0
  obtain ⟨a1, w747348, c1, d1, e1⟩ := w042391 0 2 3 (by decide) (by decide) (by decide) h1
  obtain ⟨a2, hL252, c2, d2, e2⟩ := w042391 1 0 3 (by decide) (by decide) (by decide) h2
  obtain ⟨a3, w462446, w915672, d3, w694113⟩ := w042391 1 2 0 (by decide) (by decide) (by decide) h3
  clear w042391 hs hc
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac | assumption
end w187349
end Arithmetic.LevelSeven
end
end
