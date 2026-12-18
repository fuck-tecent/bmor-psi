import Conjectures.Goldbach.AlreadFourTerm.Geometry.PermutedOrders2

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
namespace WronskianDirection
theorem w400703 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (h0: w (u 0) = maxCoordinateValuation w u)
    (hL17: smallerPairValuationRatio w u = max (w (u 2)) (w (u 3)) / maxCoordinateValuation w u) (x: F)
    (hx: w x ≤ max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) :
    w ((∏ i, u i)*x^7) / maxCoordinateValuation w u^4 ≤ max (smallerPairValuationRatio w u*maxWronskianRatio D w u) (pairedWronskianRatio D w u) := by
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hL7: maxCoordinateValuation w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hL65: maxCoordinateValuation w u^4 = maxCoordinateValuation w u*maxCoordinateValuation w u^3 := by rw [pow_succ']
  have hL128: maxCoordinateValuation w u^3 = maxCoordinateValuation w u*maxCoordinateValuation w u^2 := by rw [pow_succ']
  have hL16: w ((∏ i, u i)*x^7) =
      maxCoordinateValuation w u*w (u 1)*w (u 2)*w (u 3)*w x^7 := by
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0]
  rcases le_max_iff.mp hx with hx | hx
  · have hpp: pp D w u 1 3 ≤ maxWronskianRatio D w u :=
      Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have hL: w ((∏ i, u i)*x^7) / maxCoordinateValuation w u^4 =
        w (u 2)*(w (u 1)*w (u 3)*w x^7) / maxCoordinateValuation w u^3 := by
      rw [hL16, hL65, show maxCoordinateValuation w u*w (u 1)*w (u 2)*w (u 3)*w x^7 =
        maxCoordinateValuation w u*(w (u 2)*(w (u 1)*w (u 3)*w x^7)) by ac_rfl, mul_div_mul_left _ _ hL7]
    have hR: smallerPairValuationRatio w u*pp D w u 1 3 = max (w (u 2)) (w (u 3)) *
        (w (u 1)*w (u 3)*w (subringIdentity D (u 1 / u 3))^7) / maxCoordinateValuation w u^3 := by
      unfold Arithmetic.LevelSeven.pp
      rw [hL17, div_mul_div_comm, ← hL128, map_mul, map_mul, map_pow]
    refine le_max_of_le_left ?_
    calc w ((∏ i, u i)*x^7) / maxCoordinateValuation w u^4 ≤ smallerPairValuationRatio w u*pp D w u 1 3 := by
          rw [hL, hR]
          exact w296642
            (mul_le_mul' (le_max_left _ _) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _
      _ ≤ smallerPairValuationRatio w u*maxWronskianRatio D w u := mul_le_mul' le_rfl hpp
  · have hL: w ((∏ i, u i)*x^7) / maxCoordinateValuation w u^4 =
        w (u 1)*(w (u 2)*w (u 3)*w x^7) / maxCoordinateValuation w u^3 := by
      rw [hL16, hL65, show maxCoordinateValuation w u*w (u 1)*w (u 2)*w (u 3)*w x^7 =
        maxCoordinateValuation w u*(w (u 1)*(w (u 2)*w (u 3)*w x^7)) by ac_rfl, mul_div_mul_left _ _ hL7]
    have hR: pp D w u 2 3 = maxCoordinateValuation w u *
        (w (u 2)*w (u 3)*w (subringIdentity D (u 2 / u 3))^7) / maxCoordinateValuation w u^3 := by
      unfold Arithmetic.LevelSeven.pp
      rw [hL128, mul_div_mul_left _ _ hL7, map_mul, map_mul, map_pow]
    refine le_max_of_le_right (le_trans ?_ (le_max_right _ _))
    rw [hL, hR]
    exact w296642
      (mul_le_mul' (hle 1) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _
theorem w241850 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (q0: F → F) (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL3: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d: S.Dir)
    (hL1: pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (hL8: pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u) (hL2: ¬ CondSuccCondition D (S.w d) u) (hd: S.w d (u 0) = maxCoordinateValuation (S.w d) u) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) u) = logLeNatAbs (maxNonnegative_2 D S.finsuppStrictBound S.δ0 u) := by
  obtain ⟨φ, w584886, w701573, w520599, w311504⟩ := w002286
  have hw: ∀ g, φ (S.w d g) = S.finsuppStrictBound g := by
    intro g
    rw [w520599 (S.w d g) (S.finsuppStrictBound g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact w701573 _ (S.hPrimrecSuccEqZero g)
  have hL10: (⊥ : Γ) = 0 := le_antisymm bot_le zero_le'
  have hbot: φ ⊥ = ⊥ := by rw [hL10, map_zero]
  have hsup: ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => w584886.map_sup x y
  have hnA: φ (maxCoordinateValuation (S.w d) u) = maxCoordinateValuation S.finsuppStrictBound u := by
    unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (u i)
  have hpp: ∀ i j, φ (pp D (S.w d) u i j) = pp D S.finsuppStrictBound u i j := by
    intro i j
    unfold Arithmetic.LevelSeven.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep: φ (maxWronskianRatio D (S.w d) u) = maxWronskianRatio D S.finsuppStrictBound u := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn: φ (pairedWronskianRatio D (S.w d) u) = pairedWronskianRatio D S.finsuppStrictBound u := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [w584886.map_max, hpp, hpp]
  have hL17: φ (smallerPairValuationRatio (S.w d) u) = smallerPairValuationRatio S.finsuppStrictBound u := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [map_div₀, w584886.map_min, w584886.map_max, w584886.map_max, hw, hw, hw, hw, hnA]
  have hL24: S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u := by rw [← hw, ← hnA, hd]
  have hlt: ∀ g h, S.finsuppStrictBound g < S.finsuppStrictBound h → S.w d g < S.w d h := by
    intro g h hgh
    by_contra hc
    have := w584886 (not_lt.mp hc)
    rw [hw, hw] at this
    exact absurd hgh (not_lt.mpr this)
  have hL7: ¬ (S.finsuppStrictBound (u 0+u 1) < S.finsuppStrictBound (u 1) ∧ S.finsuppStrictBound (u 0+u 1) < S.finsuppStrictBound (u 3)) :=
    fun h => hL2 ⟨hL8, hlt _ _ h.1, hlt _ _ h.2⟩
  have hL109: maxNonnegative D (S.w d) (S.δ d) u = matrixIdentityEqToP D (S.w d) (S.δ d) u := by
    unfold Arithmetic.LevelSeven.maxNonnegative; rw [if_neg hL2, if_pos hd]
  have hL62: maxNonnegative D S.finsuppStrictBound S.δ0 u = matrixIdentityEqToP D S.finsuppStrictBound S.δ0 u := by
    unfold Arithmetic.LevelSeven.maxNonnegative; rw [if_neg (fun h => hL7 ⟨h.2.1, h.2.2⟩), if_pos hL24]
  obtain ⟨hL99, w485398⟩ : ∃ hL99, hL99 = S.finsuppStrictBound ((∏ i, u i) *
      jjImpl D (S.δ d) (u 1 / u 3) (u 2 / u 3)^7) / maxCoordinateValuation S.finsuppStrictBound u^4 := ⟨_, rfl⟩
  obtain ⟨hL107, w632629⟩ : ∃ hL107, hL107 = S.finsuppStrictBound ((∏ i, u i) *
      jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)^7) / maxCoordinateValuation S.finsuppStrictBound u^4 := ⟨_, rfl⟩
  have hjk: φ (matrixIdentityEqToP D (S.w d) (S.δ d) u) = hL99 := by
    rw [w485398]; unfold Arithmetic.LevelSeven.matrixIdentityEqToP; rw [map_div₀, map_pow, hw, hnA]
  have hL216: matrixIdentityEqToP D S.finsuppStrictBound S.δ0 u = hL107 := by rw [w632629]; rfl
  have hz: ∀ (w: Valuation F Γ) (δ: F → F), maxNonnegative_2 D w δ u =
      max (max ((maxWronskianRatio D w u*pairedWronskianRatio D w u)^7)
        (((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7))
      (max ((smallerPairValuationRatio w u*maxWronskianRatio D w u)^6*maxNonnegative D w δ u^8) (maxNonnegative D w δ u^14)) := fun _ _ => rfl
  have key: φ (maxNonnegative_2 D (S.w d) (S.δ d) u) = maxNonnegative_2 D S.finsuppStrictBound S.δ0 u := by
    rw [hz, hz, hL109, hL62, hL216]
    simp only [w584886.map_max, map_mul, map_pow, map_div₀, hep, hnn, hL17, hw, hnA, hjk]
    obtain ⟨hL158, hs1, hsn, w718680⟩ := w181512 D S.finsuppStrictBound u hu hL24 hL7
    have hnle: pairedWronskianRatio D S.finsuppStrictBound u ≤ maxWronskianRatio D S.finsuppStrictBound u := hL1.le
    have hB := w601583 K F D S d (u 1 / u 3) (u 2 / u 3)
    have hsplit: jjImpl D (S.δ d) (u 1 / u 3) (u 2 / u 3) = jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3) +
        (jjImpl D (S.δ d) (u 1 / u 3) (u 2 / u 3) - jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by ring
    by_cases hgt: max (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) <
        S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3))
    · have heq: S.finsuppStrictBound (jjImpl D (S.δ d) (u 1 / u 3) (u 2 / u 3)) =
          S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by
        rw [hsplit]
        exact Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hB hgt)
      rw [w485398, w632629, map_mul, map_mul, map_pow, map_pow, heq]
    · have hL146 := not_lt.mp hgt
      have hL208: S.finsuppStrictBound (jjImpl D (S.δ d) (u 1 / u 3) (u 2 / u 3)) ≤
          max (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) := by
        rw [hsplit]
        exact (Valuation.map_add _ _ _).trans (max_le hL146 hB)
      have gam_3 := w485398 ▸ w400703 D S.finsuppStrictBound u hu hL24 hL158 _ hL208
      have hL222 := w632629 ▸ w400703 D S.finsuppStrictBound u hu hL24 hL158 _ hL146
      rw [w593677 _ _ _ _ _ hnle hs1 hsn w718680 gam_3,
        w593677 _ _ _ _ _ hnle hs1 hsn w718680 hL222]
  rw [← w311504, key]
theorem w947012 (a: Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (a: Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [logLeNatAbs]
theorem w477682 (a: Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (a: Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [primrecSucc]
theorem w934123 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0): logLeNatAbs (x*y) = logLeNatAbs x+logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, w947012, w947012, w947012, toAdd_mul,
    ofLex_add, Prod.fst_add]
theorem w302131 (x: Γ): logLeNatAbs x⁻¹ = -logLeNatAbs x := by
  by_cases hx: x = 0
  · simp [hx, logLeNatAbs]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, w947012, w947012, toAdd_inv, ofLex_neg, Prod.fst_neg]
theorem w429257 (x: Γ) (n: ℕ): logLeNatAbs (x^n) = n*logLeNatAbs x := by
  by_cases hx: x = 0
  · rcases n with _ | n
    · rw [pow_zero, ← WithZero.coe_one, w947012]
      simp
    · simp [hx, logLeNatAbs]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_pow, w947012, w947012, toAdd_pow]
  simp [nsmul_eq_mul]
theorem w911036 {x y: Γ} (hx: x ≠ 0) (h: x ≤ y): logLeNatAbs x ≤ logLeNatAbs y := by
  have hy: y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [w947012, w947012]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h))
theorem w742813 {x y: Γ} (hy: y ≠ 0) (h: logLeNatAbs x < logLeNatAbs y): x < y := by
  by_contra h'
  linarith [w911036 hy (not_lt.1 h')]
theorem w234125 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) (ho: primrecSucc x = primrecSucc y)
    (h: logLeNatAbs x = logLeNatAbs y): x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [w947012, w947012] at h
  rw [w477682, w477682, neg_inj] at ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h ho
theorem w359017 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) :
    logLeNatAbs (max x y) = max (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (w911036 hx h)]
  · rw [max_eq_left h, max_eq_left (w911036 hy h)]
theorem w899407 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) :
    logLeNatAbs (min x y) = min (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (w911036 hx h)]
  · rw [min_eq_right h, min_eq_right (w911036 hy h)]
def w580803 (x y: Γ): Prop := (x = 0 ↔ y = 0) ∧ logLeNatAbs x = logLeNatAbs y
theorem w695132 {x x' y y' : Γ} (h: w580803 x x') (k: w580803 y y') :
    w580803 (x*y) (x' * y') := by
  refine ⟨by simp [mul_eq_zero, h.1, k.1], ?_⟩
  by_cases hx: x = 0
  · simp [hx, h.1.1 hx]
  by_cases hy: y = 0
  · simp [hy, k.1.1 hy]
  rw [w934123 hx hy, w934123 (fun e => hx (h.1.2 e)) (fun e => hy (k.1.2 e)),
    h.2, k.2]
theorem w689307 {x x' : Γ} (h: w580803 x x'): w580803 x⁻¹ x'⁻¹ :=
  ⟨by simp [h.1], by rw [w302131, w302131, h.2]⟩
theorem w333481 {x x' y y' : Γ} (h: w580803 x x') (k: w580803 y y') :
    w580803 (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact w695132 h (w689307 k)
theorem w697031 {x x' : Γ} (h: w580803 x x') (n: ℕ) :
    w580803 (x^n) (x' ^ n) :=
  ⟨by simp [pow_eq_zero_iff', h.1], by rw [w429257, w429257, h.2]⟩
theorem w203820 {x x' y y' : Γ} (h: w580803 x x') (k: w580803 y y') :
    w580803 (max x y) (max x' y') := by
  by_cases hx: x = 0
  · rw [hx, h.1.1 hx, max_eq_right (zero_le: (0: Γ) ≤ y), max_eq_right (zero_le: (0: Γ) ≤ y')]
    exact k
  by_cases hy: y = 0
  · rw [hy, k.1.1 hy, max_eq_left (zero_le: (0: Γ) ≤ x), max_eq_left (zero_le: (0: Γ) ≤ x')]
    exact h
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx') (le_max_left _ _))
  · rw [w359017 hx hy, w359017 hx' hy', h.2, k.2]
theorem w716828 {x x' y y' : Γ} (h: w580803 x x') (k: w580803 y y') :
    w580803 (min x y) (min x' y') := by
  by_cases hx: x = 0
  · rw [hx, h.1.1 hx, min_eq_left (zero_le: (0: Γ) ≤ y), min_eq_left (zero_le: (0: Γ) ≤ y')]
    exact ⟨Iff.rfl, rfl⟩
  by_cases hy: y = 0
  · rw [hy, k.1.1 hy, min_eq_right (zero_le: (0: Γ) ≤ x), min_eq_right (zero_le: (0: Γ) ≤ x')]
    exact ⟨Iff.rfl, rfl⟩
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [w899407 hx hy, w899407 hx' hy', h.2, k.2]
theorem w803674 {ι: Type} (s: Finset ι) (f g: ι → Γ)
    (h: ∀ i, w580803 (f i) (g i)): w580803 (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact w203820 (h a) ih
theorem w476921 {F: Type} [Field F]
    {v1 v2: Valuation F Γ} (hl: ∀ g, logLeNatAbs (v1 g) = logLeNatAbs (v2 g)) (g: F) :
    w580803 (v1 g) (v2 g) :=
  ⟨by simp, hl g⟩
theorem w807038 {F: Type} [Field F]
    {v1 v2: Valuation F Γ} (hl: ∀ g, logLeNatAbs (v1 g) = logLeNatAbs (v2 g)) (a: Fin 4 → F) :
    w580803 (maxCoordinateValuation v1 a) (maxCoordinateValuation v2 a) :=
  w803674 _ _ _ fun _ => w476921 hl _
theorem w345554 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {v1 v2: Valuation F Γ} (hl: ∀ g, logLeNatAbs (v1 g) = logLeNatAbs (v2 g)) (u: Fin 4 → F) :
    w580803 (maxWronskianRatio D v1 u) (maxWronskianRatio D v2 u) := by
  unfold maxWronskianRatio
  exact w803674 _ _ _ fun c => by
    unfold pp
    exact w333481 (w476921 hl _) (w697031 (w807038 hl _) 2)
theorem w324489 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {v1 v2: Valuation F Γ} (hl: ∀ g, logLeNatAbs (v1 g) = logLeNatAbs (v2 g)) (u: Fin 4 → F) :
    w580803 (pairedWronskianRatio D v1 u) (pairedWronskianRatio D v2 u) := by
  unfold pairedWronskianRatio pp
  exact w203820
    (w333481 (w476921 hl _) (w697031 (w807038 hl _) 2))
    (w333481 (w476921 hl _) (w697031 (w807038 hl _) 2))
theorem w118476 {F: Type} [Field F]
    {v1 v2: Valuation F Γ} (hl: ∀ g, logLeNatAbs (v1 g) = logLeNatAbs (v2 g)) (u: Fin 4 → F) :
    w580803 (smallerPairValuationRatio v1 u) (smallerPairValuationRatio v2 u) := by
  unfold smallerPairValuationRatio
  exact w333481 (w716828 (w203820 (w476921 hl _)
    (w476921 hl _)) (w203820 (w476921 hl _) (w476921 hl _)))
    (w807038 hl _)
def w672736 {F: Type} [Field F]
    (u: Fin 4 → F) (w: Valuation F Γ) (m: F): Γ :=
  w ((∏ i, existsFrameFlat u i)*m^7) / maxCoordinateValuation w (existsFrameFlat u)^4
def w219304 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (w: Valuation F Γ) (m: F): Γ :=
  max (max ((maxWronskianRatio D w u*pairedWronskianRatio D w u)^7)
      (((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7))
    (max ((smallerPairValuationRatio w u*maxWronskianRatio D w u)^6*w672736 u w m^8) (w672736 u w m^14))
theorem w604679 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (w: Valuation F Γ) (δ: F → F) (hN: ¬ CondSuccCondition D w u)
    (h0: w (u 0) ≠ maxCoordinateValuation w u) :
    maxNonnegative_2 D w δ u = w219304 D u w (jjImpl D δ (u 3 / u 1) (u 0 / u 1)) := by
  simp only [maxNonnegative_2, maxNonnegative, hN, h0, ↓reduceIte]
  rfl
theorem w883442 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {v1 v2: Valuation F Γ} (hl: ∀ g, logLeNatAbs (v1 g) = logLeNatAbs (v2 g)) (u: Fin 4 → F)
    (m: F): w580803 (w219304 D u v1 m) (w219304 D u v2 m) := by
  have hL6: w580803 (w672736 u v1 m) (w672736 u v2 m) :=
    w333481 (w476921 hl _) (w697031 (w807038 hl _) 4)
  have he := w345554 D hl u
  have hs := w118476 hl u
  exact w203820 (w203820 (w697031 (w695132 he
    (w324489 D hl u)) 7) (w697031 (w333481 (w695132
    (w697031 (w333481 (w476921 hl _) (w807038 hl _)) 7)
    (w697031 he 2)) (w697031 hs 5)) 7))
    (w203820 (w695132 (w697031 (w695132 hs he) 6)
    (w697031 hL6 8)) (w697031 hL6 14))
theorem w643211 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (w: Valuation F Γ) {m m' : F} (h: w m = w m') :
    w219304 D u w m = w219304 D u w m' := by
  simp only [w219304, w672736, map_mul, map_pow, h]
theorem w724409 {F: Type} [Field F]
    (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 4): w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem w375254 {F: Type} [Field F]
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0): 0 < maxCoordinateValuation w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu 0)) (w724409 w u 0)
theorem w070189 {F: Type} [Field F]
    (w: Valuation F Γ) (u: Fin 4 → F): maxCoordinateValuation w (existsFrameFlat u) = maxCoordinateValuation w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> exact w724409 w u _
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact w724409 w (existsFrameFlat u) 2
    · exact w724409 w (existsFrameFlat u) 3
    · exact w724409 w (existsFrameFlat u) 0
    · exact w724409 w (existsFrameFlat u) 1
theorem w450717 {F: Type} [Field F]
    (u: Fin 4 → F): ∏ i, existsFrameFlat u i = u 0*u 1*u 2*u 3 := by
  rw [Fin.prod_univ_four]
  show u 2*u 3*u 0*u 1 = _
  ring
theorem w354472 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) :
    w672736 u w (subringIdentity D (u 3 / u 1)) ≤ smallerPairValuationRatio w u*maxWronskianRatio D w u := by
  have hn := w375254 w u hu
  have hp: pp D w u 3 1 ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (3, 1))
  have key: w672736 u w (subringIdentity D (u 3 / u 1)) =
      w (u 0)*w (u 2) / maxCoordinateValuation w u^2*pp D w u 3 1 := by
    unfold w672736 pp
    rw [w070189]
    rw [w450717]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  refine mul_le_mul' ?_ hp
  unfold smallerPairValuationRatio
  have h1: w (u 0)*w (u 2) / maxCoordinateValuation w u ≤ max (w (u 0)) (w (u 1)) := by
    rw [div_le_iff₀ hn]
    exact mul_le_mul' (le_max_left _ _) (w724409 w u 2)
  have h2: w (u 0)*w (u 2) / maxCoordinateValuation w u ≤ max (w (u 2)) (w (u 3)) := by
    rw [div_le_iff₀ hn, mul_comm (w (u 0))]
    exact mul_le_mul' (le_max_left _ _) (w724409 w u 0)
  calc w (u 0)*w (u 2) / maxCoordinateValuation w u^2 = w (u 0)*w (u 2) / maxCoordinateValuation w u / maxCoordinateValuation w u := by
        rw [pow_two, div_div]
    _ ≤ _ := div_le_div_of_nonneg_right (le_min h1 h2) zero_le
theorem w470134 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) :
    w672736 u w (subringIdentity D (u 0 / u 1)) ≤ pairedWronskianRatio D w u := by
  have hn := w375254 w u hu
  have key: w672736 u w (subringIdentity D (u 0 / u 1)) =
      w (u 2)*w (u 3) / maxCoordinateValuation w u^2*pp D w u 0 1 := by
    unfold w672736 pp
    rw [w070189]
    rw [w450717]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  have h: w (u 2)*w (u 3) / maxCoordinateValuation w u^2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), pow_two]
    exact mul_le_mul' (w724409 w u 2) (w724409 w u 3)
  exact (mul_le_of_le_one_left' h).trans (le_max_left _ _)
theorem w043161 {F: Type} [Field F]
    (u: Fin 4 → F) (w: Valuation F Γ) {m m' : F} (h: w m ≤ w m') :
    w672736 u w m ≤ w672736 u w m' := by
  unfold w672736
  simp only [map_mul, map_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_right (pow_le_pow_left' h 7) _) zero_le
theorem w811981 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hb: w (u 1) ≤ w (u 0+u 1) ∨ w (u 3) ≤ w (u 0+u 1)) :
    smallerPairValuationRatio w u ≤ w (u 0+u 1) / maxCoordinateValuation w u := by
  unfold smallerPairValuationRatio
  apply div_le_div_of_nonneg_right _ zero_le
  rcases hb with h | h
  · apply min_le_of_left_le
    refine max_le ?_ h
    have e: w (u 0) = w ((u 0+u 1) - u 1) := by congr 1; ring
    rw [e]
    exact Valuation.map_sub_le w le_rfl h
  · apply min_le_of_right_le
    refine max_le ?_ h
    have hs := hu.eq
    simp only [Fin.sum_univ_four] at hs
    have e: w (u 2) = w (-(u 0+u 1) - u 3) := by congr 1; linear_combination hs
    rw [e]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]) h
theorem w856925 {F: Type} [Field F]
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0): 0 < smallerPairValuationRatio w u := by
  unfold smallerPairValuationRatio
  refine zero_lt_iff.2 (div_ne_zero ?_ (w375254 w u hu).ne')
  rcases min_choice (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with e | e <;> rw [e]
  · exact ((Valuation.pos_iff w).2 (hu 0)).trans_le (le_max_left _ _) |>.ne'
  · exact ((Valuation.pos_iff w).2 (hu 2)).trans_le (le_max_left _ _) |>.ne'
theorem w038393 {F: Type} [Field F]
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0): smallerPairValuationRatio w u ≤ 1 := by
  unfold smallerPairValuationRatio
  rw [div_le_one₀ (w375254 w u hu)]
  exact min_le_of_left_le (max_le (w724409 w u 0) (w724409 w u 1))
theorem w958424 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hz: pairedWronskianRatio D w u < maxWronskianRatio D w u) (hb: w (u 1) ≤ w (u 0+u 1) ∨ w (u 3) ≤ w (u 0+u 1)) (m: F)
    (hm: w672736 u w m ≤ smallerPairValuationRatio w u*maxWronskianRatio D w u ∨ w672736 u w m ≤ pairedWronskianRatio D w u) :
    w219304 D u w m = max ((maxWronskianRatio D w u*pairedWronskianRatio D w u)^7)
      (((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7) := by
  unfold w219304
  apply max_eq_left
  have hs1 := w038393 w u hu.ne
  have hs0 := w856925 w u hu.ne
  have hst := w811981 D w u hu hb
  have hNe := hz.le
  generalize w672736 u w m = j at hm ⊢
  generalize smallerPairValuationRatio w u = s at *
  generalize maxWronskianRatio D w u = e at *
  generalize pairedWronskianRatio D w u = N at *
  generalize w (u 0+u 1) / maxCoordinateValuation w u = t at *
  rcases hm with h | h
  · have key: (s*e)^14 ≤ (t^7*e^2 / s^5)^7 := by
      rw [show (s*e)^14 = ((s*e)^2)^7 by rw [← pow_mul]]
      apply pow_le_pow_left'
      rw [le_div_iff₀ (pow_pos hs0 5), mul_pow, mul_right_comm, ← pow_add]
      exact mul_le_mul' (pow_le_pow_left' hst 7) le_rfl
    apply max_le
    · calc (s*e)^6*j^8 ≤ (s*e)^6*(s*e)^8 :=
          mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (s*e)^14 := by rw [← pow_add]
        _ ≤ _ := key.trans (le_max_right _ _)
    · exact (pow_le_pow_left' h 14).trans (key.trans (le_max_right _ _))
  · have w456038: e^6*N^8 ≤ (e*N)^7 :=
      calc e^6*N^8 = e^6*N^7*N := by rw [pow_succ N 7, mul_assoc]
        _ ≤ e^6*N^7*e := mul_le_mul_right hNe _
        _ = (e*N)^7 := by rw [mul_pow, pow_succ e 6]; simp only [mul_comm, mul_assoc]
    apply max_le
    · calc (s*e)^6*j^8 ≤ e^6*N^8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_of_le_one_left' hs1) 6) (pow_le_pow_left' h 8)
        _ ≤ _ := w456038.trans (le_max_left _ _)
    · calc j^14 ≤ N^14 := pow_le_pow_left' h 14
        _ = N^6*N^8 := by rw [← pow_add]
        _ ≤ e^6*N^8 := mul_le_mul_left (pow_le_pow_left' hNe 6) _
        _ ≤ _ := w456038.trans (le_max_left _ _)
theorem w249600 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {a b: F} (h: S.finsuppStrictBound a < S.finsuppStrictBound b): S.w d a < S.w d b := by
  have hb: b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha: a = 0
  · subst ha
    simpa using (Valuation.pos_iff (S.w d)).2 hb
  have ha0: S.finsuppStrictBound a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hL10: S.finsuppStrictBound b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  apply w742813 ((Valuation.ne_zero_iff _).2 hb)
  rw [S.size, S.size]
  refine lt_of_le_of_ne (w911036 ha0 h.le) fun e => h.ne ?_
  exact w234125 ha0 hL10 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) e
theorem w048241 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (q0: F → F) (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL3: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d: S.Dir)
    (hL1: pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (hL8: pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u) (hL2: ¬ CondSuccCondition D (S.w d) u) (h0: S.finsuppStrictBound (u 0) ≠ maxCoordinateValuation S.finsuppStrictBound u) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) u) = logLeNatAbs (maxNonnegative_2 D S.finsuppStrictBound S.δ0 u) := by
  have hL0 := hu.ne
  have hl: ∀ g, logLeNatAbs (S.w d g) = logLeNatAbs (S.finsuppStrictBound g) := S.size d
  have hL7: ¬ CondSuccCondition D S.finsuppStrictBound u := by
    rintro ⟨_, h1, h3⟩
    exact hL2 ⟨hL8, w249600 D S d h1, w249600 D S d h3⟩
  have hL24: S.w d (u 0) ≠ maxCoordinateValuation (S.w d) u := by
    intro e
    apply h0
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (u i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u k) := hk
    have hlg: logLeNatAbs (S.finsuppStrictBound (u 0)) = logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound u) := by
      rw [← hl, e]
      exact (w807038 hl u).2
    refine w234125 ((Valuation.ne_zero_iff _).2 (hL0 0)) ?_ ?_ hlg
    · rw [hk']
      exact (Valuation.ne_zero_iff _).2 (hL0 k)
    · rw [hk', S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]
  rw [w604679 D u (S.w d) (S.δ d) hL2 hL24, w604679 D u S.finsuppStrictBound S.δ0 hL7 h0]
  have hL33 := w601583 K F D S d (u 3 / u 1) (u 0 / u 1)
  generalize jjImpl D (S.δ d) (u 3 / u 1) (u 0 / u 1) = M' at hL33 ⊢
  generalize jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1) = M at hL33 ⊢
  have hL43: w219304 D u S.finsuppStrictBound M' = w219304 D u S.finsuppStrictBound M := by
    by_cases hL132: S.finsuppStrictBound M' = S.finsuppStrictBound M
    · exact w643211 D u S.finsuppStrictBound hL132
    have hmax: S.finsuppStrictBound M' ≤ max (S.finsuppStrictBound (subringIdentity D (u 3 / u 1))) (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) ∧
        S.finsuppStrictBound M ≤ max (S.finsuppStrictBound (subringIdentity D (u 3 / u 1))) (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) := by
      rcases lt_or_gt_of_ne hL132 with h | h
      · have e: S.finsuppStrictBound (M' - M) = S.finsuppStrictBound M := Valuation.map_sub_eq_of_lt_right S.finsuppStrictBound h
        rw [e] at hL33
        exact ⟨h.le.trans hL33, hL33⟩
      · have e: S.finsuppStrictBound (M' - M) = S.finsuppStrictBound M' := Valuation.map_sub_eq_of_lt_left S.finsuppStrictBound h
        rw [e] at hL33
        exact ⟨hL33, h.le.trans hL33⟩
    have hb: S.finsuppStrictBound (u 1) ≤ S.finsuppStrictBound (u 0+u 1) ∨ S.finsuppStrictBound (u 3) ≤ S.finsuppStrictBound (u 0+u 1) := by
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      exact hL7 ⟨hL1, hc.1, hc.2⟩
    have hm: ∀ m, S.finsuppStrictBound m ≤ max (S.finsuppStrictBound (subringIdentity D (u 3 / u 1))) (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) →
        w672736 u S.finsuppStrictBound m ≤ smallerPairValuationRatio S.finsuppStrictBound u*maxWronskianRatio D S.finsuppStrictBound u ∨ w672736 u S.finsuppStrictBound m ≤ pairedWronskianRatio D S.finsuppStrictBound u := by
      intro m hm
      rcases le_max_iff.1 hm with h | h
      · exact Or.inl ((w043161 u S.finsuppStrictBound h).trans (w354472 D S.finsuppStrictBound u hL0))
      · exact Or.inr ((w043161 u S.finsuppStrictBound h).trans (w470134 D S.finsuppStrictBound u hL0))
    rw [w958424 D S.finsuppStrictBound u hu hL1 hb M' (hm _ hmax.1),
      w958424 D S.finsuppStrictBound u hu hL1 hb M (hm _ hmax.2)]
  rw [← hL43]
  exact (w883442 D hl u M').2
theorem w833942 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {a b: F} (ha: a ≠ 0) (hb: b ≠ 0): subringIdentity D (a / b) = D a / a - D b / b := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w607442 {F: Type} [Field F] (w: Valuation F Γ) (a b x y: F) :
    w (a*b*(x - y)^7) = w (b*a*(y - x)^7) := by
  rw [show b*a*(y - x)^7 = -(a*b*(x - y)^7) by ring, Valuation.map_neg]
theorem w973202 (m a b c x A: Γ) (hm: m ≠ 0) (hb: b ≤ m) (hc: c ≤ m)
    (h: m*x ≤ c*A): a*b*x^7 ≤ a*c*A^7 := by
  have h7: (m*x)^7 ≤ (c*A)^7 := pow_le_pow_left' h 7
  have hk: b*c^6 ≤ m^7 := by
    calc b*c^6 ≤ m*m^6 := mul_le_mul' hb (pow_le_pow_left' hc 6)
      _ = m^7 := by rw [pow_succ' m 6]
  have hL175: m^7*(a*b*x^7) ≤ m^7*(a*c*A^7) := by
    calc m^7*(a*b*x^7) = a*b*(m*x)^7 := by rw [mul_pow]; ac_rfl
      _ ≤ a*b*(c*A)^7 := mul_le_mul' le_rfl h7
      _ = (b*c^6)*(a*c*A^7) := by
        rw [mul_pow, pow_succ c 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ m^7*(a*c*A^7) := mul_le_mul' hk le_rfl
  have hL125: m^7 ≠ 0 := pow_ne_zero _ hm
  calc a*b*x^7 = (m^7)⁻¹*(m^7*(a*b*x^7)) := (inv_mul_cancel_left₀ hL125 _).symm
    _ ≤ (m^7)⁻¹*(m^7*(a*c*A^7)) := mul_le_mul' le_rfl hL175
    _ = a*c*A^7 := inv_mul_cancel_left₀ hL125 _
theorem w396445 {F: Type} [Field F] (w: Valuation F Γ) (m P Q: Γ)
    (a b c e la lb lc le: F) (hm: w (a+b) = m) (hm0: m ≠ 0) (ha: w a ≤ m) (hb: w b ≤ m)
    (hc: w c ≤ m) (he: w e ≤ m) (hs: c+e = -(a+b))
    (hl: a*la+b*lb+c*lc+e*le = 0)
    (hP: w (a*b*(la - lb)^7) = P) (hQ: w (c*e*(lc - le)^7) = Q) :
    w (a*c*(la - lc)^7) ≤ max P Q := by
  have w759487: (a+b)*(la - lc) = -(b*(lb - la)+e*(le - lc)) := by
    linear_combination hl - lc*hs
  have hx: m*w (la - lc) ≤ max (w b*w (la - lb)) (w e*w (lc - le)) := by
    rw [← hm, ← Valuation.map_mul, w759487, Valuation.map_neg]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_sub_swap w lb la,
      Valuation.map_sub_swap w le lc]
  rw [← hP, ← hQ]
  simp only [Valuation.map_mul, Valuation.map_pow]
  rcases le_max_iff.mp hx with h | h
  · exact le_max_of_le_left (w973202 m (w a) (w c) (w b) _ _ hm0 hc hb h)
  · refine le_max_of_le_right ?_
    calc w a*w c*w (la - lc)^7 = w c*w a*w (la - lc)^7 := by ac_rfl
      _ ≤ _ := w973202 m (w c) (w a) (w e) _ _ hm0 ha he h
theorem w897941 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem w963810 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hz: Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u): w (u 0+u 1) < maxCoordinateValuation w u := by
  have hle: w (u 0+u 1) ≤ maxCoordinateValuation w u :=
    (Valuation.map_add _ _ _).trans (max_le (w897941 w u 0) (w897941 w u 1))
  rcases lt_or_eq_of_le hle with h | hm
  · exact h
  exfalso
  refine (not_le.mpr hz) ?_
  have hm0: maxCoordinateValuation w u ≠ 0 := by
    rw [← hm]; exact (Valuation.ne_zero_iff w).mpr (hu.off 0 1 (by decide))
  have h4: u 0+u 1+u 2+u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hD: D (u 0)+D (u 1)+D (u 2)+D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have hul: ∀ i, u i*(D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hu.ne i)
  have hl: u 0*(D (u 0) / u 0)+u 1*(D (u 1) / u 1)+u 2*(D (u 2) / u 2) +
      u 3*(D (u 3) / u 3) = 0 := by rw [hul, hul, hul, hul]; exact hD
  have hL186: u 2+u 3 = -(u 0+u 1) := by linear_combination h4
  have hL203: u 3+u 2 = -(u 0+u 1) := by linear_combination h4
  have hL134: w (u 1+u 0) = maxCoordinateValuation w u := by rw [add_comm]; exact hm
  have hb := w897941 w u
  have hpp: ∀ i j, Arithmetic.LevelSeven.pp D w u i j =
      w (u i*u j*(D (u i) / u i - D (u j) / u j)^7) / maxCoordinateValuation w u^2 := by
    intro i j
    unfold Arithmetic.LevelSeven.pp
    rw [w833942 D (hu.ne i) (hu.ne j)]
  have key: ∀ i j, w (u i*u j*(D (u i) / u i - D (u j) / u j)^7) ≤
      max (w (u 0*u 1*(D (u 0) / u 0 - D (u 1) / u 1)^7))
        (w (u 2*u 3*(D (u 2) / u 2 - D (u 3) / u 3)^7)) := by
    have hL136 := w396445 w _ _ _ (u 0) (u 1) (u 2) (u 3)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 2) / u 2) (D (u 3) / u 3) hm hm0 (hb 0) (hb 1)
      (hb 2) (hb 3) hL186 hl rfl rfl
    have hL138 := w396445 w _ _ _ (u 0) (u 1) (u 3) (u 2)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 3) / u 3) (D (u 2) / u 2) hm hm0 (hb 0) (hb 1)
      (hb 3) (hb 2) hL203 (by linear_combination hl) rfl (w607442 w _ _ _ _)
    have hL141 := w396445 w _ _ _ (u 1) (u 0) (u 2) (u 3)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 2) / u 2) (D (u 3) / u 3) hL134 hm0 (hb 1) (hb 0)
      (hb 2) (hb 3) (by linear_combination h4) (by linear_combination hl)
      (w607442 w _ _ _ _) rfl
    have hL149 := w396445 w _ _ _ (u 1) (u 0) (u 3) (u 2)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 3) / u 3) (D (u 2) / u 2) hL134 hm0 (hb 1) (hb 0)
      (hb 3) (hb 2) (by linear_combination h4) (by linear_combination hl)
      (w607442 w _ _ _ _) (w607442 w _ _ _ _)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (simp only [sub_self]; simp)
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact (w607442 w _ _ _ _).le.trans (le_max_left _ _)
      | exact (w607442 w _ _ _ _).le.trans (le_max_right _ _)
      | exact hL136 | exact hL138 | exact hL141 | exact hL149
      | exact (w607442 w _ _ _ _).le.trans hL136
      | exact (w607442 w _ _ _ _).le.trans hL138
      | exact (w607442 w _ _ _ _).le.trans hL141
      | exact (w607442 w _ _ _ _).le.trans hL149
  unfold Arithmetic.LevelSeven.maxWronskianRatio Arithmetic.LevelSeven.pairedWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  have hL119: ∀ x y: Γ, x ≤ y → x / maxCoordinateValuation w u^2 ≤ y / maxCoordinateValuation w u^2 := fun x y h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  rw [hpp, hpp, hpp]
  rcases le_max_iff.mp (key c.1 c.2) with h | h
  · exact le_max_of_le_left (hL119 _ _ h)
  · exact le_max_of_le_right (hL119 _ _ h)
theorem w107657 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) (h: logLeNatAbs x < logLeNatAbs y): x < y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h
theorem w589634 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) (hx0: primrecSucc x = 0) (hy0: primrecSucc y = 0)
    (h: x < y): logLeNatAbs x < logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hx0 hy0
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · rw [hx0, hy0] at h; exact absurd h (lt_irrefl _)
theorem w177550 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (q0: F → F) (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL3: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d: S.Dir)
    (hL1: pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (hL8: pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u) (hL2: ¬ CondSuccCondition D (S.w d) u) (h0: S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u) (hd: S.w d (u 0) ≠ maxCoordinateValuation (S.w d) u) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) u) = logLeNatAbs (maxNonnegative_2 D S.finsuppStrictBound S.δ0 u) := by
  exfalso
  apply hL2
  have hL0: ∀ (v: Valuation F Γ) {g: F}, g ≠ 0 → v g ≠ 0 :=
    fun v g hg => (Valuation.ne_zero_iff v).mpr hg
  have hL10 := w963810 D S.finsuppStrictBound u hu hL1
  have hL59 := w963810 D (S.w d) u hu hL8
  have h4: u 0+u 1+u 2+u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have h1: S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u := by
    have hlt: S.finsuppStrictBound (u 0+u 1) < S.finsuppStrictBound (-u 0) := by rw [Valuation.map_neg, h0]; exact hL10
    have := Valuation.map_add_eq_of_lt_right S.finsuppStrictBound hlt
    rw [show u 0+u 1 + -u 0 = u 1 by ring, Valuation.map_neg] at this
    rw [this, h0]
  have hL24: S.w d (u 0) < maxCoordinateValuation (S.w d) u := lt_of_le_of_ne (w897941 _ u 0) hd
  have hL87: S.w d (u 1) < maxCoordinateValuation (S.w d) u := by
    refine lt_of_le_of_ne (w897941 _ u 1) fun w477685 => ?_
    have := Valuation.map_add_eq_of_lt_right (S.w d) (hL24.trans_eq w477685.symm)
    exact absurd (this.trans w477685) (ne_of_lt hL59)
  have h23: S.w d (u 2+u 3) < maxCoordinateValuation (S.w d) u := by
    rw [show u 2+u 3 = -(u 0+u 1) by linear_combination h4, Valuation.map_neg]; exact hL59
  have h3: S.w d (u 3) = maxCoordinateValuation (S.w d) u := by
    by_contra h3
    have hL81: S.w d (u 3) < maxCoordinateValuation (S.w d) u := lt_of_le_of_ne (w897941 _ u 3) h3
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    change maxCoordinateValuation (S.w d) u = S.w d (u k) at hk
    fin_cases k
    · exact absurd hk (ne_of_gt hL24)
    · exact absurd hk (ne_of_gt hL87)
    · have := Valuation.map_add_eq_of_lt_left (S.w d) (hL81.trans_eq hk)
      exact absurd (this.trans hk.symm) (ne_of_lt h23)
    · exact absurd hk (ne_of_gt hL81)
  refine ⟨hL8, ?_, h3 ▸ hL59⟩
  apply w107657 (hL0 _ (hu.off 0 1 (by decide))) (hL0 _ (hu.ne 1))
  rw [S.size, S.size]
  apply w589634 (hL0 _ (hu.off 0 1 (by decide))) (hL0 _ (hu.ne 1)) (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)
  rw [h1]
  exact hL10
theorem w577751 (x: Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x: Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]
theorem w306435 (x: Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (x: Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [primrecSucc]
def w413933: Γ →*₀ ℝ where
  toFun γ := if γ = 0 then 0 else Real.exp (logLeNatAbs γ)
  map_zero' := by simp
  map_one' := by
    have h1: (1: Γ) = ((1: Multiplicative (ℝ ×ₗ ℤ)): Γ) := rfl
    simp only [one_ne_zero, ↓reduceIte, h1, w577751]
    simp
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← WithZero.coe_mul]
    simp only [WithZero.coe_ne_zero, ↓reduceIte, w577751, toAdd_mul, ofLex_add,
      Prod.fst_add, Real.exp_add]
theorem w163793 {a: Γ} (ha: a ≠ 0): w413933 a = Real.exp (logLeNatAbs a) := by
  simp [w413933, ha]
theorem w240245 {a: Γ}: w413933 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    rw [w163793 ha] at h
    exact (Real.exp_pos _).ne' h
  · rintro rfl
    simp
theorem w230070 (a: Γ): 0 ≤ w413933 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [w163793 ha]
    exact (Real.exp_pos _).le
theorem w713484: Monotone w413933 := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using w230070 b
  have hb: b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [w163793 ha, w163793 hb]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [w577751, w577751]
  apply Real.exp_le_exp.mpr
  have h2: Multiplicative.toAdd x ≤ Multiplicative.toAdd y :=
    Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hab)
  exact (Prod.Lex.le_iff'.mp h2).1
theorem w715139 {a b: Γ} (h: logLeNatAbs a = logLeNatAbs b) (hz: a = 0 ↔ b = 0) :
    w413933 a = w413933 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [hz.mp rfl]
  · rw [w163793 ha, w163793 (fun hb => ha (hz.mpr hb)), h]
theorem w875302 {a b: Γ} (h: w413933 a = w413933 b): logLeNatAbs a = logLeNatAbs b := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb: b = 0 := w240245.mp (by rw [← h]; simp)
    rw [hb]
  have hb: b ≠ 0 := fun hb => ha (w240245.mp (by rw [h, hb]; simp))
  rw [w163793 ha, w163793 hb] at h
  exact Real.exp_injective h
theorem w434098 {a b: Γ} (ha: primrecSucc a = 0) (hb: primrecSucc b = 0)
    (h: w413933 a = w413933 b): a = b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact (w240245.mp (by rw [← h]; simp)).symm
  have hL10: b ≠ 0 := fun hb => ha0 (w240245.mp (by rw [h, hb]; simp))
  have hl := w875302 h
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hL10
  rw [w577751, w577751] at hl
  rw [w306435] at ha hb
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)
theorem w775765 (a b: Γ) :
    w413933 (max a b) = max (w413933 a) (w413933 b) :=
  w713484.map_max
theorem w244558 (a b: Γ) :
    w413933 (min a b) = min (w413933 a) (w413933 b) :=
  w713484.map_min
theorem w465450 (f: Fin 4 → Γ) :
    Finset.univ.sup f = max (max (max (f 0) (f 1)) (f 2)) (f 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨⟨Finset.le_sup (f := f) (Finset.mem_univ 0),
      Finset.le_sup (f := f) (Finset.mem_univ 1)⟩,
      Finset.le_sup (f := f) (Finset.mem_univ 2)⟩, Finset.le_sup (f := f) (Finset.mem_univ 3)⟩
def w447904 {F: Type} [Field F] (w: Valuation F Γ) (x: F): ℝ := w413933 (w x)
theorem w359363 {F: Type} [Field F] (w: Valuation F Γ) (x y: F) :
    w447904 w (x*y) = w447904 w x*w447904 w y := by
  simp [w447904]
theorem w937143 {F: Type} [Field F] (w: Valuation F Γ) (x y: F) :
    w447904 w (x / y) = w447904 w x / w447904 w y := by
  simp [w447904, map_div₀]
theorem w529294 {F: Type} [Field F] (w: Valuation F Γ) (x: F) :
    w447904 w x⁻¹ = (w447904 w x)⁻¹ := by
  simp [w447904, map_inv₀]
theorem w696775 {F: Type} [Field F] (w: Valuation F Γ) (x: F) (n: ℕ) :
    w447904 w (x^n) = w447904 w x^n := by
  simp [w447904]
theorem w794161 {F: Type} [Field F] (w: Valuation F Γ) (x: F) :
    w447904 w (-x) = w447904 w x := by
  simp [w447904]
theorem w288532 {F: Type} [Field F] (w: Valuation F Γ): w447904 w 1 = 1 := by
  simp [w447904]
theorem w830984 {F: Type} [Field F] (w: Valuation F Γ) (x: F) :
    0 ≤ w447904 w x := w230070 _
theorem w766654 {F: Type} [Field F] (w: Valuation F Γ) {x: F} (hx: x ≠ 0) :
    0 < w447904 w x := by
  refine lt_of_le_of_ne (w830984 w x) (fun h => hx ?_)
  exact (Valuation.zero_iff w).mp (w240245.mp h.symm)
theorem w341658 {F: Type} [Field F] (w: Valuation F Γ) {x: F} {c: Γ} (h: w x ≤ c) :
    w447904 w x ≤ w413933 c := w713484 h
theorem w195531 {F: Type} [Field F] (w: Valuation F Γ) (x y: F) :
    w447904 w (x+y) ≤ max (w447904 w x) (w447904 w y) := by
  unfold w447904
  rw [← w775765]
  exact w713484 (w.map_add x y)
theorem w422306 {F: Type} [Field F] (w: Valuation F Γ) (x y: F) :
    w447904 w (x - y) ≤ max (w447904 w x) (w447904 w y) := by
  rw [sub_eq_add_neg, ← w794161 w y]
  exact w195531 w x (-y)
theorem w980620 {F: Type} [Field F] (w: Valuation F Γ) (x y: F) :
    w447904 w x ≤ max (w447904 w (x - y)) (w447904 w y) := by
  have := w195531 w (x - y) y
  rwa [sub_add_cancel] at this
theorem w240530 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (g h: F) :
    w447904 w (δ (g+h) - δ g - δ h) ≤
      w447904 w 2*max (w447904 w g) (w447904 w h) := by
  have := w713484 (hδ.add g h)
  simpa [w447904, w775765] using this
theorem w907845 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (g h: F) :
    w447904 w (δ (g*h) - g*δ h - h*δ g) ≤
      w447904 w 2*(w447904 w g*w447904 w h) := by
  have := w713484 (hδ.mul g h)
  simpa [w447904] using this
theorem w499369 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have := hδ.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
theorem w489303 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ): w447904 w (δ 1) ≤ w447904 w 2 := by
  have := w907845 hδ 1 1
  simp only [w288532, one_mul, mul_one] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, w794161] at this
theorem w230511 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ): w447904 w (δ (-1)) ≤ w447904 w 2 := by
  have h1 := w240530 hδ 1 (-1)
  rw [add_neg_cancel, w499369 hδ, w794161, w288532, max_self, mul_one] at h1
  have h2 := w980620 w (δ (-1)) (-(0 - δ 1 - δ (-1)))
  rw [show δ (-1) - -(0 - δ 1 - δ (-1)) = -δ 1 by ring, w794161, w794161] at h2
  exact h2.trans (max_le (w489303 hδ) h1)
theorem w522473 {F: Type} [Field F] (w: Valuation F Γ) (h2: (2: F) ≠ 0) {x: F} {c: ℝ}
    (h: w447904 w x ≤ w447904 w 2*c): w447904 w (x / 2) ≤ c := by
  rw [w937143, div_le_iff₀ (w766654 w h2)]
  linarith
theorem w796161 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {g h h' : F}
    (hg: g ≠ 0) (hh: h ≠ 0) (hh' : h' ≠ 0) :
    w447904 w (jjImpl D δ g (h*h') - jjImpl D δ g h - jjImpl D δ g h') ≤ w447904 w (subringIdentity D g) := by
  have e: jjImpl D δ g (h*h') - jjImpl D δ g h - jjImpl D δ g h' =
      (-(δ (h*h') - h*δ h' - h' * δ h)*(D g / g) / (h*h')) / 2 := by
    unfold jjImpl symbol
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply w522473 w h2
  rw [w937143, w359363, w794161, w359363,
    div_le_iff₀ (mul_pos (w766654 w hh) (w766654 w hh'))]
  have := w907845 hδ h h'
  have hn := w830984 w (subringIdentity D g)
  unfold subringIdentity at hn ⊢
  nlinarith [w830984 w (D g / g)]
theorem w876381 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {g: F} (hg: g ≠ 0) :
    w447904 w (jjImpl D δ g (-1)) ≤ w447904 w (subringIdentity D g) := by
  have e: jjImpl D δ g (-1) = δ (-1)*(D g / g) / 2 := by
    unfold jjImpl symbol
    rw [map_neg, D.map_one_eq_zero]
    field_simp
    ring
  rw [e]
  apply w522473 w h2
  rw [w359363]
  unfold subringIdentity
  exact mul_le_mul_of_nonneg_right (w230511 hδ) (w830984 _ _)
theorem w697429 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {g h: F}
    (hg: g ≠ 0) (hh: h ≠ 0) :
    w447904 w (jjImpl D δ g (-h) - jjImpl D δ g h) ≤ w447904 w (subringIdentity D g) := by
  have h1 := w796161 D hδ h2 hg (neg_ne_zero.mpr one_ne_zero) hh
  rw [neg_one_mul] at h1
  have h3 := w195531 w (jjImpl D δ g (-h) - jjImpl D δ g (-1) - jjImpl D δ g h) (jjImpl D δ g (-1))
  rw [show jjImpl D δ g (-h) - jjImpl D δ g (-1) - jjImpl D δ g h+jjImpl D δ g (-1) =
    jjImpl D δ g (-h) - jjImpl D δ g h by ring] at h3
  exact h3.trans (max_le h1 (w876381 D hδ h2 hg))
theorem w325736 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g: F): jjImpl D δ g g = 0 := by
  unfold jjImpl symbol
  simp
theorem w935113 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {g h: F}
    (hg: g ≠ 0) (hh: h ≠ 0) :
    w447904 w (jjImpl D δ g⁻¹ h+jjImpl D δ g h) ≤ w447904 w (subringIdentity D h) := by
  have e: jjImpl D δ g⁻¹ h+jjImpl D δ g h =
      (δ 1 - (δ (g*g⁻¹) - g*δ g⁻¹ - g⁻¹*δ g))*(D h / h) / 2 := by
    rw [mul_inv_cancel₀ hg]
    unfold jjImpl symbol
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply w522473 w h2
  rw [w359363]
  unfold subringIdentity
  apply mul_le_mul_of_nonneg_right _ (w830984 _ _)
  have hm := w907845 hδ g g⁻¹
  have hgg: w447904 w g*w447904 w g⁻¹ = 1 := by
    rw [← w359363, mul_inv_cancel₀ hg, w288532]
  rw [hgg, mul_one] at hm
  exact (w422306 w _ _).trans (max_le (w489303 hδ) hm)
end WronskianDirection
end Arithmetic.LevelSeven
end
end

/- P.M93768 · DirectionalValuations.MapMax -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace WronskianDirection
theorem w029913 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {g h: F}
    (hg: g ≠ 0) (hh: h ≠ 0) (hL251: 1+h ≠ 0) :
    w447904 w ((1+h)*jjImpl D δ g (1+h) - h*jjImpl D δ g h) ≤
      max 1 (w447904 w h)*w447904 w (subringIdentity D g) := by
  have e: (1+h)*jjImpl D δ g (1+h) - h*jjImpl D δ g h =
      -((δ (1+h) - δ 1 - δ h)+δ 1)*(D g / g) / 2 := by
    unfold jjImpl symbol
    rw [map_add, D.map_one_eq_zero, zero_add]
    field_simp
    ring
  rw [e]
  apply w522473 w h2
  rw [w359363, w794161]
  unfold subringIdentity
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (w830984 _ _)
  have ha := w240530 hδ 1 h
  rw [w288532] at ha
  have h1 := w489303 hδ
  have h2p := w830984 w 2
  refine (w195531 w _ _).trans (max_le ha ?_)
  nlinarith [le_max_left 1 (w447904 w h)]
theorem w830787 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (x: F) :
    w447904 w (subringIdentity D x) = w447904 w (D x) / w447904 w x := by
  unfold subringIdentity
  rw [w937143]
theorem w154295 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x: F): subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w694431 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) {x: F} (hx: x ≠ 0) :
    w447904 w (subringIdentity D x⁻¹) = w447904 w (subringIdentity D x) := by
  have e: subringIdentity D x⁻¹ = -subringIdentity D x := by
    unfold subringIdentity
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
  rw [e, w794161]
theorem w920650 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    w447904 w (subringIdentity D (x*y)) ≤ max (w447904 w (subringIdentity D x)) (w447904 w (subringIdentity D y)) := by
  have e: subringIdentity D (x*y) = subringIdentity D x+subringIdentity D y := by
    unfold subringIdentity
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact w195531 w _ _
theorem w241956 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) {c: F} (h: w447904 w (1+c) = w447904 w c) :
    w447904 w (subringIdentity D (1+c)) = w447904 w (subringIdentity D c) := by
  rw [w830787, w830787, h, map_add, D.map_one_eq_zero, zero_add]
theorem w466959 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ δ' : F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {U h: F}
    (hU: U ≠ 0) (hh: h ≠ 0) (hk: 1+h ≠ 0)
    (hL35: w447904 w (jjImpl D δ' U (-(1+h)) - jjImpl D δ U (-(1+h))) ≤
      max (w447904 w (subringIdentity D U)) (w447904 w (subringIdentity D (-(1+h)))))
    (hL51: w447904 w h = 1) (hrk: w447904 w (1+h) = 1) :
    w447904 w (-(1+h)*jjImpl D δ' U (-(1+h))+h*jjImpl D δ U h) ≤
      max (w447904 w (subringIdentity D U)) (w447904 w (subringIdentity D h)) := by
  have hL211: w447904 w (subringIdentity D (-(1+h))) = w447904 w (subringIdentity D h) := by
    rw [w154295, w241956 D w (hrk.trans hL51.symm)]
  rw [hL211] at hL35
  have e: -(1+h)*jjImpl D δ' U (-(1+h))+h*jjImpl D δ U h =
      -(1+h)*(jjImpl D δ' U (-(1+h)) - jjImpl D δ U (-(1+h))) +
      (-(1+h)*(jjImpl D δ U (-(1+h)) - jjImpl D δ U (1+h))) +
      -((1+h)*jjImpl D δ U (1+h) - h*jjImpl D δ U h) := by ring
  rw [e]
  have t2 := w697429 D hδ h2 hU hk
  have w823203 := w029913 D hδ h2 hU hh hk
  rw [hL51, max_self, one_mul] at w823203
  refine (w195531 w _ _).trans (max_le ((w195531 w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [w359363, w794161, hrk, one_mul]
    exact hL35
  · rw [w359363, w794161, hrk, one_mul]
    exact t2.trans (le_max_left _ _)
  · rw [w794161]
    exact w823203.trans (le_max_left _ _)
theorem w020883 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ δ' : F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {U b: F}
    (hU: U ≠ 0) (hb: b ≠ 0) (hA: 1 + -(b*U⁻¹) ≠ 0)
    (hL35: w447904 w (jjImpl D δ' U b - jjImpl D δ U b) ≤
      max (w447904 w (subringIdentity D U)) (w447904 w (subringIdentity D b)))
    (hL48: w447904 w b = w447904 w U) (hL92: w447904 w (1 + -(b*U⁻¹)) ≤ 1) :
    w447904 w (b*jjImpl D δ' U b - U*(1 + -(b*U⁻¹))*jjImpl D δ U⁻¹ (-(1 + -(b*U⁻¹)))) ≤
      w447904 w U*max (w447904 w (subringIdentity D U)) (w447904 w (subringIdentity D b)) := by
  set V := U⁻¹ with hV
  set m := -(b*V) with hm
  set A := 1+m with w948971
  have hV0: V ≠ 0 := inv_ne_zero hU
  have hL147: b*V ≠ 0 := mul_ne_zero hb hV0
  have hm0: m ≠ 0 := neg_ne_zero.mpr hL147
  have hL52 := w766654 w hU
  have hrm: w447904 w m = 1 := by
    rw [hm, w794161, w359363, hV, w529294, hL48]
    field_simp
  have hL217: w447904 w (subringIdentity D V) = w447904 w (subringIdentity D U) := w694431 D w hU
  have e: b*jjImpl D δ' U b - U*A*jjImpl D δ V (-A) =
      b*(jjImpl D δ' U b - jjImpl D δ U b)+b*(jjImpl D δ V b+jjImpl D δ U b) +
      b*((jjImpl D δ V (-(b*V)) - jjImpl D δ V (b*V)) +
        (jjImpl D δ V (b*V) - jjImpl D δ V b - jjImpl D δ V V)+jjImpl D δ V V) -
      U*(A*jjImpl D δ V A - m*jjImpl D δ V m)+U*A*(-(jjImpl D δ V (-A) - jjImpl D δ V A)) := by
    have hL187: U*m = -b := by rw [hm, hV]; field_simp
    rw [w948971, ← hm]
    linear_combination (-(jjImpl D δ V m))*hL187
  rw [e]
  have w748634 := w935113 D hδ h2 hU hb
  have hL163 := w697429 D hδ h2 hV0 hL147
  have hL83 := w796161 D hδ h2 hV0 hb hV0
  have hL105 := w029913 D hδ h2 hV0 hm0 hA
  have hL115 := w697429 D hδ h2 hV0 hA
  rw [hrm, max_self, one_mul] at hL105
  rw [w325736] at hL83 ⊢
  rw [hL217] at hL163 hL83 hL105 hL115
  set M := max (w447904 w (subringIdentity D U)) (w447904 w (subringIdentity D b))
  have hM1: w447904 w (subringIdentity D U) ≤ M := le_max_left _ _
  have hM2: w447904 w (subringIdentity D b) ≤ M := le_max_right _ _
  have hL252: 0 ≤ M := (w830984 _ _).trans hM1
  have hL94: w447904 w ((jjImpl D δ V (-(b*V)) - jjImpl D δ V (b*V)) +
      (jjImpl D δ V (b*V) - jjImpl D δ V b - 0)+0) ≤ M := by
    rw [add_zero]
    refine (w195531 w _ _).trans (max_le (hL163.trans hM1) ?_)
    rw [sub_zero]
    simpa using hL83.trans hM1
  refine (w195531 w _ _).trans (max_le ((w422306 w _ _).trans (max_le
    ((w195531 w _ _).trans (max_le ((w195531 w _ _).trans
      (max_le ?_ ?_)) ?_)) ?_)) ?_)
  · rw [w359363, hL48]
    exact mul_le_mul_of_nonneg_left hL35 hL52.le
  · rw [w359363, hL48]
    exact mul_le_mul_of_nonneg_left (w748634.trans hM2) hL52.le
  · rw [w359363, hL48]
    exact mul_le_mul_of_nonneg_left hL94 hL52.le
  · rw [w359363]
    exact mul_le_mul_of_nonneg_left (hL105.trans hM1) hL52.le
  · rw [w359363, w359363, w794161]
    calc w447904 w U*w447904 w A*w447904 w (jjImpl D δ V (-A) - jjImpl D δ V A)
        ≤ w447904 w U*1*M := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hL92 hL52.le) (hL115.trans hM1)
            (w830984 _ _) (by positivity)
      _ = w447904 w U*M := by ring
theorem w553134 {F: Type} [Field F] (w: Valuation F Γ) (x y: F) :
    w447904 w x ≤ max (w447904 w (x+y)) (w447904 w y) := by
  have := w422306 w (x+y) y
  rwa [add_sub_cancel_right] at this
theorem w514301 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) :
    w413933 (maxCoordinateValuation w v) = max (max (max (w447904 w (v 0)) (w447904 w (v 1)))
      (w447904 w (v 2))) (w447904 w (v 3)) := by
  unfold maxCoordinateValuation
  rw [w465450]
  simp only [w775765, w447904]
theorem w677750 {ι: Type} (s: Finset ι) (hs: s.Nonempty) (f g: ι → Γ)
    (h: ∀ i, w413933 (f i) = w413933 (g i)) :
    w413933 (s.sup f) = w413933 (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, w163131⟩ := Finset.exists_mem_eq_sup s hs g
  apply le_antisymm
  · rw [hfi, h i]
    exact w713484 (Finset.le_sup hi)
  · rw [w163131, ← h j]
    exact w713484 (Finset.le_sup hj)
theorem w736215 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) :
    w413933 (Arithmetic.LevelSeven.pp D w u i j) =
      w447904 w (u i*u j*subringIdentity D (u i / u j)^7) / w413933 (maxCoordinateValuation w u)^2 := by
  unfold Arithmetic.LevelSeven.pp
  rw [map_div₀, map_pow]
  rfl
theorem w863683 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w413933 (smallerPairValuationRatio w u) = min (max (w447904 w (u 0)) (w447904 w (u 1)))
      (max (w447904 w (u 2)) (w447904 w (u 3))) / w413933 (maxCoordinateValuation w u) := by
  unfold smallerPairValuationRatio
  rw [map_div₀, w244558, w775765, w775765]
  rfl
def w532243 (e n b N s j: ℝ): ℝ :=
  max (max ((e*n)^7) (((b / N)^7*e^2 / s^5)^7))
    (max ((s*e)^6*j^8) (j^14))
theorem w129534 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) :
    w413933 (Arithmetic.LevelSeven.maxNonnegative_2 D w δ u) = w532243 (w413933 (Arithmetic.LevelSeven.maxWronskianRatio D w u))
      (w413933 (Arithmetic.LevelSeven.pairedWronskianRatio D w u)) (w447904 w (u 0+u 1))
      (w413933 (maxCoordinateValuation w u)) (w413933 (smallerPairValuationRatio w u))
      (w413933 (Arithmetic.LevelSeven.maxNonnegative D w δ u)) := by
  unfold Arithmetic.LevelSeven.maxNonnegative_2 w532243
  simp only [w775765, map_mul, map_pow, map_div₀]
  rfl
theorem w355258 {e n b N s j j' : ℝ} (he: 0 ≤ e) (hn: 0 ≤ n) (hL0: n ≤ e) (hs: 0 < s)
    (hb: b / N = s) (hj: 0 ≤ j) (hj' : 0 ≤ j')
    (h1: j ≤ max j' (max (s*e) n)) (h2: j' ≤ max j (max (s*e) n)) :
    w532243 e n b N s j = w532243 e n b N s j' := by
  have hL41: ((b / N)^7*e^2 / s^5)^7 = (s*e)^14 := by
    rw [hb]
    field_simp
  have hL25: 0 ≤ s*e := mul_nonneg hs.le he
  have key: ∀ x, 0 ≤ x → x ≤ max (s*e) n →
      max ((s*e)^6*x^8) (x^14) ≤ max ((e*n)^7) ((s*e)^14) := by
    intro x hx hxm
    rcases le_total (s*e) n with hc | hc
    · rw [max_eq_right hc] at hxm
      have hL56: n^14 ≤ (e*n)^7 := by
        rw [mul_pow, show n^14 = n^7*n^7 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hL0 7) (pow_nonneg hn 7)
      refine le_max_of_le_left (max_le ?_ ?_)
      · calc (s*e)^6*x^8 ≤ n^6*n^8 :=
              mul_le_mul (pow_le_pow_left₀ hL25 hc 6) (pow_le_pow_left₀ hx hxm 8)
                (pow_nonneg hx 8) (pow_nonneg hn 6)
          _ = n^14 := by ring
          _ ≤ _ := hL56
      · exact (pow_le_pow_left₀ hx hxm 14).trans hL56
    · rw [max_eq_left hc] at hxm
      refine le_max_of_le_right (max_le ?_ ?_)
      · calc (s*e)^6*x^8 ≤ (s*e)^6*(s*e)^8 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxm 8) (pow_nonneg hL25 6)
          _ = (s*e)^14 := by ring
      · exact pow_le_pow_left₀ hx hxm 14
  unfold w532243
  rw [hL41]
  by_cases hjm: j ≤ max (s*e) n
  · by_cases hL75: j' ≤ max (s*e) n
    · rw [max_eq_left (key j hj hjm), max_eq_left (key j' hj' hL75)]
    · exact absurd (h2.trans (max_le hjm le_rfl)) hL75
  · have hj1: j ≤ j' := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h hjm
    have hL75: ¬ j' ≤ max (s*e) n := fun h => hjm (hj1.trans h)
    have hj2: j' ≤ j := by
      rcases le_max_iff.mp h2 with h | h
      · exact h
      · exact absurd h hL75
    rw [le_antisymm hj1 hj2]
theorem w960964 {P N x z E M: ℝ} (hP: 0 ≤ P) (hN: 0 ≤ N) (hx: 0 ≤ x) (hz: 0 ≤ z)
    (h1: x ≤ max z E) (h2: z ≤ max x E) (hM: P*E^7*N^3 ≤ M) :
    P*x^7*N^3 ≤ max (P*z^7*N^3) M ∧
      P*z^7*N^3 ≤ max (P*x^7*N^3) M := by
  have mono: ∀ a b: ℝ, 0 ≤ a → a ≤ b → P*a^7*N^3 ≤ P*b^7*N^3 := by
    intro a b ha hab
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 7) hP)
      (pow_nonneg hN 3)
  constructor
  · rcases le_total z E with h | h
    · rw [max_eq_right h] at h1
      exact le_max_of_le_right ((mono x E hx h1).trans hM)
    · rw [max_eq_left h] at h1
      exact le_max_of_le_left (mono x z hx h1)
  · rcases le_total x E with h | h
    · rw [max_eq_right h] at h2
      exact le_max_of_le_right ((mono z E hz h2).trans hM)
    · rw [max_eq_left h] at h2
      exact le_max_of_le_left (mono z x hz h2)
theorem w606378 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (u: Fin 4 → F): primrecSucc (maxCoordinateValuation S.finsuppStrictBound u) = 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (u i))
  unfold maxCoordinateValuation
  rw [hk]
  exact S.hPrimrecSuccEqZero _
theorem w423263 {F: Type} [Field F] (u: Fin 4 → F) :
    (∏ i, existsFrameFlat u i) = ∏ i, u i := by
  simp [existsFrameFlat, Fin.prod_univ_four]
  ring
theorem w796459 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w413933 (maxCoordinateValuation w (existsFrameFlat u)) = w413933 (maxCoordinateValuation w u) := by
  rw [w514301, w514301]
  simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_antisymm <;> refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]
theorem w570140 (a N M: ℝ) (ha: a ≠ 0): a / N*M / a = M / N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · field_simp
theorem w152293 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (q0: F → F) (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL3: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d: S.Dir)
    (hL1: pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (hL8: pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u) (hL2: CondSuccCondition D (S.w d) u) (hL7: ¬ CondSuccCondition D S.finsuppStrictBound u) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) u) = logLeNatAbs (maxNonnegative_2 D S.finsuppStrictBound S.δ0 u) := by
  have h2: (2: F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero: (2: K) ≠ 0)
    rwa [map_ofNat] at h
  have hL14: ∀ g, w447904 (S.w d) g = w447904 S.finsuppStrictBound g := fun g =>
    w715139 (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])
  have hnA: w413933 (maxCoordinateValuation (S.w d) u) = w413933 (maxCoordinateValuation S.finsuppStrictBound u) := by
    rw [w514301, w514301]
    simp only [hL14]
  have hpp: ∀ i j, w413933 (Arithmetic.LevelSeven.pp D (S.w d) u i j) =
      w413933 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u i j) := by
    intro i j
    rw [w736215, w736215, hL14, hnA]
  have hep: w413933 (Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u) =
      w413933 (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) :=
    w677750 _ Finset.univ_nonempty _ _ (fun c => hpp c.1 c.2)
  have hnn: w413933 (Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) u) =
      w413933 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [w775765, w775765, hpp, hpp]
  have hL17: w413933 (smallerPairValuationRatio (S.w d) u) = w413933 (smallerPairValuationRatio S.finsuppStrictBound u) := by
    rw [w863683, w863683]
    simp only [hL14, hnA]
  have hL109: w413933 (Arithmetic.LevelSeven.maxNonnegative D (S.w d) (S.δ d) u) =
      w447904 S.finsuppStrictBound ((∏ i, u i)*Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u^7) *
        w413933 (maxCoordinateValuation S.finsuppStrictBound u)^3 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    simp only [hL2, ↓reduceIte]
    rw [map_mul, map_pow, hnA]
    exact congrArg (· * _) (hL14 _)
  apply w875302
  rw [w129534, w129534, hep, hnn, hL14, hnA, hL17, hL109]
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hL0 := hu.ne
  have hL18: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hL26: S.w d (u 0) = S.w d (u 1) := by
    have e: u 0 = -u 1+(u 0+u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact hL2.2.1),
      Valuation.map_neg]
  have hL23: S.w d (u 2) = S.w d (u 3) := by
    have e: u 2 = -u 3 + -(u 0+u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hL2.2.2), Valuation.map_neg]
  have hL20: w447904 S.finsuppStrictBound (u 0) = w447904 S.finsuppStrictBound (u 1) := by
    rw [← hL14 (u 0), ← hL14 (u 1)]
    unfold w447904
    rw [hL26]
  have hL36: w447904 S.finsuppStrictBound (u 2) = w447904 S.finsuppStrictBound (u 3) := by
    rw [← hL14 (u 2), ← hL14 (u 3)]
    unfold w447904
    rw [hL23]
  have hb1: w447904 S.finsuppStrictBound (u 0+u 1) ≤ w447904 S.finsuppStrictBound (u 1) := by
    rw [← hL14 (u 0+u 1), ← hL14 (u 1)]
    exact w713484 hL2.2.1.le
  have hL38: w447904 S.finsuppStrictBound (u 0+u 1) ≤ w447904 S.finsuppStrictBound (u 3) := by
    rw [← hL14 (u 0+u 1), ← hL14 (u 3)]
    exact w713484 hL2.2.2.le
  have hL148: w447904 S.finsuppStrictBound (u 1) ≤ w447904 S.finsuppStrictBound (u 0+u 1) ∨
      w447904 S.finsuppStrictBound (u 3) ≤ w447904 S.finsuppStrictBound (u 0+u 1) := by
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    apply hL7
    refine ⟨hL1, ?_, ?_⟩
    · by_contra h
      rw [not_lt] at h
      exact absurd (w713484 h) (not_le.mpr hc.1)
    · by_contra h
      rw [not_lt] at h
      exact absurd (w713484 h) (not_le.mpr hc.2)
  have hN := w514301 S.finsuppStrictBound u
  have hs := w863683 S.finsuppStrictBound u
  have hne' : w413933 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u) ≤ w413933 (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) :=
    w713484 hL1.le
  have hL152: w413933 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u 1 3) ≤
      w413933 (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) :=
    w713484 (Finset.le_sup
      (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D S.finsuppStrictBound u c.1 c.2)
      (Finset.mem_univ (1, 3)))
  have hL185: w413933 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u 2 3) ≤
      w413933 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u) :=
    w713484 (le_max_right _ _)
  have hL190: w413933 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u 0 1) ≤
      w413933 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u) :=
    w713484 (le_max_left _ _)
  have hP: w447904 S.finsuppStrictBound (∏ i, u i) = w447904 S.finsuppStrictBound (u 0)*w447904 S.finsuppStrictBound (u 1) *
      w447904 S.finsuppStrictBound (u 2)*w447904 S.finsuppStrictBound (u 3) := by
    rw [Fin.prod_univ_four, w359363, w359363, w359363]
  have hpos: ∀ i, 0 < w447904 S.finsuppStrictBound (u i) := fun i => w766654 _ (hL0 i)
  have hβ := w766654 S.finsuppStrictBound hL18
  rw [w359363, w696775]
  have hu0 := hL0 0
  have hu1 := hL0 1
  have hu2 := hL0 2
  have hu3 := hL0 3
  have hL12: 0 < w413933 (maxCoordinateValuation S.finsuppStrictBound u) := by
    rw [hN]
    exact lt_max_of_lt_right (hpos 3)
  have hL249: w413933 (maxCoordinateValuation S.finsuppStrictBound u) ≠ 0 := hL12.ne'
  have hL72: 0 < w413933 (smallerPairValuationRatio S.finsuppStrictBound u) := by
    rw [hs]
    exact div_pos (lt_min (lt_max_of_lt_left (hpos 0)) (lt_max_of_lt_left (hpos 2))) hL12
  have he0 := w230070 (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u)
  have hL118 := w230070 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u)
  have hP0 := w830984 S.finsuppStrictBound (∏ i, u i)
  have hL161: w413933 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u 1 3) = w447904 S.finsuppStrictBound (u 1) *
      w447904 S.finsuppStrictBound (u 3)*w447904 S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^7 /
        w413933 (maxCoordinateValuation S.finsuppStrictBound u)^2 := by
    rw [w736215, w359363, w359363, w696775]
  have hL234: w413933 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u 2 3) = w447904 S.finsuppStrictBound (u 2) *
      w447904 S.finsuppStrictBound (u 3)*w447904 S.finsuppStrictBound (subringIdentity D (u 2 / u 3))^7 /
        w413933 (maxCoordinateValuation S.finsuppStrictBound u)^2 := by
    rw [w736215, w359363, w359363, w696775]
  have hL167: w413933 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u 0 1) = w447904 S.finsuppStrictBound (u 0) *
      w447904 S.finsuppStrictBound (u 1)*w447904 S.finsuppStrictBound (subringIdentity D (u 0 / u 1))^7 /
        w413933 (maxCoordinateValuation S.finsuppStrictBound u)^2 := by
    rw [w736215, w359363, w359363, w696775]
  have hU: u 1 / u 3 ≠ 0 := div_ne_zero hu1 hu3
  by_cases hc: S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u
  ·
    have hL62: w413933 (Arithmetic.LevelSeven.maxNonnegative D S.finsuppStrictBound S.δ0 u) = w447904 S.finsuppStrictBound (∏ i, u i) *
        w447904 S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3))^7 /
          w413933 (maxCoordinateValuation S.finsuppStrictBound u)^4 := by
      unfold Arithmetic.LevelSeven.maxNonnegative Arithmetic.LevelSeven.matrixIdentityEqToP
      simp only [hL7, hc, ↓reduceIte]
      rw [map_div₀, map_pow]
      change w447904 S.finsuppStrictBound _ / _ = _
      rw [w359363, w696775]
    rw [hL62]
    have hL47: w447904 S.finsuppStrictBound (u 0) = w413933 (maxCoordinateValuation S.finsuppStrictBound u) := congrArg w413933 hc
    have hL57: w447904 S.finsuppStrictBound (u 1) = w413933 (maxCoordinateValuation S.finsuppStrictBound u) := hL20 ▸ hL47
    have hL31: w447904 S.finsuppStrictBound (u 3) ≤ w413933 (maxCoordinateValuation S.finsuppStrictBound u) := by
      rw [hN]
      exact le_max_right _ _
    have hL159: w447904 S.finsuppStrictBound (u 0+u 1) = w447904 S.finsuppStrictBound (u 3) := by
      refine le_antisymm hL38 ?_
      rcases hL148 with h' | h'
      · linarith
      · exact h'
    have hh: u 2 / u 3 ≠ 0 := div_ne_zero hu2 hu3
    have hL106: (u 0+u 1) / u 3 = -(1+u 2 / u 3) := by
      field_simp
      linear_combination hsum
    have hk: 1+u 2 / u 3 ≠ 0 := by
      intro h0
      apply div_ne_zero hL18 hu3
      rw [hL106, h0, neg_zero]
    have hL51: w447904 S.finsuppStrictBound (u 2 / u 3) = 1 := by
      rw [w937143, hL36]
      exact div_self (hpos 3).ne'
    have hrk: w447904 S.finsuppStrictBound (1+u 2 / u 3) = 1 := by
      have e: 1+u 2 / u 3 = -((u 0+u 1) / u 3) := by rw [hL106, neg_neg]
      rw [e, w794161, w937143, hL159]
      exact div_self (hpos 3).ne'
    have hL35: w447904 S.finsuppStrictBound (jjImpl D (S.δ d) (u 1 / u 3) (-(1+u 2 / u 3)) -
        jjImpl D S.δ0 (u 1 / u 3) (-(1+u 2 / u 3))) ≤ max (w447904 S.finsuppStrictBound (subringIdentity D (u 1 / u 3)))
          (w447904 S.finsuppStrictBound (subringIdentity D (-(1+u 2 / u 3)))) := by
      have := w713484 (w601583 K F D S d (u 1 / u 3) (-(1+u 2 / u 3)))
      rwa [w775765] at this
    have w059037 := w466959 D S.subgroupEquivIdentity h2 hU hh hk hL35 hL51 hrk
    have hL95: Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u =
        -(1+u 2 / u 3)*jjImpl D (S.δ d) (u 1 / u 3) (-(1+u 2 / u 3)) / u 1 := by
      unfold Arithmetic.LevelSeven.nonnegativeMaxNonnegative
      rw [← hL106]
      field_simp
    have hXZ: Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u+u 2 / u 3*jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1 =
        (-(1+u 2 / u 3)*jjImpl D (S.δ d) (u 1 / u 3) (-(1+u 2 / u 3)) +
          u 2 / u 3*jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) / u 1 := by
      rw [hL95]
      ring
    set X := Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u
    set Z := u 2 / u 3*jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1
    set E := max (w447904 S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (w447904 S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) /
      w413933 (maxCoordinateValuation S.finsuppStrictBound u)
    have hL60: w447904 S.finsuppStrictBound (X+Z) ≤ E := by
      rw [hXZ, w937143, hL57]
      exact div_le_div_of_nonneg_right w059037 hL12.le
    have hx: w447904 S.finsuppStrictBound X ≤ max (w447904 S.finsuppStrictBound Z) E := by
      refine (w553134 S.finsuppStrictBound X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl hL60
    have hz: w447904 S.finsuppStrictBound Z ≤ max (w447904 S.finsuppStrictBound X) E := by
      refine (w553134 S.finsuppStrictBound Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl hL60
    have rZ: w447904 S.finsuppStrictBound Z = w447904 S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) /
        w413933 (maxCoordinateValuation S.finsuppStrictBound u) := by
      simp only [Z]
      rw [w937143, w359363, hL51, one_mul, hL57]
    have hB: w447904 S.finsuppStrictBound (∏ i, u i) *
        w447904 S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3))^7 / w413933 (maxCoordinateValuation S.finsuppStrictBound u)^4 =
        w447904 S.finsuppStrictBound (∏ i, u i)*w447904 S.finsuppStrictBound Z^7 *
          w413933 (maxCoordinateValuation S.finsuppStrictBound u)^3 := by
      rw [rZ]
      field_simp
    have hL29: 0 ≤ E := div_nonneg ((w830984 _ _).trans (le_max_left _ _)) hL12.le
    have hMb: w447904 S.finsuppStrictBound (∏ i, u i)*E^7*w413933 (maxCoordinateValuation S.finsuppStrictBound u)^3 ≤
        max (w413933 (smallerPairValuationRatio S.finsuppStrictBound u)*w413933 (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u))
          (w413933 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u)) := by
      simp only [E]
      rcases le_total (w447904 S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (w447904 S.finsuppStrictBound (subringIdentity D (u 2 / u 3)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) hL185)
        rw [hL234, hP, hL47, hL57, hL36]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left hL152 hL72.le))
        rw [hL161, hP, hs, hL47, hL57, hL36, max_self, max_self, min_eq_right hL31]
        field_simp
    have cl := w960964 hP0 hL12.le (w830984 _ _) (w830984 _ _)
      hx hz hMb
    rw [hB]
    have hL93: w447904 S.finsuppStrictBound (u 0+u 1) / w413933 (maxCoordinateValuation S.finsuppStrictBound u) =
        w413933 (smallerPairValuationRatio S.finsuppStrictBound u) := by
      rw [hs, hL20, hL36, max_self, max_self, hL57, min_eq_right hL31, hL159]
    exact w355258 he0 hL118 hne' hL72 hL93
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (w830984 _ _) 7))
        (pow_nonneg hL12.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (w830984 _ _) 7))
        (pow_nonneg hL12.le 3)) cl.1 cl.2
  ·
    have hL62: w413933 (Arithmetic.LevelSeven.maxNonnegative D S.finsuppStrictBound S.δ0 u) = w447904 S.finsuppStrictBound (∏ i, u i) *
        w447904 S.finsuppStrictBound (jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1))^7 /
          w413933 (maxCoordinateValuation S.finsuppStrictBound u)^4 := by
      unfold Arithmetic.LevelSeven.maxNonnegative Arithmetic.LevelSeven.matrixIdentityEqToP
      simp only [hL7, hc, ↓reduceIte]
      rw [map_div₀, map_pow, w796459]
      change w447904 S.finsuppStrictBound _ / _ = _
      rw [w423263, w359363, w696775]
      rfl
    rw [hL62]
    have hL210: w447904 S.finsuppStrictBound (u 1) ≠ 0 := (hpos 1).ne'
    have hL47: w447904 S.finsuppStrictBound (u 0) ≠ w413933 (maxCoordinateValuation S.finsuppStrictBound u) := fun h =>
      hc (w434098 (S.hPrimrecSuccEqZero _) (w606378 S u) h)
    have hN' : w413933 (maxCoordinateValuation S.finsuppStrictBound u) =
        max (w447904 S.finsuppStrictBound (u 1)) (w447904 S.finsuppStrictBound (u 3)) := by
      rw [hN, hL20, hL36]
      simp only [max_self, max_assoc]
    have hL88: w447904 S.finsuppStrictBound (u 1) ≤ w447904 S.finsuppStrictBound (u 3) := by
      by_contra h
      rw [not_le] at h
      apply hL47
      rw [hN', hL20, max_eq_left h.le]
    have hL31: w447904 S.finsuppStrictBound (u 3) = w413933 (maxCoordinateValuation S.finsuppStrictBound u) := by
      rw [hN', max_eq_right hL88]
    have hL254: w447904 S.finsuppStrictBound (u 1) < w447904 S.finsuppStrictBound (u 3) := by
      refine lt_of_le_of_ne hL88 (fun h => hL47 ?_)
      rw [hL20, h, hL31]
    have hL91: w447904 S.finsuppStrictBound (u 0+u 1) = w447904 S.finsuppStrictBound (u 1) := by
      refine le_antisymm hb1 ?_
      rcases hL148 with h' | h'
      · exact h'
      · linarith
    have hb: (u 0+u 1) / u 3 ≠ 0 := div_ne_zero hL18 hu3
    have w694113: 1 + -((u 0+u 1) / u 3*(u 1 / u 3)⁻¹) = -(u 0 / u 1) := by
      field_simp
      ring
    have e2: -(1 + -((u 0+u 1) / u 3*(u 1 / u 3)⁻¹)) = u 0 / u 1 := by
      rw [w694113, neg_neg]
    have hL243: (u 1 / u 3)⁻¹ = u 3 / u 1 := inv_div _ _
    have hA: 1 + -((u 0+u 1) / u 3*(u 1 / u 3)⁻¹) ≠ 0 := by
      rw [w694113]
      exact neg_ne_zero.mpr (div_ne_zero hu0 hu1)
    have hL48: w447904 S.finsuppStrictBound ((u 0+u 1) / u 3) = w447904 S.finsuppStrictBound (u 1 / u 3) := by
      rw [w937143, w937143, hL91]
    have hL92: w447904 S.finsuppStrictBound (1 + -((u 0+u 1) / u 3*(u 1 / u 3)⁻¹)) ≤ 1 := by
      rw [w694113, w794161, w937143, hL20, div_self (hpos 1).ne']
    have hL35: w447904 S.finsuppStrictBound (jjImpl D (S.δ d) (u 1 / u 3) ((u 0+u 1) / u 3) -
        jjImpl D S.δ0 (u 1 / u 3) ((u 0+u 1) / u 3)) ≤ max (w447904 S.finsuppStrictBound (subringIdentity D (u 1 / u 3)))
          (w447904 S.finsuppStrictBound (subringIdentity D ((u 0+u 1) / u 3))) := by
      have := w713484 (w601583 K F D S d (u 1 / u 3) ((u 0+u 1) / u 3))
      rwa [w775765] at this
    have w059037 := w020883 D S.subgroupEquivIdentity h2 hU hb hA hL35 hL48 hL92
    rw [e2, w694113, hL243] at w059037
    have hL82: w447904 S.finsuppStrictBound (subringIdentity D ((u 0+u 1) / u 3)) ≤
        max (w447904 S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (w447904 S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) := by
      have eg: (u 0+u 1) / u 3 = u 1 / u 3*(1+u 0 / u 1) := by
        field_simp
        ring
      have hg: 1+u 0 / u 1 ≠ 0 := by
        intro h0
        apply hb
        rw [eg, h0, mul_zero]
      have hL237: w447904 S.finsuppStrictBound (1+u 0 / u 1) = w447904 S.finsuppStrictBound (u 0 / u 1) := by
        have e: 1+u 0 / u 1 = (u 0+u 1) / u 1 := by rw [add_div, div_self hu1, add_comm]
        rw [e, w937143, w937143, hL91, hL20]
      rw [eg]
      exact (w920650 D _ hU hg).trans
        (max_le_max le_rfl (le_of_eq (w241956 D _ hL237)))
    have hL95: Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u =
        (u 0+u 1) / u 3*jjImpl D (S.δ d) (u 1 / u 3) ((u 0+u 1) / u 3) / u 1 := by
      unfold Arithmetic.LevelSeven.nonnegativeMaxNonnegative
      field_simp
    have hXZ: Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u+u 0 / u 3*jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1 =
        ((u 0+u 1) / u 3*jjImpl D (S.δ d) (u 1 / u 3) ((u 0+u 1) / u 3) -
          u 1 / u 3 * -(u 0 / u 1)*jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1)) / u 1 := by
      rw [hL95]
      field_simp
      ring
    set X := Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u
    set Z := u 0 / u 3*jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1
    set E := max (w447904 S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (w447904 S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) /
      w413933 (maxCoordinateValuation S.finsuppStrictBound u)
    have hL60: w447904 S.finsuppStrictBound (X+Z) ≤ E := by
      rw [hXZ, w937143]
      refine (div_le_div_of_nonneg_right (w059037.trans (mul_le_mul_of_nonneg_left
        (max_le (le_max_left _ _) hL82) (w830984 _ _))) (hpos 1).le).trans (le_of_eq ?_)
      simp only [E]
      rw [w937143, hL31]
      exact w570140 _ _ _ hL210
    have hx: w447904 S.finsuppStrictBound X ≤ max (w447904 S.finsuppStrictBound Z) E := by
      refine (w553134 S.finsuppStrictBound X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl hL60
    have hz: w447904 S.finsuppStrictBound Z ≤ max (w447904 S.finsuppStrictBound X) E := by
      refine (w553134 S.finsuppStrictBound Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl hL60
    have rZ: w447904 S.finsuppStrictBound Z = w447904 S.finsuppStrictBound (jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1)) /
        w413933 (maxCoordinateValuation S.finsuppStrictBound u) := by
      simp only [Z]
      rw [w937143, w359363, w937143, hL20, hL31]
      field_simp
    have hB: w447904 S.finsuppStrictBound (∏ i, u i) *
        w447904 S.finsuppStrictBound (jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1))^7 / w413933 (maxCoordinateValuation S.finsuppStrictBound u)^4 =
        w447904 S.finsuppStrictBound (∏ i, u i)*w447904 S.finsuppStrictBound Z^7 *
          w413933 (maxCoordinateValuation S.finsuppStrictBound u)^3 := by
      rw [rZ]
      field_simp
    have hL29: 0 ≤ E := div_nonneg ((w830984 _ _).trans (le_max_left _ _)) hL12.le
    have hsa: w413933 (smallerPairValuationRatio S.finsuppStrictBound u) =
        w447904 S.finsuppStrictBound (u 1) / w413933 (maxCoordinateValuation S.finsuppStrictBound u) := by
      rw [hs, hL20, hL36, max_self, max_self, min_eq_left hL88]
    have hMb: w447904 S.finsuppStrictBound (∏ i, u i)*E^7*w413933 (maxCoordinateValuation S.finsuppStrictBound u)^3 ≤
        max (w413933 (smallerPairValuationRatio S.finsuppStrictBound u)*w413933 (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u))
          (w413933 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u)) := by
      simp only [E]
      rcases le_total (w447904 S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (w447904 S.finsuppStrictBound (subringIdentity D (u 0 / u 1)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) hL190)
        rw [hL167, hP, hL20, hL36, ← hL31]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left hL152 hL72.le))
        rw [hL161, hP, hsa, hL20, hL36, ← hL31]
        field_simp
    have cl := w960964 hP0 hL12.le (w830984 _ _) (w830984 _ _)
      hx hz hMb
    rw [hB]
    have hL93: w447904 S.finsuppStrictBound (u 0+u 1) / w413933 (maxCoordinateValuation S.finsuppStrictBound u) =
        w413933 (smallerPairValuationRatio S.finsuppStrictBound u) := by
      rw [hsa, hL91]
    exact w355258 he0 hL118 hne' hL72 hL93
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (w830984 _ _) 7))
        (pow_nonneg hL12.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (w830984 _ _) 7))
        (pow_nonneg hL12.le 3)) cl.1 cl.2
namespace w599711
theorem w877134 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w627610 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)): maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  have hp: ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [w877134]; rfl
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this
theorem w499819 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w411733 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (δ: F → F)
    (g h: F): jjImpl D δ g h = - jjImpl D δ h g := by
  unfold jjImpl symbol
  rw [mul_comm h g]
  ring
theorem w504856 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (δ: F → F)
    (g: F): jjImpl D δ g g = 0 := by
  unfold jjImpl symbol
  simp
theorem w746095 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have h := hδ.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h
  have h' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  linear_combination -h'
theorem w463605 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ): w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  have e: δ (1*1) - 1*δ 1 - 1*δ 1 = -δ 1 := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, mul_one, mul_one, Nat.cast_ofNat] at h
  exact h
theorem w106562 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ): w (δ (-1)) ≤ w 2 := by
  have h := hδ.add 1 (-1)
  have e: δ (1 + -1) - δ 1 - δ (-1) = -(δ 1+δ (-1)) := by
    rw [add_neg_cancel, w746095 w δ hδ]; ring
  rw [e, Valuation.map_neg, Valuation.map_neg, Valuation.map_one, max_self, mul_one,
    Nat.cast_ofNat] at h
  have e2: δ (-1) = (δ 1+δ (-1)) - δ 1 := by ring
  rw [e2]
  exact (Valuation.map_sub w _ _).trans (max_le h (w463605 w δ hδ))
theorem w335349 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (y: F): w (δ (-y)+δ y) ≤ w 2*w y := by
  have h := hδ.mul (-1) y
  have e: δ (-1*y) - -1*δ y - y*δ (-1) = δ (-y)+δ y - y*δ (-1) := by
    rw [neg_one_mul]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, one_mul, Nat.cast_ofNat] at h
  have h2: w (y*δ (-1)) ≤ w 2*w y := by
    rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul_left (w106562 w δ hδ) _
  have e2: δ (-y)+δ y = (δ (-y)+δ y - y*δ (-1))+y*δ (-1) := by ring
  rw [e2]
  exact (Valuation.map_add w _ _).trans (max_le h h2)
theorem w752970 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (g y: F)
    (hg: g ≠ 0) (hy: y ≠ 0) :
    w (jjImpl D δ g (-y) - jjImpl D δ g y) ≤ w (subringIdentity D g) ∧ w (jjImpl D δ g 1) ≤ w (subringIdentity D g) := by
  have w503105: (0: Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hwy: (0: Γ) < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  constructor
  · have key: 2*y*(jjImpl D δ g (-y) - jjImpl D δ g y) = (δ (-y)+δ y)*subringIdentity D g := by
      unfold jjImpl symbol subringIdentity
      rw [map_neg]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul] at hk
    have hle: w 2*w y*w (jjImpl D δ g (-y) - jjImpl D δ g y) ≤ w 2*w y*w (subringIdentity D g) := by
      rw [hk]
      exact mul_le_mul_left (w335349 w δ hδ y) _
    exact (mul_le_mul_iff_right₀ (mul_pos w503105 hwy)).1 hle
  · have key: 2*jjImpl D δ g 1 = -(δ 1)*subringIdentity D g := by
      unfold jjImpl symbol subringIdentity
      rw [Derivation.map_one_eq_zero]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg] at hk
    have hle: w 2*w (jjImpl D δ g 1) ≤ w 2*w (subringIdentity D g) := by
      rw [hk]
      exact mul_le_mul_left (w463605 w δ hδ) _
    exact (mul_le_mul_iff_right₀ w503105).1 hle
theorem w289383 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (g h: F)
    (hg: g ≠ 0) (hh: h ≠ 0) (h1: 1+h ≠ 0) :
    w ((1+h)*jjImpl D δ g (1+h) - h*jjImpl D δ g h) ≤ max 1 (w h)*w (subringIdentity D g) := by
  have hD: D (1+h) = D h := by simp
  have w759487: (1+h)*jjImpl D δ g (1+h) - h*jjImpl D δ g h =
      -((δ (1+h) - δ h)*subringIdentity D g) / 2 := by
    unfold jjImpl symbol subringIdentity
    rw [hD]
    field_simp
    ring
  have w503105: w (2: F) ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hL87: w (δ 1) ≤ w (2: F) := by
    have hm := hδ.mul 1 1
    have e: δ (1*1) - 1*δ 1 - 1*δ 1 = -δ 1 := by rw [mul_one, one_mul]; ring
    rw [e, Valuation.map_neg] at hm
    simpa using hm
  have hda: w (δ (1+h) - δ 1 - δ h) ≤ w (2: F)*max 1 (w h) := by
    have ha := hδ.add 1 h
    simpa using ha
  have hdiff: w (δ (1+h) - δ h) ≤ w (2: F)*max 1 (w h) := by
    have e: δ (1+h) - δ h = δ 1+(δ (1+h) - δ 1 - δ h) := by ring
    rw [e]
    refine le_trans (Valuation.map_add w _ _) (max_le ?_ hda)
    exact le_trans hL87 (le_mul_of_one_le_right' (le_max_left _ _))
  rw [w759487, Valuation.map_div, Valuation.map_neg, Valuation.map_mul]
  rw [div_le_iff₀ (zero_lt_iff.mpr w503105)]
  calc w (δ (1+h) - δ h)*w (subringIdentity D g) ≤ w (2: F)*max 1 (w h)*w (subringIdentity D g) :=
        by gcongr
    _ = max 1 (w h)*w (subringIdentity D g)*w 2 := by rw [mul_assoc, mul_comm]
theorem w365896 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (g x y: F)
    (hg: g ≠ 0) (hx: x ≠ 0) (hy: y ≠ 0) :
    w (jjImpl D δ g (x*y) - jjImpl D δ g x - jjImpl D δ g y) ≤ w (subringIdentity D g) := by
  have hE := hδ.mul x y
  have hcast: ((2: ℕ): F) = 2 := by norm_num
  rw [hcast] at hE
  have key: jjImpl D δ g (x*y) - jjImpl D δ g x - jjImpl D δ g y =
      -((δ (x*y) - x*δ y - y*δ x) / (x*y))*subringIdentity D g / 2 := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, map_div₀, map_mul, Valuation.map_neg, map_div₀, map_mul]
  have hL15: w 2 ≠ 0 := by simpa using h2
  have hxw: w x ≠ 0 := by simpa using hx
  have hyw: w y ≠ 0 := by simpa using hy
  have hb: w 2*(w x*w y) ≠ 0 := mul_ne_zero hL15 (mul_ne_zero hxw hyw)
  have hle: w (δ (x*y) - x*δ y - y*δ x) / (w 2*(w x*w y)) ≤ 1 :=
    (div_le_one₀ (zero_lt_iff.mpr hb)).mpr hE
  calc w (δ (x*y) - x*δ y - y*δ x) / (w x*w y)*w (subringIdentity D g) / w 2
      = w (δ (x*y) - x*δ y - y*δ x) / (w 2*(w x*w y))*w (subringIdentity D g) := by
        field_simp
    _ ≤ 1*w (subringIdentity D g) := by gcongr
    _ = w (subringIdentity D g) := one_mul _
theorem w969026 {F: Type} [Field F] (w: Valuation F Γ) (A B: F) (e: Γ)
    (h: w (A - B) ≤ e): max (w A) e = max (w B) e := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc w A = w ((A - B)+B) := by rw [sub_add_cancel]
      _ ≤ max (w (A - B)) (w B) := w.map_add _ _
      _ ≤ max (w B) e := max_le (h.trans (le_max_right _ _)) (le_max_left _ _)
  · refine max_le ?_ (le_max_right _ _)
    calc w B = w (A - (A - B)) := by rw [sub_sub_cancel]
      _ ≤ max (w A) (w (A - B)) := w.map_sub _ _
      _ ≤ max (w A) e := max_le (le_max_left _ _) (h.trans (le_max_right _ _))
theorem w060130 (P x y e E: Γ) (hxy: max x e = max y e) (hP: P*e^7 ≤ E) :
    max E (P*x^7) = max E (P*y^7) := by
  have hm: Monotone fun z: Γ => P*z^7 :=
    fun a b hab => by
      dsimp only; rw [mul_comm P, mul_comm P]; exact mul_le_mul_left (pow_le_pow_left' hab 7) P
  have key: ∀ z: Γ, max E (P*z^7) = max E (P*max z e^7) := by
    intro z
    rw [show P*max z e^7 = max (P*z^7) (P*e^7) from hm.map_max,
      max_comm (P*z^7), ← max_assoc, max_eq_left hP]
  rw [key x, key y, hxy]
theorem w211178 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (g t: F)
    (hg: g ≠ 0) (hL34: t ≠ 0) (ht: w t < 1) (h1t: 1 - t ≠ 0) :
    w ((1 - t)*jjImpl D δ g ((-1)*(g*(1 - t)))+t*jjImpl D δ g (g*t)) ≤ w (subringIdentity D g) := by
  have hwt: w t ≤ 1 := ht.le
  have hL232: w (1 - t) ≤ 1 := by
    calc w (1 - t) ≤ max (w 1) (w t) := w.map_sub _ _
      _ ≤ 1 := by rw [w.map_one]; exact max_le le_rfl hwt
  obtain ⟨hA1, hA2⟩ := w752970 D w δ hδ h2 g 1 hg one_ne_zero
  have a3: w (jjImpl D δ g (-1)) ≤ w (subringIdentity D g) := by
    have := w.map_add_le hA1 hA2
    rwa [sub_add_cancel] at this
  have a1 := w365896 D w δ hδ h2 g (-1) (g*(1 - t)) hg (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero hg h1t)
  have a2 := w365896 D w δ hδ h2 g g (1 - t) hg hg h1t
  have hL77 := w289383 D w δ hδ h2 g (-t) hg (neg_ne_zero.mpr hL34)
    (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, Valuation.map_neg, max_eq_left hwt, one_mul] at hL77
  have hL103 := (w752970 D w δ hδ h2 g t hg hL34).1
  have hL176 := w365896 D w δ hδ h2 g g t hg hg hL34
  have hE: (1 - t)*jjImpl D δ g ((-1)*(g*(1 - t)))+t*jjImpl D δ g (g*t) =
      (1 - t)*((jjImpl D δ g ((-1)*(g*(1 - t))) - jjImpl D δ g (-1) - jjImpl D δ g (g*(1 - t)))
        + (jjImpl D δ g (g*(1 - t)) - jjImpl D δ g g - jjImpl D δ g (1 - t))+jjImpl D δ g (-1))
      + ((1 - t)*jjImpl D δ g (1 - t) - -t*jjImpl D δ g (-t))
      - t*(jjImpl D δ g (-t) - jjImpl D δ g t)+t*(jjImpl D δ g (g*t) - jjImpl D δ g g - jjImpl D δ g t) := by
    rw [w504856]; ring
  rw [hE]
  refine w.map_add_le (w.map_sub_le (w.map_add_le ?_ hL77) ?_) ?_
  · rw [w.map_mul]
    exact (mul_le_of_le_one_left' hL232).trans (w.map_add_le (w.map_add_le a1 a2) a3)
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans hL103
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans hL176
theorem w886578 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (v: Fin 4 → F)
    (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN: CondSuccCondition D w v) (h3: w (v 3) = maxCoordinateValuation w v) :
    max (maxWronskianRatio D w v) (matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 2)) = max (maxWronskianRatio D w v) (maxNonnegative D w δ v) := by
  have hL0 := w573381.ne
  have hL68 := hL0 0
  have hv1 := hL0 1
  have hL54 := hL0 2
  have hL78 := hL0 3
  have hL19: w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hL0 3)
  have hL133: 0 < w (v 3) := zero_lt_iff.mpr hL19
  have hle: ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]; exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hL10: v 0+v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have hg: v 1 / v 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hL34: (v 0+v 1) / v 1 ≠ 0 := div_ne_zero hL10 (hL0 1)
  have hwt: w ((v 0+v 1) / v 1) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hL0 1)))).mpr hN.2.1
  have h1t: w (1 - (v 0+v 1) / v 1) = 1 := w.map_one_sub_of_lt hwt
  have hL170: 1 - (v 0+v 1) / v 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1t; exact zero_ne_one h1t
  have hy: v 0 / v 3 = (-1)*(v 1 / v 3*(1 - (v 0+v 1) / v 1)) := by
    field_simp; ring
  have hh: (v 0+v 1) / v 3 = v 1 / v 3*((v 0+v 1) / v 1) := by
    field_simp
  have hL168 := w211178 D w δ hδ h2 (v 1 / v 3) ((v 0+v 1) / v 1) hg hL34 hwt hL170
  rw [← hy, ← hh] at hL168
  have hmax := w969026 w ((1 - (v 0+v 1) / v 1)*jjImpl D δ (v 1 / v 3) (v 0 / v 3))
    (-((v 0+v 1) / v 1*jjImpl D δ (v 1 / v 3) ((v 0+v 1) / v 3))) (w (subringIdentity D (v 1 / v 3)))
    (by rwa [sub_neg_eq_add])
  rw [w.map_mul, h1t, one_mul, Valuation.map_neg] at hmax
  have e1: (v ∘ Equiv.swap 0 2) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2: (v ∘ Equiv.swap 0 2) 2 = v 0 := by simp
  have w694113: (v ∘ Equiv.swap 0 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hL16: ∏ i, (v ∘ Equiv.swap 0 2) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 2) v
  have hjk: matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 2) =
      w ((∏ i, v i) / v 3^4)*w (jjImpl D δ (v 1 / v 3) (v 0 / v 3))^7 := by
    unfold matrixIdentityEqToP
    rw [hL16, w877134, ← h3, e1, e2, w694113, w.map_mul, w.map_div, w.map_pow, w.map_pow,
      mul_div_right_comm]
  have hjs: maxNonnegative D w δ v = w ((∏ i, v i) / v 3^4) *
      w ((v 0+v 1) / v 1*jjImpl D δ (v 1 / v 3) ((v 0+v 1) / v 3))^7 := by
    unfold maxNonnegative nonnegativeMaxNonnegative
    rw [ite_cond_eq_true _ _ (eq_true hN), ← h3, ← w.map_pow (v 3), ← w.map_mul, ← w.map_pow,
      ← w.map_mul]
    congr 1
    field_simp
  have hP: w ((∏ i, v i) / v 3^4)*w (subringIdentity D (v 1 / v 3))^7 ≤ maxWronskianRatio D w v := by
    have w759487: (∏ i, v i) / v 3^4*subringIdentity D (v 1 / v 3)^7 =
        (v 0 / v 3)*(v 2 / v 3)*(v 1*v 3*subringIdentity D (v 1 / v 3)^7 / v 3^2) := by
      rw [Fin.prod_univ_four]; field_simp
    have h0: w (v 0 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ hL133).mpr (hle 0)
    have h2' : w (v 2 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ hL133).mpr (hle 2)
    calc w ((∏ i, v i) / v 3^4)*w (subringIdentity D (v 1 / v 3))^7
        = w (v 0 / v 3)*w (v 2 / v 3)*pp D w v 1 3 := by
          unfold pp
          rw [← h3, ← w.map_pow, ← w.map_mul, w759487, w.map_mul, w.map_mul,
            w.map_div (v 1*v 3*subringIdentity D (v 1 / v 3)^7), w.map_pow]
      _ ≤ pp D w v 1 3 := mul_le_of_le_one_left' (mul_le_one' h0 h2')
      _ ≤ maxWronskianRatio D w v := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2)
          (Finset.mem_univ (1, 3))
  rw [hjk, hjs]
  exact w060130 _ _ _ _ _ hmax hP
theorem w590227 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (g h: F)
    (hg: g ≠ 0) (hh: h ≠ 0) (h1: 1+h ≠ 0) (hlt: w h < 1) :
    w (jjImpl D δ g (-(1+h))) ≤ max (w h*w (jjImpl D δ g h)) (w (subringIdentity D g)) := by
  obtain ⟨hA, -⟩ := w752970 D w δ hδ h2 g (1+h) hg h1
  have hB := w289383 D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hy: w (1+h) = 1 := w.map_one_add_of_lt hlt
  have hL197: w (jjImpl D δ g (1+h)) ≤ max (w h*w (jjImpl D δ g h)) (w (subringIdentity D g)) := by
    have e: (1+h)*jjImpl D δ g (1+h) =
        ((1+h)*jjImpl D δ g (1+h) - h*jjImpl D δ g h)+h*jjImpl D δ g h := by ring
    have hm := w.map_add ((1+h)*jjImpl D δ g (1+h) - h*jjImpl D δ g h) (h*jjImpl D δ g h)
    rw [← e, w.map_mul, hy, one_mul, w.map_mul h] at hm
    exact hm.trans (max_le (hB.trans (le_max_right _ _)) (le_max_left _ _))
  have e2: jjImpl D δ g (-(1+h)) =
      (jjImpl D δ g (-(1+h)) - jjImpl D δ g (1+h))+jjImpl D δ g (1+h) := by ring
  rw [e2]
  exact (w.map_add _ _).trans (max_le (hA.trans (le_max_right _ _)) hL197)
theorem w571201 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (v: Fin 4 → F)
    (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN: CondSuccCondition D w v) (h3: w (v 3) = maxCoordinateValuation w v) :
    matrixIdentityEqToP D w δ v ≤ max (maxWronskianRatio D w v) (maxNonnegative D w δ v) := by
  have hL0 := w573381.ne
  have hsum: v 0+v 1+v 2+v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have hle: ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hn: maxCoordinateValuation w v ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (hL0 3)
  have hpos: ∀ k: ℕ, 0 < maxCoordinateValuation w v^k := fun k => zero_lt_iff.2 (pow_ne_zero k hn)
  have hL10: v 0+v 1 ≠ 0 := w573381.off 0 1 (by decide)
  set h := (v 0+v 1) / v 3 with w799057
  set g := v 1 / v 3 with w515170
  have hh: h ≠ 0 := div_ne_zero hL10 (hL0 3)
  have hg: g ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have heq: v 2 / v 3 = -(1+h) := by
    rw [w799057]; field_simp [hL0 3]; linear_combination hsum
  have h1: 1+h ≠ 0 := by
    intro h0; apply div_ne_zero (hL0 2) (hL0 3); rw [heq, h0, neg_zero]
  have hlt: w h < 1 := by
    rw [w799057, w.map_div, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hL0 3)))]
    exact hN.2.2
  have hL6 := w590227 D w δ hδ h2 g h hg hh h1 hlt
  set P := ∏ i, v i with w599538
  unfold matrixIdentityEqToP
  rw [← w515170, heq, div_le_iff₀ (hpos 4)]
  rcases le_max_iff.1 hL6 with w112085 | w531709
  ·
    have hL218: nonnegativeMaxNonnegative D δ v = h*jjImpl D δ g h / v 1 := by
      unfold nonnegativeMaxNonnegative; rw [← w515170, w799057]; ring
    have hjs: maxNonnegative D w δ v = w (P*(h*jjImpl D δ g h / v 1)^7)*maxCoordinateValuation w v^3 := by
      unfold maxNonnegative; rw [if_pos hN, hL218]
    have e1: P*(h*jjImpl D δ g h)^7 = P*(h*jjImpl D δ g h / v 1)^7*v 1^7 := by
      field_simp [hL0 1]
    calc w (P*jjImpl D δ g (-(1+h))^7) = w P*w (jjImpl D δ g (-(1+h)))^7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P*(w h*w (jjImpl D δ g h))^7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le w112085 7) _
      _ = w (P*(h*jjImpl D δ g h / v 1)^7)*w (v 1)^7 := by
          rw [← w.map_mul h, ← w.map_pow, ← w.map_mul, e1, w.map_mul, w.map_pow]
      _ ≤ w (P*(h*jjImpl D δ g h / v 1)^7)*maxCoordinateValuation w v^7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le (hle 1) 7) _
      _ = maxNonnegative D w δ v*maxCoordinateValuation w v^4 := by rw [hjs, mul_assoc, ← pow_add]
      _ ≤ max (maxWronskianRatio D w v) (maxNonnegative D w δ v)*maxCoordinateValuation w v^4 := mul_le_mul_left (le_max_right _ _) _
  ·
    have hpp: pp D w v 1 3 ≤ maxWronskianRatio D w v :=
      Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
    have hL21: pp D w v 1 3*maxCoordinateValuation w v^4 = w (v 1)*w (v 3)*w (subringIdentity D g)^7*maxCoordinateValuation w v^2 := by
      unfold pp
      rw [← w515170, w.map_mul, w.map_mul, w.map_pow, div_mul_eq_mul_div, mul_div_assoc]
      have: maxCoordinateValuation w v^4 / maxCoordinateValuation w v^2 = maxCoordinateValuation w v^2 := by
        rw [div_eq_iff (pow_ne_zero 2 hn), ← pow_add]
      rw [this]
    calc w (P*jjImpl D δ g (-(1+h))^7) = w P*w (jjImpl D δ g (-(1+h)))^7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P*w (subringIdentity D g)^7 := mul_le_mul_right (pow_le_pow_left₀ zero_le w531709 7) _
      _ = w (v 1)*w (v 3)*w (subringIdentity D g)^7*(w (v 0)*w (v 2)) := by
          rw [w599538, Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]; ac_rfl
      _ ≤ w (v 1)*w (v 3)*w (subringIdentity D g)^7*(maxCoordinateValuation w v*maxCoordinateValuation w v) :=
          mul_le_mul_right (mul_le_mul' (hle 0) (hle 2)) _
      _ = pp D w v 1 3*maxCoordinateValuation w v^4 := by rw [hL21, sq]
      _ ≤ max (maxWronskianRatio D w v) (maxNonnegative D w δ v)*maxCoordinateValuation w v^4 :=
          mul_le_mul_left (hpp.trans (le_max_left _ _)) _
theorem w797432 {F: Type} [Field F] (w: Valuation F Γ) {x y: F} {M: Γ}
    (h1: w (x - y) ≤ M) (h2: w y ≤ M): w x ≤ M := by
  have := w.map_add_le h1 h2
  simpa using this
theorem w081208 {F: Type} [Field F] (w: Valuation F Γ) {a b c: F} {M: Γ}
    (ha: w a ≤ M) (hb: w b ≤ M) (hc: w c ≤ M): w (a+b+c) ≤ M :=
  w.map_add_le (w.map_add_le ha hb) hc
theorem w832265 {F: Type} [Field F] (w: Valuation F Γ) {x y: F} (hy: y ≠ 0)
    (h: w x ≤ w y): w (x / y) ≤ 1 := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).mpr hy
  rw [map_div₀, div_eq_mul_inv]
  calc w x*(w y)⁻¹ ≤ w y*(w y)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hy'
theorem w066105 {F: Type} [Field F] (w: Valuation F Γ) (x c: F) (hc: w c ≤ 1) :
    w (x*c) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_right' hc
theorem w849956 {F: Type} [Field F] (w: Valuation F Γ) (P x y: F)
    (h: w x ≤ w y): w (P*x^7) ≤ w (P*y^7) := by
  rw [map_mul, map_mul, map_pow, map_pow]
  gcongr
theorem w403094 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (g h: F)
    (hg: g ≠ 0) (hh: h ≠ 0) (h1: 1+h ≠ 0) (hlt: w h < 1) :
    w (jjImpl D δ g (-(1+h))) ≤ max (w (h*jjImpl D δ g h)) (w (subringIdentity D g)) := by
  have hA := (w752970 D w δ hδ h2 g (1+h) hg h1).1
  have hB := w289383 D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hu: w (1+h) = 1 := Valuation.map_one_add_of_lt w hlt
  have e1: w (jjImpl D δ g (1+h)) ≤ max (w (h*jjImpl D δ g h)) (w (subringIdentity D g)) := by
    have := w797432 w (x := (1+h)*jjImpl D δ g (1+h)) (y := h*jjImpl D δ g h)
      (hB.trans (le_max_right _ _)) (le_max_left _ _)
    rwa [map_mul, hu, one_mul] at this
  exact w797432 w (hA.trans (le_max_right _ _)) e1
theorem w118926 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (g h: F)
    (hg: g ≠ 0) (hh: h ≠ 0) (ht: w (h / g) < 1) :
    w (jjImpl D δ h (-(g*(1 - h / g)))) ≤ max (w (jjImpl D δ g h)) (w (subringIdentity D h)) := by
  set M := max (w (jjImpl D δ g h)) (w (subringIdentity D h)) with w357003
  set t := h / g with w709570
  have hM: w (subringIdentity D h) ≤ M := le_max_right _ _
  have hL6: w (jjImpl D δ h g) ≤ M := by
    rw [w411733, Valuation.map_neg]
    exact le_max_left _ _
  have hL34: t ≠ 0 := div_ne_zero hh hg
  have hnt: w (-t) < 1 := by rwa [Valuation.map_neg]
  have hu: w (1 + -t) = 1 := Valuation.map_one_add_of_lt w hnt
  have h1t: 1 + -t ≠ 0 := by
    intro e
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have hL117: 1 - t ≠ 0 := by rwa [sub_eq_add_neg]
  have hL174: w (jjImpl D δ h g⁻¹) ≤ M := by
    have c := w365896 D w δ hδ h2 h g g⁻¹ hh hg (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg] at c
    have a1 := (w752970 D w δ hδ h2 h 1 hh one_ne_zero).2
    have e: jjImpl D δ h g⁻¹ =
        jjImpl D δ h 1 - jjImpl D δ h g - (jjImpl D δ h 1 - jjImpl D δ h g - jjImpl D δ h g⁻¹) := by ring
    rw [e]
    exact w.map_sub_le (w.map_sub_le (a1.trans hM) hL6) (c.trans hM)
  have eT: w (jjImpl D δ h t) ≤ M := by
    have c := w365896 D w δ hδ h2 h h g⁻¹ hh hh (inv_ne_zero hg)
    rw [w504856, sub_zero, ← div_eq_mul_inv] at c
    exact w797432 w (c.trans hM) hL174
  have hL205: w (jjImpl D δ h (-t)) ≤ M :=
    w797432 w (((w752970 D w δ hδ h2 h t hh hL34).1).trans hM) eT
  have hL256: w (jjImpl D δ h (1 + -t)) ≤ M := by
    have b := w289383 D w δ hδ h2 h (-t) hh (neg_ne_zero.mpr hL34) h1t
    rw [max_eq_left hnt.le, one_mul] at b
    have hy: w (-t*jjImpl D δ h (-t)) ≤ M := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' hnt.le).trans hL205
    have := w797432 w (b.trans hM) hy
    rwa [map_mul, hu, one_mul] at this
  have hL221: w (jjImpl D δ h (g*(1 - t))) ≤ M := by
    have c := w365896 D w δ hδ h2 h g (1 - t) hh hg hL117
    have e: jjImpl D δ h (g*(1 - t)) = (jjImpl D δ h (g*(1 - t)) - jjImpl D δ h g - jjImpl D δ h (1 - t)) +
        jjImpl D δ h g+jjImpl D δ h (1 - t) := by ring
    rw [e]
    refine w081208 w (c.trans hM) hL6 ?_
    rwa [sub_eq_add_neg]
  exact w797432 w
    (((w752970 D w δ hδ h2 h (g*(1 - t)) hh (mul_ne_zero hg hL117)).1).trans hM) hL221
theorem w129354 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (v: Fin 4 → F)
    (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN: CondSuccCondition D w v) (h3: w (v 3) = maxCoordinateValuation w v) :
    matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 1) ≤ max (maxWronskianRatio D w v) (maxNonnegative D w δ v) := by
  have hL19: v 3 ≠ 0 := w573381.ne 3
  have hL79: v 1 ≠ 0 := w573381.ne 1
  have hL80: v 0 ≠ 0 := w573381.ne 0
  have hL46: v 2 ≠ 0 := w573381.ne 2
  have hL10: v 0+v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have hsum: v 0+v 1+v 2+v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have hN' := hN
  unfold CondSuccCondition at hN'
  obtain ⟨-, hb1, hL38⟩ := hN'
  have hle: ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have q0: w (v 0 / v 3) ≤ 1 := w832265 w hL19 (hle 0)
  have hL69: w (v 1 / v 3) ≤ 1 := w832265 w hL19 (hle 1)
  have hL86: w (v 2 / v 3) ≤ 1 := w832265 w hL19 (hle 2)
  have hep: ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp: ∀ i j, pp D w v i j = w (v i*v j*subringIdentity D (v i / v j)^7 / v 3^2) := by
    intro i j
    unfold pp
    rw [← h3, ← map_pow, ← map_div₀]
  set P: F := v 0*v 1*v 2*v 3 / v 3^4 with hP
  set h: F := (v 0+v 1) / v 3 with w730680
  set g: F := v 1 / v 3 with w799495
  have hL155: h ≠ 0 := div_ne_zero hL10 hL19
  have hg0: g ≠ 0 := div_ne_zero hL79 hL19
  have hL242: w h < 1 := by
    rw [w730680, map_div₀]
    have hL78: (0: Γ) < w (v 3) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr hL19
    exact (div_lt_one₀ hL78).mpr hL38
  have hL194: w (h / g) < 1 := by
    have e: h / g = (v 0+v 1) / v 1 := by
      rw [w730680, w799495]
      field_simp
    rw [e, map_div₀]
    have hv1: (0: Γ) < w (v 1) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr hL79
    exact (div_lt_one₀ hv1).mpr hb1
  have hk: v 2 / v 3 = -(1+h) := by
    have e: v 2 = -(v 3+(v 0+v 1)) := by linear_combination hsum
    rw [e, w730680, neg_div, add_div, div_self hL19]
  have hg' : v 0 / v 3 = -(g*(1 - h / g)) := by
    rw [w730680, w799495]
    field_simp
    ring
  have hL184: 1+h ≠ 0 := by
    rw [← neg_ne_zero, ← hk]
    exact div_ne_zero hL46 hL19
  have hX: w (jjImpl D δ (v 0 / v 3) (v 2 / v 3)) ≤
      max (w (h*jjImpl D δ g h)) (max (w (D h)) (w (subringIdentity D (v 0 / v 3)))) := by
    have s1 := w403094 D w δ hδ h2 (v 0 / v 3) h (div_ne_zero hL80 hL19) hL155 hL184 hL242
    rw [← hk] at s1
    have s2 := w118926 D w δ hδ h2 g h hg0 hL155 hL194
    rw [← hg'] at s2
    have hL30: w (h*jjImpl D δ (v 0 / v 3) h) ≤ max (w (h*jjImpl D δ g h)) (w (D h)) := by
      have hL89: D h = h*subringIdentity D h := by
        unfold subringIdentity
        field_simp
      rw [map_mul, w411733, Valuation.map_neg, hL89, map_mul, map_mul]
      rcases le_max_iff.mp s2 with c | c
      · exact le_max_of_le_left (by gcongr)
      · exact le_max_of_le_right (by gcongr)
    refine s1.trans (max_le ?_ (le_max_of_le_right (le_max_right _ _)))
    exact hL30.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
  have hL227: w (D h) ≤
      max (w (v 0 / v 3*subringIdentity D (v 0 / v 3))) (w (v 1 / v 3*subringIdentity D (v 1 / v 3))) := by
    have e: D h = v 0 / v 3*subringIdentity D (v 0 / v 3)+v 1 / v 3*subringIdentity D (v 1 / v 3) := by
      unfold subringIdentity
      rw [w730680, add_div, map_add]
      field_simp
    rw [e]
    exact w.map_add _ _
  have hjk: matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 1) = w (P*jjImpl D δ (v 0 / v 3) (v 2 / v 3)^7) := by
    have s0: (Equiv.swap (0: Fin 4) 1) 0 = 1 := by decide
    have s1: (Equiv.swap (0: Fin 4) 1) 1 = 0 := by decide
    have s2: (Equiv.swap (0: Fin 4) 1) 2 = 2 := by decide
    have hL30: (Equiv.swap (0: Fin 4) 1) 3 = 3 := by decide
    unfold matrixIdentityEqToP
    rw [w877134, ← h3, ← map_pow, ← map_div₀]
    simp only [Function.comp_apply, s0, s1, s2, hL30, Fin.prod_univ_four]
    congr 1
    rw [hP]
    field_simp
  have hjs: maxNonnegative D w δ v = w (v 0*v 1*v 2*v 3*nonnegativeMaxNonnegative D δ v^7*v 3^3) := by
    unfold maxNonnegative
    simp only [hN, ↓reduceIte]
    rw [← h3, ← map_pow, ← map_mul, Fin.prod_univ_four]
  rw [hjk, hjs]
  have c1: w (P*(h*jjImpl D δ g h)^7) ≤ w (v 0*v 1*v 2*v 3*nonnegativeMaxNonnegative D δ v^7*v 3^3) := by
    have e: P*(h*jjImpl D δ g h)^7 =
        v 0*v 1*v 2*v 3*nonnegativeMaxNonnegative D δ v^7*v 3^3*(v 1 / v 3)^7 := by
      unfold nonnegativeMaxNonnegative
      rw [hP, w730680, w799495]
      field_simp
    rw [e]
    exact w066105 w _ _ (by rw [map_pow]; exact pow_le_one' hL69 7)
  have hL67: w (P*subringIdentity D (v 0 / v 3)^7) ≤ maxWronskianRatio D w v := by
    have e: P*subringIdentity D (v 0 / v 3)^7 =
        v 0*v 3*subringIdentity D (v 0 / v 3)^7 / v 3^2*(v 1 / v 3*(v 2 / v 3)) := by
      rw [hP]
      field_simp
    rw [e]
    refine (w066105 w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul]
    exact mul_le_one' hL69 hL86
  have hL235: w (P*(v 0 / v 3*subringIdentity D (v 0 / v 3))^7) ≤ maxWronskianRatio D w v := by
    have e: P*(v 0 / v 3*subringIdentity D (v 0 / v 3))^7 =
        v 0*v 3*subringIdentity D (v 0 / v 3)^7 / v 3^2 *
          (v 1 / v 3*(v 2 / v 3)*(v 0 / v 3)^7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (w066105 w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' hL69 hL86) (pow_le_one' q0 7)
  have hL223: w (P*(v 1 / v 3*subringIdentity D (v 1 / v 3))^7) ≤ maxWronskianRatio D w v := by
    have e: P*(v 1 / v 3*subringIdentity D (v 1 / v 3))^7 =
        v 1*v 3*subringIdentity D (v 1 / v 3)^7 / v 3^2 *
          (v 0 / v 3*(v 2 / v 3)*(v 1 / v 3)^7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (w066105 w _ _ ?_).trans ((hpp 1 3).symm.le.trans (hep 1 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' q0 hL86) (pow_le_one' hL69 7)
  rcases le_max_iff.mp hX with c | c
  · exact le_max_of_le_right ((w849956 w P _ _ c).trans c1)
  rcases le_max_iff.mp c with c | c
  · rcases le_max_iff.mp (c.trans hL227) with c' | c'
    · exact le_max_of_le_left ((w849956 w P _ _ c').trans hL235)
    · exact le_max_of_le_left ((w849956 w P _ _ c').trans hL223)
  · exact le_max_of_le_left ((w849956 w P _ _ c).trans hL67)
theorem w981378 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) (g k x r: F) (hg: g ≠ 0) (hk: k ≠ 0) (hx: x ≠ 0) (hr: r ≠ 0)
    (hxr: x*r = 1) :
    w (jjImpl D δ (g*r) (k*r) - (jjImpl D δ g k - jjImpl D δ g x - jjImpl D δ x k)) ≤
      max (max (w (subringIdentity D (g*r))) (w (subringIdentity D k))) (max (w (subringIdentity D r)) (w (subringIdentity D g))) := by
  have hgr: g*r ≠ 0 := mul_ne_zero hg hr
  have e1 := w365896 D w δ hδ h2 (g*r) k r hgr hk hr
  have e2 := w365896 D w δ hδ h2 k g r hk hg hr
  have w694113 := w365896 D w δ hδ h2 r g r hr hg hr
  have hL21 := w365896 D w δ hδ h2 g x r hg hx hr
  have hL143 := w365896 D w δ hδ h2 k x r hk hx hr
  have hL77 := (w752970 D w δ hδ h2 g 1 hg one_ne_zero).2
  have hL103 := (w752970 D w δ hδ h2 k 1 hk one_ne_zero).2
  rw [hxr] at hL21 hL143
  have key: jjImpl D δ (g*r) (k*r) - (jjImpl D δ g k - jjImpl D δ g x - jjImpl D δ x k) =
      (jjImpl D δ (g*r) (k*r) - jjImpl D δ (g*r) k - jjImpl D δ (g*r) r)
      - (jjImpl D δ k (g*r) - jjImpl D δ k g - jjImpl D δ k r)
      + (jjImpl D δ k 1 - jjImpl D δ k x - jjImpl D δ k r)
      - (jjImpl D δ r (g*r) - jjImpl D δ r g - jjImpl D δ r r)
      - (jjImpl D δ g 1 - jjImpl D δ g x - jjImpl D δ g r)+jjImpl D δ g 1 - jjImpl D δ k 1 := by
    have s1 := w411733 D δ (g*r) k
    have s2 := w411733 D δ (g*r) r
    have hL30 := w411733 D δ k g
    have hL239 := w411733 D δ k x
    have hL94 := w504856 D δ r
    have hL181 := w411733 D δ r g
    linear_combination s1+s2 - hL181 - hL30+hL239 - hL94
  rw [key]
  refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le
    (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact e1.trans (le_max_of_le_left (le_max_left _ _))
  · exact e2.trans (le_max_of_le_left (le_max_right _ _))
  · exact hL143.trans (le_max_of_le_left (le_max_right _ _))
  · exact w694113.trans (le_max_of_le_right (le_max_left _ _))
  · exact hL21.trans (le_max_of_le_right (le_max_right _ _))
  · exact hL77.trans (le_max_of_le_right (le_max_right _ _))
  · exact hL103.trans (le_max_of_le_left (le_max_right _ _))
theorem w153155 (X Y N: Γ) (hN: N ≠ 0) (hY: Y ≤ N^2) :
    X*Y / N^4 ≤ X / N^2 := by
  calc X*Y / N^4 ≤ X*N^2 / N^4 := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' le_rfl hY) le_rfl
    _ = X / N^2 := by
        rw [show N^4 = N^2*N^2 by rw [← pow_add],
          mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
theorem w775128 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v)
    (i j a b: Fin 4) (hp: ∏ l, v l = v i*v j*(v a*v b)) :
    w (∏ l, v l)*w (subringIdentity D (v i / v j))^7 / maxCoordinateValuation w v^4 ≤ maxWronskianRatio D w v := by
  have hle: ∀ l, w (v l) ≤ maxCoordinateValuation w v := fun l =>
    Finset.le_sup (f := fun l => w (v l)) (Finset.mem_univ l)
  have hN: maxCoordinateValuation w v ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact w573381.ne 0 ((Valuation.zero_iff w).1 (le_antisymm h0 zero_le))
  have hab: w (v a*v b) ≤ maxCoordinateValuation w v^2 := by
    rw [map_mul, sq]
    exact mul_le_mul' (hle a) (hle b)
  have h1: w (∏ l, v l)*w (subringIdentity D (v i / v j))^7 / maxCoordinateValuation w v^4 ≤ pp D w v i j := by
    unfold pp
    have hq: w (∏ l, v l)*w (subringIdentity D (v i / v j))^7 =
        w (v i*v j*subringIdentity D (v i / v j)^7)*w (v a*v b) := by
      rw [hp]
      simp only [map_mul, map_pow]
      ac_rfl
    rw [hq]
    exact w153155 _ _ _ hN hab
  exact h1.trans (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2)
    (Finset.mem_univ (i, j)))
theorem w220930 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (v: Fin 4 → F)
    (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) :
    matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 3) ≤ max (maxWronskianRatio D w v) (max (matrixIdentityEqToP D w δ v)
      (max (matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 1)) (matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 2)))) := by
  have hL0 := w573381.ne
  have h0 := hL0 0
  have h3 := hL0 3
  have e1: v 1 / v 0 = v 1 / v 3*(v 3 / v 0) := by field_simp
  have e2: v 2 / v 0 = v 2 / v 3*(v 3 / v 0) := by field_simp
  have hxr: v 0 / v 3*(v 3 / v 0) = 1 := by field_simp
  have hS := w981378 D w δ hδ h2 (v 1 / v 3) (v 2 / v 3) (v 0 / v 3) (v 3 / v 0)
    (div_ne_zero (hL0 1) h3) (div_ne_zero (hL0 2) h3) (div_ne_zero h0 h3) (div_ne_zero h3 h0) hxr
  rw [← e1, ← e2] at hS
  set A := w (∏ l, v l)
  set N := maxCoordinateValuation w v
  let f: Γ → Γ := fun t => A*t^7 / N^4
  have hf: Monotone f := fun s t hst => by
    simp only [f, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hst 7)) le_rfl
  have hjk: ∀ (σ: Perm (Fin 4)) (y: F),
      jjImpl D δ ((v ∘ σ) 1 / (v ∘ σ) 3) ((v ∘ σ) 2 / (v ∘ σ) 3) = y →
      matrixIdentityEqToP D w δ (v ∘ σ) = f (w y) := by
    intro σ y hy
    unfold matrixIdentityEqToP
    rw [hy, w877134, map_mul, map_pow]
    simp only [f, A, N]
    rw [show ∏ i, (v ∘ σ) i = ∏ i, v i from Equiv.prod_comp σ v]
  have hL50 := hjk (Equiv.swap 0 3) (jjImpl D δ (v 1 / v 0) (v 2 / v 0)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have hL4 := hjk 1 (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) (by simp)
  have hL44 := hjk (Equiv.swap 0 1) (jjImpl D δ (v 0 / v 3) (v 2 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have hL37 := hjk (Equiv.swap 0 2) (jjImpl D δ (v 1 / v 3) (v 0 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  simp only [Perm.coe_one, Function.comp_id] at hL4
  rw [hL50, hL4, hL44, hL37]
  set T := jjImpl D δ (v 1 / v 3) (v 2 / v 3) - jjImpl D δ (v 1 / v 3) (v 0 / v 3) -
    jjImpl D δ (v 0 / v 3) (v 2 / v 3)
  have hL6: w (jjImpl D δ (v 1 / v 0) (v 2 / v 0)) ≤
      max (max (max (w (jjImpl D δ (v 1 / v 3) (v 2 / v 3))) (w (jjImpl D δ (v 1 / v 3) (v 0 / v 3))))
        (w (jjImpl D δ (v 0 / v 3) (v 2 / v 3))))
      (max (max (w (subringIdentity D (v 1 / v 0))) (w (subringIdentity D (v 2 / v 3))))
        (max (w (subringIdentity D (v 3 / v 0))) (w (subringIdentity D (v 1 / v 3))))) := by
    calc w (jjImpl D δ (v 1 / v 0) (v 2 / v 0))
        = w (T+(jjImpl D δ (v 1 / v 0) (v 2 / v 0) - T)) := by ring_nf
      _ ≤ max (w T) (w (jjImpl D δ (v 1 / v 0) (v 2 / v 0) - T)) := w.map_add _ _
      _ ≤ _ := max_le_max ((w.map_sub _ _).trans (max_le_max (w.map_sub _ _) le_rfl)) hS
  refine (hf hL6).trans ?_
  simp only [hf.map_max]
  have hep: ∀ (i j a b: Fin 4), ∏ l, v l = v i*v j*(v a*v b) →
      f (w (subringIdentity D (v i / v j))) ≤ maxWronskianRatio D w v := fun i j a b hp =>
    w775128 D w v w573381 i j a b hp
  have hL16 := Fin.prod_univ_four v
  refine max_le (max_le (max_le ?_ ?_) ?_) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_left (hep 1 0 2 3 (by rw [hL16]; ring))
  · exact le_max_of_le_left (hep 2 3 0 1 (by rw [hL16]; ring))
  · exact le_max_of_le_left (hep 3 0 1 2 (by rw [hL16]; ring))
  · exact le_max_of_le_left (hep 1 3 0 2 (by rw [hL16]; ring))
end w599711
end WronskianDirection
end Arithmetic.LevelSeven
end
end
end
