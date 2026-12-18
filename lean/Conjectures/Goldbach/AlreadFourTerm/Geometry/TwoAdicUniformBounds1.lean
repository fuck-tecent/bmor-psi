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

/- P.M71748 · FourTermFunctionFields.GetCondition -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace TwoAdicBounds
theorem w591046 {x y: Γ} (hx: x ≠ 0) (h: x ≤ y): logLeNatAbs x ≤ logLeNatAbs y := by
  have hy: y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  unfold logLeNatAbs
  rw [dif_neg hx, dif_neg hy]
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le
theorem w901823 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) (hx0: primrecSucc x = 0)
    (hy0: primrecSucc y = 0) (h: logLeNatAbs x ≤ logLeNatAbs y): x ≤ y := by
  unfold logLeNatAbs at h
  unfold primrecSucc at hx0 hy0
  rw [dif_neg hx, dif_neg hy] at h
  rw [dif_neg hx, neg_eq_zero] at hx0
  rw [dif_neg hy, neg_eq_zero] at hy0
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [hx0, hy0]⟩
theorem w874196 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (g: F) :
    S.w d g = 0 ↔ S.finsuppStrictBound g = 0 := by
  rw [Valuation.zero_iff, Valuation.zero_iff]
theorem w008768 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {g h: F}
    (hgh: S.w d g ≤ S.w d h): S.finsuppStrictBound g ≤ S.finsuppStrictBound h := by
  by_cases hg: g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd: S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh: h ≠ 0 := fun hh =>
    hgd (le_antisymm (by rw [hh, Valuation.map_zero] at hgh; exact hgh) zero_le)
  apply w901823 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
    (S.hPrimrecSuccEqZero g) (S.hPrimrecSuccEqZero h)
  rw [← S.size d g, ← S.size d h]
  exact w591046 hgd hgh
theorem w565748 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {g h: F}
    (hgh: S.w d g = S.w d h): S.finsuppStrictBound g = S.finsuppStrictBound h :=
  le_antisymm (w008768 S d hgh.le) (w008768 S d hgh.ge)
namespace w217165
theorem w316361 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) (hx0: primrecSucc x = 0)
    (hy0: primrecSucc y = 0) (h: logLeNatAbs x = logLeNatAbs y): x = y :=
  le_antisymm (w901823 hx hy hx0 hy0 h.le)
    (w901823 hy hx hy0 hx0 h.ge)
theorem w076096: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d: (C.S y).Dir), Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u = Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u ∧
      Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u ≠ 0 := by
  intro G hL403 K F _ _ _ _ _ D u hL6 hL3 B hB C y d
  have h2K: (2: K) ≠ 0 := two_ne_zero
  have hL297: algebraMap K F 2 = 2 := map_ofNat _ 2
  have h2: (2: F) ≠ 0 := by
    rw [← hL297]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 h2K
  have hL15: (C.S y).finsuppStrictBound 2 < 1 := by
    have := (C.S y).small
    simpa using this
  have w503105: (C.S y).w d 2 = (C.S y).finsuppStrictBound 2 := by
    refine w316361 ((Valuation.ne_zero_iff _).2 h2) ((Valuation.ne_zero_iff _).2 h2)
      ?_ ((C.S y).hPrimrecSuccEqZero 2) ((C.S y).size d 2)
    have := (C.S y).const d 2
    rwa [hL297] at this
  have hL369: (C.S y).w d 2 < 1 := w503105 ▸ hL15
  obtain ⟨t, hBt, -⟩ := C.levelSeven y
  obtain ⟨q0, hL17⟩ := G.1.1.1 K F D u hL6 (C.S y).finsuppStrictBound (C.S y).δ0 t hL15 (C.S y).subgroupEquivIdentity hBt.1
  have hL44 := (G.1.2.1 K F D u hL6 (C.S y).finsuppStrictBound (C.S y).δ0 q0 hL15 (C.S y).subgroupEquivIdentity hL17).1
  have hL113 := (G.1.2.1 K F D u hL6 ((C.S y).w d) ((C.S y).δ d) (C.q y d) hL369 ((C.S y).ap d)
    (C.frob y d)).1
  have hlg := G.1.2.2.1 K F D u hL6 (C.S y) q0 (C.q y) ⟨t, hBt⟩ hL17 (C.frob y) d
  have hodd: primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
    (hL403 K F D u hL6 hL3 B hB C).1.2 y |>.1 d
  have hL418: primrecSucc (Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u) = 0 := by
    obtain ⟨g, -, hg, -⟩ :=
      (G.2.2.2.2.2.2.2.2.2 K F D u hL6 (C.S y).finsuppStrictBound (C.S y).finsuppStrictBound (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
    rw [hg]; exact (C.S y).hPrimrecSuccEqZero g
  exact ⟨w316361 hL113 hL44 hodd hL418 hlg, hL44⟩
theorem w395015 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (h: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩
theorem w576051 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b ∧ primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold logLeNatAbs primrecSucc
  simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  constructor
  · rfl
  · rw [← neg_add]; rfl
theorem w175607 {K F: Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) {t: F} (ht: MaxCondition_4 S.finsuppStrictBound t): Nonempty S.Dir := by
  by_contra hL0
  rw [not_nonempty_iff] at hL0
  obtain ⟨c, hc⟩ := S.scale t
  have hc0: algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, Valuation.zero_iff] at hc
    exact ht.1 hc
  obtain ⟨c', hc'⟩ := S.regular (t / algebraMap K F c) (fun d => hL0.elim d)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(c*c')) two_pos
  have h1 := ht.2.1 (algebraMap K F a) 1
  have h2: algebraMap K F a^2+t*1^2 =
      algebraMap K F c*(t / algebraMap K F c - algebraMap K F c') := by
    rw [← map_pow, ha, map_neg, map_mul]
    field_simp
    ring
  rw [h2, Valuation.map_mul, Valuation.map_one, one_pow, mul_one] at h1
  have hL409: S.finsuppStrictBound (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have h3: S.finsuppStrictBound (algebraMap K F c)*S.finsuppStrictBound (t / algebraMap K F c - algebraMap K F c') <
      S.finsuppStrictBound (algebraMap K F c) := mul_lt_of_lt_one_right (zero_lt_iff.2 hL409) hc'
  rw [h1, ← hc] at h3
  exact lt_irrefl _ (lt_of_le_of_lt (le_max_right _ _) h3)
theorem w892010 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (a b: F): isUnitIffEval w v (a+b) ≤ max (isUnitIffEval w v a) (isUnitIffEval w v b) := by
  have key: ∀ x y: F, w x ≤ w y → isUnitIffEval w v x ≤ isUnitIffEval w v y := by
    intro x y h
    unfold isUnitIffEval
    have hr: ∀ e: F, (∏ i, v i)^2*e^7 / v 0 = (∏ i, v i)^2 / v 0*e^7 :=
      fun e => by ring
    rw [hr, hr, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) _) 7
  rcases le_total (w a) (w b) with h | h
  · exact (key _ _ ((w.map_add a b).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add a b).trans (max_le le_rfl h))).trans (le_max_left _ _)
theorem w378688 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {R: Γ} (hR: primrecSucc R = 0) (hL44: R ≠ 0)
    {g h: F} (hgh: S.w d g ≤ S.w d h*R): S.finsuppStrictBound g ≤ S.finsuppStrictBound h*R := by
  by_cases hg: g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd: S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh: h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero, zero_mul] at hgh
    exact hgd (le_antisymm hgh zero_le)
  have hL326: S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have hL355: S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  obtain ⟨l1, -⟩ := w576051 hL355 hL44
  obtain ⟨hL241, w012489⟩ := w576051 hL326 hL44
  apply w901823 ((Valuation.ne_zero_iff _).2 hg) (mul_ne_zero hL326 hL44) (S.hPrimrecSuccEqZero g)
    (by rw [w012489, S.hPrimrecSuccEqZero h, hR, add_zero])
  rw [hL241, ← S.size d g, ← S.size d h, ← l1]
  exact w591046 hgd hgh
theorem w415805: placeMax → w200138 → SubmonoidEndCondition fun {_ F} _ _ _ {D} u {_} C =>
    ∀ y, (∃ q0: F → F, BoundMaxOfFnData (C.S y).finsuppStrictBound (C.S y).δ0 q0) ∧ ∀ q0: F → F, BoundMaxOfFnData (C.S y).finsuppStrictBound (C.S y).δ0 q0 →
      SubmoduleCondition D (C.S y).finsuppStrictBound (C.S y).δ0 q0 u ∧ ∀ (σ: Perm (Fin 4)) E, GamEquivCondition D (C.S y).finsuppStrictBound (C.S y).δ0 q0 (u ∘ σ) E →
        isUnitIffEval (C.S y).finsuppStrictBound (u ∘ σ) E ≤ (C.S y).finsuppStrictBound 2^49*Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C y
  obtain ⟨t, ht, -, -⟩ := C.levelSeven y
  have hL79: (C.S y).finsuppStrictBound 2 < 1 := by simpa using (C.S y).small
  refine ⟨hG.1.1.1 K F D u hL1 (C.S y).finsuppStrictBound (C.S y).δ0 t hL79 (C.S y).subgroupEquivIdentity ht.1, ?_⟩
  intro q0 hL17
  have hL441: ∃ t, FieldCharZeroCharZeroQuotData (C.S y) t := ⟨t, ht⟩
  obtain ⟨d⟩ := w175607 (C.S y) ht.1
  obtain ⟨hL113, hL44⟩ := w076096 hG hQ K F D u hL1 hL3 B hB C y d
  obtain ⟨hL361, w308868⟩ := hQ K F D u hL1 hL3 B hB C
  have hL83: primrecSucc (Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u) = 0 := by
    have h := (hL361.2 y).1 d
    unfold Arithmetic.LevelSeven.v739766 at h
    rwa [hL113] at h
  have hL291: (2: F) ≠ 0 := by
    have h: algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hL356: primrecSucc (1: Γ) = 0 := by
    unfold primrecSucc
    rw [dif_neg one_ne_zero]
    rfl
  have hL240: (C.S y).w d 2 < 1 := by
    have hL86: primrecSucc ((C.S y).w d 2) = 0 := by
      have h := (C.S y).const d 2
      rwa [map_ofNat] at h
    rw [← not_le]
    intro h1
    have h := w591046 one_ne_zero h1
    rw [(C.S y).size d 2] at h
    exact absurd (w901823 one_ne_zero ((Valuation.ne_zero_iff _).2 hL291) hL356
      ((C.S y).hPrimrecSuccEqZero 2) h) (not_le.2 hL79)
  have hsymm := hG.1.2.1 K F D u hL1 (C.S y).finsuppStrictBound (C.S y).δ0 q0 hL79 (C.S y).subgroupEquivIdentity hL17
  have hbound: ∀ (σ: Perm (Fin 4)) E, GamEquivCondition D (C.S y).finsuppStrictBound (C.S y).δ0 q0 (u ∘ σ) E →
      isUnitIffEval (C.S y).finsuppStrictBound (u ∘ σ) E ≤ (C.S y).finsuppStrictBound 2^49*Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u := by
    intro σ E hE
    obtain ⟨σ', E', hσ', hL245⟩ := (hG.1.2.2.2.1 K F D u hL1 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      hL240 ((C.S y).ap d) (C.frob y d)).1 (σ 0)
    have hex: ∃ c: Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        GamEquivCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ', E'), hσ', hL245⟩
    have hL82: normedFieldEqNorm D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        isUnitIffEval ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold normedFieldEqNorm
      exact dif_pos hex
    have hc := hex.choose_spec
    generalize hex.choose = c at hL82 hc
    obtain ⟨hc0, hL124⟩ := hc
    have hτ: (σ⁻¹*c.1) 0 = 0 := by simp [Perm.mul_apply, hc0]
    have hcomp: (u ∘ σ) ∘ ⇑(σ⁻¹*c.1) = u ∘ c.1 := by
      funext i
      simp
    have hA := hG.1.2.2.2.2.1 K F D (u ∘ σ) (w395015 hL1 σ) (C.S y) q0 (C.q y)
      hL441 hL17 (C.frob y) d (σ⁻¹*c.1) E c.2 hτ hE (by rw [hcomp]; exact hL124)
    rw [hsymm.2.1 σ] at hA
    have hL20: isUnitIffEval (C.S y).finsuppStrictBound (u ∘ σ) c.2 = isUnitIffEval (C.S y).finsuppStrictBound (u ∘ c.1) c.2 := by
      unfold isUnitIffEval
      have hp: ∀ τ: Perm (Fin 4), ∏ i, (u ∘ τ) i = ∏ i, u i := fun τ => Equiv.prod_comp τ u
      rw [hp σ, hp c.1]
      simp only [Function.comp_apply, hc0]
    have he: isUnitIffEval (C.S y).finsuppStrictBound (u ∘ c.1) c.2 ≤
        (C.S y).finsuppStrictBound 2^49*Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u := by
      have hq := w308868 y d (σ 0)
      rw [hL82, hL113] at hq
      unfold isUnitIffEval at hq ⊢
      rw [← Valuation.map_pow, ← Valuation.map_pow] at hq ⊢
      exact w378688 (C.S y) d hL83 hL44 hq
    have hsum := w892010 (C.S y).finsuppStrictBound (u ∘ σ) (E - c.2) c.2
    rw [sub_add_cancel, hL20] at hsum
    exact hsum.trans (max_le hA he)
  refine ⟨?_, hbound⟩
  intro σ E hE
  have w503105: (C.S y).finsuppStrictBound 2^49 < 1 := pow_lt_one₀ zero_le hL79 (by norm_num)
  exact lt_of_le_of_lt (hbound σ E hE) (mul_lt_of_lt_one_left (zero_lt_iff.2 hL44) w503105)
theorem w487600 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir): S.w d 2 < 1 := by
  have h0: S.finsuppStrictBound 2 < 1 := by have := S.small; simpa using this
  by_cases h2: (2: F) = 0
  · rw [h2, Valuation.map_zero]; exact zero_lt_one
  have hd: S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hw0: S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hL86: primrecSucc (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
  exact lt_of_le_of_lt (w901823 hd hw0 hL86 (S.hPrimrecSuccEqZero 2) (by rw [S.size d 2])) h0
theorem w765170 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (E E' : F): isUnitIffEval w v E ≤ max (isUnitIffEval w v (E - E')) (isUnitIffEval w v E') := by
  have h: w E ≤ max (w (E - E')) (w E') := by
    have := w.map_add (E - E') E'; rwa [sub_add_cancel] at this
  unfold isUnitIffEval
  simp only [map_div₀, map_mul, map_pow]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (by gcongr; exact zero_le)
  · exact le_max_of_le_right (by gcongr; exact zero_le)
theorem w498166 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (h: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne := fun i => h.ne (σ i)
  off := fun i j hij => h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  atTopAlgebraMap := by
    obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩
theorem w819069: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y d, SubmoduleCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u ∧ ∀ (σ: Perm (Fin 4)) E,
      GamEquivCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E →
        isUnitIffEval ((C.S y).w d) (u ∘ σ) E ≤ (C.S y).w d 2^49*Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C y d
  have hBA := w076096 hG hQ K F D u hL1 hL3 B hB C y d
  have hQ' := hQ K F D u hL1 hL3 B hB C
  obtain ⟨⟨hAlg, hL229, w635249, hL469, w029006, hL77⟩, -⟩ := hG
  have h2 := w487600 (C.S y) d
  have hL176 := (C.S y).ap d
  have hL175 := C.frob y d
  have key: ∀ (σ: Perm (Fin 4)) E,
      GamEquivCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E → isUnitIffEval ((C.S y).w d) (u ∘ σ) E ≤
        max ((C.S y).w d 2^49*Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u)
        (normedFieldEqNorm D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0)) := by
    intro σ E hE
    have hex: ∃ c: Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        GamEquivCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
    have hL82: normedFieldEqNorm D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        isUnitIffEval ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold normedFieldEqNorm; rw [dif_pos hex]
    have hc := hex.choose_spec
    have hcomp: (u ∘ σ) ∘ ⇑(σ⁻¹*hex.choose.1) = u ∘ hex.choose.1 := by
      ext i; simp
    have hN := ((hL469 K F D (u ∘ σ) (w498166 hL1 σ) _ _ _ h2 hL176 hL175).2 E hE).2
      (σ⁻¹*hex.choose.1) hex.choose.2 (by simp [Perm.mul_apply, hc.1])
      (by rw [hcomp]; exact hc.2)
    rw [(hL229 K F D u hL1 _ _ _ h2 hL176 hL175).2.1 σ] at hN
    have hL491: isUnitIffEval ((C.S y).w d) (u ∘ σ) hex.choose.2 =
        isUnitIffEval ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold isUnitIffEval
      simp only [Function.comp_apply, hc.1, Equiv.prod_comp]
    rw [hL82, ← hL491]
    exact le_trans (w765170 _ _ E hex.choose.2) (max_le_max hN le_rfl)
  refine ⟨fun σ E hE => lt_of_le_of_lt (key σ E hE) (max_lt ?_ ?_), fun σ E hE =>
    le_trans (key σ E hE) (max_le le_rfl (hQ'.2 y d (σ 0)))⟩
  · have hR: Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u ≠ 0 := by rw [hBA.1]; exact hBA.2
    have hp: (C.S y).w d 2^49 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hR) hp
  · obtain ⟨Y, -, w722820, w594193⟩ := (hQ'.1.2 y).2 (σ 0) d |>.2 (by simp)
    rw [hBA.1]; exact lt_of_le_of_lt w722820 w594193
theorem w427819 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g*h) = subringIdentity D g+subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring
theorem w521431 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  have h1: subringIdentity D (g / h*h) = subringIdentity D (g / h)+subringIdentity D h :=
    w427819 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring
theorem w477799 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {a b c: F} (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) :
    subringIdentity D (a / c) = subringIdentity D (a / b)+subringIdentity D (b / c) := by
  rw [w521431 D ha hc, w521431 D ha hb,
    w521431 D hb hc]; ring
theorem w568921 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w910204 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · exact Finset.sup_le fun i _ => by
      have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
      simpa using this
theorem w428926 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) (i j: Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [w910204]; rfl
theorem w560660 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (i j: Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  have h: subringIdentity D (u j / u i) = -subringIdentity D (u i / u j) := by
    rw [w521431 D (hu j) (hu i), w521431 D (hu i) (hu j)]; ring
  rw [h, neg_pow, mul_comm (u j) (u i)]
  congr 1
  rw [show (-1: F)^7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg]
theorem w993674 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [w428926]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · exact Finset.sup_le fun c _ => by
      have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa using this
theorem w603939 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {w: Valuation F Γ} {δ q: F → F} {u: Fin 4 → F}
    (hR: ∀ σ: Perm (Fin 4), Arithmetic.LevelSeven.dEqAdd D w δ (u ∘ σ) = Arithmetic.LevelSeven.dEqAdd D w δ u) (hL: SubmoduleCondition D w δ q u)
    (τ: Perm (Fin 4)): SubmoduleCondition D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ*σ) E hE
theorem w960589 {F: Type} (u: Fin 4 → F) :
    existsFrameFlat u = u ∘ (swap 0 2*swap 1 3: Perm (Fin 4)) := by
  funext i; fin_cases i <;> rfl
theorem w372266 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w u = u ∘ ((if w (u 1) < w (u 0) then swap 0 1 else 1: Perm (Fin 4)) *
      (if w (u 3) < w (u 2) then swap 2 3 else 1: Perm (Fin 4))) := rfl
theorem w034172 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (existsFrameFlat u) = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
  rw [w960589]
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  rw [w428926, w428926]
  simp [swap_apply_of_ne_of_ne, max_comm]
theorem w626444 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (w859662 w u) = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
  rw [w372266]
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  rw [w428926, w428926]
  split_ifs <;> simp [swap_apply_of_ne_of_ne, w560660 D w hu 1 0,
    w560660 D w hu 3 2]
theorem w726496 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (i: Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem w243970 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (i: Fin 4) :
    pp D w u i i = 0 := by
  unfold pp subringIdentity
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp
theorem w259365 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (i: Fin 4)
    (hi: w (u i) ≤ w (u 3)) (h23: w (u 2) = w (u 3)) :
    pp D w u i 2 ≤ max (pp D w u i 3) (pp D w u 2 3) := by
  have hm: subringIdentity D (u 2 / u 3) = -subringIdentity D (u 3 / u 2) := by
    rw [w521431 D (hu 2) (hu 3), w521431 D (hu 3) (hu 2)]; ring
  unfold pp
  rw [w477799 D (hu i) (hu 3) (hu 2), hm]
  simp only [div_eq_mul_inv, Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, h23]
  rcases le_total (w (subringIdentity D (u 3 / u 2))) (w (subringIdentity D (u i*(u 3)⁻¹))) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have: w (subringIdentity D (u i*(u 3)⁻¹)+subringIdentity D (u 3*(u 2)⁻¹)) ≤ w (subringIdentity D (u i*(u 3)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl (by simpa [div_eq_mul_inv] using h))
    gcongr
  · refine le_trans ?_ (le_max_right _ _)
    have: w (subringIdentity D (u i*(u 3)⁻¹)+subringIdentity D (u 3*(u 2)⁻¹)) ≤ w (subringIdentity D (u 3*(u 2)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le (by simpa [div_eq_mul_inv] using h) le_rfl)
    gcongr
theorem w067131 {s Θ t: Γ} (ht: t < 1) (hL21: Θ ≤ t) (hL501: Θ ≤ s)
    (hs: s ≠ 0): max (t^7*Θ^4 / s^3) (Θ^7) ≤ 1 := by
  have hL18: Θ ≤ 1 := hL21.trans ht.le
  refine max_le ?_ (pow_le_one₀ zero_le hL18)
  have hL54: s^3 ≠ 0 := pow_ne_zero 3 hs
  rw [div_le_iff₀ (zero_lt_iff.2 hL54), one_mul]
  calc t^7*Θ^4 ≤ 1*Θ^3 := by
        rw [pow_succ Θ 3, mul_comm (Θ^3) Θ, ← mul_assoc]
        gcongr
        exact mul_le_one' (pow_le_one₀ zero_le ht.le) hL18
    _ ≤ s^3 := by rw [one_mul]; exact pow_le_pow_left₀ zero_le hL501 3
theorem w203058 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {b: Fin 4 → F} (hb: ∀ i, b i ≠ 0)
    (hL2: w (b 0) ≤ w (b 1)) (hL: w (lam D b) ≠ 0)
    (hL14: w (b 0 / b 1*w563421 D b^7) ≤ 1): pp D w b 0 3 ≤ pp D w b 1 3 := by
  have hl: lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hz: subringIdentity D (b 0 / b 3) = lam D b*(w563421 D b+1) := by
    rw [w477799 D (hb 0) (hb 1) (hb 3)]
    have hl' : subringIdentity D (b 1 / b 3) ≠ 0 := hl
    unfold w563421 lam; rw [mul_add, mul_div_cancel₀ _ hl', mul_one]
  have key: w (b 0)*w (w563421 D b+1)^7 ≤ w (b 1) := by
    rcases le_or_gt (w (w563421 D b)) 1 with h | h
    · have: w (w563421 D b+1) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le h (by rw [Valuation.map_one]))
      calc w (b 0)*w (w563421 D b+1)^7 ≤ w (b 0)*1 := by
            gcongr; exact pow_le_one₀ zero_le this
        _ ≤ w (b 1) := by rw [mul_one]; exact hL2
    · have e: w (w563421 D b+1) = w (w563421 D b) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact h)
      have e2: w (b 0)*w (w563421 D b)^7 = w (b 0 / b 1*w563421 D b^7)*w (b 1) := by
        rw [← Valuation.map_pow, ← Valuation.map_mul, ← Valuation.map_mul]
        congr 1; field_simp [hb 1]
      rw [e, e2]
      calc w (b 0 / b 1*w563421 D b^7)*w (b 1) ≤ 1*w (b 1) := by gcongr
        _ = w (b 1) := one_mul _
  unfold pp
  have hL87: lam D b = subringIdentity D (b 1 / b 3) := rfl
  rw [hz, ← hL87, mul_pow]
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  calc w (b 0)*w (b 3)*(w (lam D b)^7*w (w563421 D b+1)^7)
      = (w (b 0)*w (w563421 D b+1)^7)*(w (b 3)*w (lam D b)^7) := by ac_rfl
    _ ≤ w (b 1)*(w (b 3)*w (lam D b)^7) := by gcongr
    _ = w (b 1)*w (b 3)*w (lam D b)^7 := by ac_rfl
theorem w215665 {F: Type} [Field F] (w: Valuation F Γ) {b: Fin 4 → F}
    (hsum: ∑ i, b i = 0) (h23: w (b 2) ≤ w (b 3)) (h3: w (b 3) = maxCoordinateValuation w b)
    (hs: w (b 0+b 1) < maxCoordinateValuation w b): w (b 2) = w (b 3) := by
  refine le_antisymm h23 (not_lt.1 fun h => ?_)
  have e: b 2+b 3 = -(b 0+b 1) := by
    rw [Fin.sum_univ_four] at hsum; linear_combination hsum
  have := Valuation.map_add_eq_of_lt_right w h
  rw [e, Valuation.map_neg, h3] at this
  exact (ne_of_lt hs) this
theorem w364870 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {b: Fin 4 → F} (hb: ∀ i, b i ≠ 0)
    (hsum: ∑ i, b i = 0) (hL2: w (b 0) ≤ w (b 1)) (h23: w (b 2) ≤ w (b 3))
    (h3: w (b 3) = maxCoordinateValuation w b) (hs: w (b 0+b 1) < maxCoordinateValuation w b) (hL: w (lam D b) ≠ 0)
    (hL14: w (b 0 / b 1*w563421 D b^7) ≤ 1) (hnn: Arithmetic.LevelSeven.pairedWronskianRatio D w b < Arithmetic.LevelSeven.maxWronskianRatio D w b) :
    Arithmetic.LevelSeven.maxWronskianRatio D w b = pp D w b 1 3 := by
  have hL13 := w215665 w hsum h23 h3 hs
  have w061671 := w203058 D w hb hL2 hL hL14
  have hL204: w (b 0) ≤ w (b 3) := hL2.trans (h3 ▸ w726496 w b 1)
  have h13: w (b 1) ≤ w (b 3) := h3 ▸ w726496 w b 1
  have hL162 := w259365 D w hb 0 hL204 hL13
  have hL197 := w259365 D w hb 1 h13 hL13
  have hL112 := w560660 D w hb
  have hL406: pp D w b 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w b := le_max_left _ _
  have hL253: pp D w b 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w b := le_max_right _ _
  set X := pp D w b 1 3
  have all: ∀ i j, pp D w b i j ≤ max X (Arithmetic.LevelSeven.pairedWronskianRatio D w b) := by
    intro i j
    have A := le_trans hL406 (le_max_right X (Arithmetic.LevelSeven.pairedWronskianRatio D w b))
    have B := le_trans hL253 (le_max_right X (Arithmetic.LevelSeven.pairedWronskianRatio D w b))
    have C := le_trans w061671 (le_max_left X (Arithmetic.LevelSeven.pairedWronskianRatio D w b))
    have E := hL162.trans (max_le_max w061671 hL253)
    have G := hL197.trans (max_le_max (le_refl X) hL253)
    have H := le_max_left X (Arithmetic.LevelSeven.pairedWronskianRatio D w b)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w243970 D w hb]
    · exact zero_le
    · exact A
    · exact E
    · exact C
    · rw [hL112]; exact A
    · exact zero_le
    · exact G
    · exact H
    · rw [hL112]; exact E
    · rw [hL112]; exact G
    · exact zero_le
    · exact B
    · rw [hL112]; exact C
    · rw [hL112]; exact H
    · rw [hL112]; exact B
    · exact zero_le
  have hle: Arithmetic.LevelSeven.maxWronskianRatio D w b ≤ max X (Arithmetic.LevelSeven.pairedWronskianRatio D w b) := Finset.sup_le fun c _ => all c.1 c.2
  have hL72: X ≤ Arithmetic.LevelSeven.maxWronskianRatio D w b :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w b c.1 c.2) (Finset.mem_univ (1, 3))
  refine le_antisymm ?_ hL72
  rcases le_total X (Arithmetic.LevelSeven.pairedWronskianRatio D w b) with h | h
  · rw [max_eq_right h] at hle; exact absurd (lt_of_lt_of_le hnn hle) (lt_irrefl _)
  · rwa [max_eq_left h] at hle
theorem w225327 {F: Type} [Field F] (w: Valuation F Γ) {b: Fin 4 → F}
    (hL2: w (b 0) ≤ w (b 1)) (h23: w (b 2) ≤ w (b 3)) (h3: w (b 3) = maxCoordinateValuation w b) :
    smallerPairValuationRatio w b = w (b 1 / b 3) := by
  unfold smallerPairValuationRatio
  rw [max_eq_right hL2, max_eq_right h23,
    min_eq_left (h3 ▸ w726496 w b 1), ← h3, Valuation.map_div]
theorem w796189 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {b: Fin 4 → F} (hb: ∀ i, b i ≠ 0)
    (h3: w (b 3) = maxCoordinateValuation w b): pp D w b 1 3 = w (b 1 / b 3*lam D b^7) := by
  unfold pp lam
  rw [← h3, ← Valuation.map_pow, ← Valuation.map_div]
  congr 1
  field_simp [hb 3]
theorem w242727 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) {b: Fin 4 → F} (hb: ∀ i, b i ≠ 0)
    (hsum: ∑ i, b i = 0) (hL2: w (b 0) ≤ w (b 1)) (h23: w (b 2) ≤ w (b 3))
    (h3: w (b 3) = maxCoordinateValuation w b) (hs: w (b 0+b 1) < maxCoordinateValuation w b) (hL: w (lam D b) ≠ 0)
    (hL14: w (b 0 / b 1*w563421 D b^7) ≤ 1) (hnn: Arithmetic.LevelSeven.pairedWronskianRatio D w b < Arithmetic.LevelSeven.maxWronskianRatio D w b)
    (hL48: ¬ CondSuccCondition D w b → Arithmetic.LevelSeven.dEqAdd D w δ b = (smallerPairValuationRatio w b*Arithmetic.LevelSeven.maxWronskianRatio D w b)^14)
    (hL103: CondSuccCondition D w b → Arithmetic.LevelSeven.dEqAdd D w δ b = (smallerPairValuationRatio w b*Arithmetic.LevelSeven.maxWronskianRatio D w b)^6*Arithmetic.LevelSeven.maxNonnegative D w δ b^8) :
    if w (b 0+b 1) < w (b 1) then
      Arithmetic.LevelSeven.dEqAdd D w δ b*w (b 1 / b 3)^28 = w (b 1*nonnegativeMaxNonnegative D δ b / lam D b)^56*w (lam D b)^98
    else Arithmetic.LevelSeven.dEqAdd D w δ b = w (b 1 / b 3)^28*w (lam D b)^98 := by
  have hl: lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D w b = w (b 1 / b 3*lam D b^7) := by
    rw [w364870 D w hb hsum hL2 h23 h3 hs hL hL14 hnn,
      w796189 D w hb h3]
  have hL11 := w225327 w hL2 h23 h3
  have hL104: CondSuccCondition D w b ↔ w (b 0+b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [hL103 (hL104.2 hc), hL11, hep]
    have hL23: w (b 0) = w (b 1) := by
      refine le_antisymm hL2 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have hL13 := w215665 w hsum h23 h3 hs
    have hjs: Arithmetic.LevelSeven.maxNonnegative D w δ b = w (b 1*b 1*b 3*b 3*nonnegativeMaxNonnegative D δ b^7*b 3^3) := by
      unfold Arithmetic.LevelSeven.maxNonnegative
      rw [if_pos (hL104.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, hL23, hL13]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn: ¬ CondSuccCondition D w b := fun h => hc (hL104.1 h)
    rw [hL48 hn, hL11, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring
theorem w071580 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w (w859662 w u 0) ≤ w (w859662 w u 1) ∧ w (w859662 w u 2) ≤ w (w859662 w u 3) := by
  unfold w859662
  split_ifs with h1 h2 h2 <;> simp only [Function.comp, Perm.coe_one, id,
      swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt ‹_› | exact not_lt.1 ‹_›
theorem w549474 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w u 0+w859662 w u 1 = u 0+u 1 := by
  unfold w859662
  split_ifs <;> simp [swap_apply_of_ne_of_ne, add_comm]
theorem w573253 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {b: Fin 4 → F} (hb: ∀ i, b i ≠ 0) :
    lam D (existsFrameFlat b) = -lam D b := by
  show subringIdentity D (b 3 / b 1) = -subringIdentity D (b 1 / b 3)
  rw [w521431 D (hb 3) (hb 1), w521431 D (hb 1) (hb 3)]; ring
theorem w970867: placeMax → w775528 fun {_ F} _ _ _ D u => ∀ (w: Valuation F Γ) (δ q: F → F) (Θ: Γ),
    w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → BoundMaxOfFnData w δ q → SubmoduleCondition D w δ q u → Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u →
    w (u 0+u 1) < maxCoordinateValuation w u → w (lam D (w859662 w u)) ≠ 0 → Θ ≠ 0 → Θ ≤ w 2 →
    (∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (b 3) = maxCoordinateValuation w b → Θ ≤ w (b 1 / b 3) ∧
      w ((b 0+b 1) / b 3)^7 ≤ max (w 2^7*Θ^4) (Θ^7) ∧
      w (b 0 / b 1*w563421 D b^7) ≤ max (w 2^7*Θ^4 / w (b 1 / b 3)^3) (Θ^7)) →
    ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (b 3) = maxCoordinateValuation w b →
      if w (b 0+b 1) < w (b 1) then
        Arithmetic.LevelSeven.dEqAdd D w δ u*w (b 1 / b 3)^28 = w (b 1*nonnegativeMaxNonnegative D δ b / lam D b)^56*w (lam D b)^98
      else Arithmetic.LevelSeven.dEqAdd D w δ u = w (b 1 / b 3)^28*w (lam D b)^98 := by
  intro G K F _ _ _ _ _ D u hu w δ q Θ h2 hap w613992 hL30 hnn hs hL12 _ hL21 w005232 b w367314 h3
  have hsy := (G.1.2.1 K F D u hu w δ q h2 hap w613992).2.1
  have hL0 := hu.ne
  obtain ⟨c1, -, hL14⟩ := w005232 b w367314 h3
  have hL237: b = w859662 w u ∨ b = existsFrameFlat (w859662 w u) := by simpa using w367314
  obtain ⟨σ, w985405, hL2, h23, hL37, w836084, w995022⟩ : ∃ σ: Perm (Fin 4), b = u ∘ σ ∧
      w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (b 0+b 1) < maxCoordinateValuation w u ∧ w (lam D b) ≠ 0 ∧
      Arithmetic.LevelSeven.pairedWronskianRatio D w b = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    have hL38 := w071580 w u
    rcases hL237 with h | h <;> rw [h]
    · exact ⟨_, w372266 w u, hL38.1, hL38.2, by rw [w549474]; exact hs,
        hL12, w626444 D w hL0⟩
    · have hsn: ∀ i, w859662 w u i ≠ 0 := by
        rw [w372266]; exact fun i => hL0 _
      have hss: Arithmetic.LevelSeven.SubMatrixRelEqCases D (w859662 w u) := by
        rw [w372266]; exact w568921 hu _
      have e: existsFrameFlat (w859662 w u) 0+existsFrameFlat (w859662 w u) 1 = -(w859662 w u 0+w859662 w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show w859662 w u 2+w859662 w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π: Perm (Fin 4), w859662 w u = u ∘ π := ⟨_, w372266 w u⟩
      refine ⟨π*(swap 0 2*swap 1 3), by rw [w960589, hπ]; rfl, hL38.2, hL38.1,
        ?_, ?_, ?_⟩
      · rw [e, Valuation.map_neg, w549474]; exact hs
      · rw [w573253 D hsn, Valuation.map_neg]; exact hL12
      · rw [w034172, w626444 D w hL0]
  subst w985405
  have hbs: Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) := w568921 hu σ
  have hb := hbs.ne
  have hL252: SubmoduleCondition D w δ q (u ∘ σ) := w603939 hsy hL30 σ
  have hnn' : Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) := by
    rw [w995022, w993674]; exact hnn
  have T := G.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap w613992 hL252 hnn'
  have hs0: w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hb 1) (hb 3))
  have hL98 := hL14.trans (w067131 h2 hL21 c1 hs0)
  have := w242727 D w δ hb hbs.eq hL2 h23 h3
    (by rw [w910204]; exact hL37) w836084 hL98 hnn' (fun h => (T.2.1 h).2)
    (fun h => (T.2.2 h).1)
  rwa [hsy σ] at this
def w538437: Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0: ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })
theorem w689322 (a: Multiplicative (ℝ ×ₗ ℤ)) :
    w538437 (a: Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd a)).1, (0: ℤ))): Multiplicative (ℝ ×ₗ ℤ)): Γ) :=
  rfl
theorem w310034 (x: Γ) (hx: x ≠ 0) :
    w538437 x ≠ 0 ∧ logLeNatAbs (w538437 x) = logLeNatAbs x ∧
      primrecSucc (w538437 x) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
    rw [w689322]
    refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩
    · unfold logLeNatAbs
      rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
        WithZero.unzero_coe]
      rfl
    · unfold primrecSucc
      rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
      simp
theorem w819432 (x: Γ) (hx: primrecSucc x = 0): w538437 x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact map_zero _
  | coe a =>
    unfold primrecSucc at hx
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe, neg_eq_zero] at hx
    rw [w689322]
    congr 1
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    simp only [toAdd_ofAdd, ofLex_toLex]
    exact Prod.ext rfl hx.symm
theorem w602567: Monotone w538437 := by
  intro x y h
  by_cases hx: x = 0
  · rw [hx, map_zero]; exact zero_le
  have hy: y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨hx1, hx2, hx3⟩ := w310034 x hx
  obtain ⟨hy1, hy2, w722886⟩ := w310034 y hy
  exact w901823 hx1 hy1 hx3 w722886 (by rw [hx2, hy2]; exact w591046 hx h)
theorem w802619 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (g: F) :
    w538437 (S.w d g) = S.finsuppStrictBound g := by
  by_cases hg: g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1: S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h0: S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨hr, hlg, hL86⟩ := w310034 _ h1
  apply le_antisymm
  · exact w901823 hr h0 hL86 (S.hPrimrecSuccEqZero g) (by rw [hlg, S.size])
  · exact w901823 h0 hr (S.hPrimrecSuccEqZero g) hL86 (by rw [hlg, S.size])
theorem w362213 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D g⁻¹ = -subringIdentity D g := by
  by_cases hg: g = 0
  · simp [subringIdentity, hg]
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp
theorem w679733 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Valuation F Γ) (g h: F) :
    v (g*h*subringIdentity D (g / h)^7) = v (h*g*subringIdentity D (h / g)^7) := by
  rw [← inv_div g h, w362213, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm g h]
theorem w283733 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F)
    (hL2: w (b 0) ≤ w (b 1)) (h23: w (b 2) ≤ w (b 3)) :
    maxCoordinateValuation w b = max (w (b 1)) (w (b 3)) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_of_le_left hL2
    · exact le_max_left _ _
    · exact le_max_of_le_right h23
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))
theorem w869338 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) :
    (∀ i, ∃ j, w859662 w u i = u j) ∧
    (w859662 w u 0+w859662 w u 1 = u 0+u 1 ∧ w859662 w u 2+w859662 w u 3 = u 2+u 3) ∧
    (∀ v: Valuation F Γ,
      v (w859662 w u 0*w859662 w u 1*subringIdentity D (w859662 w u 0 / w859662 w u 1)^7) =
        v (u 0*u 1*subringIdentity D (u 0 / u 1)^7) ∧
      v (w859662 w u 2*w859662 w u 3*subringIdentity D (w859662 w u 2 / w859662 w u 3)^7) =
        v (u 2*u 3*subringIdentity D (u 2 / u 3)^7)) ∧
    w (w859662 w u 0) ≤ w (w859662 w u 1) ∧ w (w859662 w u 2) ≤ w (w859662 w u 3) := by
  unfold w859662
  split_ifs with h1 h2 h2
  all_goals simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def]
  all_goals norm_num
  · exact ⟨⟨add_comm _ _, add_comm _ _⟩,
      fun v => ⟨by simpa using w679733 D v (u 1) (u 0),
      by simpa using w679733 D v (u 3) (u 2)⟩, h1.le, h2.le⟩
  · exact ⟨add_comm _ _, fun v => by simpa using w679733 D v (u 1) (u 0), h1.le,
      not_lt.mp h2⟩
  · exact ⟨add_comm _ _, fun v => by simpa using w679733 D v (u 3) (u 2),
      not_lt.mp h1, h2.le⟩
  · exact ⟨not_lt.mp h1, not_lt.mp h2⟩
theorem w964878 {a: Γ} (h: a < 1) (n: ℕ): a^(n+1) < 1 := by
  rw [pow_succ']
  exact mul_lt_of_lt_of_le_one h (Right.pow_le_one_of_le h.le)
theorem w627115 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Valuation F Γ) (b: Fin 4 → F) (Θ: Γ)
    (hsum: b 0+b 1+b 2+b 3 = 0) (h0: b 0 ≠ 0) (h1: b 1 ≠ 0) (h3: b 3 ≠ 0)
    (hl: lam D b ≠ 0) (hL2: v (b 0) ≤ v (b 1)) (h13: v (b 1) ≤ v (b 3))
    (h2: v 2 < 1) (hΘ: Θ ≠ 0) (hL21: Θ ≤ v 2) (c1: Θ ≤ v (b 1 / b 3))
    (c2: v ((b 0+b 1) / b 3)^7 ≤ max (v 2^7*Θ^4) (Θ^7))
    (hL14: v (b 0 / b 1*w563421 D b^7) ≤ max (v 2^7*Θ^4 / v (b 1 / b 3)^3) (Θ^7)) :
    v (b 0+b 1) < v (b 3) ∧
    v (b 0*b 1*subringIdentity D (b 0 / b 1)^7) < v (b 1*b 3*subringIdentity D (b 1 / b 3)^7) ∧
    v (b 2*b 3*subringIdentity D (b 2 / b 3)^7) < v (b 1*b 3*subringIdentity D (b 1 / b 3)^7) := by
  have hL66: subringIdentity D (b 1 / b 3) ≠ 0 := hl
  have hL141: 0 < v (b 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h3)
  have hL222: 0 < Θ := zero_lt_iff.mpr hΘ
  have hL18: Θ < 1 := lt_of_le_of_lt hL21 h2
  have hM: max (v 2^7*Θ^4) (Θ^7) < Θ := by
    apply max_lt
    · have: v 2^7*Θ^3 < 1 := mul_lt_of_lt_of_le_one (w964878 h2 6)
        (Right.pow_le_one_of_le hL18.le)
      calc v 2^7*Θ^4 = v 2^7*Θ^3*Θ := by rw [pow_succ Θ 3, mul_assoc]
        _ < Θ := mul_lt_of_lt_one_left hL222 this
    · calc Θ^7 = Θ^6*Θ := pow_succ Θ 6
        _ < Θ := mul_lt_of_lt_one_left hL222 (w964878 hL18 5)
  have he: v ((b 0+b 1) / b 3) < 1 := by
    by_contra hcon
    have := one_le_pow₀ (n := 7) (not_lt.mp hcon)
    exact lt_irrefl (1: Γ) (lt_of_le_of_lt (this.trans c2) (hM.trans hL18))
  have hA: v (b 0+b 1) < v (b 3) := by
    have: v (b 0+b 1) = v ((b 0+b 1) / b 3)*v (b 3) := by
      rw [← Valuation.map_mul, div_mul_cancel₀ _ h3]
    rw [this]
    exact mul_lt_of_lt_one_left hL141 he
  have hX1: v (b 1 / b 3) ≤ 1 := by rw [map_div₀]; exact (div_le_one₀ hL141).mpr h13
  have hL215: 0 < v (b 1 / b 3) := lt_of_lt_of_le hL222 c1
  have hrX: v (b 0 / b 1*w563421 D b^7)*v (b 1 / b 3) < 1 := by
    rcases le_max_iff.mp hL14 with hr | hr
    · have hL446: 0 < v (b 1 / b 3)^3 := zero_lt_iff.mpr (pow_ne_zero _ hL215.ne')
      have hX2: 0 < v (b 1 / b 3)^2 := zero_lt_iff.mpr (pow_ne_zero _ hL215.ne')
      have w456038: v (b 0 / b 1*w563421 D b^7)*v (b 1 / b 3)^3 ≤ v 2^7*Θ^4 :=
        (le_div_iff₀ hL446).mp hr
      have w475049: v 2^7*Θ^4 < v (b 1 / b 3)^2 := by
        have: v 2^7*Θ^2 < 1 := mul_lt_of_lt_of_le_one (w964878 h2 6)
          (Right.pow_le_one_of_le hL18.le)
        calc v 2^7*Θ^4 = v 2^7*Θ^2*Θ^2 := by rw [mul_assoc, ← pow_add]
          _ < Θ^2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hΘ)) this
          _ ≤ v (b 1 / b 3)^2 := pow_le_pow_left' c1 2
      have w303567: v (b 0 / b 1*w563421 D b^7)*v (b 1 / b 3)*v (b 1 / b 3)^2 <
          1*v (b 1 / b 3)^2 := by
        rw [one_mul, mul_assoc, ← pow_succ']
        exact lt_of_le_of_lt w456038 w475049
      exact lt_of_mul_lt_mul_right' w303567
    · calc v (b 0 / b 1*w563421 D b^7)*v (b 1 / b 3) ≤ Θ^7*1 := mul_le_mul' hr hX1
        _ < 1 := by rw [mul_one]; exact w964878 hL18 6
  have hL461: 0 < v (b 1*b 3*subringIdentity D (b 1 / b 3)^7) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ hL66)
  refine ⟨hA, ?_, ?_⟩
  · have e: b 0*b 1*subringIdentity D (b 0 / b 1)^7 =
        (b 0 / b 1*w563421 D b^7*(b 1 / b 3))*(b 1*b 3*subringIdentity D (b 1 / b 3)^7) := by
      unfold w563421 lam
      field_simp
    rw [e, Valuation.map_mul v _ (b 1*b 3*subringIdentity D (b 1 / b 3)^7),
      Valuation.map_mul v (b 0 / b 1*w563421 D b^7) (b 1 / b 3)]
    exact mul_lt_of_lt_one_left hL461 hrX
  have hb2: b 2 = -(b 0+b 1) + -b 3 := by linear_combination hsum
  have hL90: v (b 2) = v (b 3) := by
    rw [hb2, Valuation.map_add_eq_of_lt_right v
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hA), Valuation.map_neg]
  have hL291: b 2 ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hL90
    exact h3 ((Valuation.zero_iff v).1 hL90.symm)
  have hD: D (b 2 / b 3) =
      -(b 0 / b 3*subringIdentity D (b 0 / b 1)+(b 0+b 1) / b 3*subringIdentity D (b 1 / b 3)) := by
    have e1: b 2 / b 3 = -(b 0 / b 1*(b 1 / b 3)) - b 1 / b 3 - 1 := by
      rw [hb2]; field_simp; ring
    rw [e1, map_sub, map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero]
    unfold subringIdentity
    simp only [smul_eq_mul]
    field_simp
    ring
  have hΛ: 0 < v (lam D b)^7 := zero_lt_iff.mpr (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl))
  have hL456: 0 < v (b 1 / b 3)*v (lam D b)^7 :=
    zero_lt_iff.mpr (mul_ne_zero hL215.ne' (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl)))
  have hL499: v (D (b 2 / b 3))^7 < v (b 1 / b 3)*v (lam D b)^7 := by
    rw [hD, Valuation.map_neg]
    rcases le_max_iff.mp (Valuation.map_add v (b 0 / b 3*subringIdentity D (b 0 / b 1))
      ((b 0+b 1) / b 3*subringIdentity D (b 1 / b 3))) with h | h
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      have key: (b 0 / b 3*subringIdentity D (b 0 / b 1))^7 = ((b 0 / b 1)^6*(b 1 / b 3)^5) *
          ((b 0 / b 1*w563421 D b^7)*(b 1 / b 3))*(b 1 / b 3*lam D b^7) := by
        unfold w563421
        field_simp
      have hq: v (b 0 / b 1) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h1))).mpr hL2
      rw [← Valuation.map_pow, key, Valuation.map_mul v (_*_) (b 1 / b 3*lam D b^7),
        Valuation.map_mul v ((b 0 / b 1)^6*(b 1 / b 3)^5) _,
        Valuation.map_mul v (b 1 / b 3) (lam D b^7), Valuation.map_pow v (lam D b),
        Valuation.map_mul v (b 0 / b 1*w563421 D b^7) (b 1 / b 3)]
      apply mul_lt_of_lt_one_left hL456
      rw [mul_comm]
      refine mul_lt_of_lt_of_le_one hrX ?_
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      exact mul_le_one' (Right.pow_le_one_of_le hq) (Right.pow_le_one_of_le hX1)
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      rw [Valuation.map_mul, mul_pow]
      exact MulPosStrictMono.mul_lt_mul_of_pos_right hΛ
        (lt_of_le_of_lt c2 (lt_of_lt_of_le hM c1))
  have e2: b 2*b 3*subringIdentity D (b 2 / b 3)^7 = (b 3 / b 2)^6*(D (b 2 / b 3)^7*b 3^2) := by
    unfold subringIdentity
    field_simp
  have w694113: b 1*b 3*subringIdentity D (b 1 / b 3)^7 = (b 1 / b 3*lam D b^7)*b 3^2 := by
    unfold lam
    field_simp
  have h32: v (b 3 / b 2) = 1 := by rw [map_div₀, hL90, div_self hL141.ne']
  rw [e2, w694113, Valuation.map_mul v ((b 3 / b 2)^6), Valuation.map_pow v (b 3 / b 2), h32, one_pow,
    one_mul, Valuation.map_mul, Valuation.map_mul v (b 1 / b 3*lam D b^7),
    Valuation.map_pow v (D (b 2 / b 3)), Valuation.map_mul v (b 1 / b 3),
    Valuation.map_pow v (lam D b)]
  exact MulPosStrictMono.mul_lt_mul_of_pos_right
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 (pow_ne_zero 2 h3))) hL499
theorem w280179 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (j: Fin 4): w (u j) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)
theorem w217185 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (i j: Fin 4)
    (hL2: w (u 0*u 1*subringIdentity D (u 0 / u 1)^7) < w (u i*u j*subringIdentity D (u i / u j)^7))
    (h23: w (u 2*u 3*subringIdentity D (u 2 / u 3)^7) < w (u i*u j*subringIdentity D (u i / u j)^7)) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  have hA: 0 < maxCoordinateValuation w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).2 (hL0 0)))
    (w280179 w u 0)
  have hinv: 0 < (maxCoordinateValuation w u^2)⁻¹ := zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 2 hA.ne'))
  unfold Arithmetic.LevelSeven.pairedWronskianRatio Arithmetic.LevelSeven.maxWronskianRatio
  refine lt_of_lt_of_le ?_
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  apply max_lt
  · simp only [pp]
    rw [div_eq_mul_inv _ (maxCoordinateValuation w u^2), div_eq_mul_inv _ (maxCoordinateValuation w u^2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv hL2
  · simp only [pp]
    rw [div_eq_mul_inv _ (maxCoordinateValuation w u^2), div_eq_mul_inv _ (maxCoordinateValuation w u^2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv h23
theorem w580553 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (u: Fin 4 → F) (hsum: u 0+u 1+u 2+u 3 = 0)
    (hL0: ∀ i, u i ≠ 0) (S: DualNumberInProof 2 K F D) (d: S.Dir) (L Θ: Γ) (hL: L ≠ 0) (hΘ: Θ ≠ 0)
    (hL4: primrecSucc Θ = 0) (h2: Θ ≤ S.finsuppStrictBound 2) (h1: One D (S.w d) (S.δ d) u L Θ) :
    S.finsuppStrictBound (u 0+u 1) < maxCoordinateValuation S.finsuppStrictBound u ∧ Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u := by
  obtain ⟨hL8, -, hL25, hL29⟩ := h1
  obtain ⟨hL65, ⟨hL167, hL55⟩, hP, hL61, w663212⟩ := w869338 D (S.w d) u
  have w503105: S.finsuppStrictBound 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  have hL87: lam D (w859662 (S.w d) u) ≠ 0 := fun h => hL (by rw [← hL8, h, Valuation.map_zero])
  have hL66: lam D (existsFrameFlat (w859662 (S.w d) u)) ≠ 0 := by
    have e: lam D (existsFrameFlat (w859662 (S.w d) u)) = -lam D (w859662 (S.w d) u) := by
      unfold lam
      rw [← w362213, inv_div]
      rfl
    rw [e]
    exact neg_ne_zero.mpr hL87
  have hsum' : w859662 (S.w d) u 0+w859662 (S.w d) u 1+w859662 (S.w d) u 2+w859662 (S.w d) u 3 = 0 := by
    rw [add_assoc (w859662 (S.w d) u 0+w859662 (S.w d) u 1), hL167, hL55, ← add_assoc]
    exact hsum
  have key: ∀ b: Fin 4 → F, (∀ i, ∃ j, b i = u j) → lam D b ≠ 0 →
      b 0+b 1+b 2+b 3 = 0 → S.w d (b 0) ≤ S.w d (b 1) → S.w d (b 3) = maxCoordinateValuation (S.w d) b →
      SubDegLowFlagData D (S.w d) (S.δ d) b Θ →
      S.finsuppStrictBound (b 0+b 1) < S.finsuppStrictBound (b 3) ∧
      S.finsuppStrictBound (b 0*b 1*subringIdentity D (b 0 / b 1)^7) < S.finsuppStrictBound (b 1*b 3*subringIdentity D (b 1 / b 3)^7) ∧
      S.finsuppStrictBound (b 2*b 3*subringIdentity D (b 2 / b 3)^7) < S.finsuppStrictBound (b 1*b 3*subringIdentity D (b 1 / b 3)^7) := by
    intro b hbu hl hbs hL2 h3 hH
    obtain ⟨c1, c2, hL14, -, -⟩ := hH h3
    have hL7: ∀ i, b i ≠ 0 := fun i => by
      obtain ⟨j, hj⟩ := hbu i
      rw [hj]
      exact hL0 j
    have h13: S.w d (b 1) ≤ S.w d (b 3) := h3 ▸ w280179 (S.w d) b 1
    have hL161 := w602567 c1
    have hL336 := w602567 c2
    have hL98 := w602567 hL14
    simp only [map_pow, map_mul, map_div₀, w602567.map_max,
      w819432 Θ hL4, w802619] at hL161 hL336 hL98
    exact w627115 D S.finsuppStrictBound b Θ hbs (hL7 0) (hL7 1) (hL7 3) hl
      (w008768 S d hL2) (w008768 S d h13) w503105 hΘ h2
      (by simpa only [map_div₀] using hL161) (by simpa only [map_pow, map_mul, map_div₀] using hL336)
      (by simpa only [map_pow, map_mul, map_div₀] using hL98)
  rcases le_total (S.w d (w859662 (S.w d) u 1)) (S.w d (w859662 (S.w d) u 3)) with hc | hc
  · obtain ⟨w456038, w475049, w303567⟩ := key (w859662 (S.w d) u) hL65 hL87 hsum' hL61
      (by rw [w283733 (S.w d) _ hL61 w663212, max_eq_right hc]) (hL25)
    obtain ⟨i, hi⟩ := hL65 1
    obtain ⟨j, hj⟩ := hL65 3
    refine ⟨?_, ?_⟩
    · rw [← hL167]
      exact lt_of_lt_of_le w456038 (hj ▸ w280179 S.finsuppStrictBound u j)
    · apply w217185 D S.finsuppStrictBound u hL0 i j
      · rw [← (hP S.finsuppStrictBound).1, ← hi, ← hj]
        exact w475049
      · rw [← (hP S.finsuppStrictBound).2, ← hi, ← hj]
        exact w303567
  · have hnA: maxCoordinateValuation (S.w d) (existsFrameFlat (w859662 (S.w d) u)) =
        max (S.w d (w859662 (S.w d) u 3)) (S.w d (w859662 (S.w d) u 1)) :=
      w283733 (S.w d) (existsFrameFlat (w859662 (S.w d) u)) w663212 hL61
    have hbu: ∀ i, ∃ j, existsFrameFlat (w859662 (S.w d) u) i = u j := by
      intro i
      fin_cases i
      · exact hL65 2
      · exact hL65 3
      · exact hL65 0
      · exact hL65 1
    obtain ⟨w456038, w475049, w303567⟩ := key (existsFrameFlat (w859662 (S.w d) u)) hbu hL66
      (by
        change w859662 (S.w d) u 2+w859662 (S.w d) u 3+w859662 (S.w d) u 0+w859662 (S.w d) u 1 = 0
        rw [← hsum']
        ring)
      w663212 (by rw [hnA, max_eq_right hc]; rfl) hL29
    change S.finsuppStrictBound (w859662 (S.w d) u 2+w859662 (S.w d) u 3) < S.finsuppStrictBound (w859662 (S.w d) u 1) at w456038
    change S.finsuppStrictBound (w859662 (S.w d) u 2*w859662 (S.w d) u 3*subringIdentity D (w859662 (S.w d) u 2 / w859662 (S.w d) u 3)^7) <
      S.finsuppStrictBound (w859662 (S.w d) u 3*w859662 (S.w d) u 1*subringIdentity D (w859662 (S.w d) u 3 / w859662 (S.w d) u 1)^7) at w475049
    change S.finsuppStrictBound (w859662 (S.w d) u 0*w859662 (S.w d) u 1*subringIdentity D (w859662 (S.w d) u 0 / w859662 (S.w d) u 1)^7) <
      S.finsuppStrictBound (w859662 (S.w d) u 3*w859662 (S.w d) u 1*subringIdentity D (w859662 (S.w d) u 3 / w859662 (S.w d) u 1)^7) at w303567
    obtain ⟨i, hi⟩ := hL65 3
    obtain ⟨j, hj⟩ := hL65 1
    refine ⟨?_, ?_⟩
    · have e: u 0+u 1 = -(w859662 (S.w d) u 2+w859662 (S.w d) u 3) := by
        rw [hL55]
        linear_combination hsum
      rw [e, Valuation.map_neg]
      exact lt_of_lt_of_le w456038 (hj ▸ w280179 S.finsuppStrictBound u j)
    · apply w217185 D S.finsuppStrictBound u hL0 i j
      · rw [← (hP S.finsuppStrictBound).1, ← hi, ← hj]
        exact w303567
      · rw [← (hP S.finsuppStrictBound).2, ← hi, ← hj]
        exact w475049
theorem w819268: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).finsuppStrictBound 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).finsuppStrictBound (u 0+u 1) < maxCoordinateValuation (C.S y).finsuppStrictBound u ∧ Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hL1.eq
    rwa [Fin.sum_univ_four] at this
  exact w580553 u hsum hL1.ne (C.S y) d L Θ hL hΘ hL4 h2 h1
theorem w165922 (c: Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (c: Γ) = -(ofLex (Multiplicative.toAdd c)).2 := by
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
theorem w011316 {x y: Γ} (hx: primrecSucc x = 0) (hy: primrecSucc y = 0): primrecSucc (x*y) = 0 := by
  by_cases hx0: x = 0
  · rw [hx0, zero_mul]; exact hx0 ▸ hx
  by_cases hy0: y = 0
  · rw [hy0, mul_zero]; exact hy0 ▸ hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy0
  rw [← WithZero.coe_mul, w165922]
  rw [w165922] at hx hy
  rw [toAdd_mul, ofLex_add, Prod.snd_add]
  omega
theorem w537015 {x: Γ} (hx: primrecSucc x = 0) (n: ℕ): primrecSucc (x^n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, w165922]; simp
  | succ n ih => rw [pow_succ]; exact w011316 ih hx
theorem w842979 {x y: Γ} (hx: primrecSucc x = 0) (hy: primrecSucc y = 0): primrecSucc (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx
theorem w139478 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D): S.finsuppStrictBound 2 < 1 := by
  have := S.small
  simpa using this
theorem w565453 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {g: F} {M: Γ} (hM: primrecSucc M = 0)
    (h: S.w d g ≤ M): S.finsuppStrictBound g ≤ M := by
  by_cases hg: g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd: S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hL76: M ≠ 0 := fun h0 => hgd (le_antisymm (h0 ▸ h) zero_le)
  apply w901823 ((Valuation.ne_zero_iff _).2 hg) hL76 (S.hPrimrecSuccEqZero g) hM
  rw [← S.size d g]
  exact w591046 hgd h
theorem w497405 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {g: F} {M: Γ} (hM: primrecSucc M = 0)
    (h: M ≤ S.w d g): M ≤ S.finsuppStrictBound g := by
  by_cases hL76: M = 0
  · rw [hL76]; exact zero_le
  have hg: g ≠ 0 := fun hg =>
    hL76 (le_antisymm (by rw [hg, Valuation.map_zero] at h; exact h) zero_le)
  apply w901823 hL76 ((Valuation.ne_zero_iff _).2 hg) hM (S.hPrimrecSuccEqZero g)
  rw [← S.size d g]
  exact w591046 hL76 h
theorem w762359 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {g: F} {M: Γ} (hM: primrecSucc M = 0)
    (h: S.w d g = M): S.finsuppStrictBound g = M :=
  le_antisymm (w565453 S d hM h.le) (w497405 S d hM h.ge)
theorem w793764 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir): S.w d 2 = S.finsuppStrictBound 2 := by
  have h := S.const d 2
  rw [map_ofNat] at h
  exact (w762359 S d h rfl).symm
theorem w842862 {F: Type} [Field F] (w: Valuation F Γ) (a: Fin 4 → F) :
    maxCoordinateValuation w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  simp [maxCoordinateValuation, Fin.univ_succ, Finset.sup_insert, max_assoc]
theorem w196783 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w u 0 = (if w (u 1) < w (u 0) then u 1 else u 0) ∧
    w859662 w u 1 = (if w (u 1) < w (u 0) then u 0 else u 1) ∧
    w859662 w u 2 = (if w (u 3) < w (u 2) then u 3 else u 2) ∧
    w859662 w u 3 = (if w (u 3) < w (u 2) then u 2 else u 3) := by
  unfold w859662
  split_ifs <;> simp [swap_apply_of_ne_of_ne]
theorem w385781 {F: Type} (a: Fin 4 → F) :
    existsFrameFlat a 0 = a 2 ∧ existsFrameFlat a 1 = a 3 ∧ existsFrameFlat a 2 = a 0 ∧ existsFrameFlat a 3 = a 1 := by
  simp [existsFrameFlat]
theorem w027096 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w (w859662 w u 1) = max (w (u 0)) (w (u 1)) := by
  rw [(w196783 w u).2.1]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm
theorem w221712 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w (w859662 w u 3) = max (w (u 2)) (w (u 3)) := by
  rw [(w196783 w u).2.2.2]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm
theorem w928153 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w (w859662 w u 0) ≤ w (w859662 w u 1) := by
  obtain ⟨e0, e1, -, -⟩ := w196783 w u
  rw [e0, e1]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h
theorem w989164 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w (w859662 w u 2) ≤ w (w859662 w u 3) := by
  obtain ⟨-, -, e2, w694113⟩ := w196783 w u
  rw [e2, w694113]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h
theorem w373498 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w u 0+w859662 w u 1 = u 0+u 1 ∧ w859662 w u 2+w859662 w u 3 = u 2+u 3 := by
  obtain ⟨e0, e1, e2, w694113⟩ := w196783 w u
  rw [e0, e1, e2, w694113]
  constructor <;> split_ifs <;> ring
theorem w071637 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hL0: ∀ i, u i ≠ 0) (i: Fin 4): w859662 w u i ≠ 0 := by
  simp only [w859662, Function.comp]
  exact hL0 _
theorem w124796 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    maxCoordinateValuation w (w859662 w u) = max (w (w859662 w u 1)) (w (w859662 w u 3)) ∧
    maxCoordinateValuation w (existsFrameFlat (w859662 w u)) = max (w (w859662 w u 3)) (w (w859662 w u 1)) := by
  obtain ⟨a0, a1, a2, a3⟩ := w385781 (w859662 w u)
  rw [w842862, w842862, a0, a1, a2, a3,
    max_eq_right (w928153 w u), max_eq_right (w989164 w u)]
  exact ⟨rfl, rfl⟩
theorem w747815 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (u: Fin 4 → F) :
    S.finsuppStrictBound (w859662 (S.w d) u 1) = max (S.finsuppStrictBound (u 0)) (S.finsuppStrictBound (u 1)) ∧
    S.finsuppStrictBound (w859662 (S.w d) u 3) = max (S.finsuppStrictBound (u 2)) (S.finsuppStrictBound (u 3)) := by
  obtain ⟨-, e1, -, w694113⟩ := w196783 (S.w d) u
  rw [e1, w694113]
  constructor
  · split_ifs with h
    · exact (max_eq_left (w008768 S d h.le)).symm
    · exact (max_eq_right (w008768 S d (not_lt.1 h))).symm
  · split_ifs with h
    · exact (max_eq_left (w008768 S d h.le)).symm
    · exact (max_eq_right (w008768 S d (not_lt.1 h))).symm
theorem w860598 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w464675 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (a: Fin 4 → F) (L Θ: Γ)
    (hL0: ∀ i, a i ≠ 0) (hL: L ≠ 0) (hL9: primrecSucc L = 0) (h2: Θ ≤ S.finsuppStrictBound 2)
    (h23: S.w d (a 2) ≤ S.w d (a 3)) (hs: S.w d (a 0+a 1) < maxCoordinateValuation (S.w d) a)
    (hH: SubDegLowFlagData D (S.w d) (S.δ d) a Θ) (hL8: S.w d (lam D a) = L)
    (hdist: S.w d (a 0) ≠ S.w d (a 1)) (hL152: S.finsuppStrictBound (a 0) = S.finsuppStrictBound (a 1)) :
    S.finsuppStrictBound (subringIdentity D (a 0 / a 1)) < L := by
  have hsum: S.w d (a 0+a 1) = max (S.w d (a 0)) (S.w d (a 1)) :=
    Valuation.map_add_of_distinct_val _ hdist
  have hL62: S.w d (a 3) = maxCoordinateValuation (S.w d) a := by
    rw [w842862] at hs ⊢
    rw [hsum, max_eq_right h23] at hs
    rw [max_eq_right h23]
    rcases lt_max_iff.1 hs with h | h
    · exact absurd h (lt_irrefl _)
    · exact (max_eq_right h.le).symm
  obtain ⟨c1, -, hL14, -⟩ := hH hL62
  have hL15 := w139478 S
  have hL18: Θ ≤ 1 := h2.trans hL15.le
  have hs0: S.w d (a 1 / a 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hL0 1) (hL0 3))
  have hb: S.w d (a 0 / a 1*w563421 D a^7) ≤ S.w d (2^7) := by
    refine hL14.trans (max_le ?_ ?_)
    · rw [map_pow, mul_div_assoc]
      refine (mul_le_mul_right ?_ _).trans (mul_one _).le
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hs0)), one_mul]
      calc Θ^4 = Θ^3*Θ := pow_succ _ _
        _ ≤ Θ^3*1 := mul_le_mul_right hL18 _
        _ = Θ^3 := mul_one _
        _ ≤ _ := pow_le_pow_left' c1 3
    · rw [map_pow, w793764]
      exact pow_le_pow_left' h2 7
  have h0 := w008768 S d hb
  have hL243: S.finsuppStrictBound (lam D a) = L := w762359 S d hL9 hL8
  have hq: S.finsuppStrictBound (a 0 / a 1) = 1 := by
    rw [map_div₀, hL152, div_self ((Valuation.ne_zero_iff _).2 (hL0 1))]
  rw [map_mul, hq, one_mul, map_pow, map_pow, w563421, map_div₀, hL243] at h0
  have h7 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h0
  by_contra hc
  have h1: 1 ≤ S.finsuppStrictBound (subringIdentity D (a 0 / a 1)) / L := by
    rw [le_div_iff₀ (zero_lt_iff.2 hL), one_mul]
    exact not_lt.1 hc
  exact absurd (h1.trans h7) (not_le.2 hL15)
theorem w132814 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g / h) = -subringIdentity D (h / g) := by
  rw [w860598 hg hh, w860598 hh hg]
  ring
theorem w719459 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (u: Fin 4 → F) (L Θ: Γ)
    (hL0: ∀ i, u i ≠ 0) (hsum: u 2+u 3 = -(u 0+u 1)) (hL: L ≠ 0) (hL9: primrecSucc L = 0)
    (h2: Θ ≤ S.finsuppStrictBound 2) (h1: One D (S.w d) (S.δ d) u L Θ) :
    S.finsuppStrictBound (subringIdentity D (w859662 S.finsuppStrictBound u 1 / w859662 (S.w d) u 1)) < L ∧
      S.finsuppStrictBound (subringIdentity D (w859662 S.finsuppStrictBound u 3 / w859662 (S.w d) u 3)) < L := by
  obtain ⟨hl, hs, hL193, hL42⟩ := h1
  have hL7 := w071637 (S.w d) u hL0
  obtain ⟨hb01, w865380⟩ := w373498 (S.w d) u
  obtain ⟨hnb, hna⟩ := w124796 (S.w d) u
  have hL20: maxCoordinateValuation (S.w d) u = max (S.w d (w859662 (S.w d) u 1)) (S.w d (w859662 (S.w d) u 3)) := by
    rw [w842862, w027096, w221712]
  obtain ⟨c0, c1, c2, hL14⟩ := w196783 S.finsuppStrictBound u
  obtain ⟨e0, e1, e2, w694113⟩ := w196783 (S.w d) u
  obtain ⟨a0, a1, a2, a3⟩ := w385781 (w859662 (S.w d) u)
  have hom1: subringIdentity D (1: F) = 0 := by simp [subringIdentity]
  have hpos: (0: Γ) < L := zero_lt_iff.2 hL
  constructor
  · rw [c1, e1]
    by_cases h0: S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) <;> by_cases hd: S.w d (u 1) < S.w d (u 0)
    · rw [if_pos h0, if_pos hd, div_self (hL0 0), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (w008768 S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have ht := w464675 S d (w859662 (S.w d) u) L Θ hL7 hL hL9 h2
        (w989164 (S.w d) u) (by rw [hb01, hnb, ← hL20]; exact hs) hL193 hl
        (by rw [e0, e1, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [e0, e1, if_pos hd, if_pos hd]
            exact le_antisymm (w008768 S d hd.le) (not_lt.1 h0))
      rwa [e0, e1, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (hL0 1), hom1, Valuation.map_zero]; exact hpos
  · rw [hL14, w694113]
    by_cases h0: S.finsuppStrictBound (u 3) < S.finsuppStrictBound (u 2) <;> by_cases hd: S.w d (u 3) < S.w d (u 2)
    · rw [if_pos h0, if_pos hd, div_self (hL0 2), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (w008768 S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have hane: ∀ i, existsFrameFlat (w859662 (S.w d) u) i ≠ 0 := by
        intro i
        fin_cases i
        · exact a0 ▸ hL7 2
        · exact a1 ▸ hL7 3
        · exact a2 ▸ hL7 0
        · exact a3 ▸ hL7 1
      have hL8: S.w d (lam D (existsFrameFlat (w859662 (S.w d) u))) = L := by
        rw [← hl]
        simp only [lam]
        rw [a1, a3, w132814 (hL7 3) (hL7 1), Valuation.map_neg]
      have ht := w464675 S d (existsFrameFlat (w859662 (S.w d) u)) L Θ hane hL hL9 h2
        (by rw [a2, a3]; exact w928153 (S.w d) u)
        (by rw [a0, a1, w865380, hsum, Valuation.map_neg, hna, max_comm, ← hL20]; exact hs) hL42 hL8
        (by rw [a0, a1, e2, w694113, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [a0, a1, e2, w694113, if_pos hd, if_pos hd]
            exact le_antisymm (w008768 S d hd.le) (not_lt.1 h0))
      rwa [a0, a1, e2, w694113, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (hL0 3), hom1, Valuation.map_zero]; exact hpos
theorem w756769 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (u: Fin 4 → F) (L Θ: Γ)
    (hL0: ∀ i, u i ≠ 0) (hsum: u 2+u 3 = -(u 0+u 1)) (hL: L ≠ 0) (hL9: primrecSucc L = 0)
    (h2: Θ ≤ S.finsuppStrictBound 2) (h1: One D (S.w d) (S.δ d) u L Θ) :
    S.finsuppStrictBound (lam D (w859662 S.finsuppStrictBound u)) = L := by
  obtain ⟨hx, hy⟩ := w719459 S d u L Θ hL0 hsum hL hL9 h2 h1
  have hlb: S.finsuppStrictBound (lam D (w859662 (S.w d) u)) = L := w762359 S d hL9 h1.1
  have hL7 := w071637 (S.w d) u hL0
  have hL85 := w071637 S.finsuppStrictBound u hL0
  have key: lam D (w859662 S.finsuppStrictBound u) = lam D (w859662 (S.w d) u) +
      (subringIdentity D (w859662 S.finsuppStrictBound u 1 / w859662 (S.w d) u 1) - subringIdentity D (w859662 S.finsuppStrictBound u 3 / w859662 (S.w d) u 3)) := by
    simp only [lam]
    rw [w860598 (hL85 1) (hL85 3), w860598 (hL7 1) (hL7 3),
      w860598 (hL85 1) (hL7 1), w860598 (hL85 3) (hL7 3)]
    ring
  rw [key, Valuation.map_add_eq_of_lt_left _ ?_, hlb]
  rw [hlb]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)
theorem w666954 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (x1 w862646 hL155 w501625: F) (Θ: Γ)
    (hL4: primrecSucc Θ = 0) (h2: Θ ≤ S.finsuppStrictBound 2) (hx3: w862646 ≠ 0) (e1: S.finsuppStrictBound x1 = S.finsuppStrictBound hL155)
    (w694113: S.finsuppStrictBound w862646 = S.finsuppStrictBound w501625) (hd: S.w d w501625 = max (S.w d hL155) (S.w d w501625) → Θ ≤ S.w d (hL155 / w501625))
    (hc: S.finsuppStrictBound w862646 = max (S.finsuppStrictBound x1) (S.finsuppStrictBound w862646)): Θ ≤ S.finsuppStrictBound (x1 / w862646) := by
  rcases lt_or_ge (S.w d w501625) (S.w d hL155) with h | h
  · have h' := w008768 S d h.le
    have heq: S.finsuppStrictBound x1 = S.finsuppStrictBound w862646 :=
      le_antisymm ((le_max_left _ _).trans hc.ge) (by rw [e1, w694113]; exact h')
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 hx3)]
    exact h2.trans (w139478 S).le
  · have := w497405 S d hL4 (hd (max_eq_right h).symm)
    rw [map_div₀, e1, w694113, ← map_div₀]
    exact this
theorem w592695 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (s r t x: F) (M: Γ)
    (hM: primrecSucc M = 0) (hd: S.w d (s / r)^7 ≤ M) (hs: S.finsuppStrictBound t = S.finsuppStrictBound s) (hr: S.finsuppStrictBound x = S.finsuppStrictBound r) :
    S.finsuppStrictBound (t / x)^7 ≤ M := by
  rw [map_div₀, hs, hr, ← map_div₀, ← map_pow]
  exact w565453 S d hM (by rw [map_pow]; exact hd)
theorem w082655 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (u: Fin 4 → F) (L Θ: Γ)
    (hL0: ∀ i, u i ≠ 0) (hsum: u 2+u 3 = -(u 0+u 1)) (hL4: primrecSucc Θ = 0)
    (h2: Θ ≤ S.finsuppStrictBound 2) (h1: One D (S.w d) (S.δ d) u L Θ) :
    ∀ b ∈ [w859662 S.finsuppStrictBound u, existsFrameFlat (w859662 S.finsuppStrictBound u)], S.finsuppStrictBound (b 3) = maxCoordinateValuation S.finsuppStrictBound b →
      Θ ≤ S.finsuppStrictBound (b 1 / b 3) ∧ S.finsuppStrictBound ((b 0+b 1) / b 3)^7 ≤ max (S.finsuppStrictBound 2^7*Θ^4) (Θ^7) := by
  obtain ⟨-, -, hL193, hL42⟩ := h1
  have hL85 := w071637 S.finsuppStrictBound u hL0
  obtain ⟨hL421, w571228⟩ := w373498 S.finsuppStrictBound u
  obtain ⟨hb01, w865380⟩ := w373498 (S.w d) u
  obtain ⟨hnb, hna⟩ := w124796 (S.w d) u
  obtain ⟨hnc, hnca⟩ := w124796 S.finsuppStrictBound u
  obtain ⟨a0, a1, a2, a3⟩ := w385781 (w859662 (S.w d) u)
  obtain ⟨hL200, f1, f2, w207706⟩ := w385781 (w859662 S.finsuppStrictBound u)
  obtain ⟨g1, w731638⟩ := w747815 S d u
  have w456038 := w027096 S.finsuppStrictBound u
  have w303567 := w221712 S.finsuppStrictBound u
  have hM: primrecSucc (max (S.finsuppStrictBound 2^7*Θ^4) (Θ^7)) = 0 :=
    w842979 (w011316 (w537015 (S.hPrimrecSuccEqZero 2) 7)
      (w537015 hL4 4)) (w537015 hL4 7)
  have h23: S.finsuppStrictBound (u 2+u 3) = S.finsuppStrictBound (u 0+u 1) := by rw [hsum, Valuation.map_neg]
  have hL20: maxCoordinateValuation S.finsuppStrictBound u = max (S.finsuppStrictBound (w859662 S.finsuppStrictBound u 1)) (S.finsuppStrictBound (w859662 S.finsuppStrictBound u 3)) := by
    rw [w842862, w456038, w303567]
  have hD: ∃ s r: F, S.finsuppStrictBound s = S.finsuppStrictBound (u 0+u 1) ∧ S.finsuppStrictBound r = maxCoordinateValuation S.finsuppStrictBound u ∧
      S.w d (s / r)^7 ≤ max (S.finsuppStrictBound 2^7*Θ^4) (Θ^7) := by
    rw [← w793764 S d]
    rcases le_total (S.w d (w859662 (S.w d) u 1)) (S.w d (w859662 (S.w d) u 3)) with h | h
    · refine ⟨_, _, by rw [hb01], ?_, (hL193 (by rw [hnb, max_eq_right h])).2.1⟩
      have h' := w008768 S d h
      rw [hL20, w456038, w303567, ← g1, ← w731638, max_eq_right h']
    · refine ⟨_, _, by rw [a0, a1, w865380, h23], ?_, (hL42 (by rw [a3, hna, max_eq_right h])).2.1⟩
      have h' := w008768 S d h
      rw [a3, hL20, w456038, w303567, ← g1, ← w731638, max_eq_left h']
  obtain ⟨s, r, hs, hr, hsr⟩ := hD
  intro b hb hL31
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨?_, w592695 S d s r _ _ _ hM hsr (by rw [hL421, hs])
      (by rw [hL31, hr, hnc, hL20])⟩
    refine w666954 S d _ _ (w859662 (S.w d) u 1) (w859662 (S.w d) u 3) Θ hL4 h2 (hL85 3)
      (by rw [w456038, g1]) (by rw [w303567, w731638]) (fun h => (hL193 (by rw [hnb]; exact h)).1) (hL31.trans hnc)
  · refine ⟨?_, w592695 S d s r _ _ _ hM hsr (by rw [hL200, f1, w571228, h23, hs])
      (by rw [hL31, hr, hnca, hL20]; exact max_comm _ _)⟩
    rw [f1, w207706]
    refine w666954 S d _ _ (w859662 (S.w d) u 3) (w859662 (S.w d) u 1) Θ hL4 h2 (hL85 1)
      (by rw [w303567, w731638]) (by rw [w456038, g1])
      (fun h => by have := (hL42 (by rw [a3, hna]; exact h)).1; rwa [a1, a3] at this)
      (by have h := hL31.trans hnca; rwa [w207706] at h)
theorem w859056: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).finsuppStrictBound 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).finsuppStrictBound (lam D (w859662 (C.S y).finsuppStrictBound u)) = L ∧
      ∀ b ∈ [w859662 (C.S y).finsuppStrictBound u, existsFrameFlat (w859662 (C.S y).finsuppStrictBound u)], (C.S y).finsuppStrictBound (b 3) = maxCoordinateValuation (C.S y).finsuppStrictBound b →
        Θ ≤ (C.S y).finsuppStrictBound (b 1 / b 3) ∧ (C.S y).finsuppStrictBound ((b 0+b 1) / b 3)^7 ≤ max ((C.S y).finsuppStrictBound 2^7*Θ^4) (Θ^7) := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hsum: u 2+u 3 = -(u 0+u 1) := by
    have h := hL1.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  exact ⟨w756769 (C.S y) d u L Θ hL1.ne hsum hL hL9 h2 h1,
    w082655 (C.S y) d u L Θ hL1.ne hsum hL4 h2 h1⟩
def w129313: Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0: ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply ofLex.injective
        ext
        · rfl
        · simp }
theorem w491756 {γ: Γ} (h: γ ≠ 0) :
    w129313 γ =
      ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, (0: ℤ))): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  conv_lhs => rw [← WithZero.coe_unzero h]
  unfold w129313 logLeNatAbs
  rw [WithZero.map'_coe, dif_neg h]
  rfl
theorem w347349: Monotone w129313 := by
  intro a b hab
  by_cases ha: a = 0
  · rw [ha, map_zero]; exact zero_le'
  have hb: b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ hab) zero_le')
  have hl := w591046 ha hab
  rw [w491756 ha, w491756 hb, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases hl.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩
theorem w960667 {γ: Γ} (h: primrecSucc γ = 0): w129313 γ = γ := by
  by_cases h0: γ = 0
  · rw [h0, map_zero]
  rw [w491756 h0]
  unfold logLeNatAbs
  unfold primrecSucc at h
  rw [dif_neg h0, neg_eq_zero] at h
  rw [dif_neg h0]
  conv_rhs => rw [← WithZero.coe_unzero h0]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · rfl
  · exact h.symm
theorem w511213 (a b: Γ) :
    w129313 (max a b) = max (w129313 a) (w129313 b) :=
  w347349.map_max
theorem w848943 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (g: F) :
    w129313 (S.w d g) = S.finsuppStrictBound g := by
  by_cases hg: g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1: S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h2: S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  rw [← w960667 (S.hPrimrecSuccEqZero g), w491756 h1,
    w491756 h2, S.size]
theorem w463429 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {a b: F} (ha: a ≠ 0) (hb: b ≠ 0) :
    subringIdentity D (a / b) = (D a*b - a*D b) / (a*b) := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w196951 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {a b: F} (ha: a ≠ 0) (hb: b ≠ 0): subringIdentity D (b / a) = -subringIdentity D (a / b) := by
  rw [w463429 D hb ha, w463429 D ha hb]
  field_simp
  ring
theorem w012082 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x: Fin 4 → F) (h1: x 1 ≠ 0) (h3: x 3 ≠ 0) :
    lam D (existsFrameFlat x) = -lam D x := by
  unfold lam
  exact w196951 D h1 h3
theorem w265096 {F: Type} (x: Fin 4 → F): existsFrameFlat (existsFrameFlat x) = x := by
  funext i
  fin_cases i <;> rfl
theorem w075706 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w (existsFrameFlat u) = existsFrameFlat (w859662 w u) := by
  funext i
  by_cases h1: w (u 1) < w (u 0) <;> by_cases h2: w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [w859662, existsFrameFlat, h1, h2, swap_apply_def]
theorem w665283 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) :
    maxCoordinateValuation w v = max (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · have h: ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
theorem w839880 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (σ: Perm (Fin 4)): maxCoordinateValuation w (v ∘ σ) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w597107 {F: Type} [Field F] (w w' : Valuation F Γ) (v: Fin 4 → F) :
    maxCoordinateValuation w (w859662 w' v) = maxCoordinateValuation w v := by
  unfold w859662
  rw [← Equiv.Perm.coe_mul]
  exact w839880 w v _
theorem w772227 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat v) = maxCoordinateValuation w v := by
  rw [w665283, w665283]
  exact max_comm _ _
theorem w021388 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (h: ∀ i, v i ≠ 0) (i: Fin 4): w859662 w v i ≠ 0 := by
  unfold w859662
  exact h _
theorem w471367 {F: Type} [Field F] (w: Valuation F Γ) {a b: F}
    (h: w (a+b) < w a): w b = w a := by
  have e: b = (a+b) + -a := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]
theorem w015464 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {g h: F}
    (hgh: S.finsuppStrictBound g < S.finsuppStrictBound h): S.w d g < S.w d h := by
  by_contra hc
  exact absurd (w008768 S d (not_lt.1 hc)) (not_le.2 hgh)
theorem w193792 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (v: Fin 4 → F) (i: Fin 4)
    (h: S.w d (v i) = maxCoordinateValuation (S.w d) v): S.finsuppStrictBound (v i) = maxCoordinateValuation S.finsuppStrictBound v := by
  apply le_antisymm (Finset.le_sup (f := fun i => S.finsuppStrictBound (v i)) (Finset.mem_univ i))
  refine Finset.sup_le fun j _ => w008768 S d ?_
  rw [h]
  exact Finset.le_sup (f := fun i => S.w d (v i)) (Finset.mem_univ j)
theorem w349255 {A2 Θ X: Γ} (hΘ: Θ ≠ 0) (hL21: Θ ≤ A2) (h2: A2 < 1)
    (hX: Θ ≤ X): max (A2^7*Θ^4 / X^3) (Θ^7) < 1 := by
  have hL278: 0 < Θ := zero_lt_iff.2 hΘ
  have hL18: Θ < 1 := lt_of_le_of_lt hL21 h2
  have hL525: 0 < X^3 := pow_pos (lt_of_lt_of_le hL278 hX) 3
  apply max_lt
  · rw [div_lt_one₀ hL525]
    have h7: A2^7 ≤ 1 := pow_le_one₀ zero_le h2.le
    calc A2^7*Θ^4 = (A2^7*Θ)*Θ^3 := by rw [mul_assoc, ← pow_succ']
      _ < Θ^3 := mul_lt_of_lt_one_left (pow_pos hL278 3)
          (lt_of_le_of_lt (mul_le_of_le_one_left zero_le h7) hL18)
      _ ≤ X^3 := pow_le_pow_left₀ zero_le hX 3
  · exact pow_lt_one₀ zero_le hL18 (by norm_num)
theorem w532153 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (b: Fin 4 → F) (Θ: Γ)
    (hL4: primrecSucc Θ = 0) (hH: SubDegLowFlagData D (S.w d) (S.δ d) b Θ) (hL31: S.w d (b 3) = maxCoordinateValuation (S.w d) b) :
    Θ ≤ S.finsuppStrictBound (b 1 / b 3) ∧ S.finsuppStrictBound ((b 0+b 1) / b 3)^7 ≤ max (S.finsuppStrictBound 2^7*Θ^4) (Θ^7) ∧
      S.finsuppStrictBound (b 0 / b 1*w563421 D b^7) ≤ max (S.finsuppStrictBound 2^7*Θ^4 / S.finsuppStrictBound (b 1 / b 3)^3) (Θ^7) := by
  obtain ⟨h1, h2, h3, -⟩ := hH hL31
  have hw := w848943 S d
  have hL143 := w960667 hL4
  refine ⟨?_, ?_, ?_⟩
  · have := w347349 h1
    rwa [hL143, hw] at this
  · have := w347349 h2
    simp only [w511213, map_div₀, map_mul, map_pow, hw, hL143] at this
    simpa only [map_mul, map_pow, map_div₀] using this
  · have := w347349 h3
    simp only [w511213, map_div₀, map_mul, map_pow, hw, hL143] at this
    simpa only [map_mul, map_pow, map_div₀] using this
theorem w439799 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (b b' : Fin 4 → F) (h0: b' 0 = b 1)
    (h1: b' 1 = b 0) (h3: b' 3 = b 3) (hb: ∀ i, b i ≠ 0) (hL152: w (b 0) = w (b 1))
    (hL8: lam D b' ≠ 0) {M: Γ} (hM: M < 1) (h: w (b' 0 / b' 1*w563421 D b' ^ 7) ≤ M) :
    w (b 0 / b 1*w563421 D b^7) ≤ M := by
  unfold w563421 lam at *
  simp only [h0, h1, h3] at h hL8
  have hx: subringIdentity D (b 1 / b 0) = -subringIdentity D (b 0 / b 1) := w196951 D (hb 0) (hb 1)
  have hxy: subringIdentity D (b 0 / b 3) = subringIdentity D (b 0 / b 1)+subringIdentity D (b 1 / b 3) := by
    rw [w463429 D (hb 0) (hb 3), w463429 D (hb 0) (hb 1),
      w463429 D (hb 1) (hb 3)]
    have := hb 0
    have := hb 1
    have := hb 3
    field_simp
    ring
  rw [hx, hxy] at h
  rw [hxy] at hL8
  have hw01: w (b 0 / b 1) = 1 := by
    rw [map_div₀, hL152, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  have hL370: w (b 1 / b 0) = 1 := by
    rw [map_div₀, hL152, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  rw [map_mul, hL370, one_mul, map_pow] at h
  rw [map_mul, hw01, one_mul, map_pow]
  generalize subringIdentity D (b 0 / b 1) = x at h hL8 ⊢
  generalize subringIdentity D (b 1 / b 3) = y at h hL8 ⊢
  have hlt: w (-x / (x+y)) < 1 := by
    by_contra hc
    exact absurd (lt_of_le_of_lt (le_trans (one_le_pow₀ (not_lt.1 hc)) h) hM) (lt_irrefl _)
  have hpos: 0 < w (x+y) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hL8)
  rw [map_div₀, Valuation.map_neg, div_lt_one₀ hpos] at hlt
  have hy: w y = w (x+y) := by
    have e: y = (x+y) + -x := by ring
    rw [e, Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg])]
    congr 1
    ring
  have heq: w (x / y) = w (-x / (x+y)) := by
    rw [map_div₀, map_div₀, Valuation.map_neg, hy]
  rw [heq]
  exact h
theorem w508557 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (p q: F) (hp: p ≠ 0) (hq: q ≠ 0) (hr: -1 - q*(1+p) ≠ 0)
    (hL274: D q ≠ 0) :
    D (-1 - q*(1+p)) / (-1 - q*(1+p)) / -(D q / q)*(-1 - q*(1+p)) =
      q*(1+p)+q*p*(D p / p / (D q / q)) := by
  have hD: D (-1 - q*(1+p)) = -(D q*(1+p)+q*D p) := by
    simp only [map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero, map_add,
      smul_eq_mul]
    ring
  rw [hD]
  generalize -1 - q*(1+p) = r at hr ⊢
  field_simp
theorem w738605 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F)
    (hsum: v 0+v 1+v 2+v 3 = 0) (w573381: ∀ i, v i ≠ 0) (h0: w (v 0) = w (v 3))
    (h1: w (v 1) = w (v 3)) (h2: w (v 2) = w (v 3)) {M: Γ}
    (hA: w (v 0 / v 1*w563421 D v^7) ≤ M) (hE: w ((v 0+v 1) / v 3)^7 ≤ M) :
    w (existsFrameFlat v 0 / existsFrameFlat v 1*w563421 D (existsFrameFlat v)^7) ≤ M := by
  have e0: existsFrameFlat v 0 = v 2 := rfl
  have e1: existsFrameFlat v 1 = v 3 := rfl
  have w694113: existsFrameFlat v 3 = v 1 := rfl
  have hL35: w (v 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (w573381 3)
  have hw01: w (v 0 / v 1) = 1 := by rw [map_div₀, h0, h1, div_self hL35]
  have hL384: w (v 0 / v 3) = 1 := by rw [map_div₀, h0, div_self hL35]
  have hL117: w (v 2 / v 3) = 1 := by rw [map_div₀, h2, div_self hL35]
  unfold w563421 lam at hA ⊢
  rw [e0, e1, w694113]
  rw [map_mul, hw01, one_mul, map_pow] at hA
  rw [map_mul, hL117, one_mul, map_pow]
  by_cases hl: subringIdentity D (v 1 / v 3) = 0
  · rw [w196951 D (w573381 1) (w573381 3), hl, neg_zero, div_zero, Valuation.map_zero,
      zero_pow (by norm_num)]
    exact zero_le
  have key: subringIdentity D (v 2 / v 3) / subringIdentity D (v 3 / v 1)*(v 2 / v 3) =
      (v 0+v 1) / v 3+v 0 / v 3*(subringIdentity D (v 0 / v 1) / subringIdentity D (v 1 / v 3)) := by
    have := w573381 0
    have := w573381 1
    have := w573381 3
    have hL90: v 2 = -(v 0+v 1+v 3) := by linear_combination hsum
    have hr: v 2 / v 3 = -1 - v 1 / v 3*(1+v 0 / v 1) := by
      rw [hL90]
      field_simp
      ring
    have he: (v 0+v 1) / v 3 = v 1 / v 3*(1+v 0 / v 1) := by
      field_simp
      ring
    have hL204: v 0 / v 3 = v 1 / v 3*(v 0 / v 1) := by
      field_simp
    have hr0: -1 - v 1 / v 3*(1+v 0 / v 1) ≠ 0 := hr ▸ div_ne_zero (w573381 2) (w573381 3)
    have hL274: D (v 1 / v 3) ≠ 0 := fun h => hl (by unfold subringIdentity; rw [h, zero_div])
    rw [w196951 D (w573381 1) (w573381 3), he, hL204]
    unfold subringIdentity
    rw [hr]
    exact w508557 D _ _ (div_ne_zero (w573381 0) (w573381 1)) (div_ne_zero (w573381 1) (w573381 3)) hr0 hL274
  have hT: w (subringIdentity D (v 2 / v 3) / subringIdentity D (v 3 / v 1)) ≤
      max (w ((v 0+v 1) / v 3)) (w (subringIdentity D (v 0 / v 1) / subringIdentity D (v 1 / v 3))) := by
    have := congrArg w key
    rw [map_mul, hL117, mul_one] at this
    rw [this]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
    rw [map_mul, hL384, one_mul]
  refine le_trans (pow_le_pow_left₀ zero_le hT 7) ?_
  rcases le_total (w ((v 0+v 1) / v 3)) (w (subringIdentity D (v 0 / v 1) / subringIdentity D (v 1 / v 3))) with h | h
  · rw [max_eq_right h]; exact hA
  · rw [max_eq_left h]; exact hE
theorem w112929 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (u: Fin 4 → F) (Θ: Γ)
    (hsum: u 0+u 1+u 2+u 3 = 0) (hL0: ∀ i, u i ≠ 0) (hΘ: Θ ≠ 0) (hL4: primrecSucc Θ = 0)
    (hL21: Θ ≤ S.finsuppStrictBound 2) (hc: S.finsuppStrictBound (u 0+u 1) < maxCoordinateValuation S.finsuppStrictBound u)
    (hd: S.w d (u 0+u 1) < maxCoordinateValuation (S.w d) u) (hL8: lam D (w859662 (S.w d) u) ≠ 0)
    (hL25: SubDegLowFlagData D (S.w d) (S.δ d) (w859662 (S.w d) u) Θ)
    (hL29: SubDegLowFlagData D (S.w d) (S.δ d) (existsFrameFlat (w859662 (S.w d) u)) Θ)
    (h3: S.finsuppStrictBound (w859662 S.finsuppStrictBound u 3) = maxCoordinateValuation S.finsuppStrictBound (w859662 S.finsuppStrictBound u)) :
    S.finsuppStrictBound (w859662 S.finsuppStrictBound u 0 / w859662 S.finsuppStrictBound u 1*w563421 D (w859662 S.finsuppStrictBound u)^7) ≤
      max (S.finsuppStrictBound 2^7*Θ^4 / S.finsuppStrictBound (w859662 S.finsuppStrictBound u 1 / w859662 S.finsuppStrictBound u 3)^3) (Θ^7) := by
  have h2: S.finsuppStrictBound 2 < 1 := S.small
  have hL131: u 2+u 3 = -(u 0+u 1) := by linear_combination hsum
  have hL147: S.finsuppStrictBound (u 2+u 3) < maxCoordinateValuation S.finsuppStrictBound u := by rw [hL131, Valuation.map_neg]; exact hc
  have hL323: S.w d (u 2+u 3) < maxCoordinateValuation (S.w d) u := by rw [hL131, Valuation.map_neg]; exact hd
  rw [w597107] at h3
  have hn3: ¬ S.finsuppStrictBound (u 3) < S.finsuppStrictBound (u 2) := by
    intro hlt
    have hs: w859662 S.finsuppStrictBound u 3 = u 2 := by
      unfold w859662
      rw [if_pos hlt]
      split_ifs <;> simp [swap_apply_def]
    rw [hs] at h3
    have e: S.finsuppStrictBound (u 2+u 3) = S.finsuppStrictBound (u 2) := Valuation.map_add_eq_of_lt_left _ hlt
    rw [e, h3] at hL147
    exact lt_irrefl _ hL147
  have hL468: w859662 S.finsuppStrictBound u 3 = u 3 := by
    unfold w859662
    rw [if_neg hn3]
    split_ifs <;> simp [swap_apply_def]
  rw [hL468] at h3
  have hL219: S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) :=
    w471367 _ (by rw [add_comm, h3]; exact hL147)
  have hnz: ∀ (w: Valuation F Γ) i, w (u i) ≠ 0 := fun w i => (Valuation.ne_zero_iff _).2 (hL0 i)
  by_cases hL105: S.w d (u 3) = maxCoordinateValuation (S.w d) u
  · have hL383: S.w d (u 2) = S.w d (u 3) :=
      w471367 _ (by rw [add_comm, hL105]; exact hL323)
    have hL170: ¬ S.w d (u 3) < S.w d (u 2) := by rw [hL383]; exact lt_irrefl _
    rcases lt_trichotomy (S.finsuppStrictBound (u 0)) (S.finsuppStrictBound (u 1)) with hL2 | hL2 | hL2
    · have hn: ¬ S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) := not_lt.2 hL2.le
      have hnd: ¬ S.w d (u 1) < S.w d (u 0) := not_lt.2 (w015464 S d hL2).le
      have hsA: w859662 S.finsuppStrictBound u = u := by unfold w859662; rw [if_neg hn, if_neg hn3]; rfl
      have hsB: w859662 (S.w d) u = u := by unfold w859662; rw [if_neg hnd, if_neg hL170]; rfl
      rw [hsB] at hL25
      rw [hsA]
      exact (w532153 S d u Θ hL4 hL25 hL105).2.2
    · have hn: ¬ S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) := by rw [hL2]; exact lt_irrefl _
      have hsA: w859662 S.finsuppStrictBound u = u := by unfold w859662; rw [if_neg hn, if_neg hn3]; rfl
      rw [hsA]
      by_cases hb: S.w d (u 1) < S.w d (u 0)
      · have hsB: w859662 (S.w d) u = u ∘ swap 0 1 :=     by unfold w859662; rw [if_pos hb, if_neg hL170]; rfl
        rw [hsB] at hL25 hL8
        have hL31: S.w d ((u ∘ swap 0 1) 3) = maxCoordinateValuation  (S.w d) (u ∘ swap 0 1) := by
          rw [w839880]
          simpa [swap_apply_def] using hL105
        obtain ⟨c1, -, hL14⟩ := w532153                 S d _ Θ hL4 hL25 hL31
        have hX: S.finsuppStrictBound ((u ∘ swap 0 1) 1 / (u ∘ swap  0   1) 3) = S.finsuppStrictBound (u 1 / u 3) := by
          simp only [Function.comp_apply, swap_apply_right,    map_div₀, hL2]
          rw [show swap (0: Fin 4) 1 3 = 3 by decide]
        rw [hX] at c1 hL14
        exact w439799 D S.finsuppStrictBound u (u ∘                   swap 0 1) (by simp) (by simp)
          (by simp [swap_apply_def]) hL0 hL2 hL8 (w349255 hΘ hL21 h2 c1) hL14
      · have hsB: w859662 (S.w d) u = u := by unfold      w859662; rw [if_neg hb, if_neg hL170]; rfl
        rw [hsB] at hL25
        exact (w532153 S d u Θ hL4          hL25             hL105).2.2
    · have hL78: S.w d (u 1) < S.w d (u 0) := w015464 S d hL2
      have hsA: w859662 S.finsuppStrictBound u = u ∘ swap 0 1 := by unfold w859662; rw [if_pos hL2, if_neg hn3]; rfl
      have hsB: w859662 (S.w d) u = u ∘ swap 0 1 := by unfold w859662; rw [if_pos hL78, if_neg hL170]; rfl
      rw [hsB] at hL25
      rw [hsA]
      have hL31: S.w d ((u ∘ swap 0 1) 3) = maxCoordinateValuation (S.w d) (u ∘ swap 0 1) := by
        rw [w839880]
        simpa [swap_apply_def] using hL105
      exact (w532153 S d _ Θ hL4 hL25 hL31).2.2
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    have hi' : S.w d (u i) = maxCoordinateValuation (S.w d) u := hi.symm
    have hL121: S.w d (u 0) = maxCoordinateValuation (S.w d) u ∧ S.w d (u 1) = maxCoordinateValuation (S.w d) u := by
      fin_cases i
      · have h1 := w471367 (S.w d) (a := u 0) (b := u 1)
          (by simp only [Fin.zero_eta] at hi'; rw [hi']; exact hd)
        simp only [Fin.zero_eta] at hi'
        exact ⟨hi', h1.trans hi'⟩
      · have h1 := w471367 (S.w d) (a := u 1) (b := u 0)
          (by simp only [Fin.mk_one] at hi'; rw [add_comm, hi']; exact hd)
        simp only [Fin.mk_one] at hi'
        exact ⟨h1.trans hi', hi'⟩
      · have h1 := w471367 (S.w d) (a := u 2) (b := u 3)
          (by rw [show u 2 = u ⟨2, by norm_num⟩ from rfl, hi']; exact hL323)
        exact absurd (h1.trans hi') hL105
      · exact absurd hi' hL105
    have hL180: S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u := w193792 S d u 0 hL121.1
    have hA1: S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u := w193792 S d u 1 hL121.2
    have hn: ¬ S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) := by rw [hL180, hA1]; exact lt_irrefl _
    have hsA: w859662 S.finsuppStrictBound u = u := by unfold w859662; rw [if_neg hn, if_neg hn3]; rfl
    rw [hsA]
    have hnA: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← h3]; exact hnz _ 3
    have hL467: S.finsuppStrictBound (u 3 / u 1) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have hL437: S.finsuppStrictBound (u 1 / u 3) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have hL221: S.finsuppStrictBound (u 2 / u 1) = 1 := by rw [map_div₀, hL219, h3, hA1, div_self hnA]
    have hnd: ¬ S.w d (u 1) < S.w d (u 0) := by rw [hL121.1, hL121.2]; exact lt_irrefl _
    have key: S.finsuppStrictBound (existsFrameFlat u 0 / existsFrameFlat u 1*w563421 D (existsFrameFlat u)^7) ≤
        max (S.finsuppStrictBound 2^7*Θ^4) (Θ^7) ∧
        S.finsuppStrictBound ((u 2+u 3) / u 1)^7 ≤ max (S.finsuppStrictBound 2^7*Θ^4) (Θ^7) := by
      by_cases hb: S.w d (u 3) < S.w d (u 2)
      · have hsB: w859662 (S.w d) u = u ∘ swap 2 3 := by unfold w859662; rw [if_neg hnd, if_pos hb]; rfl
        rw [hsB] at hL29 hL8
        have hL31: S.w d (existsFrameFlat (u ∘ swap 2 3) 3) = maxCoordinateValuation (S.w d) (existsFrameFlat (u ∘ swap 2 3)) := by
          rw [w772227, w839880]
          simpa [existsFrameFlat, swap_apply_def] using hL121.2
        obtain ⟨c1, c2, hL14⟩ := w532153 S d            _ Θ hL4 hL29 hL31
        have e0: existsFrameFlat (u ∘ swap 2 3) 0 = u 3 := by simp [existsFrameFlat, swap_apply_def]
        have e1: existsFrameFlat (u ∘ swap 2 3) 1 = u 2 := by simp [existsFrameFlat, swap_apply_def]
        have w694113: existsFrameFlat (u ∘ swap 2 3) 3 = u 1 := by simp [existsFrameFlat, swap_apply_def]
        rw [e0, e1, w694113, hL221, one_pow, div_one] at hL14
        rw [e0, e1, w694113, add_comm] at c2
        refine ⟨?_, c2⟩
        have hl' : lam D (existsFrameFlat (u ∘ swap 2 3)) ≠ 0 :=   by
          rw [w012082 D _ (by simpa                        [swap_apply_def] using hL0 1)
            (by simpa [swap_apply_def] using hL0 2)]
          exact neg_ne_zero.2 hL8
        have hM: max (S.finsuppStrictBound 2^7*Θ^4) (Θ^7) < 1 := by
          have := w349255 (X := 1) hΘ hL21              h2 (le_trans hL21 h2.le)
          rwa [one_pow, div_one] at this
        exact w439799 D S.finsuppStrictBound (existsFrameFlat u) (existsFrameFlat     (u ∘ swap 2 3))
          (by simp [existsFrameFlat, swap_apply_def]) (by simp [existsFrameFlat, swap_apply_def])
          (by simp [existsFrameFlat, swap_apply_def]) (fun j =>    by fin_cases j <;> exact hL0 _)
          (by simpa [existsFrameFlat] using hL219) hl' hM hL14
      · have hsB: w859662 (S.w d) u = u := by unfold w859662; rw [if_neg hnd, if_neg hb]; rfl
        rw [hsB] at hL29
        have hL31: S.w d (existsFrameFlat u 3) = maxCoordinateValuation (S.w d) (existsFrameFlat u) := by
          rw [w772227]
          exact hL121.2
        obtain ⟨-, c2, hL14⟩ := w532153      S d _ Θ hL4 hL29 hL31
        have e1: existsFrameFlat u 1 = u 3 := rfl
        have w694113: existsFrameFlat u 3 = u 1 := rfl
        have e0: existsFrameFlat u 0 = u 2 := rfl
        rw [e1, w694113, hL467, one_pow, div_one] at hL14
        rw [e0, e1, w694113] at c2
        exact ⟨hL14, c2⟩
    have w573381 := w738605 D S.finsuppStrictBound (existsFrameFlat u)
      (by show u 2+u 3+u 0+u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact hL0 _)
      (show S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 1) by rw [hL219, h3, hA1])
      (show S.finsuppStrictBound (u 3) = S.finsuppStrictBound (u 1) by rw [h3, hA1])
      (show S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) by rw [hL180, hA1]) key.1 key.2
    rw [w265096] at w573381
    rw [hL437, one_pow, div_one]
    exact w573381
theorem w139170: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).finsuppStrictBound 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [w859662 (C.S y).finsuppStrictBound u, existsFrameFlat (w859662 (C.S y).finsuppStrictBound u)], (C.S y).finsuppStrictBound (b 3) = maxCoordinateValuation (C.S y).finsuppStrictBound b →
        (C.S y).finsuppStrictBound (b 0 / b 1*w563421 D b^7) ≤ max ((C.S y).finsuppStrictBound 2^7*Θ^4 / (C.S y).finsuppStrictBound (b 1 / b 3)^3) (Θ^7) := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hE := w819268 hG hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  obtain ⟨hL138, w223204, hL25, hL29⟩ := h1
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hL1.eq
    rwa [Fin.sum_univ_four] at this
  have hL0 := hL1.ne
  have hL8: lam D (w859662 ((C.S y).w d) u) ≠ 0 := fun h => hL (by rw [← hL138, h, Valuation.map_zero])
  intro b hb h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact w112929 (C.S y) d u Θ hsum hL0 hΘ hL4 h2 hE.1 w223204 hL8 hL25 hL29 h3
  · have hL131: u 2+u 3 = -(u 0+u 1) := by linear_combination hsum
    have hm := w112929 (C.S y) d                   (existsFrameFlat u) Θ
      (by show u 2+u 3+u 0+u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact hL0 _) hΘ hL4 h2
      (by
        show (C.S y).finsuppStrictBound (u 2+u 3) < _
        rw [hL131, Valuation.map_neg, w772227]
        exact hE.1)
      (by
        show (C.S y).w d (u 2+u 3) < _
        rw [hL131, Valuation.map_neg, w772227]
        exact w223204)
      (by
        rw [w075706, w012082                       D _
          (w021388 _ u hL0 1) (w021388         _ u hL0 3)]
        exact neg_ne_zero.2 hL8)
      (by rw [w075706]; exact                      hL29)
      (by rw [w075706, w265096];                   exact hL25)
      (by rw [w075706]; exact                      h3)
    rw [w075706] at hm
    exact hm
theorem w915121 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (h: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have h1 := h.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h1
  have h2: δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h1 zero_le')
  linear_combination -h2
theorem w235976 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (h: IsHomogeneousSubalgebraCondition 2 w δ): w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  simp only [one_mul, map_one, mul_one] at h1
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg, Nat.cast_ofNat] at h1
theorem w388196 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (h: IsHomogeneousSubalgebraCondition 2 w δ) {x y z: F} (hs: x+y+z+1 = 0) (hx: w x ≤ 1) (hy: w y ≤ 1)
    (hz: w z ≤ 1): w (δ x+δ y+δ z) ≤ w 2 := by
  have h2: ∀ a b: F, w a ≤ 1 → w b ≤ 1 → w (δ (a+b) - δ a - δ b) ≤ w 2 := fun a b ha hb => by
    have := h.add a b
    rw [Nat.cast_ofNat] at this
    exact this.trans (mul_le_of_le_one_right' (max_le ha hb))
  have hxy: w (x+y) ≤ 1 := (w.map_add x y).trans (max_le hx hy)
  have hxyz: w (x+y+z) ≤ 1 := (w.map_add _ z).trans (max_le hxy hz)
  have e1 := h2 _ _ hxyz (le_of_eq (map_one w))
  have e2 := h2 _ _ hxy hz
  have w694113 := h2 _ _ hx hy
  have hL69 := w235976 h
  rw [hs, w915121 h] at e1
  have key: δ x+δ y+δ z = -(0 - δ (x+y+z) - δ 1) - (δ (x+y+z) - δ (x+y) - δ z) -
      (δ (x+y) - δ x - δ y) - δ 1 := by ring
  rw [key]
  refine w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ e2) w694113) hL69
  rw [Valuation.map_neg]; exact e1
theorem w329352 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g*h) = subringIdentity D g+subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w164805 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) {g1 g2 k: F}
    (h1: g1 ≠ 0) (h2: g2 ≠ 0) (hk: k ≠ 0) :
    w (symbol D δ (g1*g2) k - symbol D δ g1 k - symbol D δ g2 k) ≤ w 2*w (subringIdentity D k) := by
  have e: symbol D δ (g1*g2) k - symbol D δ g1 k - symbol D δ g2 k =
      (δ (g1*g2) - g1*δ g2 - g2*δ g1) / (g1*g2)*subringIdentity D k := by
    unfold symbol subringIdentity
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_mul]
  refine mul_le_mul' ?_ le_rfl
  have hm := h.mul g1 g2
  rw [Nat.cast_ofNat] at hm
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero h1 h2)), map_mul]
  exact hm
theorem w966095 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (k: F) :
    w (symbol D δ 1 k) ≤ w 2*w (subringIdentity D k) := by
  have e: symbol D δ 1 k = δ 1*subringIdentity D k := by
    unfold symbol subringIdentity
    rw [Derivation.map_one_eq_zero]
    ring
  rw [e, map_mul]
  exact mul_le_mul' (w235976 h) le_rfl
theorem w938710 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g k: F): symbol D δ g k = -symbol D δ k g := by
  unfold symbol
  rw [mul_comm k g]
  ring
theorem w115506 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g: F): symbol D δ g g = 0 := by
  unfold symbol
  ring
theorem w876001 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ δ' : F → F} (φ: F) (w503105: w 2 ≠ 0)
    (hc: ∀ g, w (δ' g - δ g - φ*D g) ≤ w 2*w g) {g k: F} (hg: g ≠ 0) (hk: k ≠ 0) :
    w (jjImpl D δ' g k - jjImpl D δ g k) ≤ max (w (subringIdentity D g)) (w (subringIdentity D k)) := by
  have h2: (2: F) ≠ 0 := fun h => w503105 (by rw [h, map_zero])
  have e: jjImpl D δ' g k - jjImpl D δ g k = ((δ' g - δ g - φ*D g) / g*subringIdentity D k -
      (δ' k - δ k - φ*D k) / k*subringIdentity D g) / 2 := by
    unfold jjImpl symbol subringIdentity; field_simp; ring
  have hq: ∀ x, x ≠ 0 → w ((δ' x - δ x - φ*D x) / x) ≤ w 2 := fun x hx => by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]; exact hc x
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  apply w.map_sub_le
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_left _ _) (hq k hk)
theorem w609094 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ δ' : F → F} (φ: F) (w503105: w 2 ≠ 0)
    (hc: ∀ g, w (δ' g - δ g - φ*D g) ≤ w 2*w g) (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0) :
    w (w721339 D δ' v - w721339 D δ v) ≤ max 1 (w (w563421 D v)) := by
  unfold w721339 w563421 lam
  by_cases hl: subringIdentity D (v 1 / v 3) = 0
  · simp [hl]
  have hp: 0 < w (subringIdentity D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  rw [← sub_div, map_div₀, map_div₀, div_le_iff₀ hp]
  refine (w876001 D φ w503105 hc (div_ne_zero (w573381 0) (w573381 1))
    (div_ne_zero (w573381 1) (w573381 3))).trans (max_le ?_ ?_)
  · calc w (subringIdentity D (v 0 / v 1)) = w (subringIdentity D (v 0 / v 1)) / w (subringIdentity D (v 1 / v 3)) *
          w (subringIdentity D (v 1 / v 3)) := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  · calc w (subringIdentity D (v 1 / v 3)) = 1*w (subringIdentity D (v 1 / v 3)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
theorem w038267 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0)
    (v v' : Fin 4 → F) (w573381: ∀ i, v i ≠ 0) (h0: v' 0 = v 1) (h1: v' 1 = v 0) (h3: v' 3 = v 3)
    (ht: w (w563421 D v) < 1): w (w721339 D δ v) ≤ max 1 (w (w721339 D δ v')) := by
  have h2: (2: F) ≠ 0 := fun h => w503105 (by rw [h, map_zero])
  have hg: v 0 / v 1 ≠ 0 := div_ne_zero (w573381 0) (w573381 1)
  have hk: v 1 / v 3 ≠ 0 := div_ne_zero (w573381 1) (w573381 3)
  have eg: v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
  have hL226: v' 1 / v' 3 = v 0 / v 1*(v 1 / v 3) := by
    rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (w573381 1)]
  unfold w721339 lam at ⊢
  unfold w563421 lam at ht
  rw [eg, hL226]
  generalize v 0 / v 1 = g at hg ht ⊢
  generalize v 1 / v 3 = k at hk ht ⊢
  by_cases hl: subringIdentity D k = 0
  · simp [hl]
  have hp: 0 < w (subringIdentity D k) := (Valuation.pos_iff w).2 hl
  have hgk := w329352 D hg hk
  have hL126: w (subringIdentity D g) < w (subringIdentity D k) := by
    rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have hL182: w (subringIdentity D (g*k)) = w (subringIdentity D k) := by
    rw [hgk]; exact w.map_add_eq_of_lt_right hL126
  have hL528: subringIdentity D (g*k) ≠ 0 := by
    intro e; rw [e, map_zero] at hL182; exact hl ((Valuation.zero_iff w).1 hL182.symm)
  have A1 := w164805 D h (inv_ne_zero hg) hg (mul_ne_zero hg hk)
  have A2 := w966095 D h (g*k)
  have hL99 := w164805 D h hg hk hg
  rw [inv_mul_cancel₀ hg] at A1
  rw [w115506, w938710 D δ k g] at hL99
  have hL198: jjImpl D δ g k+jjImpl D δ g⁻¹ (g*k) = (symbol D δ 1 (g*k) -
      (symbol D δ 1 (g*k) - symbol D δ g⁻¹ (g*k) - symbol D δ g (g*k)) +
      (symbol D δ (g*k) g - 0 - -symbol D δ g k)) / 2 := by
    unfold jjImpl
    rw [w938710 D δ g (g*k)]
    ring
  have hE: w (jjImpl D δ g k+jjImpl D δ g⁻¹ (g*k)) ≤ w (subringIdentity D k) := by
    rw [hL198, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
    refine le_trans ?_ (le_of_eq (mul_comm (w 2) _))
    have hb: w 2*w (subringIdentity D (g*k)) ≤ w 2*w (subringIdentity D k) := by rw [hL182]
    have hc: w 2*w (subringIdentity D g) ≤ w 2*w (subringIdentity D k) := mul_le_mul' le_rfl hL126.le
    exact w.map_add_le (w.map_sub_le (A2.trans hb) (A1.trans hb)) (hL99.trans hc)
  have eq: jjImpl D δ g k / subringIdentity D k = (jjImpl D δ g k+jjImpl D δ g⁻¹ (g*k)) / subringIdentity D k -
      jjImpl D δ g⁻¹ (g*k) / subringIdentity D (g*k)*(subringIdentity D (g*k) / subringIdentity D k) := by
    field_simp; ring
  rw [eq]
  refine (w.map_sub _ _).trans (max_le_max ?_ ?_)
  · rw [map_div₀, div_le_one₀ hp]; exact hE
  · rw [map_mul, map_div₀ w (subringIdentity D (g*k)), hL182, div_self hp.ne', mul_one]
theorem w699042 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0)
    (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0) (hs: v 0+v 1+v 2+v 3 = 0)
    (he: ∀ i, w (v i) = w (v 3)) (ht: w (w563421 D v) ≤ 1) :
    w (w721339 D δ v) ≤ max 1 (w (w721339 D δ (existsFrameFlat v))) ∧
      w (w721339 D δ (existsFrameFlat v)) ≤ max 1 (w (w721339 D δ v)) := by
  have h2: (2: F) ≠ 0 := fun h => w503105 (by rw [h, map_zero])
  have hL123: w721339 D δ (existsFrameFlat v) = jjImpl D δ (v 2 / v 3) (v 3 / v 1) / subringIdentity D (v 3 / v 1) := rfl
  have e1: v 3 / v 1 = (v 1 / v 3)⁻¹ := (inv_div _ _).symm
  have e0: v 0 / v 1 = v 0 / v 3*(v 1 / v 3)⁻¹ := by
    rw [inv_div, div_mul_div_comm, mul_comm (v 3) (v 1), mul_div_mul_right _ _ (w573381 3)]
  have hs' : v 0 / v 3+v 1 / v 3+v 2 / v 3+1 = 0 := by
    field_simp [w573381 3]; linear_combination hs
  have hw: ∀ i, w (v i / v 3) = 1 := fun i => by
    rw [map_div₀, he i, div_self ((Valuation.ne_zero_iff w).2 (w573381 3))]
  have hx0: v 0 / v 3 ≠ 0 := div_ne_zero (w573381 0) (w573381 3)
  have hy0: v 1 / v 3 ≠ 0 := div_ne_zero (w573381 1) (w573381 3)
  have hL286: v 2 / v 3 ≠ 0 := div_ne_zero (w573381 2) (w573381 3)
  have hx1 := hw 0
  have hy1 := hw 1
  have hL122 := hw 2
  unfold w563421 lam at ht
  rw [hL123]
  unfold w721339 lam
  rw [e1, e0]
  rw [e0] at ht
  generalize v 0 / v 3 = x at hx0 hx1 hs' ht ⊢
  generalize v 1 / v 3 = y at hy0 hy1 hs' ht ⊢
  generalize v 2 / v 3 = z at hL286 hL122 hs' ht ⊢
  have hL463: subringIdentity D y⁻¹ = -subringIdentity D y := by
    have := w329352 D hy0 (inv_ne_zero hy0)
    rw [mul_inv_cancel₀ hy0] at this
    have h1: subringIdentity D 1 = 0 := by unfold subringIdentity; rw [Derivation.map_one_eq_zero, zero_div]
    linear_combination -this+h1
  rw [hL463]
  by_cases hl: subringIdentity D y = 0
  · simp [hl]
  have hp: 0 < w (subringIdentity D y) := (Valuation.pos_iff w).2 hl
  have hD: D x+D y+D z = 0 := by
    have := congrArg D hs'
    rw [map_add, map_add, map_add, Derivation.map_one_eq_zero, map_zero] at this
    linear_combination this
  have hxy := w329352 D (mul_ne_zero hx0 (inv_ne_zero hy0)) hy0
  rw [inv_mul_cancel_right₀ hy0] at hxy
  have hwx: w (subringIdentity D x) ≤ w (subringIdentity D y) := by
    rw [hxy]
    refine w.map_add_le ?_ le_rfl
    rw [map_div₀, div_le_one₀ hp] at ht
    exact ht
  have hwz: w (subringIdentity D z) ≤ w (subringIdentity D y) := by
    have hL208: subringIdentity D z = -(x*subringIdentity D x+y*subringIdentity D y) / z := by
      unfold subringIdentity; field_simp; linear_combination hD
    rw [hL208, map_div₀, hL122, div_one, Valuation.map_neg]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, hx1, one_mul]; exact hwx
    · rw [map_mul, hy1, one_mul]
  have hL32 := w164805 D h hx0 (inv_ne_zero hy0) hy0
  have hL28 := w164805 D h hy0 (inv_ne_zero hy0) hy0
  have hL265 := w164805 D h hy0 (inv_ne_zero hy0) hL286
  rw [mul_inv_cancel₀ hy0, w115506] at hL28
  rw [mul_inv_cancel₀ hy0] at hL265
  have S1 := w966095 D h y
  have hL464 := w966095 D h z
  have hL439: x*symbol D δ x y+z*symbol D δ z y = (δ x+δ y+δ z)*subringIdentity D y := by
    have hL89: D x = -D y - D z := by linear_combination hD
    unfold symbol subringIdentity
    rw [hL89]
    field_simp
    ring
  have hL435: w ((δ x+δ y+δ z)*subringIdentity D y) ≤ w 2*w (subringIdentity D y) := by
    rw [map_mul]
    exact mul_le_mul' (w388196 h hs' hx1.le hy1.le hL122.le) le_rfl
  have hL405: x*(jjImpl D δ (x*y⁻¹) y / subringIdentity D y)+z*(jjImpl D δ z y⁻¹ / -subringIdentity D y) =
      ((δ x+δ y+δ z)*subringIdentity D y+x*(symbol D δ (x*y⁻¹) y - symbol D δ x y -
        symbol D δ y⁻¹ y)+x*symbol D δ 1 y - x*(symbol D δ 1 y - 0 - symbol D δ y⁻¹ y) +
        z*symbol D δ 1 z - z*(symbol D δ 1 z - symbol D δ y z - symbol D δ y⁻¹ z)) /
        (2*subringIdentity D y) := by
    rw [← hL439]
    unfold jjImpl
    rw [w938710 D δ z y⁻¹, w938710 D δ y z]
    field_simp
    ring
  have hR: w (x*(jjImpl D δ (x*y⁻¹) y / subringIdentity D y)+z*(jjImpl D δ z y⁻¹ / -subringIdentity D y)) ≤ 1 := by
    rw [hL405, map_div₀, div_le_one₀ (by rw [map_mul]; exact mul_pos (zero_lt_iff.2 w503105) hp),
      map_mul]
    have hb: w 2*w (subringIdentity D z) ≤ w 2*w (subringIdentity D y) := mul_le_mul' le_rfl hwz
    have hxm: ∀ t, w t ≤ w 2*w (subringIdentity D y) → w (x*t) ≤ w 2*w (subringIdentity D y) := fun t ht' => by
      rw [map_mul, hx1, one_mul]; exact ht'
    have hL270: ∀ t, w t ≤ w 2*w (subringIdentity D y) → w (z*t) ≤ w 2*w (subringIdentity D y) := fun t ht' => by
      rw [map_mul, hL122, one_mul]; exact ht'
    refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le hL435
      (hxm _ hL32)) (hxm _ S1)) (hxm _ hL28)) (hL270 _ (hL464.trans hb))) (hL270 _ (hL265.trans hb))
  constructor
  · have ex: jjImpl D δ (x*y⁻¹) y / subringIdentity D y = x⁻¹*((x*(jjImpl D δ (x*y⁻¹) y / subringIdentity D y) +
        z*(jjImpl D δ z y⁻¹ / -subringIdentity D y)) - z*(jjImpl D δ z y⁻¹ / -subringIdentity D y)) := by
      field_simp; ring
    rw [ex, map_mul, map_inv₀, hx1, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hL122, one_mul]
  · have hL208: jjImpl D δ z y⁻¹ / -subringIdentity D y = z⁻¹*((x*(jjImpl D δ (x*y⁻¹) y / subringIdentity D y) +
        z*(jjImpl D δ z y⁻¹ / -subringIdentity D y)) - x*(jjImpl D δ (x*y⁻¹) y / subringIdentity D y)) := by
      field_simp; ring
    rw [hL208, map_mul, map_inv₀, hL122, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hx1, one_mul]
theorem w569940 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g: F} (hg: g ≠ 0): subringIdentity D g⁻¹ = -subringIdentity D g := by
  have := w329352 D hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at this
  have h1: subringIdentity D 1 = 0 := by unfold subringIdentity; rw [Derivation.map_one_eq_zero, zero_div]
  linear_combination -this+h1
theorem w861240 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ δ' : F → F} (φ: F) (w503105: w 2 ≠ 0)
    (hc: ∀ g, w (δ' g - δ g - φ*D g) ≤ w 2*w g) (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0)
    (ht: w (w563421 D v) ≤ 1) (hd: w (w721339 D δ' v) ≤ 1): w (w721339 D δ v) ≤ 1 := by
  have h1 := w609094 D φ w503105 hc v w573381
  rw [max_eq_left ht] at h1
  have e: w721339 D δ v = w721339 D δ' v - (w721339 D δ' v - w721339 D δ v) := by ring
  rw [e]
  exact w.map_sub_le hd h1
theorem w513362 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ δ' : F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (φ: F)
    (w503105: w 2 ≠ 0) (hc: ∀ g, w (δ' g - δ g - φ*D g) ≤ w 2*w g) (v v' : Fin 4 → F)
    (w573381: ∀ i, v i ≠ 0) (hv' : ∀ i, v' i ≠ 0) (h0: v' 0 = v 1) (h1: v' 1 = v 0)
    (h3: v' 3 = v 3) (ht: w (w563421 D v) < 1) (hd: w (w721339 D δ' v') ≤ 1): w (w721339 D δ v) ≤ 1 := by
  by_cases hl: subringIdentity D (v 1 / v 3) = 0
  · unfold w721339 lam; rw [hl, div_zero, map_zero]; exact zero_le'
  have hp: 0 < w (subringIdentity D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  have hg: v 0 / v 1 ≠ 0 := div_ne_zero (w573381 0) (w573381 1)
  have hk: v 1 / v 3 ≠ 0 := div_ne_zero (w573381 1) (w573381 3)
  have hL126: w (subringIdentity D (v 0 / v 1)) < w (subringIdentity D (v 1 / v 3)) := by
    unfold w563421 lam at ht; rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have ht' : w (w563421 D v') ≤ 1 := by
    have eg: v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
    have hL226: v' 1 / v' 3 = v 0 / v 1*(v 1 / v 3) := by
      rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (w573381 1)]
    unfold w563421 lam
    rw [eg, hL226, w569940 D hg, w329352 D hg hk, map_div₀,
      Valuation.map_neg, w.map_add_eq_of_lt_right hL126]
    exact (div_le_one₀ hp).2 hL126.le
  have hj' := w861240 D φ w503105 hc v' hv' ht' hd
  exact (w038267 D h w503105 v v' w573381 h0 h1 h3 ht).trans (max_le le_rfl hj')
theorem w028472 {a j w083718 t c: Γ} (hj: j ≤ max w083718 (max 1 t))
    (hA: a^2*w083718^14 ≤ c) (hT: a^2*t^14 ≤ c) (ha: a^2 ≤ c) :
    a^2*j^14 ≤ c := by
  rcases le_max_iff.1 hj with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hA
  · rcases le_max_iff.1 h with h | h
    · exact (mul_le_mul' le_rfl (pow_le_one' h 14)).trans (by rw [mul_one]; exact ha)
    · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hT
end w217165
end TwoAdicBounds
end Arithmetic.FourTermFunctionFields
end
end
