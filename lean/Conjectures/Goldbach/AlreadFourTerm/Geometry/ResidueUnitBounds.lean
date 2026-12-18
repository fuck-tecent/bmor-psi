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

/- P.M62575 · FourTermFunctionFields.NeZeroIffExistsUnzeroCoe -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w389668
theorem w214285 {γ γ' : Γ} (h: γ ≠ 0) (h' : γ' ≠ 0) (hl: logLeNatAbs γ = logLeNatAbs γ') (ho: primrecSucc γ = primrecSucc γ') :
    γ = γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho
theorem w686263 {γ γ' : Γ} (h: γ ≠ 0) (h' : γ' ≠ 0) (hl: logLeNatAbs γ = logLeNatAbs γ') (hle: γ ≤ γ') :
    primrecSucc γ' ≤ primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe] at hle
  have := Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_le_neg h2
theorem flat {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof p K F D) (g: F) (hg: g ≠ 0) (hle: ∀ d, S.w d g ≤ S.finsuppStrictBound g) :
    ∀ d, S.w d g = S.finsuppStrictBound g := by
  have h0: ∀ d, 0 ≤ primrecSucc (S.w d g) := fun d => by
    have := w686263 ((S.w d).ne_zero_iff.mpr hg) (S.finsuppStrictBound.ne_zero_iff.mpr hg) (S.size d g) (hle d)
    rw [S.hPrimrecSuccEqZero] at this
    exact this
  have hz: ∀ d, primrecSucc (S.w d g) = 0 := by
    intro d
    have hs := S.sum g
    have hfin := S.fin g
    rw [finsum_eq_sum _ hfin] at hs
    by_contra hL0
    have hmem: d ∈ hfin.toFinset := by simpa using hL0
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp hs d hmem
    exact hL0 this
  intro d
  exact w214285 ((S.w d).ne_zero_iff.mpr hg) (S.finsuppStrictBound.ne_zero_iff.mpr hg) (S.size d g)
    (by rw [hz, S.hPrimrecSuccEqZero])
theorem w115317 {γ γ' : Γ} (h: γ ≠ 0) (h' : γ' ≠ 0) (hl: logLeNatAbs γ = logLeNatAbs γ') (hlt: γ < γ') :
    primrecSucc γ' < primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_lt_coe] at hlt
  have := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_lt_neg h2
theorem w341389 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) (g: F) (hg1: S.finsuppStrictBound g ≤ 1)
    (hc: ∀ c: K, ¬ S.finsuppStrictBound (g - algebraMap K F c) < 1) :
    (∃ d, primrecSucc (S.w d g) < 0) ∧ ∃ d, 0 < primrecSucc (S.w d g) := by
  have hg: g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have hL94: ∃ d, primrecSucc (S.w d g) < 0 := by
    by_contra hno
    push Not at hno
    have hreg: ∀ d, S.w d g ≤ 1 := by
      intro d
      by_contra hgt
      push Not at hgt
      have := w115317 (S.finsuppStrictBound.ne_zero_iff.mpr hg) ((S.w d).ne_zero_iff.mpr hg)
        (S.size d g).symm (lt_of_le_of_lt hg1 hgt)
      rw [S.hPrimrecSuccEqZero] at this
      exact absurd (hno d) (not_le.mpr this)
    obtain ⟨c, hc'⟩ := S.regular g hreg
    exact hc c hc'
  refine ⟨hL94, ?_⟩
  obtain ⟨d0, w579870⟩ := hL94
  by_contra hno
  push Not at hno
  have hs := S.sum g
  have hfin := S.fin g
  rw [finsum_eq_sum _ hfin] at hs
  have hmem: d0 ∈ hfin.toFinset := by simpa using w579870.ne
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hno i)).mp hs d0 hmem
  exact w579870.ne this
theorem w251392 {F: Type} [Field F] (w: Valuation F Γ) {a b: F} (hb: b ≠ 0)
    (h: w a < w b): w (a / b) < 1 := by
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))]
  exact h
theorem w713560 {K F: Type} [Field K] [Field F] [Algebra K F] (w: Valuation F Γ)
    {a b: F} (h: w (a+b) < w a): w (b / a - algebraMap K F (-1)) < 1 := by
  have ha: a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have e: b / a - algebraMap K F (-1) = (a+b) / a := by
    rw [map_neg, map_one]
    field_simp
    ring
  rw [e]
  exact w251392 w ha h
theorem w433769 {K F: Type} [Field K] [Field F] [Algebra K F] (w: Valuation F Γ)
    {a b: F} (ha: a ≠ 0) (h: w b < w a): w (b / a - algebraMap K F 0) < 1 := by
  rw [map_zero, sub_zero]
  exact w251392 w ha h
theorem w336939 {K F: Type} [Field K] [Field F] [Algebra K F] (w: Valuation F Γ)
    {a: F} (ha: a ≠ 0): w (a / a - algebraMap K F 1) < 1 := by
  rw [map_one, div_self ha, sub_self, map_zero]
  exact zero_lt_one
theorem w834745 {F: Type} [Field F] (w: Valuation F Γ) {a b A B: F} (ha: w a ≤ 1)
    (hb: w b = 1) (hA: w (a - A) < 1) (hB: w (b - B) < 1): w (a / b - A / B) < 1 := by
  have hB1: w B = 1 := by
    have h := Valuation.map_sub_eq_of_lt_left w (x := b) (y := b - B) (by rw [hb]; exact hB)
    rwa [sub_sub_cancel, hb] at h
  have hA1: w A ≤ 1 := by
    have h := Valuation.map_sub w a (a - A)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le ha hA.le)
  have hL7: b ≠ 0 := by
    rw [← w.ne_zero_iff, hb]
    exact one_ne_zero
  have hB0: B ≠ 0 := by
    rw [← w.ne_zero_iff, hB1]
    exact one_ne_zero
  have e: a / b - A / B = (B*(a - A) - A*(b - B)) / (b*B) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hb, hB1, mul_one, div_one]
  apply Valuation.map_sub_lt
  · rw [map_mul, hB1, one_mul]
    exact hA
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hA1) hB
theorem w115243 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL2: w526652 u S Θ) (hT: w749538 u S Θ) (hM: MatrixAlgCondition u S) :
    S.finsuppStrictBound (u 1 / u 3) = 1 ∧ (∀ c: K, ¬ S.finsuppStrictBound ((u 1 / u 3) - algebraMap K F c) < 1) ∧
    ∀ d, (S.w d (u 1) < S.w d (u 3) ↔ S.w d (u 1 / u 3) < 1) ∧ (S.w d (u 3) < S.w d (u 1) ↔ 1 < S.w
      d (u 1 / u 3)) := by
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    exact h
  have hle: ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have hL3: S.finsuppStrictBound (u 0+u 1) < maxCoordinateValuation S.finsuppStrictBound u := hN.2.2.2.2.2.1.2.1
  have h23: S.finsuppStrictBound (u 2+u 3) < maxCoordinateValuation S.finsuppStrictBound u := by
    have e: u 2+u 3 = -(u 0+u 1) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact hL3
  have hL47: S.finsuppStrictBound (u 1+u 0) < maxCoordinateValuation S.finsuppStrictBound u := by rw [add_comm]; exact hL3
  have h32: S.finsuppStrictBound (u 3+u 2) < maxCoordinateValuation S.finsuppStrictBound u := by rw [add_comm]; exact h23
  have pair: ∀ a b: F, S.finsuppStrictBound (a+b) < maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound a = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound b = maxCoordinateValuation S.finsuppStrictBound u := by
    intro a b hab ha
    have h := Valuation.map_sub_eq_of_lt_right S.finsuppStrictBound (x := a+b) (y := a) (by rw [ha]; exact hab)
    rwa [add_sub_cancel_left, ha] at h
  have h13: S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    by_contra hL115
    have H: (S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 1) < maxCoordinateValuation S.finsuppStrictBound u) ∨
        (S.finsuppStrictBound (u 2) < maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 3) < maxCoordinateValuation S.finsuppStrictBound u) := by
      rcases (hle 1).lt_or_eq with h1 | h1
      · left
        refine ⟨?_, h1⟩
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ hL3 h0) h1.ne
      · rcases (hle 3).lt_or_eq with h3 | h3
        · right
          refine ⟨?_, h3⟩
          rcases (hle 2).lt_or_eq with h2 | h2
          · exact h2
          · exact absurd (pair _ _ h23 h2) h3.ne
        · exact absurd (h1.trans h3.symm) hL115
    obtain ⟨i, j, hi, hj⟩ := hM
    obtain ⟨c, hc⟩ : ∃ c: K, S.finsuppStrictBound (u j / u i - algebraMap K F c) < 1 := by
      rcases H with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hi (ne_of_lt ha)
        | exact absurd hi (ne_of_lt hb)
        | exact ⟨1, w336939 S.finsuppStrictBound (hu.ne _)⟩
        | exact ⟨-1, w713560 S.finsuppStrictBound (lt_of_lt_of_eq hL3 hi.symm)⟩
        | exact ⟨-1, w713560 S.finsuppStrictBound (lt_of_lt_of_eq hL47 hi.symm)⟩
        | exact ⟨-1, w713560 S.finsuppStrictBound (lt_of_lt_of_eq h23 hi.symm)⟩
        | exact ⟨-1, w713560 S.finsuppStrictBound (lt_of_lt_of_eq h32 hi.symm)⟩
        | exact ⟨0, w433769 S.finsuppStrictBound (hu.ne _) (lt_of_lt_of_eq ha hi.symm)⟩
        | exact ⟨0, w433769 S.finsuppStrictBound (hu.ne _) (lt_of_lt_of_eq hb hi.symm)⟩
    exact hj c hc
  have hpos: ∀ i, S.finsuppStrictBound (u i) ≠ 0 := fun i => (S.finsuppStrictBound.ne_zero_iff).mpr (hu.ne i)
  have h1: S.finsuppStrictBound (u 1 / u 3) = 1 := by
    rw [map_div₀, h13, div_self (hpos 3)]
  have hL27: S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := by
    rcases (hle 3).lt_or_eq with h3 | h3
    · exfalso
      have hL93: S.finsuppStrictBound (u 1) < maxCoordinateValuation S.finsuppStrictBound u := h13 ▸ h3
      have h0: S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u := by
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ hL3 h0) hL93.ne
      have h2: S.finsuppStrictBound (u 2) < maxCoordinateValuation S.finsuppStrictBound u := by
        rcases (hle 2).lt_or_eq with h2 | h2
        · exact h2
        · exact absurd (pair _ _ h23 h2) h3.ne
      obtain ⟨k, -, hk⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (u i))
      have hk' : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u k) := hk
      fin_cases k
      · exact absurd hk' (ne_of_gt h0)
      · exact absurd hk' (ne_of_gt hL93)
      · exact absurd hk' (ne_of_gt h2)
      · exact absurd hk' (ne_of_gt h3)
    · exact h3
  have hL106: 0 < maxCoordinateValuation S.finsuppStrictBound u := by
    rw [← hL27]
    exact zero_lt_iff.mpr (hpos 3)
  refine ⟨h1, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, j, hi, hj⟩ := hM
    have e0: S.finsuppStrictBound (u 0 / u 3 - algebraMap K F (-c)) < 1 := by
      have e: u 0 / u 3 - algebraMap K F (-c) =
          (u 0+u 1) / u 3 - (u 1 / u 3 - algebraMap K F c) := by
        rw [map_neg]
        ring
      rw [e]
      exact Valuation.map_sub_lt S.finsuppStrictBound
        (w251392 S.finsuppStrictBound (hu.ne 3) (lt_of_lt_of_eq hL3 hL27.symm)) hc
    have e2: S.finsuppStrictBound (u 2 / u 3 - algebraMap K F (-1)) < 1 :=
      w713560 S.finsuppStrictBound (lt_of_lt_of_eq h32 hL27.symm)
    have w694113: S.finsuppStrictBound (u 3 / u 3 - algebraMap K F 1) < 1 := w336939 S.finsuppStrictBound (hu.ne 3)
    have hk: ∀ k, ∃ e: K, S.finsuppStrictBound (u k / u 3 - algebraMap K F e) < 1 := by
      intro k
      fin_cases k
      exacts [⟨-c, e0⟩, ⟨c, hc⟩, ⟨-1, e2⟩, ⟨1, w694113⟩]
    obtain ⟨hL98, w429416⟩ := hk i
    obtain ⟨hL132, w977828⟩ := hk j
    have ha: S.finsuppStrictBound (u j / u 3) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (hpos 3)), hL27]
      exact hle j
    have hb: S.finsuppStrictBound (u i / u 3) = 1 := by
      rw [map_div₀, hi, hL27, div_self hL106.ne']
    have hq := w834745 S.finsuppStrictBound ha hb w977828 w429416
    apply hj (hL132 / hL98)
    have e: u j / u i = u j / u 3 / (u i / u 3) := by
      have := hu.ne 3
      have := hu.ne i
      field_simp
    rw [e, map_div₀]
    exact hq
  · intro d
    have hp: 0 < S.w d (u 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr (hu.ne 3))
    rw [map_div₀, div_lt_one₀ hp, one_lt_div₀ hp]
    exact ⟨Iff.rfl, Iff.rfl⟩
theorem w112051 {γ γ' : Γ} (h: γ ≠ 0) (h0: primrecSucc γ = 0) (hl: logLeNatAbs γ' = logLeNatAbs γ)
    (hlt: γ < 1): γ' < 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rcases eq_or_ne γ' 0 with rfl | h'
  · exact WithZero.zero_lt_coe 1
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl h0
  rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hlt ⊢
  have ha := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  apply Multiplicative.toAdd_lt.mp
  apply Prod.Lex.lt_iff.mpr
  simp only [toAdd_one] at ha ⊢
  left
  rcases ha with h1 | ⟨h1, h2⟩
  · rw [hl]; exact h1
  · exfalso
    rw [h0] at h2
    exact lt_irrefl _ h2
theorem w520538 {F: Type} [Field F] (w: Valuation F Γ) {a b: F} (hb: b ≠ 0)
    (h: w ((a+b) / b) < 1): w a = w b := by
  have hb' : (0: Γ) < w b := zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)
  rw [Valuation.map_div, div_lt_one₀ hb'] at h
  have e: a = (a+b) + -b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]
theorem w539590 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hL3: w (u 0) = w (u 1)) (h23: w (u 2) = w (u 3)): w859662 w u = u := by
  simp [w859662, hL3, h23]
theorem w573837 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hL3: w (u 0) = w (u 1)) (h23: w (u 2) = w (u 3)): maxCoordinateValuation w u = max (w (u 1)) (w (u 3)) := by
  simp only [maxCoordinateValuation]
  rw [show (Finset.univ: Finset (Fin 4)) = {0, 1, 2, 3} by rfl]
  simp [Finset.sup_insert, hL3, h23]
theorem w154357 (a b Y m: Γ) (hb: b ≠ 0) (hm: m ≠ 0) :
    a*a*Y^4 / (b*m)^2*(a / b)^2*m^2 = (a / b*Y)^4 := by
  field_simp
theorem w333801 (b Y m: Γ) (hb: b ≠ 0) (hm: m ≠ 0) :
    b*b*Y^4 / (b*m)^2*m^2 = Y^4 := by
  field_simp
theorem w461930 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (h3: u 3 ≠ 0)
    (hL3: w (u 0) = w (u 1)) (h23: w (u 2) = w (u 3)) :
    w680947 D w δ u*w (u 1 / u 3)^2*max 1 (w (u 1 / u 3))^2 =
        w (-(u 1 / u 3*w281531 D δ u 0))^4 ∧
      w680947 D w δ (existsFrameFlat u)*max 1 (w (u 1 / u 3))^2 = w (w281531 D δ (existsFrameFlat u) 0)^4 := by
  have hb: w (u 3) ≠ 0 := w.ne_zero_iff.mpr h3
  have hb' : (0: Γ) < w (u 3) := zero_lt_iff.mpr hb
  have hn: maxCoordinateValuation w u = w (u 3)*max 1 (w (u 1 / u 3)) := by
    rw [w573837 w u hL3 h23, Valuation.map_div]
    rcases le_total (w (u 1)) (w (u 3)) with h | h
    · rw [max_eq_right h, max_eq_left ((div_le_one₀ hb').mpr h), mul_one]
    · rw [max_eq_left h, max_eq_right ((one_le_div₀ hb').mpr h)]
      field_simp
  have hna: maxCoordinateValuation w (existsFrameFlat u) = maxCoordinateValuation w u := by
    rw [w573837 w u hL3 h23,
      w573837 w (existsFrameFlat u) (by simpa [existsFrameFlat] using h23) (by simpa [existsFrameFlat] using hL3)]
    simp [existsFrameFlat, max_comm]
  have hs' : w859662 w (existsFrameFlat u) = existsFrameFlat u :=
    w539590 w (existsFrameFlat u) (by simpa [existsFrameFlat] using h23) (by simpa [existsFrameFlat] using hL3)
  have hc: ¬ w (existsFrameFlat u 0) < w (existsFrameFlat u 1) := by simp [existsFrameFlat, h23]
  have ha0: existsFrameFlat u 0 = u 2 := rfl
  have hL120: existsFrameFlat u 1 = u 3 := rfl
  generalize w424745: max 1 (w (u 1 / u 3)) = m at hn
  have hm: m ≠ 0 := by
    rw [← w424745]
    exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  refine ⟨?_, ?_⟩
  · simp only [w680947, w822701, w539590 w u hL3 h23, hL3, lt_irrefl, ite_false, hn]
    simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, Valuation.map_div, hL3]
    exact w154357 _ _ _ _ hb hm
  · simp only [w680947, w822701, hs', hc, ite_false, hna, hn]
    rw [ha0, hL120]
    simp only [Valuation.map_mul, Valuation.map_pow, h23]
    exact w333801 _ _ _ hb hm
theorem w697005 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL2: w526652 u S Θ) (hT: w749538 u S Θ) (hM: MatrixAlgCondition u S) :
    w680947 D S.finsuppStrictBound S.δ0 u = S.finsuppStrictBound (-(u 1 / u 3*w281531 D S.δ0 u 0))^4 ∧ w680947 D S.finsuppStrictBound S.δ0 (existsFrameFlat u) = S.finsuppStrictBound
      (w281531 D S.δ0 (existsFrameFlat u) 0)^4 ∧
    ∀ d, w680947 D (S.w d) (S.δ d) u*S.w d (u 1 / u 3)^2*max 1 (S.w d (u 1 / u 3))^2 = S.w d (-(u
      1 / u 3*w281531 D (S.δ d) u 0))^4 ∧
      w680947 D (S.w d) (S.δ d) (existsFrameFlat u)*max 1 (S.w d (u 1 / u 3))^2 = S.w d (w281531 D (S.δ d) (existsFrameFlat
        u) 0)^4 := by
  have hA := (w115243 hu S hN hL2 hT hM).1
  have hL0 := hu.ne
  have h4: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hL151: u 2+u 3 = -(u 0+u 1) := by linear_combination h4
  have hoff: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hlt: S.finsuppStrictBound (u 0+u 1) < maxCoordinateValuation S.finsuppStrictBound u := hN.2.2.2.2.2.1.2.1
  have h13: S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    rw [Valuation.map_div, div_eq_one_iff_eq (S.finsuppStrictBound.ne_zero_iff.mpr (hL0 3))] at hA
    exact hA
  have hc0: S.finsuppStrictBound (u 0+u 1) < S.finsuppStrictBound (u 1) := by
    by_contra hc
    rw [not_lt] at hc
    have hL37: S.finsuppStrictBound (u 1) < maxCoordinateValuation S.finsuppStrictBound u := lt_of_le_of_lt hc hlt
    have w586492: S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u := by
      have e: u 0 = (u 0+u 1) - u 1 := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.finsuppStrictBound _ _) (max_lt hlt hL37)
    have g2: S.finsuppStrictBound (u 2) < maxCoordinateValuation S.finsuppStrictBound u := by
      have e: u 2 = -(u 0+u 1) - u 3 := by linear_combination h4
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.finsuppStrictBound _ _)
        (max_lt (by rwa [Valuation.map_neg]) (h13 ▸ hL37))
    have w731638: S.finsuppStrictBound (u 3) < maxCoordinateValuation S.finsuppStrictBound u := h13 ▸ hL37
    have hL114: ∀ i, S.finsuppStrictBound (u i) < maxCoordinateValuation S.finsuppStrictBound u := by
      intro i
      fin_cases i
      · exact w586492
      · exact hL37
      · exact g2
      · exact w731638
    exact lt_irrefl _ ((Finset.sup_lt_iff (lt_of_le_of_lt bot_le hlt)).mpr fun i _ => hL114 i)
  have hL86: S.finsuppStrictBound ((u 0+u 1) / u 1) < 1 := by
    rw [Valuation.map_div, div_lt_one₀ (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr (hL0 1)))]
    exact hc0
  have hL88: S.finsuppStrictBound ((u 2+u 3) / u 3) < 1 := by
    rw [hL151, Valuation.map_div, Valuation.map_neg,
      div_lt_one₀ (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr (hL0 3))), ← h13]
    exact hc0
  have hd: ∀ d, S.w d ((u 0+u 1) / u 1) < 1 ∧ S.w d ((u 2+u 3) / u 3) < 1 := fun d =>
    ⟨w112051 (S.finsuppStrictBound.ne_zero_iff.mpr (div_ne_zero hoff (hL0 1))) (S.hPrimrecSuccEqZero _)
        (S.size d _) hL86,
      w112051 (S.finsuppStrictBound.ne_zero_iff.mpr (div_ne_zero (hu.off 2 3 (by decide)) (hL0 3)))
        (S.hPrimrecSuccEqZero _) (S.size d _) hL88⟩
  have e0 := w461930 (D := D) S.finsuppStrictBound S.δ0 u (hL0 3) (w520538 S.finsuppStrictBound (hL0 1) hL86)
    (w520538 S.finsuppStrictBound (hL0 3) hL88)
  rw [hA] at e0
  refine ⟨?_, ?_, fun d => w461930 (D := D) (S.w d) (S.δ d) u (hL0 3)
    (w520538 _ (hL0 1) (hd d).1) (w520538 _ (hL0 3) (hd d).2)⟩
  · simpa using e0.1
  · simpa using e0.2
theorem w498377 {F: Type} [Field F] (w: Valuation F Γ) {Θ: Γ} {y z: F}
    (hy: w y^2 < Θ) (hz: w z^2 < Θ): w (y+z)^2 < Θ := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add y z) 2) ?_
  rcases max_choice (w y) (w z) with h | h <;> rw [h] <;> assumption
theorem w350049 {F: Type} [Field F] (w: Valuation F Γ) {Θ: Γ} {y z: F}
    (hy: w y^2 < Θ) (hz: w z^2 < Θ): w (y - z)^2 < Θ := by
  rw [sub_eq_add_neg]
  exact w498377 w hy (by rwa [Valuation.map_neg])
theorem w966031 {F: Type} [Field F] (w: Valuation F Γ) {Θ: Γ} {y z: F}
    (hy: w y^2 < Θ) (hz: w z ≤ 1): w (y*z)^2 < Θ := by
  rw [map_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_of_le_one_right zero_le hz) 2) hy
theorem w846194 {F: Type} [Field F] (w: Valuation F Γ) {Θ: Γ} {y: F}
    (hy: w y^2 < Θ) (hΘ: Θ < 1): w y < 1 :=
  (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).mp (hy.trans hΘ)
theorem w043576 {x Θ t: Γ} (hL11: Θ ≠ 0) (hL6: Θ < 1) (ht: t < 1)
    (hx: x^7 ≤ max (t^7*Θ^4) (Θ^7)): x^2 < Θ := by
  have hpos: 0 < Θ := zero_lt_iff.mpr hL11
  by_contra hc
  push Not at hc
  have h1: Θ^7 ≤ max (t^7*Θ^4) (Θ^7)^2 := by
    calc Θ^7 ≤ (x^2)^7 := pow_le_pow_left₀ zero_le hc 7
      _ = (x^7)^2 := by rw [← pow_mul, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ zero_le hx 2
  rcases max_choice (t^7*Θ^4) (Θ^7) with h | h <;> rw [h] at h1
  · have hL145: t^14*Θ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le hL6.le) (pow_lt_one₀ zero_le ht (by norm_num))
    have e: (t^7*Θ^4)^2 = (t^14*Θ)*Θ^7 := by
      rw [mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul]
    rw [e] at h1
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left (pow_pos hpos 7) hL145))
  · rw [← pow_mul] at h1
    exact absurd h1 (not_le.mpr (pow_lt_pow_right_of_lt_one₀ hpos hL6 (by norm_num)))
theorem w875050 {F: Type} [Field F] (w: Valuation F Γ) {N: Γ} {a c: F}
    (hc: w c ≤ N) (hs: w (a+c) < N): w a = N → w c = N := by
  intro h
  by_contra hc'
  have hlt: w c < w a := h ▸ lt_of_le_of_ne hc hc'
  rw [w.map_add_eq_of_lt_left hlt, h] at hs
  exact lt_irrefl _ hs
theorem w557566 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (b x: F) (hx: x ≠ 0) (hL5: D x ≠ 0) (hbx: b - x ≠ 0) :
    D b / (D x / x) = b+D ((b - x) / x) / ((b - x) / x) / (D x / x)*(b - x) := by
  rw [Derivation.leibniz_div, map_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w631010 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (b x t: F) (hx: x ≠ 0) (hL5: D x ≠ 0) (hβ: D b / (D x / x) = b+t*(b - x)) :
    D (D b / (D x / x)) / (D x / x) =
      D b / (D x / x)+D t / (D x / x)*(b - x)+t*(D b / (D x / x) - x) := by
  have e: D (D b / (D x / x)) = D (b+t*(b - x)) := by rw [hβ]
  rw [e, map_add, Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w156054 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL2: w526652 u S Θ) (hT: w749538 u S Θ) (hM: MatrixAlgCondition u S) :
    S.finsuppStrictBound ((u 0+u 1) / u 3)^2 < Θ ∧ S.finsuppStrictBound (w563421 D u)^2 < Θ ∧ S.finsuppStrictBound (D ((u 0+u 1) / u 3) / lam D
      u)^2 < Θ ∧
    S.finsuppStrictBound (D (D ((u 0+u 1) / u 3) / lam D u) / lam D u)^2 < Θ := by
  obtain ⟨hx1, -, -⟩ := w115243 hu S hN hL2 hT hM
  unfold w582286 at hN
  obtain ⟨hL56, -, hL11, -, w155282, w313416, -⟩ := hN
  unfold LevelSeven.One at w313416
  obtain ⟨hL, hlt, hH, -⟩ := w313416
  have hL0 := hu.ne
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL6: Θ < 1 := w155282
  have hpos: 0 < Θ := zero_lt_iff.mpr hL11
  have hle: ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have h23: S.finsuppStrictBound (u 2+u 3) < maxCoordinateValuation S.finsuppStrictBound u := by
    have hs := hu.eq
    rw [Fin.sum_univ_four] at hs
    have: u 2+u 3 = -(u 0+u 1) := by linear_combination hs
    rw [this, Valuation.map_neg]
    exact hlt
  have hL60: S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq ((S.finsuppStrictBound.ne_zero_iff).mpr (hL0 3))).mp hx1
  have w456038: S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (u i))
    have hk' : S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := hk.symm
    fin_cases k
    · exact w875050 S.finsuppStrictBound (hle 1) hlt hk'
    · exact hk'
    · exact hL60.trans (w875050 S.finsuppStrictBound (hle 3) h23 hk')
    · exact hL60.trans hk'
  have hL42: S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u :=
    w875050 S.finsuppStrictBound (hle 0) (by rwa [add_comm]) w456038
  have w303567: S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := hL60.symm.trans w456038
  have w475049: S.finsuppStrictBound (u 2) = maxCoordinateValuation S.finsuppStrictBound u :=
    w875050 S.finsuppStrictBound (hle 2) (by rwa [add_comm]) w303567
  have hL45: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := w456038 ▸ (S.finsuppStrictBound.ne_zero_iff).mpr (hL0 1)
  have hL13: w859662 S.finsuppStrictBound u = u := by
    unfold w859662
    simp [hL42, w456038, w475049, w303567]
  rw [hL13] at hL hH
  unfold SubDegLowFlagData at hH
  obtain ⟨-, w616095, w400511, -, -⟩ := hH w303567
  have hb: S.finsuppStrictBound ((u 0+u 1) / u 3)^2 < Θ := w043576 hL11 hL6 h2 w616095
  have hL138: S.finsuppStrictBound (u 0 / u 1) = 1 := by rw [map_div₀, hL42, w456038, div_self hL45]
  have htA: S.finsuppStrictBound (w563421 D u)^2 < Θ := by
    rw [map_mul, hL138, one_mul, map_pow, hx1, one_pow, div_one] at w400511
    exact w043576 hL11 hL6 h2 w400511
  have hL12: lam D u = D (u 1 / u 3) / (u 1 / u 3) := rfl
  have hL95: u 1 / u 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hL139: lam D u ≠ 0 := fun h => hL56 (by rw [← hL, h, map_zero])
  have hDX: D (u 1 / u 3) ≠ 0 := by
    intro h
    apply hL139
    rw [hL12, h, zero_div]
  have hb1: S.finsuppStrictBound ((u 0+u 1) / u 3) < 1 := w846194 S.finsuppStrictBound hb hL6
  have hL142: S.finsuppStrictBound (w563421 D u) < 1 := w846194 S.finsuppStrictBound htA hL6
  have hbx: (u 0+u 1) / u 3 - u 1 / u 3 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, hx1] at hb1
    exact lt_irrefl _ hb1
  have hL76: S.finsuppStrictBound ((u 0+u 1) / u 3 - u 1 / u 3) ≤ 1 :=
    (S.finsuppStrictBound.map_sub _ _).trans (max_le hb1.le hx1.le)
  have hq: u 0 / u 1 = ((u 0+u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
    field_simp [hL0 1, hL0 3]
    ring
  have hL104: w563421 D u = D (((u 0+u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) /
      (((u 0+u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) / (D (u 1 / u 3) / (u 1 / u 3)) := by
    unfold w563421 subringIdentity lam subringIdentity
    rw [hq]
  have hL75: D ((u 0+u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) =
      (u 0+u 1) / u 3+w563421 D u*((u 0+u 1) / u 3 - u 1 / u 3) := by
    rw [hL104]
    exact w557566 D _ _ hL95 hDX hbx
  have hβ: S.finsuppStrictBound (D ((u 0+u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)))^2 < Θ := by
    rw [hL75]
    exact w498377 S.finsuppStrictBound hb (w966031 S.finsuppStrictBound htA hL76)
  have hL19: S.finsuppStrictBound (D ((u 0+u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) - u 1 / u 3) ≤ 1 :=
    (S.finsuppStrictBound.map_sub _ _).trans (max_le (w846194 S.finsuppStrictBound hβ hL6).le hx1.le)
  have hL102: S.finsuppStrictBound (v930430 D u 1)^2 < Θ := by
    have hz := hL2.1
    unfold w476996 at hz
    rw [if_pos (w475049.trans w303567.symm), hL13] at hz
    unfold w574720 at hz
    rw [if_neg (by rw [hL42, w456038]; exact lt_irrefl _)] at hz
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hL42, w456038, w475049, w303567, mul_comm,
      mul_div_assoc, ← pow_three', div_self (pow_ne_zero 3 hL45), mul_one] at hz
    have hsq: (S.finsuppStrictBound (v930430 D u 1)^2)^2 ≤ (S.finsuppStrictBound 2^2*Θ)^2 := by
      rw [← pow_mul, mul_pow, ← pow_mul]
      exact hz
    have := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
    exact lt_of_le_of_lt this (mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le h2 two_ne_zero))
  have hL124: D (w563421 D u) / (D (u 1 / u 3) / (u 1 / u 3)) = v930430 D u 1 - w563421 D u - w563421 D u^2 := by
    unfold v930430
    rw [hL12]
    ring
  have hL127: S.finsuppStrictBound (D (w563421 D u) / (D (u 1 / u 3) / (u 1 / u 3)))^2 < Θ := by
    rw [hL124, pow_two (w563421 D u)]
    exact w350049 S.finsuppStrictBound (w350049 S.finsuppStrictBound hL102 htA) (w966031 S.finsuppStrictBound htA hL142.le)
  rw [hL12]
  refine ⟨hb, htA, hβ, ?_⟩
  rw [w631010 D _ _ _ hL95 hDX hL75]
  exact w498377 S.finsuppStrictBound (w498377 S.finsuppStrictBound hβ (w966031 S.finsuppStrictBound hL127 hL76))
    (w966031 S.finsuppStrictBound htA hL19)
theorem w521723 {w187560 t m Θ Y: Γ} (w503105: w187560 ≠ 0) (ht: t ≤ w187560*m) (hm: m^2 < Θ)
    (hY: w187560^4*Θ^2 ≤ Y): t^4 < Y := by
  calc t^4 ≤ (w187560*m)^4 := pow_le_pow_left₀ zero_le ht 4
    _ = w187560^4*(m^2)^2 := by rw [mul_pow, ← pow_mul]
    _ < w187560^4*Θ^2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hm zero_le two_ne_zero)
          (pow_pos (zero_lt_iff.mpr w503105) 4)
    _ ≤ Y := hY
theorem w269719 {a c Θ: Γ} (ha: a^2 < Θ) (hc: c^2 < Θ): max a c^2 < Θ := by
  rcases le_total a c with h | h
  · rw [max_eq_right h]; exact hc
  · rw [max_eq_left h]; exact ha
theorem w833897 {a Θ: Γ} (ha: a^2 < Θ) (hΘ: Θ < 1): a < 1 := by
  by_contra hc
  push Not at hc
  exact absurd (lt_of_le_of_lt (one_le_pow₀ hc) (ha.trans hΘ)) (lt_irrefl _)
theorem w639074 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x b l β: F) (hx: x ≠ 0) (hbx: b - x ≠ 0) (hl: l ≠ 0) (hL5: D x = l*x)
    (hL16: D b = l*β): subringIdentity D ((b - x) / x) / l = (β - b) / (b - x) := by
  simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul, map_sub, hL5, hL16]
  field_simp
  ring
theorem w966807 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x b l β y: F) (hbx: b - x ≠ 0) (hl: l ≠ 0) (hL5: D x = l*x) (hL16: D b = l*β)
    (hL31: D β = l*y) :
    D ((β - b) / (b - x)) / l = ((y - β)*(b - x) - (β - b)*(β - x)) / (b - x)^2 := by
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, hL5, hL16, hL31]
  field_simp
theorem w115388 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL2: w526652 u S Θ) (hT: w749538 u S Θ) (hM: MatrixAlgCondition u S) :
    ∀ d, S.finsuppStrictBound ((-(u 1 / u 3*w281531 D (S.δ d) u 0)) - (-(u 1 / u 3*w281531 D S.δ0 u 0)))^4 < w580876 D S.finsuppStrictBound
      S.δ0 u ∧
    S.finsuppStrictBound ((2*(u 1*nonnegativeMaxNonnegative D (S.δ d) u / lam D u)) - (2*(u 1*nonnegativeMaxNonnegative D S.δ0 u / lam D u)))^4 < w580876 D
      S.finsuppStrictBound S.δ0 u := by
  intro d
  have hL0 := hu.ne
  have h1: u 1 ≠ 0 := hL0 1
  have h3: u 3 ≠ 0 := hL0 3
  have hL3: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hL29: (2: F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  obtain ⟨hx1, -, -⟩ := w115243 hu S hN hL2 hT hM
  obtain ⟨hb, htA, hβ, hy⟩ := w156054 hu S hN hL2 hT hM
  obtain ⟨φ, hφ⟩ := S.compat d
  have he: ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ*D g) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound g := by
    intro g
    have := hφ g
    simpa using this
  have w503105: S.finsuppStrictBound (2: F) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hL29
  have hL81: S.finsuppStrictBound (2: F) < 1 := by
    have := S.small
    simpa using this
  have hL6: Θ < 1 := hN.2.2.2.2.1
  have hx0: u 1 / u 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hL5: D (u 1 / u 3) = lam D u*(u 1 / u 3) := by
    rw [lam, subringIdentity, div_mul_cancel₀ _ hx0]
  have hL74: max (max (S.finsuppStrictBound ((u 0+u 1) / u 3)) (S.finsuppStrictBound (w563421 D u)))
      (max (S.finsuppStrictBound (D ((u 0+u 1) / u 3) / lam D u))
        (S.finsuppStrictBound (D (D ((u 0+u 1) / u 3) / lam D u) / lam D u)))^2 < Θ :=
    w269719 (w269719 hb htA) (w269719 hβ hy)
  set m := max (max (S.finsuppStrictBound ((u 0+u 1) / u 3)) (S.finsuppStrictBound (w563421 D u)))
      (max (S.finsuppStrictBound (D ((u 0+u 1) / u 3) / lam D u))
        (S.finsuppStrictBound (D (D ((u 0+u 1) / u 3) / lam D u) / lam D u))) with hm
  have hL77: S.finsuppStrictBound ((u 0+u 1) / u 3) ≤ m := le_max_of_le_left (le_max_left _ _)
  have htm: S.finsuppStrictBound (w563421 D u) ≤ m := le_max_of_le_left (le_max_right _ _)
  have hL51: S.finsuppStrictBound (D ((u 0+u 1) / u 3) / lam D u) ≤ m := le_max_of_le_right (le_max_left _ _)
  have hL147: S.finsuppStrictBound (D (D ((u 0+u 1) / u 3) / lam D u) / lam D u) ≤ m :=
    le_max_of_le_right (le_max_right _ _)
  have hb1 := w833897 hb hL6
  have hL19 := w833897 hβ hL6
  have hTm: S.finsuppStrictBound (D (w563421 D u) / lam D u) ≤ m := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have hbx: S.finsuppStrictBound ((u 0+u 1) / u 3 - u 1 / u 3) = 1 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hx1]; exact hb1)]
      exact hx1
    have hL91: (u 0+u 1) / u 3 - u 1 / u 3 ≠ 0 := by
      intro h
      rw [h, map_zero] at hbx
      exact zero_ne_one hbx
    have hL16: D ((u 0+u 1) / u 3) = lam D u*(D ((u 0+u 1) / u 3) / lam D u) := by
      rw [mul_div_assoc']
      exact (mul_div_cancel_left₀ _ hl).symm
    have hL31: D (D ((u 0+u 1) / u 3) / lam D u) =
        lam D u*(D (D ((u 0+u 1) / u 3) / lam D u) / lam D u) := by
      field_simp
    have hq: u 0 / u 1 = ((u 0+u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
      field_simp
      ring
    have hL119: w563421 D u = (D ((u 0+u 1) / u 3) / lam D u - (u 0+u 1) / u 3) /
        ((u 0+u 1) / u 3 - u 1 / u 3) := by
      rw [w563421, hq]
      exact w639074 D _ _ _ _ hx0 hL91 hl hL5 hL16
    rw [hL119, w966807 D _ _ _ _ _ hL91 hl hL5 hL16 hL31, map_div₀, map_pow, hbx, one_pow,
      div_one]
    apply Valuation.map_sub_le
    · rw [map_mul, hbx, mul_one]
      exact Valuation.map_sub_le _ hL147 hL51
    · rw [map_mul, ← mul_one m]
      exact mul_le_mul' (Valuation.map_sub_le _ hL51 hL77)
        (Valuation.map_sub_le _ hL19.le hx1.le)
  have hK: φ*D (w563421 D u) = φ*D (u 1 / u 3) / (u 1 / u 3)*(D (w563421 D u) / lam D u) := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [w563421, hl]
    · rw [hL5]
      field_simp
  refine ⟨w521723 w503105 ?_ hL74 hT.1, w521723 w503105 ?_ hL74 hT.1⟩
  · have w759487: (-(u 1 / u 3*w281531 D (S.δ d) u 0)) - (-(u 1 / u 3*w281531 D S.δ0 u 0)) =
        -(u 1 / u 3)*((S.δ d (w563421 D u) - S.δ0 (w563421 D u) - φ*D (w563421 D u)) -
          (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ*D (u 1 / u 3)) / (u 1 / u 3) *
            (D (w563421 D u) / lam D u)) := by
      simp only [w281531, zero_mul, add_zero]
      linear_combination (-(u 1 / u 3))*hK
    rw [w759487, map_mul, Valuation.map_neg, hx1, one_mul]
    apply Valuation.map_sub_le
    · exact (he _).trans (mul_le_mul' le_rfl htm)
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) hTm
  · rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have w759487: (2*(u 1*nonnegativeMaxNonnegative D (S.δ d) u / lam D u)) - (2*(u 1*nonnegativeMaxNonnegative D S.δ0 u / lam D u)) =
        (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ*D (u 1 / u 3)) / (u 1 / u 3) *
          (D ((u 0+u 1) / u 3) / lam D u) -
        (S.δ d ((u 0+u 1) / u 3) - S.δ0 ((u 0+u 1) / u 3) - φ*D ((u 0+u 1) / u 3)) := by
      simp only [nonnegativeMaxNonnegative, jjImpl, symbol]
      rw [hL5]
      field_simp
      ring
    rw [w759487]
    apply Valuation.map_sub_le
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) hL51
    · exact (he _).trans (mul_le_mul' le_rfl hL77)
theorem w041829 {a b: Γ} (h: a^2 < b): a^4 < b^2 := by
  have h' : (a^2)^2 < b^2 := pow_lt_pow_left₀ h zero_le two_ne_zero
  rwa [← pow_mul] at h'
theorem w307336 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (h1: u 1 ≠ 0) (h3: u 3 ≠ 0): lam D (existsFrameFlat u) = -lam D u := by
  have he: (existsFrameFlat u) 1 / (existsFrameFlat u) 3 = (u 1 / u 3)⁻¹ := by
    simp [existsFrameFlat, inv_div]
  simp only [lam, subringIdentity, he, Derivation.leibniz_inv, smul_eq_mul]
  field_simp
theorem w491080 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (hb: 1+(u 0+u 1) / u 3 ≠ 0) :
    w563421 D (existsFrameFlat u) = -(D ((u 0+u 1) / u 3) / lam D u) / (1+(u 0+u 1) / u 3) := by
  have h3 := hu.ne 3
  have hs: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23: (existsFrameFlat u) 0 / (existsFrameFlat u) 1 = -(1+(u 0+u 1) / u 3) := by
    simp only [existsFrameFlat]
    simp
    field_simp
    linear_combination hs
  rw [w563421, h23, w307336 (hu.ne 1) h3]
  have hb' : -(1+(u 0+u 1) / u 3) ≠ 0 := neg_ne_zero.mpr hb
  simp only [subringIdentity, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
  by_cases hl: lam D u = 0
  · simp [hl]
  · field_simp
theorem w962905 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL2: w526652 u S Θ) (hT: w749538 u S Θ) (hM: MatrixAlgCondition u S) :
    ∀ d, S.finsuppStrictBound ((w281531 D (S.δ d) (existsFrameFlat u) 0) - (w281531 D S.δ0 (existsFrameFlat u) 0))^4 < w580876 D S.finsuppStrictBound S.δ0 u := by
  intro d
  obtain ⟨hL99, -, hL61, w647467⟩ := w156054 hu S hN hL2 hT hM
  obtain ⟨-, -, hL11, -, w155282, -⟩ := hN
  have hL14 := hT.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hφ' : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ*D g) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound g := by
    intro g
    simpa using hφ g
  have hL160: S.finsuppStrictBound 2 ≤ 1 := by
    have := S.finsuppStrictBound.map_add 1 1
    rwa [one_add_one_eq_two, S.finsuppStrictBound.map_one, max_self] at this
  have hL89: S.finsuppStrictBound 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hL6: Θ ≤ 1 := w155282.le
  have hL55: ∀ a: Γ, a^2 < Θ → a < 1 := by
    intro a ha
    by_contra hc
    push Not at hc
    exact absurd (ha.trans_le hL6) (not_lt.mpr (one_le_pow₀ hc))
  have hb1: S.finsuppStrictBound (1+(u 0+u 1) / u 3) = 1 := Valuation.map_one_add_of_lt _ (hL55 _ hL99)
  have hL7: 1+(u 0+u 1) / u 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hb1
    exact zero_ne_one hb1
  have hL39 := w491080 (K := K) (D := D) hu hL7
  have hL12 := w307336 (K := K) (D := D) h1 h3
  set w128421 := (u 0+u 1) / u 3 with w917417
  set β := D w128421 / lam D u with hβ
  set γ := D β / lam D u with hγ
  set w144969 := w563421 D (existsFrameFlat u) with w213920
  set x' := (existsFrameFlat u) 1 / (existsFrameFlat u) 3 with hx'
  have hL111: x' ≠ 0 := by simp [x', existsFrameFlat, h1, h3]
  set w424811 := lam D (existsFrameFlat u) with w083024
  set E := D w144969 / w424811 with hE
  have hL130: E = γ / (1+w128421) - β^2 / (1+w128421)^2 := by
    rw [hE, hL39, hL12]
    by_cases hl: lam D u = 0
    · simp [hβ, hγ, hl]
    · have hL16: D w128421 = β*lam D u := by rw [hβ]; field_simp
      have hL31: D β = γ*lam D u := by rw     [hγ]; field_simp
      rw [Derivation.leibniz_div, map_neg,          map_add, Derivation.map_one_eq_zero, zero_add, hL16, hL31]
      simp only [smul_eq_mul]
      field_simp
      ring
  have key: D w144969 = w424811*E := by
    by_cases hl: w424811 = 0
    · have: w144969 = 0 := by
        simp only [w144969, w563421]
        rw [show lam D (existsFrameFlat u) = 0 from hl, div_zero]
      rw [this, D.map_zero, hl, zero_mul]
    · rw [hE]
      field_simp
  have hyc: w281531 D (S.δ d) (existsFrameFlat u) 0 - w281531 D S.δ0 (existsFrameFlat u) 0 =
      (S.δ d w144969 - S.δ0 w144969 - φ*D w144969) - (S.δ d x' - S.δ0 x' - φ*D x') / x' * E +
        φ*(D w144969 - D x' / x' * E) := by
    show (S.δ d w144969 - S.δ d x' / x' * D w144969 / w424811+0*w144969*2*w721339 D (S.δ d) (existsFrameFlat u)) -
      (S.δ0 w144969 - S.δ0 x' / x' * D w144969 / w424811+0*w144969*2*w721339 D S.δ0 (existsFrameFlat u)) = _
    rw [hE]
    ring
  have hz: D w144969 - D x' / x' * E = 0 := sub_eq_zero.mpr key
  rw [hyc, hz, mul_zero, add_zero]
  set M := max (S.finsuppStrictBound β) (max (S.finsuppStrictBound γ) (S.finsuppStrictBound β^2)) with w357003
  have hL126: S.finsuppStrictBound w144969 = S.finsuppStrictBound β := by
    rw [hL39, map_div₀, Valuation.map_neg, hb1, div_one]
  have hL103: S.finsuppStrictBound E ≤ max (S.finsuppStrictBound γ) (S.finsuppStrictBound β^2) := by
    rw [hL130]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_div₀, hb1, div_one]
    · rw [map_div₀, map_pow, map_pow, hb1, one_pow, div_one]
  have hL158: S.finsuppStrictBound ((S.δ d x' - S.δ0 x' - φ*D x') / x') ≤ S.finsuppStrictBound 2 := by
    have hx0: S.finsuppStrictBound x' ≠ 0 := (Valuation.ne_zero_iff _).mpr hL111
    rw [map_div₀]
    calc S.finsuppStrictBound (S.δ d x' - S.δ0 x' - φ*D x') / S.finsuppStrictBound x' ≤ S.finsuppStrictBound 2*S.finsuppStrictBound x' / S.finsuppStrictBound x' := by
          gcongr <;> first | exact hφ' x' | exact zero_le
      _ = S.finsuppStrictBound 2 := by field_simp
  have hdiff: S.finsuppStrictBound ((S.δ d w144969 - S.δ0 w144969 - φ*D w144969) -
      (S.δ d x' - S.δ0 x' - φ*D x') / x' * E) ≤ S.finsuppStrictBound 2*M := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hφ' w144969).trans ?_
      rw [hL126]
      gcongr
      exact le_max_left _ _
    · rw [map_mul]
      calc _ ≤ S.finsuppStrictBound 2*S.finsuppStrictBound E := by gcongr
        _ ≤ S.finsuppStrictBound 2*M := by
          gcongr
          exact hL103.trans (le_max_right     _ _)
  have hM2: M^2 < Θ := by
    have hL19: S.finsuppStrictBound β^2 ≤ 1 := (hL61.trans_le hL6).le
    have hL155: (S.finsuppStrictBound β^2)^2 < Θ :=
      lt_of_le_of_lt (pow_le_of_le_one zero_le hL19 two_ne_zero) hL61
    rcases max_choice (S.finsuppStrictBound β) (max (S.finsuppStrictBound γ) (S.finsuppStrictBound β^2)) with h | h <;> rw [w357003, h]
    · exact hL61
    · rcases max_choice (S.finsuppStrictBound γ) (S.finsuppStrictBound β^2) with h' | h' <;> rw [h']
      · exact w647467
      · exact hL155
  calc _ ≤ (S.finsuppStrictBound 2*M)^4 := pow_le_pow_left₀ zero_le hdiff 4
    _ = S.finsuppStrictBound 2^4*M^4 := mul_pow _ _ _
    _ < S.finsuppStrictBound 2^4*Θ^2 :=
        mul_lt_mul_of_pos_left (w041829 hM2) (pow_pos (zero_lt_iff.mpr hL89) 4)
    _ ≤ _ := hL14
theorem w948412 {γ γ' : Γ} (h: γ ≠ 0) (h' : γ' ≠ 0) (hl: logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.toAdd_lt.mp (Prod.Lex.lt_iff.mpr (Or.inl hl))
theorem w786176 {γ γ' : Γ} (h: γ ≠ 0) (h' : γ' ≠ 0) (ho: primrecSucc γ = primrecSucc γ')
    (hlt: γ < γ'): logLeNatAbs γ < logLeNatAbs γ' := by
  rcases lt_trichotomy (logLeNatAbs γ) (logLeNatAbs γ') with hl | hl | hl
  · exact hl
  · exact absurd (w214285 h h' hl ho) hlt.ne
  · exact absurd (w948412 h' h hl) (not_lt.mpr hlt.le)
theorem w022208 {F: Type} [Field F] (w: Valuation F Γ) {u: Fin 4 → F}
    (heq: ∑ i, u i = 0) (hL3: w (u 0+u 1) < w (u 1)) (h13: w (u 1) ≤ w (u 3)) :
    w859662 w u = u ∧ w (u 3) = maxCoordinateValuation w u := by
  have h23: u 2+u 3 = -(u 0+u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have hL26: w (u 2+u 3) = w (u 0+u 1) := by rw [h23, Valuation.map_neg]
  have hL47: ¬ w (u 1) < w (u 0) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at hL3
    exact absurd (hL3.trans h) (lt_irrefl _)
  have h32: ¬ w (u 3) < w (u 2) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at hL26
    rw [hL26] at h
    exact absurd ((h.trans hL3).trans_le h13) (lt_irrefl _)
  have h2' : ¬ w (u 2) < w (u 3) := by
    intro h
    have := w.map_add_eq_of_lt_right h
    rw [this] at hL26
    rw [← hL26] at hL3
    exact absurd (hL3.trans_le h13) (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · funext i
    simp [w859662, hL47, h32]
  · refine le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact (not_lt.mp hL47).trans h13
    · exact h13
    · exact not_lt.mp h32
    · exact le_rfl
theorem w153380 {F: Type} [Field F] (w: Valuation F Γ) {u: Fin 4 → F}
    (heq: ∑ i, u i = 0) (h13: w (u 1) = w (u 3)) (hlt: w (u 0+u 1) < maxCoordinateValuation w u) :
    w (u 0+u 1) < w (u 1) := by
  have h23: u 2+u 3 = -(u 0+u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have hL26: w (u 2+u 3) = w (u 0+u 1) := by rw [h23, Valuation.map_neg]
  have hle: w (u 1) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  rcases hle.lt_or_eq with h1 | h1
  · exfalso
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    change maxCoordinateValuation w u = w (u i) at hi
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      rw [hi] at h1 hlt
      rw [w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.mk_one] at hi
      rw [hi] at h1
      exact lt_irrefl _ h1
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      rw [hi, ← hL26, w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      exact lt_irrefl _ h1
  · rw [h1]
    exact hlt
theorem w658995 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL2: w526652 u S Θ) (hT: w749538 u S Θ) (hM: MatrixAlgCondition u S) :
    S.finsuppStrictBound (2*(u 1*nonnegativeMaxNonnegative D S.δ0 u / lam D u))^4 ≤ w580876 D S.finsuppStrictBound S.δ0 u ∧ ∀ d, S.w d (u 1 / u 3) < 1 →
    S.w d (2*(u 1*nonnegativeMaxNonnegative D (S.δ d) u / lam D u))^2 = S.finsuppStrictBound (2*(u 1*nonnegativeMaxNonnegative D S.δ0 u / lam D u)) ^
      2*S.w d (u 1 / u 3) := by
  have hL122: S.finsuppStrictBound 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hx1: S.finsuppStrictBound (u 1 / u 3) = 1 := (w115243 hu S hN hL2 hT hM).1
  have hL133: S.finsuppStrictBound (u 3) ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr (hu.ne 3)
  have h13: S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq hL133).mp hx1
  obtain ⟨-, w262220, hL70, -⟩ := hN.2.2.2.2.2.1
  have hL3: S.finsuppStrictBound (u 0+u 1) < S.finsuppStrictBound (u 1) := w153380 S.finsuppStrictBound hu.eq h13 w262220
  obtain ⟨hL148, w143865⟩ := w022208 S.finsuppStrictBound hu.eq hL3 h13.le
  rw [hL148] at hL70
  have hL62 := (hL70 w143865).2.2.2.2
  simp only [hL3, ↓reduceIte, hx1, mul_one] at hL62
  refine ⟨?_, ?_⟩
  · rw [map_mul, mul_pow, show S.finsuppStrictBound (u 1*nonnegativeMaxNonnegative D S.δ0 u / lam D u)^4 =
      (S.finsuppStrictBound (u 1*nonnegativeMaxNonnegative D S.δ0 u / lam D u)^2)^2 by rw [← pow_mul], hL62]
    exact hT.1
  · intro d hd
    have hL90: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
    have hlg: logLeNatAbs (S.finsuppStrictBound (u 0+u 1)) < logLeNatAbs (S.finsuppStrictBound (u 1)) :=
      w786176 ((S.finsuppStrictBound.ne_zero_iff).mpr hL90) ((S.finsuppStrictBound.ne_zero_iff).mpr (hu.ne 1))
        (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hL3
    have hL84: S.w d (u 0+u 1) < S.w d (u 1) := by
      apply w948412 ((S.w d).ne_zero_iff.mpr hL90) ((S.w d).ne_zero_iff.mpr (hu.ne 1))
      rw [S.size, S.size]
      exact hlg
    have hL121: S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (hu.ne 3)
    have hL153: S.w d (u 1) ≤ S.w d (u 3) := by
      rw [map_div₀] at hd
      have := (div_lt_one₀ (zero_lt_iff.mpr hL121)).mp hd
      exact this.le
    obtain ⟨-, -, hL92, -⟩ := hN.2.2.2.2.2.2 d
    obtain ⟨hL116, hnd⟩ := w022208 (S.w d) hu.eq hL84 hL153
    rw [hL116] at hL92
    have hL24 := (hL92 hnd).2.2.2.2
    simp only [hL84, ↓reduceIte] at hL24
    have hL137: S.w d 2 = S.finsuppStrictBound 2 := by
      have hL100: S.w d 2 ≠ 0 := by
        rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
        exact two_ne_zero
      refine w214285 hL100 hL122 (S.size d 2) ?_
      rw [S.hPrimrecSuccEqZero, ← map_ofNat (algebraMap K F) 2]
      exact S.const d 2
    rw [map_mul, map_mul, mul_pow, mul_pow, hL24, hL62, hL137]
    exact (mul_assoc _ _ _).symm
theorem w575824 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof p K F D) (g h: F) (hle: ∀ d, primrecSucc (S.w d h) ≤ 2*primrecSucc (S.w d g)) :
    ∀ d, primrecSucc (S.w d h) = 2*primrecSucc (S.w d g) := by
  intro d
  classical
  set T: Finset S.Dir := ((S.fin g).union (S.fin h)).toFinset with hT
  have hg: ∑ᶠ e, primrecSucc (S.w e g) = ∑ e ∈ T, primrecSucc (S.w e g) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inl he
  have hh: ∑ᶠ e, primrecSucc (S.w e h) = ∑ e ∈ T, primrecSucc (S.w e h) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inr he
  have hs: ∑ e ∈ T, (2*primrecSucc (S.w e g) - primrecSucc (S.w e h)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hg, ← hh, S.sum g, S.sum h]
    simp
  have hnn: ∀ e, 0 ≤ 2*primrecSucc (S.w e g) - primrecSucc (S.w e h) := fun e => by linarith [hle e]
  by_contra hL0
  have hmem: d ∈ T := by
    simp only [hT, Set.Finite.mem_toFinset, Set.mem_union]
    by_contra hc
    apply hL0
    simp only [not_or, Set.mem_ofPred_eq, not_not] at hc
    rw [hc.1, hc.2]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hmem
  omega
theorem w084855 {F: Type} [Field F] (w: Valuation F Γ) {C: Γ} {a b: F}
    (ha: w a^2 < C) (hb: w b^2 < C): w (a+b)^2 < C := by
  rcases le_total (w a) (w b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le h le_rfl)) 2) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le le_rfl h)) 2) ha
theorem w072429 {F: Type} [Field F] (w: Valuation F Γ) {C: Γ} {a b: F}
    (ha: w a^2 < C) (hb: w b^2 < C): w (a - b)^2 < C := by
  rw [sub_eq_add_neg]
  exact w084855 w ha (by rwa [Valuation.map_neg])
theorem w979868 {F: Type} [Field F] (w: Valuation F Γ) {e: F} {c m Θ: Γ} (hc: c ≠ 0)
    (he: w e ≤ c*m) (hm: m^2 < Θ): w e^2 < c^2*Θ := by
  calc w e^2 ≤ (c*m)^2 := pow_le_pow_left₀ zero_le he 2
    _ = c^2*m^2 := mul_pow _ _ _
    _ < c^2*Θ := mul_lt_mul_of_pos_left hm (pow_pos (zero_lt_iff.mpr hc) 2)
theorem w903557 {a b Θ: Γ} (ha: a^2 < Θ) (hb: b^2 < Θ): max a b^2 < Θ := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
theorem w988418 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (h: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 := (Valuation.zero_iff w).mp (le_antisymm h1 zero_le)
  linear_combination -h2
theorem w257985 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (h: IsHomogeneousSubalgebraCondition 2 w δ) (g: F): w (δ (-g)+δ g) ≤ w 2*w g := by
  have h1 := h.add g (-g)
  rw [add_neg_cancel, w988418 h, Valuation.map_neg, max_self, Nat.cast_ofNat] at h1
  have h2: δ (-g)+δ g = -(0 - δ g - δ (-g)) := by ring
  rwa [h2, Valuation.map_neg]
theorem w952735 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (x g h: F) :
    (δ (g+h) - δ x*D (g+h) / D x) - (δ g - δ x*D g / D x) - (δ h - δ x*D h / D x) =
      δ (g+h) - δ g - δ h := by
  rw [map_add]; ring
theorem w384096 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (x g: F) :
    (δ (-g) - δ x*D (-g) / D x)+(δ g - δ x*D g / D x) = δ (-g)+δ g := by
  rw [map_neg]; ring
theorem w887176 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (x g h: F) :
    (δ (g*h) - δ x*D (g*h) / D x) - g*(δ h - δ x*D h / D x) -
      h*(δ g - δ x*D g / D x) = δ (g*h) - g*δ h - h*δ g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
theorem w340555 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL2: w526652 u S Θ) (hT: w749538 u S Θ) (hM: MatrixAlgCondition u S) :
    S.finsuppStrictBound ((-(u 1 / u 3*w281531 D S.δ0 u 0)) - (u 1 / u 3)*((S.δ0 (D ((u 0+u 1) / u 3) / lam D u) -
      S.δ0 (u 1 / u 3)*D (D ((u 0+u 1) / u 3) / lam D u) / D (u 1 / u 3)) - (S.δ0 ((u 0+u 1) /
      u 3) - S.δ0 (u 1 / u 3)*D ((u 0+u 1) / u 3) / D (u 1 / u 3))) / ((u 1 / u 3) - ((u 0+u
      1) / u 3)))^4 < w580876 D S.finsuppStrictBound S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := w115243 hu S hN hL2 hT hM
  obtain ⟨hb, htA, hβ, -⟩ := w156054 hu S hN hL2 hT hM
  have hTop := hT.1
  obtain ⟨-, -, hL11, -, w155282, w313416, -⟩ := hN
  obtain ⟨-, hlt, hL28, -⟩ := w313416
  have hL0 := hu.ne
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hL15: S.finsuppStrictBound (u 3) ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr (hL0 3)
  have hL83: S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    have h := hx1; rwa [map_div₀, div_eq_one_iff_eq hL15] at h
  have hle: ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have hM1: S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u := by
    refine le_antisymm (hle 1) (not_lt.mp fun h => ?_)
    have h3: S.finsuppStrictBound (u 3) < maxCoordinateValuation S.finsuppStrictBound u := by rw [← hL83]; exact h
    have h23: S.finsuppStrictBound (u 2+u 3) < maxCoordinateValuation S.finsuppStrictBound u := by
      have e: u 2+u 3 = -(u 0+u 1) := by linear_combination hsum
      rw [e, Valuation.map_neg]; exact hlt
    have h0: S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u := by
      have e: u 0 = (u 0+u 1) - u 1 := by ring
      rw [e]; exact S.finsuppStrictBound.map_sub_lt hlt h
    have h2: S.finsuppStrictBound (u 2) < maxCoordinateValuation S.finsuppStrictBound u := by
      have e: u 2 = (u 2+u 3) - u 3 := by ring
      rw [e]; exact S.finsuppStrictBound.map_sub_lt h23 h3
    have key: ∀ j, S.finsuppStrictBound (u j) < maxCoordinateValuation S.finsuppStrictBound u := by
      intro j; fin_cases j
      exacts [h0, h, h2, h3]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (u i))
    exact (key i).ne hi.symm
  have hL85: S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := hL83.symm.trans hM1
  have hL55: S.finsuppStrictBound (u 0+u 1) < S.finsuppStrictBound (u 1) := hlt.trans_eq hM1.symm
  have hL13: w859662 S.finsuppStrictBound u = u := by
    have n1: ¬ S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) := not_lt.mpr ((hle 0).trans hM1.ge)
    have w570428: ¬ S.finsuppStrictBound (u 3) < S.finsuppStrictBound (u 2) := not_lt.mpr ((hle 2).trans hL85.ge)
    unfold w859662; simp only [n1, w570428, ↓reduceIte]; rfl
  rw [hL13] at hL28
  have hL9 := (hL28 hL85).2.2.2.2
  simp only [hL55, ↓reduceIte] at hL9
  rw [hx1, mul_one] at hL9
  have hx0: u 1 / u 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hL7: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hL156 := hL0 0
  have hne1 := hL0 1
  have hL157 := hL0 3
  have hL5: D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hl: lam D u = 0 := by simp only [lam, subringIdentity, h0, zero_div]
    rw [hl, div_zero, map_zero, zero_pow two_ne_zero] at hL9
    exact hL11 hL9.symm
  have hL29: (2: F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have hL17: S.finsuppStrictBound 2 ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr hL29
  have hL162: S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hL57: u 1*nonnegativeMaxNonnegative D S.δ0 u / lam D u = -(S.δ0 ((u 0+u 1) / u 3) -
      S.δ0 (u 1 / u 3)*D ((u 0+u 1) / u 3) / D (u 1 / u 3)) / 2 := by
    simp only [nonnegativeMaxNonnegative, jjImpl, symbol, lam, subringIdentity]
    field_simp
    ring
  have hL72: S.finsuppStrictBound (S.δ0 ((u 0+u 1) / u 3) -
      S.δ0 (u 1 / u 3)*D ((u 0+u 1) / u 3) / D (u 1 / u 3))^2 = S.finsuppStrictBound 2^2*Θ := by
    rw [hL57, map_div₀, Valuation.map_neg, div_pow, div_eq_iff (pow_ne_zero 2 hL17)] at hL9
    rw [hL9, mul_comm]
  have hL136: w563421 D u*((u 0+u 1) / u 3 - u 1 / u 3) =
      D ((u 0+u 1) / u 3) / lam D u - (u 0+u 1) / u 3 := by
    have hy: u 0 / u 1*(u 1 / u 3) = (u 0+u 1) / u 3 - u 1 / u 3 := by
      field_simp; ring
    have hL71 := congrArg D hy
    rw [Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul] at hL71
    have hY: D (u 0 / u 1) = (D ((u 0+u 1) / u 3) - D (u 1 / u 3) -
        u 0 / u 1*D (u 1 / u 3)) / (u 1 / u 3) := by
      rw [eq_div_iff hx0]; linear_combination hL71
    simp only [w563421, lam, subringIdentity]
    rw [hY]
    field_simp
    ring
  have hyc: w281531 D S.δ0 u 0 = S.δ0 (w563421 D u) - S.δ0 (u 1 / u 3)*D (w563421 D u) / D (u 1 / u 3) := by
    simp only [w281531, zero_mul, add_zero]
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl]
    field_simp
  rw [hyc]
  have hL6: Θ < 1 := w155282
  have hL149: ∀ γ: Γ, γ^2 < Θ → γ < 1 := fun γ h =>
    lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [one_pow]; exact h.trans hL6)
  set x := u 1 / u 3 with hxd
  set b := (u 0+u 1) / u 3 with hL25
  set t := w563421 D u with htd
  set β := D b / lam D u with w675720
  obtain ⟨N, hN⟩ : ∃ N: F → F, N = fun h => S.δ0 h - S.δ0 x*D h / D x := ⟨_, rfl⟩
  have hL38: ∀ h, S.δ0 h - S.δ0 x*D h / D x = N h := fun h => by rw [hN]
  rw [hL38 t, hL38 β, hL38 b]
  rw [hL38 b] at hL72
  have hb1: S.finsuppStrictBound b < 1 := hL149 _ hb
  have hL53: S.finsuppStrictBound (x - b) = 1 := by rw [S.finsuppStrictBound.map_sub_eq_of_lt_left (hb1.trans_eq hx1.symm), hx1]
  have hL129: S.finsuppStrictBound (b - x) = 1 := by rw [S.finsuppStrictBound.map_sub_swap, hL53]
  have hL146: x - b ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mp (by rw [hL53]; exact one_ne_zero)
  have hL107: S.finsuppStrictBound (-x) = 1 := by rw [Valuation.map_neg, hx1]
  have hL58: N x = 0 := by rw [hN]; simp only; rw [mul_div_assoc, div_self hL5, mul_one, sub_self]
  have hL68: ∀ g h, S.finsuppStrictBound (S.δ0 (g+h) - S.δ0 g - S.δ0 h) ≤ S.finsuppStrictBound 2*max (S.finsuppStrictBound g) (S.finsuppStrictBound h) :=
    fun g h => by have := S.subgroupEquivIdentity.add g h; rwa [Nat.cast_ofNat] at this
  have hmul: ∀ g h, S.finsuppStrictBound (S.δ0 (g*h) - g*S.δ0 h - h*S.δ0 g) ≤
      S.finsuppStrictBound 2*(S.finsuppStrictBound g*S.finsuppStrictBound h) :=
    fun g h => by have := S.subgroupEquivIdentity.mul g h; rwa [Nat.cast_ofNat] at this
  have hneg := w257985 S.subgroupEquivIdentity
  have hL152: S.finsuppStrictBound (N (t*(b - x)) - t*N (b - x) - (b - x)*N t)^2 < S.finsuppStrictBound 2^2*Θ := by
    have e: N (t*(b - x)) - t*N (b - x) - (b - x)*N t =
        S.δ0 (t*(b - x)) - t*S.δ0 (b - x) - (b - x)*S.δ0 t := by
      rw [hN]; exact w887176 D S.δ0 x t (b - x)
    rw [e]
    refine w979868 S.finsuppStrictBound hL17 ?_ htA
    have := hmul t (b - x); rwa [hL129, mul_one] at this
  have E2: S.finsuppStrictBound (N (β + -b) - N β - N (-b))^2 < S.finsuppStrictBound 2^2*Θ := by
    have e: N (β + -b) - N β - N (-b) = S.δ0 (β + -b) - S.δ0 β - S.δ0 (-b) := by
      rw [hN]; exact w952735 D S.δ0 x β (-b)
    rw [e]
    refine w979868 S.finsuppStrictBound hL17 (hL68 β (-b)) (w903557 hβ ?_)
    rwa [Valuation.map_neg]
  have w209888: S.finsuppStrictBound (N (-b)+N b)^2 < S.finsuppStrictBound 2^2*Θ := by
    have e: N (-b)+N b = S.δ0 (-b)+S.δ0 b := by
      rw [hN]; exact w384096 D S.δ0 x b
    rw [e]
    exact w979868 S.finsuppStrictBound hL17 (hneg b) hb
  have hL131: S.finsuppStrictBound (t*(N (b + -x) - N b - N (-x)))^2 < S.finsuppStrictBound 2^2*Θ := by
    have e: N (b + -x) - N b - N (-x) = S.δ0 (b + -x) - S.δ0 b - S.δ0 (-x) := by
      rw [hN]; exact w952735 D S.δ0 x b (-x)
    rw [e]
    refine w979868 S.finsuppStrictBound hL17 ?_ htA
    have h1 := hL68 b (-x)
    rw [hL107, max_eq_right hb1.le, mul_one] at h1
    rw [map_mul, mul_comm (S.finsuppStrictBound 2)]
    exact mul_le_mul' le_rfl h1
  have hL112: S.finsuppStrictBound (t*(N (-x)+N x))^2 < S.finsuppStrictBound 2^2*Θ := by
    have e: N (-x)+N x = S.δ0 (-x)+S.δ0 x := by
      rw [hN]; exact w384096 D S.δ0 x x
    rw [e]
    refine w979868 S.finsuppStrictBound hL17 ?_ htA
    have h1 := hneg x
    rw [hx1, mul_one] at h1
    rw [map_mul, mul_comm (S.finsuppStrictBound 2)]
    exact mul_le_mul' le_rfl h1
  have E6: S.finsuppStrictBound (t*N b)^2 < S.finsuppStrictBound 2^2*Θ := by
    rw [map_mul, mul_pow, hL72]
    refine mul_lt_of_lt_one_left ?_ (htA.trans hL6)
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 hL17) hL11)
  have h1: N (t*(b - x)) = N (β + -b) := by rw [hL136, sub_eq_add_neg]
  have h2: N (b - x) = N (b + -x) := by rw [sub_eq_add_neg]
  have hL143: (b - x)*N t - (N β - N b) =
      (N (β + -b) - N β - N (-b))+(N (-b)+N b) - t*N b - t*(N (-x)+N x) -
        t*(N (b + -x) - N b - N (-x)) - (N (t*(b - x)) - t*N (b - x) - (b - x)*N t) := by
    linear_combination h1 - t*h2+t*hL58
  have hR: S.finsuppStrictBound ((b - x)*N t - (N β - N b))^2 < S.finsuppStrictBound 2^2*Θ := by
    rw [hL143]
    exact w072429 _ (w072429 _ (w072429 _ (w072429 _
      (w084855 _ E2 w209888) E6) hL112) hL131) hL152
  have hgoal: -(x*N t) - x*(N β - N b) / (x - b) =
      x / (x - b)*((b - x)*N t - (N β - N b)) := by
    field_simp; ring
  rw [hgoal, map_mul, map_div₀, hx1, hL53, div_one, one_mul]
  calc S.finsuppStrictBound ((b - x)*N t - (N β - N b))^4
        = (S.finsuppStrictBound ((b - x)*N t - (N β - N b))^2)^2 := by rw [← pow_mul]
    _ < (S.finsuppStrictBound 2^2*Θ)^2 := pow_lt_pow_left₀ hR zero_le two_ne_zero
    _ = S.finsuppStrictBound 2^4*Θ^2 := by rw [mul_pow, ← pow_mul]
    _ ≤ w580876 D S.finsuppStrictBound S.δ0 u := hTop
theorem w847044 {F: Type} [Field F] (w: Valuation F Γ) {a c: F} {T: Γ}
    (ha: w a^2 < T) (hc: w c^2 < T): w (a+c)^2 < T := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add a c) 2) ?_
  rcases max_choice (w a) (w c) with h | h <;> rw [h] <;> assumption
theorem w365586 {F: Type} [Field F] (w: Valuation F Γ) {a: F} {e s Θ: Γ}
    (he: e ≠ 0) (ha: w a ≤ e*s) (hs: s^2 < Θ): w a^2 < e^2*Θ := by
  calc w a^2 ≤ (e*s)^2 := pow_le_pow_left₀ zero_le ha 2
    _ = e^2*s^2 := mul_pow e s 2
    _ < e^2*Θ := mul_lt_mul_of_pos_left hs (zero_lt_iff.mpr (pow_ne_zero 2 he))
theorem w695460 {F: Type} [Field F] (w: Valuation F Γ) {A B C: F} {e: Γ}
    (h: w (A - B - C) ≤ e) (hA: w A ≤ e) (hB: w B ≤ e): w C ≤ e := by
  have: C = A - B - (A - B - C) := by ring
  rw [this]
  exact w.map_sub_le (w.map_sub_le hA hB) h
theorem w870447 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)
theorem w641772 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  have e: δ (1*1) - 1*δ 1 - 1*δ 1 = -δ 1 := by rw [one_mul]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  simpa using h
theorem w861239 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hap: IsHomogeneousSubalgebraCondition 2 w δ) (x: F) (N: F → F)
    (hN: ∀ a, N a = δ a - δ x*D a / D x) (a c: F) :
    w (N (a*c) - a*N c - c*N a) ≤ w 2*(w a*w c) := by
  have e: N (a*c) - a*N c - c*N a = δ (a*c) - a*δ c - c*δ a := by
    simp only [hN, Derivation.leibniz, smul_eq_mul]; ring
  rw [e]
  simpa using hap.mul a c
theorem w888062 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hap: IsHomogeneousSubalgebraCondition 2 w δ) (x: F) (N: F → F)
    (hN: ∀ a, N a = δ a - δ x*D a / D x) (a c: F) :
    w (N (a+c) - N a - N c) ≤ w 2*max (w a) (w c) := by
  have e: N (a+c) - N a - N c = δ (a+c) - δ a - δ c := by
    simp only [hN, map_add]; ring
  rw [e]
  simpa using hap.add a c
theorem w005621 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x b: F) (hx: x ≠ 0) (hL5: D x ≠ 0) (hb: 1+b ≠ 0) :
    subringIdentity D (-(1+b)) / subringIdentity D x⁻¹ = -(D b / subringIdentity D x) / (1+b) := by
  have hb' : -(1+b) ≠ 0 := neg_ne_zero.mpr hb
  simp only [subringIdentity, map_neg, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
    smul_eq_mul]
  field_simp
theorem w213741 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (x t j: F) (hx: x ≠ 0) (hL5: D x ≠ 0) :
    δ t - δ x⁻¹ / x⁻¹*D t / subringIdentity D x⁻¹+0*t*2*j =
      (δ t - δ x*D t / D x)+(δ x / x+x*δ x⁻¹)*(D t / subringIdentity D x) := by
  simp only [subringIdentity, Derivation.leibniz_inv, smul_eq_mul, zero_mul, add_zero]
  field_simp
  ring
theorem w354833 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (β h l: F) (hh: h ≠ 0) (hl: l ≠ 0) (hD: D h = β*l) :
    D (-β / h) / l = -(D β / l) / h+β^2 / h^2 := by
  rw [Derivation.leibniz_div, map_neg, hD]
  simp only [smul_eq_mul]
  field_simp
  ring
theorem w958383 {F: Type} [Field F] (w: Valuation F Γ) {T: Γ}
    (hL40 nb hL46 hL49 n1 w107317 w144969 h E dt: F) (hh: h ≠ 0) (hw: w h = 1)
    (h1: w (hL46 - w144969*hL49 - h*hL40)^2 < T) (h2: w (nb+hL46)^2 < T)
    (h3: w (w144969*(hL49 - n1 - w107317))^2 < T) (h4: w (w144969*n1)^2 < T)
    (h5: w (w144969*w107317)^2 < T) (hL150: w (E*dt)^2 < T) :
    w (hL40+E*dt+nb / h)^2 < T := by
  have e: hL40+E*dt+nb / h = -(hL46 - w144969*hL49 - h*hL40) / h+(nb+hL46) / h +
      -(w144969*(hL49 - n1 - w107317)) / h + -(w144969*n1) / h + -(w144969*w107317) / h+E*dt := by
    field_simp
    ring
  have hd: ∀ a: F, w (-a / h) = w a := fun a => by
    rw [Valuation.map_div, Valuation.map_neg, hw, div_one]
  have hd' : ∀ a: F, w (a / h) = w a := fun a => by
    rw [Valuation.map_div, hw, div_one]
  rw [e]
  refine w847044 w (w847044 w (w847044 w
    (w847044 w (w847044 w ?_ ?_) ?_) ?_) ?_) hL150
  · rwa [hd]
  · rwa [hd']
  · rwa [hd]
  · rwa [hd]
  · rwa [hd]
theorem w329187 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL2: w526652 u S Θ) (hT: w749538 u S Θ) (hM: MatrixAlgCondition u S) :
    S.finsuppStrictBound ((w281531 D S.δ0 (existsFrameFlat u) 0)+(S.δ0 (D ((u 0+u 1) / u 3) / lam D u) - S.δ0 (u 1 / u 3)*D
      (D ((u 0+u 1) / u 3) / lam D u) / D (u 1 / u 3)) / (1+((u 0+u 1) / u 3)))^4 < w580876 D
      S.finsuppStrictBound S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := w115243 hu S hN hL2 hT hM
  obtain ⟨hb2, -, w117257, w361702⟩ := w156054 hu S hN hL2 hT hM
  have hL14 := hT.1
  obtain ⟨hL56, -, hL11, -, w155282, w313416, -⟩ := hN
  have ap := S.subgroupEquivIdentity
  have hL81: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL22: S.finsuppStrictBound 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hL6: Θ ≤ 1 := w155282.le
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hL15: S.finsuppStrictBound (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr h3
  have hw1: S.finsuppStrictBound (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hb1: S.finsuppStrictBound ((u 0+u 1) / u 3) < 1 := by
    by_contra hc
    push Not at hc
    exact absurd (lt_of_lt_of_le hb2 hL6) (not_lt.mpr (one_le_pow₀ hc))
  have hL43: S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    have e := hx1
    rw [Valuation.map_div, div_eq_one_iff_eq hL15] at e
    exact e
  have hL80: S.finsuppStrictBound (u 0+u 1) < S.finsuppStrictBound (u 3) := by
    have e: u 0+u 1 = (u 0+u 1) / u 3*u 3 := (div_mul_cancel₀ _ h3).symm
    rw [e, Valuation.map_mul]
    calc _ < 1*S.finsuppStrictBound (u 3) := mul_lt_mul_of_pos_right hb1 (zero_lt_iff.mpr hL15)
      _ = _ := one_mul _
  have hw0: S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) := by
    have e: u 0 = -u 1+(u 0+u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hL43]; exact hL80),
      Valuation.map_neg]
  have w503105: S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) := by
    have e: u 2 = -u 3 + -(u 0+u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hL80), Valuation.map_neg]
  have hnA: maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (hw0.trans hL43).le
      · exact hL43.le
      · exact w503105.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ 3)
  have hL13: w859662 S.finsuppStrictBound u = u := by
    have c1: ¬ S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) := by rw [hw0]; exact lt_irrefl _
    have c2: ¬ S.finsuppStrictBound (u 3) < S.finsuppStrictBound (u 2) := by rw [w503105]; exact lt_irrefl _
    simp only [w859662, if_neg c1, if_neg c2, Equiv.Perm.coe_one, Function.comp_id]
  obtain ⟨hL, -, hL28, -⟩ := w313416
  rw [hL13] at hL hL28
  have hL12: lam D u ≠ 0 := fun h => hL56 (by rw [← hL, h, map_zero])
  have hx0: u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have hL5: D (u 1 / u 3) ≠ 0 := fun h => hL12 (by simp only [lam, subringIdentity, h, zero_div])
  have h4 := (hL28 (by rw [hnA])).2.2.2.1
  have hL64: S.finsuppStrictBound (u 0 / u 1) = 1 := by rw [Valuation.map_div, hw0, div_self hw1]
  rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hL64, one_pow, one_mul,
    max_eq_right (pow_le_one₀ zero_le hL81.le)] at h4
  have hL113: S.finsuppStrictBound (w721339 D S.δ0 u) ≤ 1 := by
    by_contra hc
    push Not at hc
    exact absurd h4 (not_le.mpr (one_lt_pow₀ hc (by norm_num)))
  obtain ⟨N, hN⟩ : ∃ N: F → F, ∀ a, N a = S.δ0 a - S.δ0 (u 1 / u 3)*D a / D (u 1 / u 3) :=
    ⟨_, fun a => rfl⟩
  have hL89: (2: F) ≠ 0 := fun h => hL22 (by rw [h, map_zero])
  have hg0: u 0 / u 1 ≠ 0 := div_ne_zero h0 h1
  have hL140: N (u 0 / u 1) = 2*(u 0 / u 1)*w721339 D S.δ0 u := by
    rw [hN]
    simp only [w721339, jjImpl, symbol, lam, subringIdentity]
    field_simp
  have hL118: S.finsuppStrictBound (N (u 0 / u 1)) ≤ S.finsuppStrictBound 2 := by
    rw [hL140, Valuation.map_mul, Valuation.map_mul, hL64, mul_one]
    exact mul_le_of_le_one_right' hL113
  have hN1: N 1 = S.δ0 1 := by rw [hN, Derivation.map_one_eq_zero]; simp
  have hL52: S.finsuppStrictBound (N 1) ≤ S.finsuppStrictBound 2 := hN1 ▸ w641772 ap
  have hL45: N 0 = 0 := by rw [hN, w870447 ap, map_zero]; simp
  have hL58: N (u 1 / u 3) = 0 := by rw [hN, mul_div_assoc, div_self hL5, mul_one, sub_self]
  have hX: u 1 / u 3*(u 3 / u 1) = 1 := by field_simp
  have hL35: S.finsuppStrictBound (u 3 / u 1) = 1 := by rw [Valuation.map_div, hL43, div_self hL15]
  have hL105: S.finsuppStrictBound (N (u 3 / u 1)) ≤ S.finsuppStrictBound 2 := by
    have hm := w861239 D ap (u 1 / u 3) N hN (u 1 / u 3) (u 3 / u 1)
    rw [hX, hL58, mul_zero, sub_zero, hx1, hL35, mul_one, mul_one] at hm
    have e: u 1 / u 3*N (u 3 / u 1) = N 1 - (N 1 - u 1 / u 3*N (u 3 / u 1)) := by ring
    have := S.finsuppStrictBound.map_sub_le hL52 hm
    rw [← e, Valuation.map_mul, hx1, one_mul] at this
    exact this
  have hI0: u 0 / u 1+1 = (u 0+u 1) / u 3*(u 3 / u 1) := by field_simp
  have hL96: S.finsuppStrictBound (N ((u 0+u 1) / u 3*(u 3 / u 1))) ≤ S.finsuppStrictBound 2 := by
    have ha := w888062 D ap (u 1 / u 3) N hN (u 0 / u 1) 1
    rw [hL64, map_one, max_self, mul_one, hI0] at ha
    have e: N ((u 0+u 1) / u 3*(u 3 / u 1)) = (N ((u 0+u 1) / u 3*(u 3 / u 1)) -
        N (u 0 / u 1) - N 1)+N (u 0 / u 1)+N 1 := by ring
    rw [e]
    exact S.finsuppStrictBound.map_add_le (S.finsuppStrictBound.map_add_le ha hL118) hL52
  have hL135: S.finsuppStrictBound (N ((u 0+u 1) / u 3)) ≤ S.finsuppStrictBound 2 := by
    have hm := w861239 D ap (u 1 / u 3) N hN ((u 0+u 1) / u 3) (u 3 / u 1)
    rw [hL35, mul_one] at hm
    have hB: S.finsuppStrictBound ((u 0+u 1) / u 3*N (u 3 / u 1)) ≤ S.finsuppStrictBound 2 := by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' hb1.le).trans hL105
    have := w695460 S.finsuppStrictBound (hm.trans (mul_le_of_le_one_right' hb1.le)) hL96 hB
    rwa [Valuation.map_mul, hL35, one_mul] at this
  have hL54: u 3 / u 1 = (u 1 / u 3)⁻¹ := (inv_div _ _).symm
  have hL20: S.finsuppStrictBound (1+(u 0+u 1) / u 3) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hL7: 1+(u 0+u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at hL20
    exact zero_ne_one hL20
  have hL117: u 2 / u 3 = -(1+(u 0+u 1) / u 3) := by
    rw [show u 2 = -(u 0+u 1+u 3) by linear_combination hsum]
    field_simp
    ring
  have hL39: w563421 D (existsFrameFlat u) = -(D ((u 0+u 1) / u 3) / lam D u) / (1+(u 0+u 1) / u 3) := by
    have := w005621 D (u 1 / u 3) ((u 0+u 1) / u 3) hx0 hL5 hL7
    rw [← hL117, ← hL54] at this
    exact this
  have hg: w281531 D S.δ0 (existsFrameFlat u) 0 = N (w563421 D (existsFrameFlat u)) +
      (S.δ0 (u 1 / u 3) / (u 1 / u 3)+u 1 / u 3*S.δ0 (u 3 / u 1)) *
        (D (w563421 D (existsFrameFlat u)) / lam D u) := by
    have := w213741 D S.δ0 (u 1 / u 3) (w563421 D (existsFrameFlat u)) (w721339 D S.δ0 (existsFrameFlat u)) hx0 hL5
    rw [← hL54, ← hN] at this
    exact this
  have hE: S.finsuppStrictBound (S.δ0 (u 1 / u 3) / (u 1 / u 3)+u 1 / u 3*S.δ0 (u 3 / u 1)) ≤ S.finsuppStrictBound 2 := by
    have hm := ap.mul (u 1 / u 3) (u 3 / u 1)
    rw [hX, hx1, hL35, mul_one, mul_one] at hm
    have e: S.δ0 (u 1 / u 3) / (u 1 / u 3)+u 1 / u 3*S.δ0 (u 3 / u 1) = S.δ0 1 -
        (S.δ0 1 - u 1 / u 3*S.δ0 (u 3 / u 1) - u 3 / u 1*S.δ0 (u 1 / u 3)) := by
      rw [hL54]
      field_simp
      ring
    rw [e]
    exact S.finsuppStrictBound.map_sub_le (w641772 ap) (by simpa using hm)
  rw [← hN, hg, hL39]
  set b := (u 0+u 1) / u 3 with hL25
  set β := D b / lam D u with w675720
  set h := 1+b with w061861
  have hL48: S.finsuppStrictBound (-β / h) = S.finsuppStrictBound β := by rw [Valuation.map_div, Valuation.map_neg, hL20, div_one]
  have hL123: -β / h*h = -β := div_mul_cancel₀ _ hL7
  have hdt := w354833 D β h (lam D u) hL7 hL12
    (by rw [w061861, map_add, Derivation.map_one_eq_zero, zero_add, w675720, div_mul_cancel₀ _ hL12])
  have hL19: S.finsuppStrictBound β^2 ≤ 1 := w117257.le.trans hL6
  have hL125: S.finsuppStrictBound (D (-β / h) / lam D u)^2 < Θ := by
    rw [hdt]
    refine w847044 S.finsuppStrictBound ?_ ?_
    · rwa [Valuation.map_div, Valuation.map_neg, hL20, div_one]
    · rw [Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hL20, one_pow, div_one]
      exact lt_of_le_of_lt (by rw [sq (S.finsuppStrictBound β^2)]; exact mul_le_of_le_one_right' hL19) w117257
  have w456038: S.finsuppStrictBound (N (-β) - -β / h*N h - h*N (-β / h))^2 < S.finsuppStrictBound 2^2*Θ := by
    have hm := w861239 D ap (u 1 / u 3) N hN (-β / h) h
    rw [hL123, hL48, hL20, mul_one] at hm
    exact w365586 S.finsuppStrictBound hL22 hm w117257
  have w475049: S.finsuppStrictBound (N β+N (-β))^2 < S.finsuppStrictBound 2^2*Θ := by
    have ha := w888062 D ap (u 1 / u 3) N hN β (-β)
    rw [add_neg_cancel, hL45, Valuation.map_neg, max_self] at ha
    have e: N β+N (-β) = -(0 - N β - N (-β)) := by ring
    rw [e, Valuation.map_neg]
    exact w365586 S.finsuppStrictBound hL22 ha w117257
  have w303567: S.finsuppStrictBound (-β / h*(N h - N 1 - N b))^2 < S.finsuppStrictBound 2^2*Θ := by
    have ha := w888062 D ap (u 1 / u 3) N hN 1 b
    rw [map_one, max_eq_left hb1.le, mul_one] at ha
    refine w365586 S.finsuppStrictBound hL22 ?_ w117257
    rw [Valuation.map_mul, hL48, mul_comm]
    exact mul_le_mul_of_nonneg_right ha zero_le
  have w824431: S.finsuppStrictBound (-β / h*N 1)^2 < S.finsuppStrictBound 2^2*Θ := by
    refine w365586 S.finsuppStrictBound hL22 ?_ w117257
    rw [Valuation.map_mul, hL48, mul_comm]
    exact mul_le_mul_of_nonneg_right hL52 zero_le
  have w353047: S.finsuppStrictBound (-β / h*N b)^2 < S.finsuppStrictBound 2^2*Θ := by
    refine w365586 S.finsuppStrictBound hL22 ?_ w117257
    rw [Valuation.map_mul, hL48, mul_comm]
    exact mul_le_mul_of_nonneg_right hL135 zero_le
  have hL134: S.finsuppStrictBound ((S.δ0 (u 1 / u 3) / (u 1 / u 3)+u 1 / u 3*S.δ0 (u 3 / u 1)) *
      (D (-β / h) / lam D u))^2 < S.finsuppStrictBound 2^2*Θ := by
    refine w365586 S.finsuppStrictBound hL22 ?_ hL125
    rw [Valuation.map_mul]
    exact mul_le_mul_of_nonneg_right hE zero_le
  have key := w958383 S.finsuppStrictBound (N (-β / h)) (N β) (N (-β)) (N h) (N 1) (N b) (-β / h) h
    (S.δ0 (u 1 / u 3) / (u 1 / u 3)+u 1 / u 3*S.δ0 (u 3 / u 1)) (D (-β / h) / lam D u)
    hL7 hL20 w456038 w475049 w303567 w824431 w353047 hL134
  refine lt_of_lt_of_le ?_ hL14
  have hL18: ∀ a: Γ, a^4 = (a^2)^2 := fun a => by rw [← pow_mul]
  rw [hL18, hL18, ← mul_pow]
  exact pow_lt_pow_left₀ key zero_le two_ne_zero
theorem w354977 {F: Type} [Field F] (u0 u1 w991243 hL82 hL79 hL36 w381785: F) (h1: u1 ≠ 0)
    (h3: w991243 ≠ 0) (hs: u0+u1 ≠ 0) (hD: hL36 ≠ 0) (h2: (2: F) ≠ 0) :
    2*(u1*((u0+u1)*((hL82*w381785 - hL79*hL36) / (u1 / w991243*((u0+u1) / w991243)) / 2) / (u1*w991243))
      / (hL36 / (u1 / w991243))) = -(hL79 - hL82*w381785 / hL36) := by
  field_simp
  ring
theorem w788090 {F: Type} [Field F] (w: Valuation F Γ) (a c: F) (Y: Γ)
    (ha: w a^4 ≤ Y) (hc: w c^4 ≤ Y): w (a+c)^4 ≤ Y := by
  rcases le_total (w a) (w c) with h | h
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4).trans hc
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4).trans ha
theorem w955286 {F: Type} [Field F] (w: Valuation F Γ) (a c: F) (Y: Γ)
    (ha: w a^4 < Y) (hc: w c^4 < Y): w (a+c)^4 < Y := by
  rcases le_total (w a) (w c) with h | h
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4) hc
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4) ha
theorem w703086 {F: Type} [Field F] (w: Valuation F Γ) (x b w219439 hL10 f g J: F) (Y: Γ)
    (hY: Y ≠ 0) (hx: w x = 1) (hb: w b < 1) (hL9: J = -w219439) (hf: w f^4 ≤ Y)
    (hJY: w J^4 ≤ Y) (hG: w (f - x*(hL10 - w219439) / (x - b))^4 < Y)
    (hH: w (g+hL10 / (1+b))^4 < Y): w (f+g - J)^4 < Y := by
  have hxb: w (x - b) = 1 := by rw [w.map_sub_eq_of_lt_left (by rw [hx]; exact hb), hx]
  have h1b: w (1+b) = 1 := by
    rw [w.map_add_eq_of_lt_left (by rw [w.map_one]; exact hb), w.map_one]
  have hL146: x - b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at hxb
    exact zero_ne_one hxb
  have hL161: 1+b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at h1b
    exact zero_ne_one h1b
  have hE: w (hL10 - w219439) = w (x*(hL10 - w219439) / (x - b)) := by
    rw [map_div₀, map_mul, hx, hxb, one_mul, div_one]
  have hL78: w (hL10 - w219439)^4 ≤ Y := by
    rw [hE]
    have: x*(hL10 - w219439) / (x - b) = f + -(f - x*(hL10 - w219439) / (x - b)) := by ring
    rw [this]
    exact w788090 w _ _ Y hf (by rw [w.map_neg]; exact hG.le)
  have hL57: w w219439^4 ≤ Y := by
    rw [hL9, w.map_neg] at hJY
    exact hJY
  have hL108: w hL10^4 ≤ Y := by
    have: hL10 = (hL10 - w219439)+w219439 := by ring
    rw [this]
    exact w788090 w _ _ Y hL78 hL57
  have hL128: w b^4 < 1 := pow_lt_one₀ zero_le hb (by norm_num)
  have hL144: 0 < Y := zero_lt_iff.mpr hY
  have hL32: ∀ m: F, w m^4 ≤ Y → (w b*w m)^4 < Y := fun m hm => by
    rw [mul_pow]
    calc w b^4*w m^4 ≤ w b^4*Y := mul_le_mul_right hm _
      _ < Y := mul_lt_of_lt_one_left hL144 hL128
  have hR: w (b*(hL10 - w219439) / (x - b)+hL10*b / (1+b))^4 < Y := by
    apply w955286
    · rw [map_div₀, map_mul, hxb, div_one]
      exact hL32 _ hL78
    · rw [map_div₀, map_mul, h1b, div_one, mul_comm]
      exact hL32 _ hL108
  have key: f+g - J = (f - x*(hL10 - w219439) / (x - b))+(g+hL10 / (1+b)) +
      (b*(hL10 - w219439) / (x - b)+hL10*b / (1+b)) := by
    rw [hL9]
    field_simp
    ring
  rw [key]
  exact w955286 w _ _ Y (w955286 w _ _ Y hG hH) hR
theorem w733193 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL2: w526652 u S Θ) (hT: w749538 u S Θ) (hM: MatrixAlgCondition u S) :
    S.finsuppStrictBound ((-(u 1 / u 3*w281531 D S.δ0 u 0))+(w281531 D S.δ0 (existsFrameFlat u) 0) - (2*(u 1*nonnegativeMaxNonnegative D S.δ0 u / lam
      D u)))^4 < w580876 D S.finsuppStrictBound S.δ0 u := by
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have hs: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  obtain ⟨hx1, -, -⟩ := w115243 hu S hN hL2 hT hM
  have hC := (w156054 hu S hN hL2 hT hM).1
  have w503105: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hb1: S.finsuppStrictBound ((u 0+u 1) / u 3) < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow_of_one_le' h 2
    exact absurd (lt_of_lt_of_le hC hN.2.2.2.2.1.le) (not_lt.mpr this)
  have hL15: S.finsuppStrictBound (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hu3
  have h13: S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq hL15).mp hx1
  have hlt: S.finsuppStrictBound (u 0+u 1) < S.finsuppStrictBound (u 3) := by
    have: u 0+u 1 = (u 0+u 1) / u 3*u 3 := by field_simp
    rw [this, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hL15) hb1
  have hL3: S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) := by
    have: u 0 = -u 1+(u 0+u 1) := by ring
    rw [this, S.finsuppStrictBound.map_add_eq_of_lt_left (by rw [S.finsuppStrictBound.map_neg, h13]; exact hlt), S.finsuppStrictBound.map_neg]
  have h23: S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) := by
    have he := hu.eq
    rw [Fin.sum_univ_four] at he
    have: u 2 = -u 3 + -(u 0+u 1) := by linear_combination he
    rw [this, S.finsuppStrictBound.map_add_eq_of_lt_left (by rw [S.finsuppStrictBound.map_neg, S.finsuppStrictBound.map_neg]; exact hlt),
      S.finsuppStrictBound.map_neg]
  have hL13: w859662 S.finsuppStrictBound u = u := by simp [w859662, hL3, h23]
  have hL5: D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hL := (hN.2.2.2.2.2.1).1
    rw [hL13, show lam D u = 0 by simp [lam, subringIdentity, h0], map_zero] at hL
    exact hN.1 hL.symm
  have hL9: 2*(u 1*nonnegativeMaxNonnegative D S.δ0 u / lam D u) = -(S.δ0 ((u 0+u 1) / u 3) -
      S.δ0 (u 1 / u 3)*D ((u 0+u 1) / u 3) / D (u 1 / u 3)) := by
    have hL29: (2: F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2, Ne, map_eq_zero]
      exact two_ne_zero
    simp only [nonnegativeMaxNonnegative, jjImpl, symbol, lam, subringIdentity]
    exact w354977 _ _ _ _ _ _ _ hu1 hu3 hs hL5 hL29
  have hB := (w697005 hu S hN hL2 hT hM).1
  have hF := (w658995 hu S hN hL2 hT hM).1
  have hf: S.finsuppStrictBound (-(u 1 / u 3*w281531 D S.δ0 u 0))^4 ≤ w580876 D S.finsuppStrictBound S.δ0 u := by
    rw [← hB]
    unfold w580876
    exact le_max_left _ _
  have hL14: w580876 D S.finsuppStrictBound S.δ0 u ≠ 0 := by
    have h2: S.finsuppStrictBound 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos: (0: Γ) < S.finsuppStrictBound 2^4*Θ^2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  exact w703086 S.finsuppStrictBound (u 1 / u 3) ((u 0+u 1) / u 3) _ _ _ _ _ _ hL14 hx1 hb1 hL9 hf hF
    (w340555 hu S hN hL2 hT hM) (w329187 hu S hN hL2 hT hM)
theorem w056918 {γ γ' : Γ} (h: γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ*γ') = logLeNatAbs γ+logLeNatAbs γ' ∧ primrecSucc (γ*γ') = primrecSucc γ+primrecSucc γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add]
  simp
theorem w385440: logLeNatAbs (1: Γ) = 0 ∧ primrecSucc (1: Γ) = 0 := by
  have e: (1: Γ) = ((1: Multiplicative (ℝ ×ₗ ℤ)): Γ) := rfl
  rw [e]
  refine ⟨?_, ?_⟩ <;> simp [logLeNatAbs, primrecSucc] <;> rfl
theorem w219127 {γ: Γ} (h: γ ≠ 0) (n: ℕ) :
    logLeNatAbs (γ^n) = n*logLeNatAbs γ ∧ primrecSucc (γ^n) = n*primrecSucc γ := by
  induction n with
  | zero => simpa using w385440
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := w056918 (pow_ne_zero n h) h
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring
theorem w811432 {γ γ' : Γ} (h: γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ (logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' < primrecSucc γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
theorem w138833 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) {g h: F} (hg: g ≠ 0) (hlt: S.finsuppStrictBound h < S.finsuppStrictBound g)
    (d: S.Dir): S.w d h < S.w d g := by
  by_cases hh: h = 0
  · rw [hh, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hg)
  rw [w811432 (S.finsuppStrictBound.ne_zero_iff.mpr hh) (S.finsuppStrictBound.ne_zero_iff.mpr hg), S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero] at hlt
  rw [w811432 ((S.w d).ne_zero_iff.mpr hh) ((S.w d).ne_zero_iff.mpr hg), S.size,
    S.size]
  rcases hlt with hlt | ⟨_, hlt⟩
  · exact Or.inl hlt
  · exact absurd hlt (lt_irrefl 0)
theorem w883851 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof p K F D) (x hL1 w586492 w847787: F) (fd hL8: S.Dir → F) (a b: S.Dir → Γ) (a0 w277002: Γ)
    (hx1: S.finsuppStrictBound x = 1) (hxc: ∀ c: K, ¬ S.finsuppStrictBound (x - algebraMap K F c) < 1)
    (ha0: a0 = S.finsuppStrictBound hL1^4) (hL7: w277002 = S.finsuppStrictBound w586492^4) (hM: max a0 w277002 ≠ 0)
    (hab: ∀ d, a d*S.w d x^2*max 1 (S.w d x)^2 = S.w d (fd d)^4 ∧
      b d*max 1 (S.w d x)^2 = S.w d (hL8 d)^4)
    (htop: ∀ d, max (a d) (b d) ≤ max a0 w277002)
    (hL21: ∀ d, S.finsuppStrictBound (fd d - hL1)^4 < max a0 w277002 ∧ S.finsuppStrictBound (hL8 d - w586492)^4 < max a0 w277002)
    (hR: S.finsuppStrictBound (hL1+w586492 - w847787)^4 < max a0 w277002)
    (hL9: S.finsuppStrictBound w847787^4 < max a0 w277002) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 w277002) ∨ (1 < S.w d x ∧ b d = max a0 w277002) := by
  set M := max a0 w277002 with w357003
  have hL59: ∀ γ γ' : Γ, γ^4 < γ' ^ 4 ↔ γ < γ' := fun γ γ' =>
    pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)
  have hsum: S.finsuppStrictBound (hL1+w586492)^4 < M := by
    have hle: S.finsuppStrictBound (hL1+w586492) ≤ max (S.finsuppStrictBound (hL1+w586492 - w847787)) (S.finsuppStrictBound w847787) := by
      have := S.finsuppStrictBound.map_add (hL1+w586492 - w847787) w847787
      rwa [sub_add_cancel] at this
    rcases le_total (S.finsuppStrictBound (hL1+w586492 - w847787)) (S.finsuppStrictBound w847787) with h | h
    · rw [max_eq_right h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) hL9
    · rw [max_eq_left h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) hR
  have hfg: S.finsuppStrictBound hL1 = S.finsuppStrictBound w586492 := by
    by_contra hL0
    rcases lt_or_gt_of_ne hL0 with h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hsum
      have e: M = S.finsuppStrictBound w586492^4 := by
        rw [w357003, ha0, hL7]
        exact max_eq_right (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hsum
      have e: M = S.finsuppStrictBound hL1^4 := by
        rw [w357003, ha0, hL7]
        exact max_eq_left (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
  have hMf: M = S.finsuppStrictBound hL1^4 := by rw [w357003, ha0, hL7, hfg, max_self]
  have hMg: M = S.finsuppStrictBound w586492^4 := by rw [hMf, hfg]
  have hL34: hL1 ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMf]
    simp
  have hg0: w586492 ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMg]
    simp
  have hL73: x ≠ 0 := by
    rintro rfl
    simp at hx1
  have hL63: ∀ d, logLeNatAbs (S.w d x) = 0 := fun d => by rw [S.size, hx1, w385440.1]
  have hfd: ∀ d, S.w d (fd d) = S.w d hL1 := fun d => by
    have h0: S.finsuppStrictBound (fd d - hL1) < S.finsuppStrictBound hL1 := (hL59 _ _).mp (by rw [← hMf]; exact (hL21 d).1)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (w138833 S hL34 h0 d)
    rwa [sub_add_cancel] at this
  have hgf: ∀ d, S.w d w586492 = S.w d hL1 := fun d => by
    have h0: S.finsuppStrictBound (hL1+w586492) < S.finsuppStrictBound hL1 := (hL59 _ _).mp (by rw [← hMf]; exact hsum)
    have h1: S.w d (hL1+w586492) < S.w d (-hL1) := by
      rw [Valuation.map_neg]
      exact w138833 S hL34 h0 d
    have := Valuation.map_add_eq_of_lt_right (S.w d) h1
    have e: hL1+w586492 + -hL1 = w586492 := by ring
    rwa [e, Valuation.map_neg] at this
  have hgd: ∀ d, S.w d (hL8 d) = S.w d hL1 := fun d => by
    have h0: S.finsuppStrictBound (hL8 d - w586492) < S.finsuppStrictBound w586492 := (hL59 _ _).mp (by rw [← hMg]; exact (hL21 d).2)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (w138833 S hg0 h0 d)
    rwa [sub_add_cancel, hgf] at this
  have hF: ∀ d, S.w d hL1 ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr hL34
  have hL30: logLeNatAbs M = 4*logLeNatAbs (S.finsuppStrictBound hL1) ∧ primrecSucc M = 0 := by
    have e := w219127 (S.finsuppStrictBound.ne_zero_iff.mpr hL34) 4
    rw [hMf, e.1, e.2, S.hPrimrecSuccEqZero]
    norm_num
  have key: ∀ d, a d ≠ 0 ∧ logLeNatAbs (a d) = logLeNatAbs M ∧
      (S.w d x ≤ 1 → primrecSucc (a d)+2*primrecSucc (S.w d x) = 4*primrecSucc (S.w d hL1)) ∧
      primrecSucc (S.w d x) ≤ 2*primrecSucc (S.w d hL1) := by
    intro d
    obtain ⟨ha, hb⟩ := hab d
    rw [hfd] at ha
    rw [hgd] at hb
    have hX := (S.w d).ne_zero_iff.mpr hL73
    have hL67: max 1 (S.w d x) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have hL41: a d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← ha, h] at this
      simp at this
    have hL25: b d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← hb, h] at this
      simp at this
    have e1 := w056918 (mul_ne_zero hL41 (pow_ne_zero 2 hX)) (pow_ne_zero 2 hL67)
    have e2 := w056918 hL41 (pow_ne_zero 2 hX)
    have w694113 := w219127 hX 2
    have hL18 := w219127 hL67 2
    have hL44 := w219127 (hF d) 4
    have hL87 := w056918 hL25 (pow_ne_zero 2 hL67)
    have la := congrArg logLeNatAbs ha
    have hL50 := congrArg primrecSucc ha
    have lb := congrArg logLeNatAbs hb
    have w557745 := congrArg primrecSucc hb
    rw [e1.1, e2.1, w694113.1, hL18.1, hL44.1] at la
    rw [e1.2, e2.2, w694113.2, hL18.2, hL44.2] at hL50
    rw [hL87.1, hL18.1, hL44.1] at lb
    rw [hL87.2, hL18.2, hL44.2] at w557745
    have hlm: logLeNatAbs (max 1 (S.w d x)) = 0 := by
      rcases le_total 1 (S.w d x) with h | h
      · rw [max_eq_right h, hL63]
      · rw [max_eq_left h, w385440.1]
    rw [hlm, hL63, S.size] at la
    rw [hlm, S.size] at lb
    have hla: logLeNatAbs (a d) = logLeNatAbs M := by
      rw [hL30.1]
      push_cast at la
      linarith
    have hlb: logLeNatAbs (b d) = logLeNatAbs M := by
      rw [hL30.1]
      push_cast at lb
      linarith
    have hL159: 0 ≤ primrecSucc (a d) := by
      have := w686263 hL41 hM hla (le_trans (le_max_left _ _) (htop d))
      rwa [hL30.2] at this
    have hL163: 0 ≤ primrecSucc (b d) := by
      have := w686263 hL25 hM hlb (le_trans (le_max_right _ _) (htop d))
      rwa [hL30.2] at this
    push_cast at hL50 w557745
    refine ⟨hL41, hla, fun h => ?_, ?_⟩
    · rw [max_eq_left h, w385440.2] at hL50
      linarith
    · rcases le_total (S.w d x) 1 with h | h
      · rw [max_eq_left h, w385440.2] at hL50
        linarith
      · rw [max_eq_right h] at w557745
        linarith
  have heq := w575824 S hL1 x (fun d => (key d).2.2.2)
  obtain ⟨d, hd⟩ := (w341389 S x hx1.le hxc).2
  have hX := (S.w d).ne_zero_iff.mpr hL73
  have hlt: S.w d x < 1 := by
    rw [w811432 hX one_ne_zero, hL63, w385440.1, w385440.2]
    exact Or.inr ⟨rfl, hd⟩
  refine ⟨d, Or.inl ⟨hlt, ?_⟩⟩
  have h1 := (key d).2.2.1 hlt.le
  have h2 := heq d
  have hL101: primrecSucc (a d) = 0 := by linarith
  exact w214285 (key d).1 hM (key d).2.1 (by rw [hL101, hL30.2])
theorem w030958 {γ γ' : Γ} (h: γ ≠ 0) (h' : γ' ≠ 0) (hle: γ ≤ γ') :
    logLeNatAbs γ ≤ logLeNatAbs γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe] at hle
  rcases Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle) with h1 | ⟨h2, _⟩
  · exact h1.le
  · exact h2.le
theorem w296087 {γ γ' : Γ} (h' : γ' ≠ 0) (hl: logLeNatAbs γ < logLeNatAbs γ'): γ < γ' := by
  by_cases h: γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  by_contra hc
  exact absurd (w030958 h' h (not_lt.mp hc)) (not_le.mpr hl)
theorem w738724 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) {g h: F} (hlt: S.finsuppStrictBound g < S.finsuppStrictBound h)
    (d: S.Dir): S.w d g < S.w d h := by
  have hL65: S.finsuppStrictBound h ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hh: h ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mp hL65
  by_cases hg: g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hh)
  have hg0: S.finsuppStrictBound g ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr hg
  have hl: logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    rcases lt_or_eq_of_le (w030958 hg0 hL65 hlt.le) with h1 | h1
    · exact h1
    · exact absurd (w214285 hg0 hL65 h1 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])) hlt.ne
  apply w296087 ((S.w d).ne_zero_iff.mpr hh)
  rw [S.size, S.size]
  exact hl
theorem w024816 {γ γ' : Γ} (h: γ^4 < γ' ^ 4): γ < γ' :=
  lt_of_pow_lt_pow_left₀ 4 zero_le h
theorem w695313 (γ: Γ): γ^4 = (γ^2)^2 := by
  rw [← pow_mul]
theorem w819303 {F: Type} [Field F] (v: Valuation F Γ) {a b: F} {M: Γ}
    (ha: v a^4 < M) (hb: v b^4 < M): v (a+b)^4 < M := by
  rcases le_total (v a) (v b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le h le_rfl) 4) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le le_rfl h) 4) ha
theorem w375936 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof p K F D) (x hL1 w586492 w847787: F) (fd hL8: S.Dir → F) (a b: S.Dir → Γ) (a0 w277002: Γ)
    (hx1: S.finsuppStrictBound x = 1) (hxc: ∀ c: K, ¬ S.finsuppStrictBound (x - algebraMap K F c) < 1)
    (ha0: a0 = S.finsuppStrictBound hL1^4) (hL7: w277002 = S.finsuppStrictBound w586492^4) (hM: max a0 w277002 ≠ 0)
    (hab: ∀ d, a d*S.w d x^2*max 1 (S.w d x)^2 = S.w d (fd d)^4 ∧
      b d*max 1 (S.w d x)^2 = S.w d (hL8 d)^4)
    (htop: ∀ d, max (a d) (b d) ≤ max a0 w277002)
    (hL21: ∀ d, S.finsuppStrictBound (fd d - hL1)^4 < max a0 w277002 ∧ S.finsuppStrictBound (hL8 d - w586492)^4 < max a0 w277002)
    (hR: S.finsuppStrictBound (hL1+w586492 - w847787)^4 < max a0 w277002)
    (hL4: S.Dir → F) (hL9: S.finsuppStrictBound w847787^4 = max a0 w277002)
    (hL24: ∀ d, S.w d x < 1 → S.w d (hL4 d)^2 = S.finsuppStrictBound w847787^2*S.w d x)
    (hL66: ∀ d, S.finsuppStrictBound (hL4 d - w847787)^4 < max a0 w277002) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 w277002) ∨ (1 < S.w d x ∧ b d = max a0 w277002) := by
  have hx0: x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx1
    exact zero_ne_one hx1
  have hL23: ∀ d, S.w d x ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr hx0
  have hL109: ∀ d, S.finsuppStrictBound (hL4 d) = S.finsuppStrictBound w847787 := by
    intro d
    have h1: S.finsuppStrictBound (hL4 d - w847787) < S.finsuppStrictBound w847787 := w024816 (by rw [hL9]; exact hL66 d)
    have h2 := S.finsuppStrictBound.map_add_eq_of_lt_left h1
    rwa [show w847787+(hL4 d - w847787) = hL4 d by ring] at h2
  have hJx: ∀ d, S.w d x < 1 → S.w d (hL4 d)^4 = max a0 w277002*S.w d x^2 := by
    intro d hd
    rw [w695313, hL24 d hd, mul_pow, ← w695313, hL9]
  have hL32: ∀ d e, S.finsuppStrictBound e^4 < max a0 w277002 → S.w d e < S.w d (hL4 d) := by
    intro d e he
    apply w738724 S _ d
    rw [hL109 d]
    exact w024816 (by rw [hL9]; exact he)
  obtain ⟨⟨dp, w350140⟩, ⟨w833574, w441784⟩⟩ := w341389 S x hx1.le hxc
  have hxz: S.w w833574 x < 1 := by
    by_contra hc
    have h1 := w686263 (S.finsuppStrictBound.ne_zero_iff.mpr hx0) (hL23 w833574) (S.size w833574 x).symm
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.hPrimrecSuccEqZero] at h1
    omega
  have hxp: 1 < S.w dp x := by
    by_contra hc
    have h1 := w686263 (hL23 dp) (S.finsuppStrictBound.ne_zero_iff.mpr hx0) (S.size dp x)
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.hPrimrecSuccEqZero] at h1
    omega
  rcases eq_or_lt_of_le (le_max_right a0 w277002) with w774095 | w774095
  ·
    have hL33: S.finsuppStrictBound w586492^4 = max a0 w277002 := by rw [← hL7]; exact w774095
    have hg0: S.finsuppStrictBound w586492 ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num)] at hL33
      exact hM hL33.symm
    have hL110: w586492 ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mp hg0
    have hgd: ∀ d, S.w d (hL8 d) = S.w d w586492 := by
      intro d
      have h1: S.finsuppStrictBound (hL8 d - w586492) < S.finsuppStrictBound w586492 := w024816 (by rw [hL33]; exact (hL21 d).2)
      have h2 := (S.w d).map_add_eq_of_lt_left (w738724 S h1 d)
      rwa [show w586492+(hL8 d - w586492) = hL8 d by ring] at h2
    have hP: ∀ d, S.w d w586492^4 ≤ max a0 w277002*S.w d x^2 := by
      intro d
      rcases lt_or_ge (S.w d x) 1 with hxd | hxd
      · have hfd: S.w d (fd d) ≤ S.w d (hL4 d) := by
          apply le_of_pow_le_pow_left₀ (by norm_num: (4: ℕ) ≠ 0) zero_le
          rw [← (hab d).1, max_eq_left hxd.le, one_pow, mul_one, hJx d hxd]
          exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (htop d)) zero_le
        have hE: S.finsuppStrictBound (fd d+hL8 d - hL4 d)^4 < max a0 w277002 := by
          have e: fd d+hL8 d - hL4 d =
              (fd d - hL1)+((hL8 d - w586492)+((hL1+w586492 - w847787) + -(hL4 d - w847787))) := by ring
          rw [e]
          exact w819303 _ (hL21 d).1 (w819303 _ (hL21 d).2
            (w819303 _ hR (by rw [Valuation.map_neg]; exact hL66 d)))
        have hL97: S.w d (hL8 d) ≤ S.w d (hL4 d) := by
          have e: hL8 d = (hL4 d - fd d)+(fd d+hL8 d - hL4 d) := by ring
          rw [e]
          exact (S.w d).map_add_le ((S.w d).map_sub_le le_rfl hfd) (hL32 d _ hE).le
        rw [← hgd d, ← hJx d hxd]
        exact pow_le_pow_left₀ zero_le hL97 4
      · have h2 := (hab d).2
        rw [max_eq_right hxd, hgd d] at h2
        rw [← h2]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (htop d)) zero_le
    by_contra hno
    have hL25: b dp ≠ max a0 w277002 := fun h => hno ⟨dp, Or.inr ⟨hxp, h⟩⟩
    have hbd' : b dp < max a0 w277002 := lt_of_le_of_ne ((le_max_right _ _).trans (htop dp)) hL25
    have hstrict: S.w dp w586492^4 < max a0 w277002*S.w dp x^2 := by
      have h2 := (hab dp).2
      rw [max_eq_right hxp.le, hgd dp] at h2
      rw [← h2]
      exact mul_lt_mul_of_pos_right hbd' (zero_lt_iff.mpr (pow_ne_zero 2 (hL23 dp)))
    have hy: w586492^2 / x ≠ 0 := div_ne_zero (pow_ne_zero 2 hL110) hx0
    have hconv: ∀ d, S.w d (w586492^2 / x) ≤ S.finsuppStrictBound (w586492^2 / x) := by
      intro d
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_le_iff₀ (zero_lt_iff.mpr (hL23 d))]
      apply le_of_pow_le_pow_left₀ (by norm_num: (2: ℕ) ≠ 0) zero_le
      rw [← w695313, mul_pow, ← w695313, hL33]
      exact hP d
    have hL154 := flat S _ hy hconv
    have hlt: S.w dp (w586492^2 / x) < S.finsuppStrictBound (w586492^2 / x) := by
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_lt_iff₀ (zero_lt_iff.mpr (hL23 dp))]
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [← w695313, mul_pow, ← w695313, hL33]
      exact hstrict
    exact absurd (hL154 dp) hlt.ne
  ·
    refine ⟨w833574, Or.inl ⟨hxz, ?_⟩⟩
    have hg: S.finsuppStrictBound (-w586492)^4 < max a0 w277002 := by rw [Valuation.map_neg, ← hL7]; exact w774095
    have hE: S.finsuppStrictBound (fd w833574 - hL4 w833574)^4 < max a0 w277002 := by
      have e: fd w833574 - hL4 w833574 = (fd w833574 - hL1)+((hL1+w586492 - w847787)+(-w586492 + -(hL4 w833574 - w847787))) := by
        ring
      rw [e]
      exact w819303 _ (hL21 w833574).1 (w819303 _ hR (w819303 _ hg
        (by rw [Valuation.map_neg]; exact hL66 w833574)))
    have hf: S.w w833574 (fd w833574) = S.w w833574 (hL4 w833574) := by
      have h1 := (S.w w833574).map_add_eq_of_lt_left (hL32 w833574 _ hE)
      rwa [show hL4 w833574+(fd w833574 - hL4 w833574) = fd w833574 by ring] at h1
    have h2 := (hab w833574).1
    rw [max_eq_left hxz.le, one_pow, mul_one, hf, hJx w833574 hxz] at h2
    exact mul_right_cancel₀ (pow_ne_zero 2 (hL23 w833574)) h2
end w389668
theorem w389668: w574294 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN hL2 hT hM
  obtain ⟨hx1, hxc, hdir⟩ := w389668.w115243 hu S hN hL2 hT hM
  obtain ⟨ha0, hL7, hab⟩ := w389668.w697005 hu S hN hL2 hT hM
  have hDf := w389668.w115388 hu S hN hL2 hT hM
  have hL69 := w389668.w962905 hu S hN hL2 hT hM
  obtain ⟨hL141, hL24⟩ := w389668.w658995 hu S hN hL2 hT hM
  have hR := w389668.w733193 hu S hN hL2 hT hM
  have hL14: w580876 D S.finsuppStrictBound S.δ0 u ≠ 0 := by
    have h2: S.finsuppStrictBound 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos: (0: Γ) < S.finsuppStrictBound 2^4*Θ^2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  have key: ∃ d, (S.w d (u 1 / u 3) < 1 ∧ w680947 D (S.w d) (S.δ d) u = w580876 D S.finsuppStrictBound S.δ0 u) ∨
      (1 < S.w d (u 1 / u 3) ∧ w680947 D (S.w d) (S.δ d) (existsFrameFlat u) = w580876 D S.finsuppStrictBound S.δ0 u) := by
    rcases lt_or_eq_of_le hL141 with hlt | heq
    · exact w389668.w883851 S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3*w281531 D (S.δ d) u 0))
        (fun d => w281531 D (S.δ d) (existsFrameFlat u) 0) (fun d => w680947 D (S.w d) (S.δ d) u)
        (fun d => w680947 D (S.w d) (S.δ d) (existsFrameFlat u)) _ _ hx1 hxc ha0 hL7 hL14 hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, hL69 d⟩) hR hlt
    · exact w389668.w375936 S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3*w281531 D (S.δ d) u 0))
        (fun d => w281531 D (S.δ d) (existsFrameFlat u) 0) (fun d => w680947 D (S.w d) (S.δ d) u)
        (fun d => w680947 D (S.w d) (S.δ d) (existsFrameFlat u)) _ _ hx1 hxc ha0 hL7 hL14 hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, hL69 d⟩) hR (fun d => 2*(u 1*nonnegativeMaxNonnegative D (S.δ d) u / lam D u)) heq hL24
        (fun d => (hDf d).2)
  obtain ⟨d, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := key
  · exact ⟨u, by simp, d, (hdir d).1.mpr hx, hy⟩
  · refine ⟨existsFrameFlat u, by simp, d, ?_, hy⟩
    simpa [existsFrameFlat] using (hdir d).2.mpr hx
end Arithmetic.FourTermFunctionFields
end
end
