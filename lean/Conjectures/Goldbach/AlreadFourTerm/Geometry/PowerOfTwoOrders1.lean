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

section
/- P.M21850 · FourTermFunctionFields.DirPointSubmodule -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w624849
theorem w982526 {a b: Γ} (hb: b ≠ 0) (h: logLeNatAbs a < logLeNatAbs b): a < b := by
  by_cases ha: a = 0
  · subst ha; exact zero_lt_iff.2 hb
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
    unfold logLeNatAbs at h
    simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
    rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
    exact Prod.Lex.lt_iff.2 (Or.inl h)
theorem w566661 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h1: logLeNatAbs a = logLeNatAbs b) (h2: primrecSucc a = primrecSucc b) :
    a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold logLeNatAbs at h1
  unfold primrecSucc at h2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 h2
  have h: ofLex (Multiplicative.toAdd x) = ofLex (Multiplicative.toAdd y) := Prod.ext h1 h2
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))
theorem w351658 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof p K F D) (g: F) (h: ∀ d, 0 ≤ primrecSucc (S.w d g)) (d: S.Dir): primrecSucc (S.w d g) = 0 := by
  have hsum := S.sum g
  rw [finsum_eq_sum_of_support_subset_of_finite _ (s := {d | primrecSucc (S.w d g) ≠ 0})
    (fun x hx => hx) (S.fin g)] at hsum
  by_contra hd
  exact hd ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).1 hsum d (by simpa using hd))
theorem w934988 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof p K F D) (d: S.Dir) {g e: F} (hg: g ≠ 0) (h: logLeNatAbs (S.finsuppStrictBound e) < logLeNatAbs (S.finsuppStrictBound g)) :
    S.w d (g+e) = S.w d g := by
  apply Valuation.map_eq_of_sub_lt
  rw [add_sub_cancel_left]
  apply w982526 ((Valuation.ne_zero_iff _).2 hg)
  rw [S.size, S.size]
  exact h
theorem w783618 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w (existsFrameFlat u) = existsFrameFlat (w859662 w u) := by
  funext i
  by_cases h1: w (u 1) < w (u 0) <;> by_cases h3: w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [w859662, existsFrameFlat, h1, h3, Equiv.swap_apply_def]
theorem valueEqZero_15: logLeNatAbs (1: Γ) = 0 := by
  have h: (1: Γ) = ((1: Multiplicative (ℝ ×ₗ ℤ)): Γ) := rfl
  rw [h]; unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl
theorem normRightCongrRight: primrecSucc (1: Γ) = 0 := by
  have h: (1: Γ) = ((1: Multiplicative (ℝ ×ₗ ℤ)): Γ) := rfl
  rw [h]; unfold primrecSucc
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl
theorem w425041 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h1: primrecSucc a = primrecSucc b) (h: a < b) :
    logLeNatAbs a < logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold logLeNatAbs
  unfold primrecSucc at h1
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · exact absurd h1 (ne_of_lt h)
theorem w109515 {a: Γ} (ha: a ≠ 0) (ho: primrecSucc a = 0) (h: a < 1): logLeNatAbs a < 0 := by
  have h' := w425041 ha one_ne_zero (by rw [ho, normRightCongrRight]) h
  rwa [valueEqZero_15] at h'
theorem w887355 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (hm: ¬ MatrixAlgCondition u S) :
    ∃ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u ∧ ∀ d, maxCoordinateValuation (S.w d) u = S.w d (u i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (u i))
  have hi' : S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u := hi.symm
  refine ⟨i, hi', fun d => le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup (f :=
    fun i => S.w d (u i)) (Finset.mem_univ i))⟩
  have hui: S.finsuppStrictBound (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  by_cases hj: S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u
  · simp only [MatrixAlgCondition, not_exists, not_and, not_forall, not_not] at hm
    obtain ⟨c, hc⟩ := hm i j hi'
    set q := u j / u i with hq
    have hL53: S.finsuppStrictBound q = 1 := by
      rw [hq, map_div₀, hj, ← hi', div_self hui]
    have hc1: S.finsuppStrictBound (algebraMap K F c) = 1 := by
      rw [← hL53]; apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap, hL53]; exact hc
    have hdc: S.w d (algebraMap K F c) = 1 := by
      apply w566661 _ one_ne_zero
      · rw [S.size, hc1]
      · rw [S.const, normRightCongrRight]
      · intro h0
        have := S.size d (algebraMap K F c)
        rw [h0, hc1, valueEqZero_15] at this
        rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
        exact zero_ne_one hc1
    have hL101: S.w d q = 1 := by
      rw [← hdc]
      by_cases hqc: q - algebraMap K F c = 0
      · rw [sub_eq_zero.1 hqc]
      · apply Valuation.map_eq_of_sub_lt
        rw [Valuation.map_sub_swap]
        apply w982526 (by rw [hdc]; exact one_ne_zero)
        rw [S.size, S.size, hc1, valueEqZero_15]
        have h0 := w425041 ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
          (by rw [S.hPrimrecSuccEqZero, normRightCongrRight]) hc
        rw [Valuation.map_sub_swap]
        rwa [valueEqZero_15] at h0
    have: u j = q*u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
    rw [this, map_mul, hL101, one_mul]
  · have hlt: S.finsuppStrictBound (u j) < S.finsuppStrictBound (u i) := by
      rw [hi']; exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i))
        (Finset.mem_univ j)) hj
    apply le_of_lt
    apply w982526 ((Valuation.ne_zero_iff _).2 (hu i))
    rw [S.size, S.size]
    exact w425041 ((Valuation.ne_zero_iff _).2 (hu j)) hui (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt
theorem w686263 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h1: logLeNatAbs a = logLeNatAbs b) (h: a ≤ b) :
    primrecSucc b ≤ primrecSucc a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold logLeNatAbs at h1
  unfold primrecSucc
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h1 ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd h1 (ne_of_lt h)
  · exact neg_le_neg h
theorem w965760 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) {G: F} (hG: G ≠ 0)
    (h: ∀ d, S.w d G ≤ S.finsuppStrictBound G) (d: S.Dir): S.w d G = S.finsuppStrictBound G := by
  have hL0: ∀ d, S.w d G ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hG
  have h0: S.finsuppStrictBound G ≠ 0 := (Valuation.ne_zero_iff _).2 hG
  have hL131: ∀ d, 0 ≤ primrecSucc (S.w d G) := fun d => by
    have := w686263 (hL0 d) h0 (S.size d G) (h d)
    rwa [S.hPrimrecSuccEqZero] at this
  exact w566661 (hL0 d) h0 (S.size d G) (by rw [w351658 S G hL131 d, S.hPrimrecSuccEqZero])
theorem w707312 {F: Type} [Field F] (w: Valuation F Γ) (a b: Fin 4 → F)
    (h: ∀ i, ∃ j, a i = b j): maxCoordinateValuation w a ≤ maxCoordinateValuation w b := by
  unfold maxCoordinateValuation
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨j, hj⟩ := h i
  rw [hj]
  exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ j)
theorem w823028 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ τ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ ∘ τ) = maxCoordinateValuation w u := by
  apply le_antisymm
  · exact w707312 w _ _ fun i => ⟨σ (τ i), rfl⟩
  · exact w707312 w _ _ fun i => ⟨τ.symm (σ.symm i), by simp⟩
theorem w509598 {F: Type} [Field F] (w: Valuation F Γ) (u b: Fin 4 → F)
    (hb: b ∈ [u, existsFrameFlat u]) :
    maxCoordinateValuation w (w859662 w b) = maxCoordinateValuation w u := by
  have hs: maxCoordinateValuation w (w859662 w b) = maxCoordinateValuation w b := w823028 w b _ _
  rw [hs]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · rfl
  · apply le_antisymm
    · apply w707312
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    · apply w707312
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
theorem w071693 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (hm: ¬ MatrixAlgCondition u S) {i j: Fin 4}
    (hi: S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) (hj: S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u) (d: S.Dir) :
    S.w d (u j) = S.w d (u i) := by
  have hui: S.finsuppStrictBound (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  simp only [MatrixAlgCondition, not_exists, not_and, not_forall, not_not] at hm
  obtain ⟨c, hc⟩ := hm i j hi
  set q := u j / u i with hq
  have hL53: S.finsuppStrictBound q = 1 := by
    rw [hq, map_div₀, hj, ← hi, div_self hui]
  have hc1: S.finsuppStrictBound (algebraMap K F c) = 1 := by
    rw [← hL53]; apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hL53]; exact hc
  have hdc: S.w d (algebraMap K F c) = 1 := by
    apply w566661 _ one_ne_zero
    · rw [S.size, hc1]
    · rw [S.const, normRightCongrRight]
    · intro h0
      have := S.size d (algebraMap K F c)
      rw [h0, hc1, valueEqZero_15] at this
      rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
      exact zero_ne_one hc1
  have hL101: S.w d q = 1 := by
    rw [← hdc]
    by_cases hqc: q - algebraMap K F c = 0
    · rw [sub_eq_zero.1 hqc]
    · apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap]
      apply w982526 (by rw [hdc]; exact one_ne_zero)
      rw [S.size, S.size, hc1, valueEqZero_15]
      have h0 := w425041 ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
        (by rw [S.hPrimrecSuccEqZero, normRightCongrRight]) hc
      rw [Valuation.map_sub_swap]
      rwa [valueEqZero_15] at h0
  have: u j = q*u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
  rw [this, map_mul, hL101, one_mul]
theorem w953985 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) (d: S.Dir) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0)
    (h: S.finsuppStrictBound x < S.finsuppStrictBound y): S.w d x < S.w d y := by
  apply w982526 ((Valuation.ne_zero_iff _).2 hy)
  rw [S.size, S.size]
  exact w425041 ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h
theorem w222842 {F: Type} [Field F] (w: Valuation F Γ) {x y: F} {N: Γ}
    (hxy: w (x+y) < N) (h: w y = N ∨ w x = N) :
    w x = N ∧ w y = N := by
  by_contra hL0
  have hd: w x ≠ w y := by
    intro heq
    rcases h with h | h
    · exact hL0 ⟨heq.trans h, h⟩
    · exact hL0 ⟨h, heq.symm.trans h⟩
  have hm := (Valuation.map_add_of_distinct_val _ hd) ▸ hxy
  rcases h with h | h
  · exact (lt_of_le_of_lt (le_max_right _ _) hm).ne h
  · exact (lt_of_le_of_lt (le_max_left _ _) hm).ne h
theorem w368585 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL1: w526652 u S Θ) (hY: w749538 u S Θ) (hM: ¬ MatrixAlgCondition u S) {b: Fin 4 → F}
    (hb: b ∈ [u, existsFrameFlat u]) (hmax: w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u) (d: S.Dir)
        (h3: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) :
    w859662 (S.w d) b = w859662 S.finsuppStrictBound b ∨ (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) = S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) ∧
      S.w d (w859662 S.finsuppStrictBound b 1) < S.w d (w859662 S.finsuppStrictBound b 0) ∧
      w859662 (S.w d) b = w859662 S.finsuppStrictBound b ∘ (Equiv.swap (0: Fin 4) 1: Perm (Fin 4))) := by
  have hnb: ∀ k, b k ≠ 0 := by
    intro k
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne k
    · rw [List.mem_singleton.1 h]; fin_cases k <;> simp [existsFrameFlat, hu.ne]
  have hL10: S.finsuppStrictBound (u 0+u 1) < maxCoordinateValuation S.finsuppStrictBound u := hN.2.2.2.2.2.1.2.1
  have hL43: S.finsuppStrictBound (b 3) = maxCoordinateValuation S.finsuppStrictBound u ∨ S.finsuppStrictBound (b 2) = maxCoordinateValuation S.finsuppStrictBound u := by
    unfold w859662 at h3
    by_cases h1: S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 0) <;> by_cases h2: S.finsuppStrictBound (b 3) < S.finsuppStrictBound (b 2) <;>
      simp [h1, h2, Equiv.swap_apply_def] at h3 <;> tauto
  have key: S.finsuppStrictBound (b 2) = S.finsuppStrictBound (b 3) ∧ S.w d (b 2) = S.w d (b 3) := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h] at hL43 ⊢
      have hsum: u 2+u 3 = -(u 0+u 1) := by
        have := hu.eq
        rw [Fin.sum_univ_four] at this
        linear_combination this
      obtain ⟨h2, h3⟩ := w222842 S.finsuppStrictBound
        (by rw [hsum, Valuation.map_neg]; exact hL10) hL43
      exact ⟨h2.trans h3.symm, (w071693 S u hu.ne hM h2 h3 d).symm⟩
    · rw [List.mem_singleton.1 h] at hL43 ⊢
      have hL136: S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u ∨ S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u := hL43
      obtain ⟨h0, h1⟩ := w222842 S.finsuppStrictBound hL10 hL136
      exact ⟨h0.trans h1.symm, (w071693 S u hu.ne hM h0 h1 d).symm⟩
  have hL44: ¬ S.finsuppStrictBound (b 3) < S.finsuppStrictBound (b 2) := by rw [key.1]; exact lt_irrefl _
  have hL76: ¬ S.w d (b 3) < S.w d (b 2) := by rw [key.2]; exact lt_irrefl _
  by_cases hA: S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 0)
  · left
    unfold w859662
    simp only [hA, w953985 S d (hnb 1) (hnb 0) hA, hL44, hL76, ↓reduceIte]
  · by_cases hB: S.finsuppStrictBound (b 0) < S.finsuppStrictBound (b 1)
    · left
      unfold w859662
      simp only [hA, lt_asymm (w953985 S d (hnb 0) (hnb 1) hB), hL44, hL76, ↓reduceIte]
    · have hL2: S.finsuppStrictBound (b 0) = S.finsuppStrictBound (b 1) := le_antisymm (not_lt.1 hA) (not_lt.1 hB)
      by_cases hL107: S.w d (b 1) < S.w d (b 0)
      · right
        unfold w859662
        simp only [hA, hL107, hL44, hL76, ↓reduceIte, Equiv.Perm.coe_one, Function.comp_id,
          Function.comp_apply, id, and_true]
        exact hL2
      · left
        unfold w859662
        simp only [hA, hL107, hL44, hL76, ↓reduceIte]
theorem w943752 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof p K F D) (d: S.Dir) (x Y w279962: F) (hx: x ≠ 0) (hL7: w279962 ≠ 0)
    (h: logLeNatAbs (S.finsuppStrictBound (Y - w279962)) < logLeNatAbs (S.finsuppStrictBound w279962)): S.w d (x*Y^4) = S.w d (x*w279962^4) := by
  by_cases h0: Y - w279962 = 0
  · rw [sub_eq_zero.1 h0]
  have hL121: S.finsuppStrictBound w279962 ≠ 0 := (Valuation.ne_zero_iff _).2 hL7
  have hlt: S.finsuppStrictBound (Y - w279962) < S.finsuppStrictBound w279962 := w982526 hL121 h
  have hY: S.finsuppStrictBound Y = S.finsuppStrictBound w279962 := Valuation.map_eq_of_sub_lt _ hlt
  have hL178: S.finsuppStrictBound (Y^3+Y^2*w279962+Y*w279962^2+w279962^3) ≤ S.finsuppStrictBound w279962^3 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_ <;>
      simp only [map_mul, map_pow, hY] <;>
      first
        | exact le_rfl
        | exact le_of_eq (pow_succ _ 2).symm
        | exact le_of_eq (pow_succ' _ 2).symm
  have he: x*Y^4 =
      x*w279962^4+x*((Y - w279962)*(Y^3+Y^2*w279962+Y*w279962^2+w279962^3)) := by
    ring
  rw [he]
  have hg: x*w279962^4 ≠ 0 := mul_ne_zero hx (pow_ne_zero 4 hL7)
  by_cases he0: x*((Y - w279962)*(Y^3+Y^2*w279962+Y*w279962^2+w279962^3)) = 0
  · rw [he0, add_zero]
  apply w934988 S d hg
  apply w425041 ((Valuation.ne_zero_iff _).2 he0) ((Valuation.ne_zero_iff _).2 hg)
    (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
  rw [map_mul, map_mul, map_mul, map_pow]
  have hx0: 0 < S.finsuppStrictBound x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  apply mul_lt_mul_of_pos_left _ hx0
  calc S.finsuppStrictBound (Y - w279962)*S.finsuppStrictBound (Y^3+Y^2*w279962+Y*w279962^2+w279962^3)
        ≤ S.finsuppStrictBound (Y - w279962)*S.finsuppStrictBound w279962^3 := by gcongr
    _ < S.finsuppStrictBound w279962*S.finsuppStrictBound w279962^3 := mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.2 hL121) 3)
    _ = S.finsuppStrictBound w279962^4 := (pow_succ' _ 3).symm
theorem w040944 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl
theorem w091159 {a: Γ} (ha: a ≠ 0): logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  have h := w040944 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valueEqZero_15] at h
  linarith
theorem w102664 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  rw [div_eq_mul_inv, w040944 ha (inv_ne_zero hb), w091159 hb]
  ring
theorem w436109 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih =>
    rw [pow_succ, w040944 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
theorem w179371 {a b: Γ} (ha: primrecSucc a = 0) (hb: primrecSucc b = 0): primrecSucc (a*b) = 0 := by
  by_cases h0: a = 0
  · rw [h0, zero_mul]; exact ha ▸ h0 ▸ rfl
  by_cases h1: b = 0
  · rw [h1, mul_zero]; exact hb ▸ h1 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 h1
  rw [← WithZero.coe_mul]
  unfold primrecSucc at ha hb ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha hb ⊢
  show -((ofLex (Multiplicative.toAdd x)).2+(ofLex (Multiplicative.toAdd y)).2) = 0
  linarith
theorem w474919 {a: Γ} (ha: primrecSucc a = 0): primrecSucc a⁻¹ = 0 := by
  by_cases h0: a = 0
  · rw [h0, inv_zero]; exact ha ▸ h0 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  rw [← WithZero.coe_inv]
  unfold primrecSucc at ha ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha ⊢
  show -(-(ofLex (Multiplicative.toAdd x)).2) = 0
  linarith
theorem w608955 {a b: Γ} (ha: primrecSucc a = 0) (hb: primrecSucc b = 0): primrecSucc (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact w179371 ha (w474919 hb)
theorem w415659 {a: Γ} (ha: primrecSucc a = 0) (n: ℕ): primrecSucc (a^n) = 0 := by
  induction n with
  | zero => simpa using normRightCongrRight
  | succ n ih => rw [pow_succ]; exact w179371 ih ha
theorem w113966 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (hL75: primrecSucc a = 0) (hL82: primrecSucc b = 0) :
    a ≤ b ↔ logLeNatAbs a ≤ logLeNatAbs b := by
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · rw [h]
    · exact le_of_lt (w425041 ha hb (hL75.trans hL82.symm) h)
  · intro h
    by_contra h'
    have := w425041 hb ha (hL82.trans hL75.symm) (not_le.1 h')
    linarith
theorem w649954 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (hL75: primrecSucc a = 0) (hL82: primrecSucc b = 0) :
    a < b ↔ logLeNatAbs a < logLeNatAbs b := by
  rw [← not_le, ← not_le, w113966 hb ha hL82 hL75]
theorem w096677 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (hL8 δ0: F → F) (φ c: F) (a: Fin 4 → F) (h0: a 0 ≠ 0) (h1: a 1 ≠ 0) (h3: a 3 ≠ 0)
    (hl: lam D a ≠ 0) (h2: (2: F) ≠ 0) :
    w281531 D hL8 a c - w281531 D δ0 a c =
      (hL8 (w563421 D a) - δ0 (w563421 D a) - φ*D (w563421 D a)) -
      (hL8 (a 1 / a 3) - δ0 (a 1 / a 3) - φ*D (a 1 / a 3)) / (a 1 / a 3) *
        (D (w563421 D a) / lam D a) +
      c*w563421 D a*((hL8 (a 0 / a 1) - δ0 (a 0 / a 1) - φ*D (a 0 / a 1)) / (a 0 / a 1) -
        (hL8 (a 1 / a 3) - δ0 (a 1 / a 3) - φ*D (a 1 / a 3)) / (a 1 / a 3)*w563421 D a) := by
  have hg: a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh: a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have hT: D (a 0 / a 1) = w563421 D a*lam D a*(a 0 / a 1) := by
    unfold w563421; rw [div_mul_cancel₀ _ hl]; unfold subringIdentity; field_simp
  have hL: D (a 1 / a 3) = lam D a*(a 1 / a 3) := by
    unfold lam subringIdentity; field_simp
  unfold w281531 w721339 jjImpl symbol
  rw [hT, hL]
  generalize D (w563421 D a) = X at *
  generalize w563421 D a = T at *
  generalize lam D a = l at *
  generalize a 0 / a 1 = g at *
  generalize a 1 / a 3 = h at *
  field_simp
  ring
theorem w339171 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (hL8 δ0: F → F) (φ c: F) (a: Fin 4 → F) (h0: a 0 ≠ 0) (h1: a 1 ≠ 0)
    (h3: a 3 ≠ 0) (h2: (2: F) ≠ 0) (he: ∀ g, w (hL8 g - δ0 g - φ*D g) ≤ w 2*w g)
    (hc: w c ≤ 1) (ht: w (w563421 D a) ≤ 1) :
    w (w281531 D hL8 a c - w281531 D δ0 a c) ≤ w 2*max (w (w563421 D a)) (w (D (w563421 D a) / lam D a)) := by
  by_cases hl: lam D a = 0
  · have hT: w563421 D a = 0 := by unfold w563421; rw [hl, div_zero]
    have hd: w281531 D hL8 a c - w281531 D δ0 a c = hL8 0 - δ0 0 - φ*D 0 := by
      unfold w281531; rw [hT, hl]; simp
    rw [hd]
    refine le_trans (he 0) ?_
    rw [map_zero, mul_zero]
    exact zero_le
  rw [w096677 D hL8 δ0 φ c a h0 h1 h3 hl h2]
  have hE: ∀ g, g ≠ 0 → w ((hL8 g - δ0 g - φ*D g) / g) ≤ w 2 := by
    intro g hg
    have hw: w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc w (hL8 g - δ0 g - φ*D g)*(w g)⁻¹ ≤ w 2*w g*(w g)⁻¹ :=
          mul_le_mul' (he g) le_rfl
      _ = w 2 := mul_inv_cancel_right₀ hw _
  have hL115 := hE _ (div_ne_zero h1 h3)
  have hL132 := hE _ (div_ne_zero h0 h1)
  set M := max (w (w563421 D a)) (w (D (w563421 D a) / lam D a)) with hM
  have hL109: w (w563421 D a) ≤ M := le_max_left _ _
  have hL67: w (D (w563421 D a) / lam D a) ≤ M := le_max_right _ _
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact le_trans (he _) (mul_le_mul' le_rfl hL109)
    · rw [map_mul]; exact mul_le_mul' hL115 hL67
  · have hL153: w ((hL8 (a 0 / a 1) - δ0 (a 0 / a 1) - φ*D (a 0 / a 1)) / (a 0 / a 1) -
        (hL8 (a 1 / a 3) - δ0 (a 1 / a 3) - φ*D (a 1 / a 3)) / (a 1 / a 3)*w563421 D a) ≤ w 2 := by
      apply Valuation.map_sub_le _ hL132
      rw [map_mul]
      calc _ ≤ w 2*1 := mul_le_mul' hL115 ht
        _ = w 2 := mul_one _
    rw [map_mul, map_mul]
    calc w c*w (w563421 D a)*_ ≤ 1*M*w 2 := mul_le_mul' (mul_le_mul' hc hL109) hL153
      _ = w 2*M := by rw [one_mul, mul_comm]
theorem w958588 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    w (w859662 w b 0) ≤ w (w859662 w b 1) := by
  unfold w859662
  split_ifs with h1 h2 <;> simp [Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1
theorem w704402 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    w859662 w b 2+w859662 w b 3 = b 2+b 3 := by
  unfold w859662
  split_ifs <;> simp [Equiv.swap_apply_def] <;> ring
theorem w706432 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL1: w526652 u S Θ) (hY: w749538 u S Θ) (hM: ¬ MatrixAlgCondition u S) {b: Fin 4 → F}
    (hb: b ∈ [u, existsFrameFlat u]) (hmax: w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u) (d: S.Dir)
        (h3: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (hz: w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound b))
    (ht: S.finsuppStrictBound (w563421 D (w859662 S.finsuppStrictBound b)) ≤ 1) (c: F) (hc: c = 0 ∨ c = 1 / 7) (hL0: w281531 D (S.δ d)
        (w859662 S.finsuppStrictBound b) c ≠ w281531 D S.δ0 (w859662 S.finsuppStrictBound b) c) :
    logLeNatAbs (S.finsuppStrictBound (w281531 D (S.δ d) (w859662 S.finsuppStrictBound b) c - w281531 D S.δ0 (w859662 S.finsuppStrictBound b) c)) <
      logLeNatAbs (S.finsuppStrictBound (w281531 D S.δ0 (w859662 S.finsuppStrictBound b)
               (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then 1 / 7 else 0))) := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [existsFrameFlat, hu.ne]
  have hbs: S.finsuppStrictBound (b 2+b 3) = S.finsuppStrictBound (u 0+u 1) := by
    rcases List.mem_cons.1 hb with h | h
    · have h4 := hu.eq
      rw [Fin.sum_univ_four] at h4
      have: u 2+u 3 = -(u 0+u 1) := by linear_combination h4
      rw [h, this, Valuation.map_neg]
    · rw [List.mem_singleton.1 h]; simp [existsFrameFlat]
  have hL31 := w704402 S.finsuppStrictBound b
  have hL10 := w958588 S.finsuppStrictBound b
  have hL96: maxCoordinateValuation S.finsuppStrictBound (w859662 S.finsuppStrictBound b) = S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) := (w509598 S.finsuppStrictBound u b hb).trans h3.symm
  obtain ⟨-, hL74, hL32, hL62⟩ := hN.2.2.2.2.2.1
  have hL35: SubDegLowFlagData D S.finsuppStrictBound S.δ0 (w859662 S.finsuppStrictBound b) Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hL32
    · rw [List.mem_singleton.1 h, w783618]; exact hL62
  have hL46: S.finsuppStrictBound 2^4*Θ^2 ≤ w822701 D S.finsuppStrictBound S.δ0 (w859662 S.finsuppStrictBound b) := by
    have := hY.1; rw [← hmax] at this; exact this
  have hL61: w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound b) ≤ S.finsuppStrictBound 2^4*Θ^2 := by rw [← hz]; exact hL1.1
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have w503105: S.finsuppStrictBound 2 < 1 := by have := S.small; simpa using this
  have hL5: (2: F) ≠ 0 := by
    have h: algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hθ := hN.2.2.1
  have hL52 := hN.2.2.2.1
  have hL137 := hN.2.2.2.2.1
  set a := w859662 S.finsuppStrictBound b with w112074
  have ha: ∀ i, a i ≠ 0 := fun i => hb' _
  obtain ⟨-, -, hc3, -, -⟩ := hL35 hL96.symm
  have h13: S.finsuppStrictBound (a 1) ≤ S.finsuppStrictBound (a 3) := by
    rw [← hL96]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 1)
  have hL146: S.finsuppStrictBound (a 2) = S.finsuppStrictBound (a 3) := by
    have hs: S.finsuppStrictBound (a 2+a 3) < S.finsuppStrictBound (a 3) := by rw [hL31, hbs, h3]; exact hL74
    have he: a 2 = (a 2+a 3) - a 3 := by ring
    conv_lhs => rw [he]
    exact Valuation.map_sub_eq_of_lt_right _ hs
  have hL127: S.finsuppStrictBound (3: F) = 1 := by
    rw [show (3: F) = 1+2 by norm_num]; exact Valuation.map_one_add_of_lt _ w503105
  have hL114: S.finsuppStrictBound (7: F) = 1 := by
    rw [show (7: F) = 1+2*3 by norm_num]
    apply Valuation.map_one_add_of_lt
    rw [map_mul, hL127, mul_one]; exact w503105
  have hL143: S.finsuppStrictBound c ≤ 1 := by
    rcases hc with h | h <;> rw [h]
    · simp
    · rw [map_div₀, map_one, hL114, div_one]
  have he: ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ*D g) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound g := hφ
  have hB := w339171 D S.finsuppStrictBound (S.δ d) S.δ0 φ c a (ha 0) (ha 1) (ha 3) hL5 he hL143 ht
  set c' : F := if S.finsuppStrictBound (a 0) < S.finsuppStrictBound (a 1) then 1 / 7 else 1 with hc'
  have hL129: S.finsuppStrictBound c' ≤ 1 := by
    rw [hc']; split_ifs
    · rw [map_div₀, map_one, hL114, div_one]
    · rw [map_one]
  have hQ: S.finsuppStrictBound (D (w563421 D a) / lam D a) ≤ max (S.finsuppStrictBound (v930430 D a c')) (S.finsuppStrictBound (w563421 D a)) := by
    have hq: D (w563421 D a) / lam D a = v930430 D a c' - w563421 D a - c' * w563421 D a^2 := by unfold v930430; ring
    rw [hq]
    apply Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_max_left _ _) (le_max_right _ _))
    rw [map_mul, map_pow, pow_two]
    calc S.finsuppStrictBound c' * (S.finsuppStrictBound (w563421 D a)*S.finsuppStrictBound (w563421 D a)) ≤ 1*(S.finsuppStrictBound (w563421 D a)*1) :=
          mul_le_mul' hL129 (mul_le_mul' le_rfl ht)
      _ = S.finsuppStrictBound (w563421 D a) := by rw [one_mul, mul_one]
      _ ≤ _ := le_max_right _ _
  set c0: F := if S.finsuppStrictBound (a 0) < S.finsuppStrictBound (a 1) then 1 / 7 else 0 with hc0
  have hL95: S.finsuppStrictBound 2^4*Θ^2 ≤
      S.finsuppStrictBound (a 0)*S.finsuppStrictBound (a 1)*S.finsuppStrictBound (w281531 D S.δ0 a c0)^4 / S.finsuppStrictBound (a 3)^2 := by
    have := hL46; unfold w822701 at this; rw [hL96, map_mul, map_mul, map_pow] at this; exact this
  have hL11: S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 hL5
  have hwa: ∀ i, S.finsuppStrictBound (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (ha i)
  have hL39: w281531 D S.δ0 a c0 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow (by norm_num), mul_zero, zero_div] at hL95
    exact mul_ne_zero (pow_ne_zero _ hL11) (pow_ne_zero _ hθ) (le_antisymm hL95 zero_le)
  have hwy: S.finsuppStrictBound (w281531 D S.δ0 a c0) ≠ 0 := (Valuation.ne_zero_iff _).2 hL39
  have hL87 := (w113966 (by simp [hL11, hθ]) (by simp [hwa, hwy])
    (w179371 (w415659 (S.hPrimrecSuccEqZero _) _) (w415659 hL52 _))
    (w608955 (w179371 (w179371 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _))
      (w415659 (S.hPrimrecSuccEqZero _) _)) (w415659 (S.hPrimrecSuccEqZero _) _))).1 hL95
  rw [w040944 (pow_ne_zero _ hL11) (pow_ne_zero _ hθ), w436109 hL11,
    w436109 hθ, w102664 (by simp [hwa, hwy]) (pow_ne_zero _ (hwa 3)),
    w040944 (by simp [hwa]) (pow_ne_zero _ hwy), w040944 (hwa 0) (hwa 1),
    w436109 hwy, w436109 (hwa 3)] at hL87
  have hL181: logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have := (w649954 hL11 one_ne_zero (S.hPrimrecSuccEqZero _) normRightCongrRight).1 w503105
    rwa [valueEqZero_15] at this
  have hL184: logLeNatAbs Θ < 0 := w109515 hθ hL52 hL137
  have hL194: logLeNatAbs (S.finsuppStrictBound (a 0)) ≤ logLeNatAbs (S.finsuppStrictBound (a 1)) :=
    (w113966 (hwa 0) (hwa 1) (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)).1 hL10
  have hL182: logLeNatAbs (S.finsuppStrictBound (a 1)) ≤ logLeNatAbs (S.finsuppStrictBound (a 3)) :=
    (w113966 (hwa 1) (hwa 3) (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)).1 h13
  have hK2: S.finsuppStrictBound 2*S.finsuppStrictBound (v930430 D a c') < S.finsuppStrictBound (w281531 D S.δ0 a c0) := by
    by_cases hL22: v930430 D a c' = 0
    · rw [hL22, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwz: S.finsuppStrictBound (v930430 D a c') ≠ 0 := (Valuation.ne_zero_iff _).2 hL22
    have hZ' : S.finsuppStrictBound (a 0)*S.finsuppStrictBound (a 1)*S.finsuppStrictBound (a 3)*S.finsuppStrictBound (v930430 D a c')^4 / S.finsuppStrictBound (a 3)^3 ≤
        S.finsuppStrictBound 2^4*Θ^2 := by
      have := hL61; unfold w574720 at this
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hL146] at this
      exact this
    have hL119 := (w113966 (by simp [hwa, hwz])
      (mul_ne_zero (pow_ne_zero _ hL11) (pow_ne_zero _ hθ))
      (w608955 (w179371 (w179371 (w179371 (S.hPrimrecSuccEqZero _)
        (S.hPrimrecSuccEqZero _)) (S.hPrimrecSuccEqZero _)) (w415659 (S.hPrimrecSuccEqZero _) _)) (w415659 (S.hPrimrecSuccEqZero _) _))
      (w179371 (w415659 (S.hPrimrecSuccEqZero _) _)
        (w415659 hL52 _))).1 hZ'
    rw [w102664 (by simp [hwa, hwz]) (pow_ne_zero _ (hwa 3)),
      w040944 (by simp [hwa]) (pow_ne_zero _ hwz),
      w040944 (by simp [hwa]) (hwa 3), w040944 (hwa 0) (hwa 1),
      w436109 hwz, w436109 (hwa 3),
      w040944 (pow_ne_zero _ hL11) (pow_ne_zero _ hθ),
      w436109 hL11, w436109 hθ] at hL119
    rw [w649954 (mul_ne_zero hL11 hwz) hwy (w179371 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _))
      (S.hPrimrecSuccEqZero _), w040944 hL11 hwz]
    push_cast at hL87 hL119
    nlinarith
  have hK1: S.finsuppStrictBound 2*S.finsuppStrictBound (w563421 D a) < S.finsuppStrictBound (w281531 D S.δ0 a c0) := by
    by_cases hL124: w563421 D a = 0
    · rw [hL124, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwt: S.finsuppStrictBound (w563421 D a) ≠ 0 := (Valuation.ne_zero_iff _).2 hL124
    have hL19: logLeNatAbs (S.finsuppStrictBound (w563421 D a)) ≤ 0 := by
      have := (w113966 hwt one_ne_zero (S.hPrimrecSuccEqZero _) normRightCongrRight).1 ht
      rwa [valueEqZero_15] at this
    rw [map_mul, map_div₀, map_pow, map_div₀] at hc3
    have hL: logLeNatAbs (S.finsuppStrictBound (a 0) / S.finsuppStrictBound (a 1)*S.finsuppStrictBound (w563421 D a)^7) =
        logLeNatAbs (S.finsuppStrictBound (a 0)) - logLeNatAbs (S.finsuppStrictBound (a 1))+7*logLeNatAbs (S.finsuppStrictBound (w563421 D a)) := by
      rw [w040944 (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt),
        w102664 (hwa 0) (hwa 1), w436109 hwt]
      push_cast; ring
    have hL117: primrecSucc (S.finsuppStrictBound (a 0) / S.finsuppStrictBound (a 1)*S.finsuppStrictBound (w563421 D a)^7) = 0 :=
      w179371 (w608955 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)) (w415659 (S.hPrimrecSuccEqZero _) _)
    have hL118: S.finsuppStrictBound (a 0) / S.finsuppStrictBound (a 1)*S.finsuppStrictBound (w563421 D a)^7 ≠ 0 :=
      mul_ne_zero (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt)
    have hL164: logLeNatAbs (S.finsuppStrictBound (a 0)) - logLeNatAbs (S.finsuppStrictBound (a 1))+7*logLeNatAbs (S.finsuppStrictBound (w563421 D a)) ≤
        7*logLeNatAbs (S.finsuppStrictBound 2)+4*logLeNatAbs Θ - 3*(logLeNatAbs (S.finsuppStrictBound (a 1)) - logLeNatAbs (S.finsuppStrictBound (a 3))) ∨
        logLeNatAbs (S.finsuppStrictBound (a 0)) - logLeNatAbs (S.finsuppStrictBound (a 1))+7*logLeNatAbs (S.finsuppStrictBound (w563421 D a)) ≤ 7*logLeNatAbs Θ := by
      rcases le_max_iff.1 hc3 with h | h
      · left
        have hx: S.finsuppStrictBound (a 1) / S.finsuppStrictBound (a 3) ≠ 0 := div_ne_zero (hwa 1) (hwa 3)
        have hr: S.finsuppStrictBound 2^7*Θ^4 / (S.finsuppStrictBound (a 1) / S.finsuppStrictBound (a 3))^3 ≠ 0 :=
          div_ne_zero (mul_ne_zero (pow_ne_zero _ hL11) (pow_ne_zero _ hθ)) (pow_ne_zero _ hx)
        have hg := (w113966 hL118 hr hL117 (w608955 (w179371
          (w415659 (S.hPrimrecSuccEqZero _) _) (w415659 hL52 _))
          (w415659 (w608955 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)) _))).1 h
        rw [hL, w102664 (mul_ne_zero (pow_ne_zero _ hL11) (pow_ne_zero _ hθ))
          (pow_ne_zero _ hx), w040944 (pow_ne_zero _ hL11) (pow_ne_zero _ hθ),
          w436109 hL11, w436109 hθ, w436109 hx,
          w102664 (hwa 1) (hwa 3)] at hg
        push_cast at hg
        linarith
      · right
        have hg := (w113966 hL118 (pow_ne_zero _ hθ) hL117 (w415659 hL52 _)).1 h
        rw [hL, w436109 hθ] at hg
        push_cast at hg
        linarith
    rw [w649954 (mul_ne_zero hL11 hwt) hwy (w179371 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _))
      (S.hPrimrecSuccEqZero _), w040944 hL11 hwt]
    push_cast at hL87
    rcases hL164 with h | h <;> nlinarith
  have hlt: ∀ x, x ≤ max (S.finsuppStrictBound (v930430 D a c')) (S.finsuppStrictBound (w563421 D a)) →
      S.finsuppStrictBound 2*x < S.finsuppStrictBound (w281531 D S.δ0 a c0) := fun x hx => by
    rcases le_max_iff.1 hx with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK2
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK1
  have hdiff := lt_of_le_of_lt hB (hlt _ (max_le (le_max_right _ _) hQ))
  exact w425041 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hL0)) hwy
    (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hdiff
theorem w054177 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) {b: Fin 4 → F} (hb: b ∈ [u, existsFrameFlat u]) :
    ∀ j, b j ≠ 0 := by
  rcases List.mem_cons.1 hb with h | h
  · rw [h]; exact hu.ne
  · rw [List.mem_singleton.1 h]
    intro j
    fin_cases j <;> simp [existsFrameFlat, hu.ne]
theorem w646127 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL1: w526652 u S Θ) (hY: w749538 u S Θ) (hM: ¬ MatrixAlgCondition u S) {b: Fin 4 → F}
    (hb: b ∈ [u, existsFrameFlat u]) (hmax: w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u) (d: S.Dir)
        (h3: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (hz: w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound b))
    (hs: w859662 (S.w d) b = w859662 S.finsuppStrictBound b)
        (hc: (S.w d (w859662 S.finsuppStrictBound b 0) < S.w d (w859662 S.finsuppStrictBound b 1) ↔ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b
        1)))
    (ht: S.finsuppStrictBound (w563421 D (w859662 S.finsuppStrictBound b)) ≤ 1) :
    S.w d (w859662 (S.w d) b 0*w859662 (S.w d) b 1*w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0)^4) =
    S.w d (w859662 S.finsuppStrictBound b 0*w859662 S.finsuppStrictBound b 1*w281531 D S.δ0 (w859662 S.finsuppStrictBound b)
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then 1 / 7 else 0)^4) := by
  have hB: ∀ j, w859662 S.finsuppStrictBound b j ≠ 0 := fun j => by unfold w859662; exact w054177 hu hb _
  rw [hs]
  have hif: (if S.w d (w859662 S.finsuppStrictBound b 0) < S.w d (w859662 S.finsuppStrictBound b 1) then (1 / 7: F) else 0) =
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then (1 / 7: F) else 0) := by
    exact if_congr hc rfl rfl
  rw [hif]
  have hc' : (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then (1 / 7: F) else 0) = 0 ∨
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then (1 / 7: F) else 0) = 1 / 7 := by
    split_ifs <;> simp
  by_cases hL36: w281531 D (S.δ d) (w859662 S.finsuppStrictBound b)
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then (1 / 7: F) else 0) =
      w281531 D S.δ0 (w859662 S.finsuppStrictBound b) (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then (1 / 7: F) else 0)
  · rw [hL36]
  have hD := w706432 hu S hN hL1 hY hM hb hmax d h3 hz ht _ hc' hL36
  have hL5: (2: F) ≠ 0 := by
    have h: algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hL7: w281531 D S.δ0 (w859662 S.finsuppStrictBound b)
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then (1 / 7: F) else 0) ≠ 0 := by
    intro h0
    have h1 := hY.1
    rw [← hmax] at h1
    unfold w680947 w822701 at h1
    rw [h0] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero,
      zero_div] at h1
    have h2: S.finsuppStrictBound 2^4*Θ^2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hL5)) (pow_ne_zero _ hN.2.2.1)
    exact h2 (le_antisymm h1 zero_le)
  exact w943752 S d _ _ _ (mul_ne_zero (hB 0) (hB 1)) hL7 hD
theorem w334379 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl
theorem w808273 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih =>
    rw [pow_succ, w334379 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
theorem w069649 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  have h := w334379 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith
theorem w849247 {a b: Γ} (ha: a ≠ 0) (h: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  by_contra h'
  exact absurd h (not_le.2 (w982526 ha (not_le.1 h')))
theorem w091050 {F: Type} [Field F] (w: Valuation F Γ) {u b: Fin 4 → F}
    (hu: ∀ i, u i ≠ 0) (hb: b ∈ [u, existsFrameFlat u]) (i: Fin 4): w859662 w b i ≠ 0 := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [existsFrameFlat, hu]
  unfold w859662
  simp only [Function.comp_apply]
  exact hb' _
theorem w497621 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    w (w859662 w b 0) ≤ w (w859662 w b 1) := by
  unfold w859662
  by_cases h1: w (b 1) < w (b 0) <;> by_cases h3: w (b 3) < w (b 2) <;>
    simp [h1, h3, Equiv.swap_apply_def]
  all_goals first | exact le_of_lt h1 | exact not_lt.1 h1
theorem w536195 {F: Type} [Field F] (w: Valuation F Γ) (h2: w 2 < 1): w 7 = 1 := by
  have h3: w 3 = 1 := by
    have h: (3: F) = 1+2 := by norm_num
    rw [h]; exact Valuation.map_one_add_of_lt w h2
  have hL168: w 6 < 1 := by
    have h: (6: F) = 2*3 := by norm_num
    rw [h, map_mul, h3, mul_one]; exact h2
  have h: (7: F) = 1+6 := by norm_num
  rw [h]; exact Valuation.map_one_add_of_lt w hL168
theorem w574309 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL1: w526652 u S Θ) (hY: w749538 u S Θ) (hM: ¬ MatrixAlgCondition u S) {b: Fin 4 → F}
    (hb: b ∈ [u, existsFrameFlat u]) (hmax: w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u) (d: S.Dir)
        (h3: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (hz: w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound b))
    (hs: w859662 (S.w d) b = w859662 S.finsuppStrictBound b)
        (hc: ¬ (S.w d (w859662 S.finsuppStrictBound b 0) < S.w d (w859662 S.finsuppStrictBound b 1) ↔ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound
        b 1))) :
    S.w d (w859662 (S.w d) b 0*w859662 (S.w d) b 1*w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0)^4) =
    S.w d (w859662 S.finsuppStrictBound b 0*w859662 S.finsuppStrictBound b 1*w281531 D S.δ0 (w859662 S.finsuppStrictBound b)
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then 1 / 7 else 0)^4) := by
  have hL0: ∀ i, w859662 S.finsuppStrictBound b i ≠ 0 := w091050 S.finsuppStrictBound hu.ne hb
  have w573381: ∀ i, S.finsuppStrictBound (w859662 S.finsuppStrictBound b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hL0 i)
  have hL151 := w497621 S.finsuppStrictBound b
  have hL2: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) = S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) := by
    by_contra h
    have hlt := lt_of_le_of_ne hL151 h
    have hL89: S.w d (w859662 S.finsuppStrictBound b 0) < S.w d (w859662 S.finsuppStrictBound b 1) := by
      apply w982526 ((Valuation.ne_zero_iff _).2 (hL0 1))
      rw [S.size, S.size]
      exact w425041 (w573381 0) (w573381 1) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt
    exact hc ⟨fun _ => hlt, fun _ => hL89⟩
  have hL47: ¬ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) := by rw [hL2]; exact lt_irrefl _
  have hL89: S.w d (w859662 S.finsuppStrictBound b 0) < S.w d (w859662 S.finsuppStrictBound b 1) := by
    by_contra h
    exact hc ⟨fun h' => absurd h' h, fun h' => absurd h' hL47⟩
  rw [hs, ite_eq_left hL89, ite_eq_right hL47]
  have hnA: maxCoordinateValuation S.finsuppStrictBound (w859662 S.finsuppStrictBound b) = maxCoordinateValuation S.finsuppStrictBound u := w509598 S.finsuppStrictBound u b hb
  have hL97: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound (w859662 S.finsuppStrictBound b) := by rw [hnA]; exact h3
  have hL35: SubDegLowFlagData D S.finsuppStrictBound S.δ0 (w859662 S.finsuppStrictBound b) Θ := by
    have hL27 := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hL27.2.2.1
    · rw [List.mem_singleton.1 h, w783618]; exact hL27.2.2.2
  obtain ⟨hc1, -, hc3, w148024, -⟩ := hL35 hL97
  have hL77: S.finsuppStrictBound 2^4*Θ^2 ≤
      S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0*w859662 S.finsuppStrictBound b 1*w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0^4) /
        maxCoordinateValuation S.finsuppStrictBound (w859662 S.finsuppStrictBound b)^2 := by
    have h := hY.1
    rw [← hmax] at h
    unfold w680947 w822701 at h
    rwa [ite_eq_right hL47] at h
  have h2: S.finsuppStrictBound 2 < 1 := by
    have h := S.small
    simpa using h
  have hL5: (2: F) ≠ 0 := by
    have h: algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hL12: S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 hL5
  have hΘ: Θ ≠ 0 := hN.2.2.1
  have h7: S.finsuppStrictBound 7 = 1 := w536195 S.finsuppStrictBound h2
  have hL7: w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0 ≠ 0 := by
    intro h0
    have hL9: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0*w859662 S.finsuppStrictBound b 1*w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0^4) /
        maxCoordinateValuation S.finsuppStrictBound (w859662 S.finsuppStrictBound b)^2 = 0 := by
      rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div]
    rw [hL9] at hL77
    exact mul_ne_zero (pow_ne_zero _ hL12) (pow_ne_zero _ hΘ) (le_antisymm hL77 zero_le)
  have hL26: S.finsuppStrictBound (w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0) ≠ 0 := (Valuation.ne_zero_iff _).2 hL7
  have hr1: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0 / w859662 S.finsuppStrictBound b 1) = 1 := by rw [map_div₀, hL2, div_self (w573381 1)]
  have hx0: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1 / w859662 S.finsuppStrictBound b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hL0 1) (hL0 3))
  have hL191: logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have h := w425041 hL12 one_ne_zero (by rw [S.hPrimrecSuccEqZero, normRightCongrRight]) h2
    rwa [valueEqZero_15] at h
  have hL175: logLeNatAbs Θ < 0 := w109515 hΘ hN.2.2.2.1 hN.2.2.2.2.1
  have hL177: logLeNatAbs Θ ≤ logLeNatAbs (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1 / w859662 S.finsuppStrictBound b 3)) := w849247 hΘ hc1
  have hL176: logLeNatAbs (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1 / w859662 S.finsuppStrictBound b 3)) =
      logLeNatAbs (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1)) - logLeNatAbs (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3)) := by
    rw [map_div₀, w069649 (w573381 1) (w573381 3)]
  have hL187: logLeNatAbs (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1)) ≤ logLeNatAbs (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3)) := by
    apply w849247 (w573381 1)
    rw [hL97]
    exact Finset.le_sup (f := fun i => S.finsuppStrictBound (w859662 S.finsuppStrictBound b i)) (Finset.mem_univ 1)
  have hL188: logLeNatAbs (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0)) = logLeNatAbs (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1)) := by rw [hL2]
  have w829584: 4*logLeNatAbs (S.finsuppStrictBound 2)+2*logLeNatAbs Θ ≤ logLeNatAbs (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0))+logLeNatAbs (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1)) +
      4*logLeNatAbs (S.finsuppStrictBound (w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0)) - 2*logLeNatAbs (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3)) := by
    rw [← hL97, map_mul, map_mul, map_pow] at hL77
    have L := w849247 (mul_ne_zero (pow_ne_zero 4 hL12) (pow_ne_zero 2 hΘ)) hL77
    rw [w334379 (pow_ne_zero 4 hL12) (pow_ne_zero 2 hΘ), w808273 hL12,
      w808273 hΘ, w069649 (mul_ne_zero (mul_ne_zero (w573381 0) (w573381 1))
      (pow_ne_zero 4 hL26)) (pow_ne_zero 2 (w573381 3)), w334379 (mul_ne_zero (w573381 0) (w573381 1))
      (pow_ne_zero 4 hL26), w334379 (w573381 0) (w573381 1), w808273 hL26,
      w808273 (w573381 3)] at L
    push_cast at L
    linarith
  rw [map_mul, hr1, one_mul, map_pow] at hc3
  rw [map_mul, map_pow, hr1, one_pow, one_mul, map_pow] at w148024
  have Lt: w563421 D (w859662 S.finsuppStrictBound b) ≠ 0 →
      2*logLeNatAbs (S.finsuppStrictBound (w563421 D (w859662 S.finsuppStrictBound b)))+logLeNatAbs (S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1 / w859662 S.finsuppStrictBound b 3)) < logLeNatAbs Θ ∧
      logLeNatAbs (S.finsuppStrictBound (w563421 D (w859662 S.finsuppStrictBound b))) < 0 := by
    intro hT
    have hT' : S.finsuppStrictBound (w563421 D (w859662 S.finsuppStrictBound b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    rcases le_max_iff.1 hc3 with h | h
    · have L := w849247 (pow_ne_zero 7 hT') h
      rw [w808273 hT', w069649 (mul_ne_zero (pow_ne_zero _ hL12)
        (pow_ne_zero _ hΘ)) (pow_ne_zero _ hx0), w334379 (pow_ne_zero _ hL12)
        (pow_ne_zero _ hΘ), w808273 hL12, w808273 hΘ,
        w808273 hx0] at L
      push_cast at L
      constructor <;> linarith
    · have L := w849247 (pow_ne_zero 7 hT') h
      rw [w808273 hT', w808273 hΘ] at L
      push_cast at L
      constructor <;> linarith
  have ht: S.finsuppStrictBound (w563421 D (w859662 S.finsuppStrictBound b)) ≤ 1 := by
    by_cases hT: w563421 D (w859662 S.finsuppStrictBound b) = 0
    · rw [hT, map_zero]; exact zero_le
    apply le_of_lt
    apply w982526 one_ne_zero
    rw [valueEqZero_15]
    exact (Lt hT).2
  have hX2: S.finsuppStrictBound (w281531 D S.δ0 (w859662 S.finsuppStrictBound b) (1 / 7) - w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0) <
      S.finsuppStrictBound (w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0) := by
    have he: w281531 D S.δ0 (w859662 S.finsuppStrictBound b) (1 / 7) - w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0 =
        2 / 7*(w563421 D (w859662 S.finsuppStrictBound b)*w721339 D S.δ0 (w859662 S.finsuppStrictBound b)) := by
      unfold w281531; ring
    rw [he]
    by_cases hT: w563421 D (w859662 S.finsuppStrictBound b) = 0
    · rw [hT, zero_mul, mul_zero, map_zero]; exact zero_lt_iff.2 hL26
    by_cases hL13: w721339 D S.δ0 (w859662 S.finsuppStrictBound b) = 0
    · rw [hL13, mul_zero, mul_zero, map_zero]; exact zero_lt_iff.2 hL26
    have hT' : S.finsuppStrictBound (w563421 D (w859662 S.finsuppStrictBound b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    have hJ' : S.finsuppStrictBound (w721339 D S.δ0 (w859662 S.finsuppStrictBound b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hL13
    have hL185: logLeNatAbs (S.finsuppStrictBound (w721339 D S.δ0 (w859662 S.finsuppStrictBound b))) ≤ 0 := by
      rcases le_max_iff.1 w148024 with h | h
      · have L := w849247 (pow_ne_zero 14 hJ') h
        rw [w808273 hJ', w808273 hL12] at L
        push_cast at L
        linarith
      · have L := w849247 (pow_ne_zero 14 hJ') h
        rw [w808273 hJ', valueEqZero_15] at L
        push_cast at L
        linarith
    have hL189 := (Lt hT).1
    apply w982526 hL26
    rw [map_mul, map_div₀, h7, div_one, map_mul, w334379 hL12 (mul_ne_zero hT' hJ'),
      w334379 hT' hJ']
    linarith
  have hD := fun hL36 => w706432 hu S hN hL1 hY hM hb hmax d h3 hz ht (1 / 7) (Or.inr rfl) hL36
  rw [ite_eq_right hL47] at hD
  have hX1: S.finsuppStrictBound (w281531 D (S.δ d) (w859662 S.finsuppStrictBound b) (1 / 7) - w281531 D S.δ0 (w859662 S.finsuppStrictBound b) (1 / 7)) <
      S.finsuppStrictBound (w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0) := by
    by_cases hL36: w281531 D (S.δ d) (w859662 S.finsuppStrictBound b) (1 / 7) = w281531 D S.δ0 (w859662 S.finsuppStrictBound b) (1 / 7)
    · rw [hL36, sub_self, map_zero]; exact zero_lt_iff.2 hL26
    · exact w982526 hL26 (hD hL36)
  by_cases hL111: w281531 D (S.δ d) (w859662 S.finsuppStrictBound b) (1 / 7) - w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0 = 0
  · rw [sub_eq_zero.1 hL111]
  have hsum: w281531 D (S.δ d) (w859662 S.finsuppStrictBound b) (1 / 7) - w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0 =
      (w281531 D (S.δ d) (w859662 S.finsuppStrictBound b) (1 / 7) - w281531 D S.δ0 (w859662 S.finsuppStrictBound b) (1 / 7)) +
      (w281531 D S.δ0 (w859662 S.finsuppStrictBound b) (1 / 7) - w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0) := by ring
  have hlt: S.finsuppStrictBound (w281531 D (S.δ d) (w859662 S.finsuppStrictBound b) (1 / 7) - w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0) <
      S.finsuppStrictBound (w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0) := by
    rw [hsum]
    exact Valuation.map_add_lt _ hX1 hX2
  exact w943752 S d _ _ _ (mul_ne_zero (hL0 0) (hL0 1)) hL7
    (w425041 ((Valuation.ne_zero_iff _).2 hL111) hL26 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt)
theorem w842774 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl
theorem w723002 {a: Γ} (ha: a ≠ 0): logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl
theorem w126419 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  rw [div_eq_mul_inv, w842774 ha (inv_ne_zero hb), w723002 hb, sub_eq_add_neg]
theorem w870162 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih =>
    rw [pow_succ, w842774 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem w128827 {a b: Γ} (ha: a ≠ 0) (h: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  have hb: b ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 ha) h).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h
theorem w902642 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (a: Fin 4 → F) (h0: a 0 ≠ 0) (h1: a 1 ≠ 0) (h3: a 3 ≠ 0) (hl: lam D a ≠ 0)
    (ht: 1+w563421 D a ≠ 0) :
    lam D (a ∘ swap (0: Fin 4) 1) = lam D a*(1+w563421 D a) ∧
    w563421 D (a ∘ swap (0: Fin 4) 1) = -w563421 D a / (1+w563421 D a) ∧
    D (w563421 D (a ∘ swap (0: Fin 4) 1)) = -D (w563421 D a) / (1+w563421 D a)^2 := by
  have hL28: D (a 1 / a 3) = lam D a*(a 1 / a 3) := by
    simp only [lam, subringIdentity]; field_simp
  have hL25: D (a 0 / a 1) = w563421 D a*lam D a*(a 0 / a 1) := by
    simp only [w563421, subringIdentity]; field_simp
  have e1: (a ∘ swap (0: Fin 4) 1) 1 / (a ∘ swap (0: Fin 4) 1) 3 = a 0 / a 1*(a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have e0: (a ∘ swap (0: Fin 4) 1) 0 / (a ∘ swap (0: Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by
    simp
  have hl' : lam D (a ∘ swap (0: Fin 4) 1) = lam D a*(1+w563421 D a) := by
    rw [show lam D (a ∘ swap (0: Fin 4) 1) = D ((a ∘ swap (0: Fin 4) 1) 1 /
      (a ∘ swap (0: Fin 4) 1) 3) / ((a ∘ swap (0: Fin 4) 1) 1 / (a ∘ swap (0: Fin 4) 1) 3)
      from rfl, e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hL28, hL25]
    field_simp
  have ht' : w563421 D (a ∘ swap (0: Fin 4) 1) = -w563421 D a / (1+w563421 D a) := by
    rw [show w563421 D (a ∘ swap (0: Fin 4) 1) = D ((a ∘ swap (0: Fin 4) 1) 0 /
      (a ∘ swap (0: Fin 4) 1) 1) / ((a ∘ swap (0: Fin 4) 1) 0 / (a ∘ swap (0: Fin 4) 1) 1) /
      lam D (a ∘ swap (0: Fin 4) 1) from rfl, e0, hl', Derivation.leibniz_inv, smul_eq_mul, hL25]
    field_simp
  refine ⟨hl', ht', ?_⟩
  rw [ht', neg_div, map_neg, Derivation.leibniz_div, map_add, Derivation.map_one_eq_zero,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w696426 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (w: Valuation F Γ) (δ δ' : F → F) (φ: F)
    (hε: ∀ g, w (δ' g - δ g - φ*D g) ≤ w 2*w g) (c: Fin 4 → F) (h0: c 0 ≠ 0)
    (h1: c 1 ≠ 0) (h3: c 3 ≠ 0) (hl: lam D c ≠ 0) (h2: (2: F) ≠ 0) (k: F) (hk: w k ≤ 1)
    (ht: w (w563421 D c) ≤ 1) :
    w (w281531 D δ' c k - w281531 D δ c k) ≤ w 2*max (w (w563421 D c)) (w (D (w563421 D c) / lam D c)) := by
  obtain ⟨e, he, hb⟩ : ∃ e: F → F, (∀ y, δ' y = δ y+φ*D y+e y) ∧
      ∀ y, w (e y) ≤ w 2*w y :=
    ⟨fun y => δ' y - δ y - φ*D y, fun y => by ring, hε⟩
  have hL28: D (c 1 / c 3) = lam D c*(c 1 / c 3) := by
    simp only [lam, subringIdentity]; field_simp
  have hL25: D (c 0 / c 1) = w563421 D c*lam D c*(c 0 / c 1) := by
    simp only [w563421, subringIdentity]; field_simp
  have hg: c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have hh: c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key: w281531 D δ' c k - w281531 D δ c k = e (w563421 D c) - e (c 1 / c 3) / (c 1 / c 3) *
      (D (w563421 D c) / lam D c)+k*w563421 D c*(e (c 0 / c 1) / (c 0 / c 1) -
      e (c 1 / c 3) / (c 1 / c 3)*w563421 D c) := by
    simp only [w281531, w721339, jjImpl, symbol, he, hL28, hL25]
    field_simp
    ring
  rw [key]
  have w956954: w (e (c 1 / c 3) / (c 1 / c 3)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh))]; exact hb _
  have hL158: w (e (c 0 / c 1) / (c 0 / c 1)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg))]; exact hb _
  have hT: w 2*w (w563421 D c) ≤ w 2*max (w (w563421 D c)) (w (D (w563421 D c) / lam D c)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact (hb _).trans hT
    · rw [map_mul]; exact mul_le_mul' w956954 (le_max_right _ _)
  · rw [map_mul, map_mul]
    have hs: w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3)*w563421 D c) ≤ w 2 :=
      Valuation.map_sub_le _ hL158 (by
        rw [map_mul]; exact (mul_le_mul' w956954 ht).trans (le_of_eq (mul_one _)))
    calc w k*w (w563421 D c)*w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3)*w563421 D c)
        ≤ 1*w (w563421 D c)*w 2 := mul_le_mul' (mul_le_mul' hk le_rfl) hs
      _ = w 2*w (w563421 D c) := by rw [one_mul, mul_comm]
      _ ≤ _ := hT
theorem w750843 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (a: Fin 4 → F) (h0: a 0 ≠ 0)
    (h1: a 1 ≠ 0) (h3: a 3 ≠ 0) (hl: lam D a ≠ 0) (h2: (2: F) ≠ 0) (w503105: w 2 < 1)
    (hL30: w 7 = 1) (hT: w (w563421 D a) < 1) (hL13: w (w721339 D δ a) ≤ 1) :
    w (w281531 D δ (a ∘ swap (0: Fin 4) 1) (1 / 7)+w281531 D δ a 0) ≤
      max (w (w281531 D δ a 0)*w (w563421 D a)) (w 2*max (w (w563421 D a)) (w (D (w563421 D a) / lam D a))) := by
  have hX1: w (1+w563421 D a) = 1 := Valuation.map_one_add_of_lt _ hT
  have hL24: 1+w563421 D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := w902642 D a h0 h1 h3 hl hL24
  have h7: (7: F) ≠ 0 := by intro h; rw [h, map_zero] at hL30; exact zero_ne_one hL30
  have hg: a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh: a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have hL28: D (a 1 / a 3) = lam D a*(a 1 / a 3) := by simp only [lam, subringIdentity]; field_simp
  have hL25: D (a 0 / a 1) = w563421 D a*lam D a*(a 0 / a 1) := by
    simp only [w563421, subringIdentity]; field_simp
  have hL23 := hδ.add
  have hmul := hδ.mul
  simp only [Nat.cast_ofNat] at hL23 hmul
  have hL92: δ 0 = 0 := by
    have h' := hL23 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hδ1: w (δ 1) ≤ w 2 := by
    have h' := hmul 1 1
    simp only [mul_one, one_mul, map_one] at h'
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h'
  obtain ⟨e1, he1, hb1⟩ : ∃ e1, δ (-w563421 D a / (1+w563421 D a)) =
      e1 - δ (w563421 D a) / (1+w563421 D a)^2 ∧ w e1 ≤ w 2*w (w563421 D a) := by
    have hwy: w (-w563421 D a / (1+w563421 D a)) = w (w563421 D a) := by
      rw [map_div₀, Valuation.map_neg, hX1, div_one]
    have hL160: -w563421 D a / (1+w563421 D a)*(1+w563421 D a) = -w563421 D a := by field_simp
    have m1 := hmul (-w563421 D a / (1+w563421 D a)) (1+w563421 D a)
    have a1 := hL23 (w563421 D a) (-w563421 D a)
    have a2 := hL23 1 (w563421 D a)
    rw [hL160, hwy, hX1, mul_one] at m1
    rw [add_neg_cancel, hL92, Valuation.map_neg, max_self] at a1
    rw [map_one, max_eq_left hT.le, mul_one] at a2
    refine ⟨δ (-w563421 D a / (1+w563421 D a))+δ (w563421 D a) / (1+w563421 D a)^2, by ring, ?_⟩
    generalize δ (-w563421 D a / (1+w563421 D a)) = w738747 at m1 ⊢
    generalize δ (-w563421 D a) = hL110 at m1 a1 ⊢
    generalize δ (1+w563421 D a) = hL116 at m1 a2 ⊢
    generalize δ (w563421 D a) = dX at a1 a2 ⊢
    generalize δ 1 = d1 at a2 hδ1 ⊢
    have key: w738747+dX / (1+w563421 D a)^2 = -((0 - dX - hL110) + -w563421 D a / (1+w563421 D a)*d1 +
        -w563421 D a / (1+w563421 D a)*(hL116 - d1 - dX)+(hL110 - -w563421 D a / (1+w563421 D a)*hL116 -
        (1+w563421 D a)*w738747)) / (1+w563421 D a) := by
      field_simp; ring
    rw [key, map_div₀, hX1, div_one, Valuation.map_neg]
    have hB: w 2*w (w563421 D a) = w (w563421 D a)*w 2 := mul_comm _ _
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact a1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl hδ1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl a2
    · exact m1
  obtain ⟨e2, w441559, hb2⟩ : ∃ e2, δ (a 0 / a 1*(a 1 / a 3)) = (e2+δ (a 0 / a 1) / (a 0 / a 1) +
      δ (a 1 / a 3) / (a 1 / a 3))*(a 0 / a 1*(a 1 / a 3)) ∧ w e2 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 1 / a 3)
    refine ⟨(δ (a 0 / a 1*(a 1 / a 3)) - a 0 / a 1*δ (a 1 / a 3) -
      a 1 / a 3*δ (a 0 / a 1)) / (a 0 / a 1*(a 1 / a 3)), by field_simp; ring, ?_⟩
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh))),
      map_mul, mul_comm (w 2)]
    exact m.trans (le_of_eq (mul_comm _ _))
  obtain ⟨w694113, w166399, w924906⟩ : ∃ w694113, δ (a 0 / a 1)⁻¹ = (w694113 - δ (a 0 / a 1) / (a 0 / a 1)) *
      (a 0 / a 1)⁻¹ ∧ w w694113 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 0 / a 1)⁻¹
    rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hg),
      mul_one] at m
    refine ⟨δ 1 - (δ 1 - a 0 / a 1*δ (a 0 / a 1)⁻¹ - (a 0 / a 1)⁻¹*δ (a 0 / a 1)),
      by field_simp; ring, ?_⟩
    exact Valuation.map_sub_le _ hδ1 m
  have hL159: (a ∘ swap (0: Fin 4) 1) 1 / (a ∘ swap (0: Fin 4) 1) 3 =
      a 0 / a 1*(a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have hL135: (a ∘ swap (0: Fin 4) 1) 0 / (a ∘ swap (0: Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by simp
  have hyc: w281531 D δ (a ∘ swap (0: Fin 4) 1) (1 / 7) = δ (w563421 D (a ∘ swap (0: Fin 4) 1)) -
      δ (a 0 / a 1*(a 1 / a 3)) / (a 0 / a 1*(a 1 / a 3))*D (w563421 D (a ∘ swap (0: Fin 4) 1)) /
      lam D (a ∘ swap (0: Fin 4) 1)+1 / 7*w563421 D (a ∘ swap (0: Fin 4) 1)*2 *
      (symbol D δ (a 0 / a 1)⁻¹ (a 0 / a 1*(a 1 / a 3)) / 2 /
        lam D (a ∘ swap (0: Fin 4) 1)) := by
    simp only [w281531, w721339, jjImpl]; rw [hL159, hL135]
  have key: w281531 D δ (a ∘ swap (0: Fin 4) 1) (1 / 7)+w281531 D δ a 0 =
      w281531 D δ a 0*(w563421 D a*(2+w563421 D a) / (1+w563421 D a)^2) +
      2*w721339 D δ a*(D (w563421 D a) / lam D a / (1+w563421 D a)+w563421 D a / 7) / (1+w563421 D a)^2 +
      (e1+e2*(D (w563421 D a) / lam D a) / (1+w563421 D a)^3 +
        1 / 7*(-w563421 D a / (1+w563421 D a))*(w694113+e2*w563421 D a / (1+w563421 D a))) := by
    rw [hyc]
    simp only [symbol]
    rw [hD', ht', hl', he1, w441559, w166399, Derivation.leibniz, Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    rw [hL28, hL25]
    simp only [w281531, w721339, jjImpl, symbol, hL28, hL25]
    field_simp
    ring
  rw [key]
  have hw1: ∀ n: ℕ, w ((1+w563421 D a)^n) = 1 := fun n => by rw [map_pow, hX1, one_pow]
  have hB: w 2*w (w563421 D a) ≤ w 2*max (w (w563421 D a)) (w (D (w563421 D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  have hL166: w 2*w (D (w563421 D a) / lam D a) ≤
      w 2*max (w (w563421 D a)) (w (D (w563421 D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have hL140: w (1 / 7: F) = 1 := by rw [map_div₀, map_one, hL30, div_one]
  have hL40: w (-w563421 D a / (1+w563421 D a)) = w (w563421 D a) := by
    rw [map_div₀, Valuation.map_neg, hX1, div_one]
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · apply le_max_of_le_left
    rw [map_mul, map_div₀, map_mul, hw1, div_one]
    exact mul_le_mul' le_rfl (mul_le_of_le_one_right' (Valuation.map_add_le _ w503105.le hT.le))
  · apply le_max_of_le_right
    rw [map_div₀, hw1, div_one, map_mul, map_mul]
    have hs: w (D (w563421 D a) / lam D a / (1+w563421 D a)+w563421 D a / 7) ≤
        max (w (w563421 D a)) (w (D (w563421 D a) / lam D a)) := by
      apply Valuation.map_add_le
      · rw [map_div₀, hX1, div_one]; exact le_max_right _ _
      · rw [map_div₀, hL30, div_one]; exact le_max_left _ _
    exact (mul_le_mul' (mul_le_mul' le_rfl hL13) hs).trans (le_of_eq (by rw [mul_one]))
  · apply le_max_of_le_right
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact hb1.trans hB
    · rw [map_div₀, hw1, div_one, map_mul]; exact (mul_le_mul' hb2 le_rfl).trans hL166
    · rw [map_mul, map_mul, hL140, one_mul, hL40]
      have hs: w (w694113+e2*w563421 D a / (1+w563421 D a)) ≤ w 2 := Valuation.map_add_le _ w924906 (by
        rw [map_div₀, hX1, div_one, map_mul]
        exact (mul_le_mul' hb2 hT.le).trans (le_of_eq (mul_one _)))
      exact ((mul_le_mul' le_rfl hs).trans (le_of_eq (mul_comm _ _))).trans hB
theorem w026808 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL1: w526652 u S Θ) (hY: w749538 u S Θ) (hM: ¬ MatrixAlgCondition u S) {b: Fin 4 → F}
    (hb: b ∈ [u, existsFrameFlat u]) (hmax: w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u) (d: S.Dir)
        (h3: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (hz: w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound b))
    (hL2: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) = S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1))
    (hlt: S.w d (w859662 S.finsuppStrictBound b 1) < S.w d (w859662 S.finsuppStrictBound b 0))
    (hs: w859662 (S.w d) b = w859662 S.finsuppStrictBound b ∘ (Equiv.swap (0: Fin 4) 1: Perm (Fin 4))) :
    S.w d (w859662 (S.w d) b 0*w859662 (S.w d) b 1*w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0)^4) =
    S.w d (w859662 S.finsuppStrictBound b 0*w859662 S.finsuppStrictBound b 1*w281531 D S.δ0 (w859662 S.finsuppStrictBound b)
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then 1 / 7 else 0)^4) := by
  generalize ha: w859662 S.finsuppStrictBound b = a at hs hL2 hlt h3 hz ⊢
  have hnt: ¬ S.finsuppStrictBound (a 0) < S.finsuppStrictBound (a 1) := by rw [hL2]; exact lt_irrefl _
  rw [hs]
  simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
  rw [if_pos hlt, if_neg hnt]
  have hL165: ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [existsFrameFlat, hu.ne]
  have han: ∀ i, a i ≠ 0 := by
    intro i; rw [← ha]; simp only [w859662, Function.comp_apply]; exact hL165 _
  have hwn: ∀ x: F, x ≠ 0 → S.finsuppStrictBound x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hnA: maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a 3) := by
    have h' := w509598 S.finsuppStrictBound u b hb
    rw [ha] at h'
    exact h'.trans h3.symm
  have hL60: ∀ i, S.finsuppStrictBound (a i) ≤ S.finsuppStrictBound (a 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ i)
  have hL27 := hN.2.2.2.2.2.1
  have hL35: SubDegLowFlagData D S.finsuppStrictBound S.δ0 a Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [← ha, h]; exact hL27.2.2.1
    · rw [← ha, List.mem_singleton.1 h, w783618]; exact hL27.2.2.2
  obtain ⟨hL32, -, w050718, w504689, -⟩ := hL35 hnA.symm
  have hr: S.finsuppStrictBound (a 0 / a 1) = 1 := by rw [map_div₀, hL2, div_self (hwn _ (han 1))]
  have w503105: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL5: (2: F) ≠ 0 := by
    have h: algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hL29 := hwn 2 hL5
  have hL94: S.finsuppStrictBound 8 = S.finsuppStrictBound 2^3 := by rw [← map_pow]; norm_num
  have hL30: S.finsuppStrictBound 7 = 1 := by
    rw [show (7: F) = -1+8 by norm_num, Valuation.map_add_eq_of_lt_left, Valuation.map_neg,
      map_one]
    rw [Valuation.map_neg, map_one, hL94]; exact pow_lt_one' w503105 (by norm_num)
  have hL13: S.finsuppStrictBound (w721339 D S.δ0 a) ≤ 1 := by
    rw [map_mul, map_pow, hr, one_pow, one_mul, map_pow,
      max_eq_right (pow_le_one' w503105.le 7)] at w504689
    exact (pow_le_one_iff (by norm_num)).1 w504689
  rw [map_mul, hr, one_mul, map_pow] at w050718
  have hL46: S.finsuppStrictBound 2^4*Θ^2 ≤ S.finsuppStrictBound (a 0*a 1*w281531 D S.δ0 a 0^4) / S.finsuppStrictBound (a 3)^2 := by
    have h' := hY.1
    rw [← hmax] at h'
    simp only [w680947, w822701] at h'
    rw [ha] at h'
    rwa [if_neg hnt, hnA] at h'
  have hL61: S.finsuppStrictBound (a 0*a 1*a 3*v930430 D a 1^4 / a 2^3) ≤ S.finsuppStrictBound 2^4*Θ^2 := by
    have h' := hL1.1
    rw [hz] at h'
    simp only [w574720] at h'
    rwa [if_neg hnt] at h'
  have hΘ := hN.2.2.1
  have hL34 := hN.2.2.2.2.1
  have hL7: w281531 D S.δ0 a 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at hL46
    exact mul_ne_zero (pow_ne_zero _ hL29) (pow_ne_zero _ hΘ) (le_antisymm hL46 zero_le)
  have hL92: S.δ0 0 = 0 := by
    have h' := S.subgroupEquivIdentity.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : S.δ0 0 - S.δ0 0 - S.δ0 0 = 0 :=
      (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hl: lam D a ≠ 0 := by
    intro h0
    apply hL7
    simp only [w281531, w563421, h0, div_zero, map_zero, zero_mul, mul_zero, add_zero, sub_zero, hL92]
  have l2Impl: logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have h' := w425041 hL29 one_ne_zero (by rw [S.hPrimrecSuccEqZero, normRightCongrRight]) w503105
    rwa [valueEqZero_15] at h'
  have hL186: logLeNatAbs Θ < 0 := w109515 hΘ hN.2.2.2.1 hL34
  have hL192: logLeNatAbs Θ ≤ logLeNatAbs (S.finsuppStrictBound (a 1)) - logLeNatAbs (S.finsuppStrictBound (a 3)) := by
    have h' := w128827 hΘ hL32
    rwa [map_div₀, w126419 (hwn _ (han 1)) (hwn _ (han 3))] at h'
  have hL193: logLeNatAbs (S.finsuppStrictBound (a 1)) ≤ logLeNatAbs (S.finsuppStrictBound (a 3)) := w128827 (hwn _ (han 1)) (hL60 1)
  have l23: logLeNatAbs (S.finsuppStrictBound (a 2)) ≤ logLeNatAbs (S.finsuppStrictBound (a 3)) := w128827 (hwn _ (han 2)) (hL60 2)
  have hL179: logLeNatAbs (S.finsuppStrictBound (a 0)) = logLeNatAbs (S.finsuppStrictBound (a 1)) := by rw [hL2]
  have hL183: 4*logLeNatAbs (S.finsuppStrictBound 2)+2*logLeNatAbs Θ ≤ logLeNatAbs (S.finsuppStrictBound (a 0))+logLeNatAbs (S.finsuppStrictBound (a 1)) +
      4*logLeNatAbs (S.finsuppStrictBound (w281531 D S.δ0 a 0)) - 2*logLeNatAbs (S.finsuppStrictBound (a 3)) := by
    have h' := w128827 (mul_ne_zero (pow_ne_zero _ hL29) (pow_ne_zero _ hΘ)) hL46
    simp (disch := simp [hL29, hΘ, han, hL7, Valuation.zero_iff, hL5]) only [map_mul,
      map_pow, w842774, w126419, w870162] at h'
    push_cast at h'; linarith
  have hL125: w563421 D a ≠ 0 → (7*logLeNatAbs (S.finsuppStrictBound (w563421 D a)) ≤ 7*logLeNatAbs (S.finsuppStrictBound 2)+4*logLeNatAbs Θ -
      3*(logLeNatAbs (S.finsuppStrictBound (a 1)) - logLeNatAbs (S.finsuppStrictBound (a 3))) ∨ 7*logLeNatAbs (S.finsuppStrictBound (w563421 D a)) ≤ 7*logLeNatAbs Θ) := by
    intro hL19
    rcases le_total (S.finsuppStrictBound 2^7*Θ^4 / S.finsuppStrictBound (a 1 / a 3)^3) (Θ^7) with h | h
    · rw [max_eq_right h] at w050718
      right
      have h' := w128827 (pow_ne_zero _ (hwn _ hL19)) w050718
      rw [w870162 (hwn _ hL19), w870162 hΘ] at h'
      push_cast at h'; linarith
    · rw [max_eq_left h] at w050718
      left
      have h' := w128827 (pow_ne_zero _ (hwn _ hL19)) w050718
      simp (disch := simp [hL29, hΘ, han, hL19, Valuation.zero_iff, hL5]) only [map_div₀,
        w842774, w126419, w870162] at h'
      push_cast at h'; linarith
  have hL55: S.finsuppStrictBound (w563421 D a) < 1 := by
    by_cases hL19: w563421 D a = 0
    · rw [hL19, map_zero]; exact zero_lt_one
    · apply w982526 one_ne_zero
      rw [valueEqZero_15]
      rcases hL125 hL19 with h | h <;> linarith
  have hTY: S.finsuppStrictBound 2*S.finsuppStrictBound (w563421 D a) < S.finsuppStrictBound (w281531 D S.δ0 a 0) := by
    by_cases hL19: w563421 D a = 0
    · rw [hL19, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ hL7)
    · apply w982526 (hwn _ hL7)
      rw [w842774 hL29 (hwn _ hL19)]
      rcases hL125 hL19 with h | h <;> linarith
  have hL152: S.finsuppStrictBound 2*S.finsuppStrictBound (v930430 D a 1) < S.finsuppStrictBound (w281531 D S.δ0 a 0) := by
    by_cases hL65: v930430 D a 1 = 0
    · rw [hL65, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ hL7)
    · apply w982526 (hwn _ hL7)
      rw [w842774 hL29 (hwn _ hL65)]
      have h' := w128827 (hwn _ (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (han 0) (han 1)) (han 3)) (pow_ne_zero _ hL65)) (pow_ne_zero _ (han 2)))) hL61
      simp (disch := simp [hL29, hΘ, han, hL65, Valuation.zero_iff, hL5]) only [map_mul, map_div₀,
        map_pow, w842774, w126419, w870162] at h'
      push_cast at h'; linarith
  have hQ: S.finsuppStrictBound (D (w563421 D a) / lam D a) ≤ max (S.finsuppStrictBound (v930430 D a 1)) (S.finsuppStrictBound (w563421 D a)) := by
    have e: D (w563421 D a) / lam D a = v930430 D a 1 - w563421 D a - w563421 D a^2 := by simp only [v930430]; ring
    rw [e]
    apply Valuation.map_sub_le
    apply Valuation.map_sub_le
    · exact le_max_left _ _
    · exact le_max_right _ _
    · rw [map_pow, pow_two]
      exact (mul_le_of_le_one_right' hL55.le).trans (le_max_right _ _)
  have hL108: S.finsuppStrictBound 2*max (S.finsuppStrictBound (w563421 D a)) (S.finsuppStrictBound (D (w563421 D a) / lam D a)) <
      S.finsuppStrictBound (w281531 D S.δ0 a 0) := by
    rcases le_total (S.finsuppStrictBound (w563421 D a)) (S.finsuppStrictBound (D (w563421 D a) / lam D a)) with h | h
    · rw [max_eq_right h]
      refine lt_of_le_of_lt (mul_le_mul' le_rfl hQ) ?_
      rcases le_total (S.finsuppStrictBound (v930430 D a 1)) (S.finsuppStrictBound (w563421 D a)) with h' | h'
      · rw [max_eq_right h']; exact hTY
      · rw [max_eq_left h']; exact hL152
    · rw [max_eq_left h]; exact hTY
  have hL147: S.finsuppStrictBound (w281531 D S.δ0 a 0)*S.finsuppStrictBound (w563421 D a) < S.finsuppStrictBound (w281531 D S.δ0 a 0) :=
    mul_lt_of_lt_one_right (zero_lt_iff.2 (hwn _ hL7)) hL55
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hX1: S.finsuppStrictBound (1+w563421 D a) = 1 := Valuation.map_one_add_of_lt _ hL55
  have hL24: 1+w563421 D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := w902642 D a (han 0) (han 1) (han 3) hl hL24
  have hT'' : S.finsuppStrictBound (w563421 D (a ∘ swap (0: Fin 4) 1)) = S.finsuppStrictBound (w563421 D a) := by
    rw [ht', map_div₀, Valuation.map_neg, hX1, div_one]
  have hL139: S.finsuppStrictBound (D (w563421 D (a ∘ swap (0: Fin 4) 1)) / lam D (a ∘ swap (0: Fin 4) 1)) =
      S.finsuppStrictBound (D (w563421 D a) / lam D a) := by
    rw [hD', hl', map_div₀, map_div₀, map_mul, map_div₀, Valuation.map_neg, map_pow, hX1, one_pow,
      div_one, mul_one]
  have hc := w696426 S.finsuppStrictBound S.δ0 (S.δ d) φ hφ (a ∘ swap (0: Fin 4) 1) (by simpa using han 1)
    (by simpa using han 0) (by simpa [swap_apply_of_ne_of_ne] using han 3)
    (by rw [hl']; exact mul_ne_zero hl hL24) hL5 (1 / 7) (by rw [map_div₀, map_one, hL30, div_one])
    (by rw [hT'']; exact hL55.le)
  rw [hT'', hL139] at hc
  have hm := w750843 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity a (han 0) (han 1) (han 3) hl hL5 w503105 hL30 hL55 hL13
  have hsum: S.finsuppStrictBound (w281531 D (S.δ d) (a ∘ swap (0: Fin 4) 1) (1 / 7)+w281531 D S.δ0 a 0) <
      S.finsuppStrictBound (w281531 D S.δ0 a 0) := by
    rw [show w281531 D (S.δ d) (a ∘ swap (0: Fin 4) 1) (1 / 7)+w281531 D S.δ0 a 0 =
      (w281531 D (S.δ d) (a ∘ swap (0: Fin 4) 1) (1 / 7) - w281531 D S.δ0 (a ∘ swap (0: Fin 4) 1) (1 / 7)) +
      (w281531 D S.δ0 (a ∘ swap (0: Fin 4) 1) (1 / 7)+w281531 D S.δ0 a 0) by ring]
    exact Valuation.map_add_lt _ (lt_of_le_of_lt hc hL108) (lt_of_le_of_lt hm (max_lt hL147 hL108))
  rw [mul_comm (a 1) (a 0)]
  by_cases hE: w281531 D (S.δ d) (a ∘ swap (0: Fin 4) 1) (1 / 7)+w281531 D S.δ0 a 0 = 0
  · rw [eq_neg_of_add_eq_zero_left hE]; congr 1; ring
  · rw [w943752 S d (a 0*a 1) _ (-w281531 D S.δ0 a 0) (mul_ne_zero (han 0) (han 1))
      (neg_ne_zero.2 hL7) ?_]
    · congr 1; ring
    · rw [sub_neg_eq_add, Valuation.map_neg]
      exact w425041 ((Valuation.ne_zero_iff _).2 hE) (hwn _ hL7) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hsum
theorem w047824 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl
theorem w726017 {a: Γ} (ha: a ≠ 0): logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl
theorem w692242 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  rw [div_eq_mul_inv, w047824 ha (inv_ne_zero hb), w726017 hb, sub_eq_add_neg]
theorem w201819 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih =>
    rw [pow_succ, w047824 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring
theorem w858413 {a b: Γ} (ha: a ≠ 0) (h: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  by_contra h'
  exact absurd h (not_le.2 (w982526 ha (lt_of_not_ge h')))
theorem w085773 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (hL8 δ0: F → F) (φ: F) (u: Fin 4 → F) (h2: (2: F) ≠ 0) (hg: u 0 / u 1 ≠ 0)
    (hh: u 1 / u 3 ≠ 0) (hl: lam D u ≠ 0) :
    w281531 D hL8 u (1 / 7) - w281531 D δ0 u (1 / 7) =
      (hL8 (w563421 D u) - δ0 (w563421 D u) - φ*D (w563421 D u)) -
      (hL8 (u 1 / u 3) - δ0 (u 1 / u 3) - φ*D (u 1 / u 3)) / (u 1 / u 3) *
        (v930430 D u (1 / 7) - w563421 D u) +
      1 / 7*w563421 D u*((hL8 (u 0 / u 1) - δ0 (u 0 / u 1) - φ*D (u 0 / u 1)) / (u 0 / u 1)) := by
  have hL28: D (u 1 / u 3) = lam D u*(u 1 / u 3) := by
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl, div_mul_cancel₀ _ hh]
  have hL25: D (u 0 / u 1) = w563421 D u*lam D u*(u 0 / u 1) := by
    rw [show w563421 D u = D (u 0 / u 1) / (u 0 / u 1) / lam D u from rfl, div_mul_cancel₀ _ hl,
      div_mul_cancel₀ _ hg]
  simp only [w281531, v930430, w721339, jjImpl, symbol]
  rw [hL28, hL25]
  generalize u 0 / u 1 = g at *
  generalize u 1 / u 3 = h at *
  field_simp
  ring
theorem w824399 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL1: w526652 u S Θ) (hY: w749538 u S Θ) (hM: ¬ MatrixAlgCondition u S) {b: Fin 4 → F}
    (hb: b ∈ [u, existsFrameFlat u]) (hmax: w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u) (d: S.Dir)
        (h3: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (hz: w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound b))
    (hs: w859662 (S.w d) b = w859662 S.finsuppStrictBound b)
        (hc: (S.w d (w859662 S.finsuppStrictBound b 0) < S.w d (w859662 S.finsuppStrictBound b 1) ↔ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b
        1)))
    (ht: ¬ S.finsuppStrictBound (w563421 D (w859662 S.finsuppStrictBound b)) ≤ 1) :
    S.w d (w859662 (S.w d) b 0*w859662 (S.w d) b 1*w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0)^4) =
    S.w d (w859662 S.finsuppStrictBound b 0*w859662 S.finsuppStrictBound b 1*w281531 D S.δ0 (w859662 S.finsuppStrictBound b)
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then 1 / 7 else 0)^4) := by
  set c := w859662 S.finsuppStrictBound b with w839225
  have hL5: (2: F) ≠ 0 := by
    have h: algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hL84: ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [existsFrameFlat, hu.ne]
  have hL21: ∀ i, c i ≠ 0 := fun i => by
    simp only [w839225, w859662, Function.comp]; exact hL84 _
  have hw: ∀ i, S.finsuppStrictBound (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hL21 i)
  have hnA: maxCoordinateValuation S.finsuppStrictBound c = S.finsuppStrictBound (c 3) := by
    have hA := w509598 S.finsuppStrictBound u b hb
    rw [← w839225] at hA
    rw [hA, h3]
  have hL60: ∀ i, S.finsuppStrictBound (c i) ≤ S.finsuppStrictBound (c 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ i)
  have hL35: SubDegLowFlagData D S.finsuppStrictBound S.δ0 c Θ := by
    have hL27 := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [w839225, h]; exact hL27.2.2.1
    · rw [w839225, List.mem_singleton.1 h, w783618]; exact hL27.2.2.2
  obtain ⟨hx, -, h7, -⟩ := hL35 hnA.symm
  have hL18: S.finsuppStrictBound (2: F) ≠ 0 := (Valuation.ne_zero_iff _).2 hL5
  have hL74: S.finsuppStrictBound (2: F) < 1 := by
    have h := S.small
    simpa only [Nat.cast_ofNat] using h
  have hL2: logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have h := w425041 hL18 one_ne_zero (by rw [S.hPrimrecSuccEqZero, normRightCongrRight]) hL74
    rwa [valueEqZero_15] at h
  have hL4: Θ ≠ 0 := hN.2.2.1
  have hL190: logLeNatAbs Θ < 0 := w109515 hL4 hN.2.2.2.1 hN.2.2.2.2.1
  set t := w563421 D c with w709570
  have hL85: 1 < S.finsuppStrictBound t := lt_of_not_ge ht
  have htne: t ≠ 0 := by
    intro h0; rw [h0, map_zero] at hL85; exact absurd hL85 (not_lt.2 zero_le)
  have hL81: S.finsuppStrictBound t ≠ 0 := (Valuation.ne_zero_iff _).2 htne
  have hat: 0 < logLeNatAbs (S.finsuppStrictBound t) := by
    have h := w425041 one_ne_zero hL81 (by rw [S.hPrimrecSuccEqZero, normRightCongrRight]) hL85
    rwa [valueEqZero_15] at h
  have hl: lam D c ≠ 0 := by
    intro h0; apply htne; rw [w709570, w563421, h0, div_zero]
  have hxl: logLeNatAbs Θ ≤ logLeNatAbs (S.finsuppStrictBound (c 1)) - logLeNatAbs (S.finsuppStrictBound (c 3)) := by
    have h := w858413 hL4 hx
    rwa [map_div₀, w692242 (hw 1) (hw 3)] at h
  have h13: logLeNatAbs (S.finsuppStrictBound (c 1)) ≤ logLeNatAbs (S.finsuppStrictBound (c 3)) := w858413 (hw 1) (hL60 1)
  have h23: logLeNatAbs (S.finsuppStrictBound (c 2)) ≤ logLeNatAbs (S.finsuppStrictBound (c 3)) := w858413 (hw 2) (hL60 2)
  have hq: S.finsuppStrictBound (c 1) / S.finsuppStrictBound (c 3) ≠ 0 := div_ne_zero (hw 1) (hw 3)
  have hL90: logLeNatAbs (S.finsuppStrictBound (c 0)) - logLeNatAbs (S.finsuppStrictBound (c 1))+7*logLeNatAbs (S.finsuppStrictBound t) ≤
        7*logLeNatAbs (S.finsuppStrictBound 2)+4*logLeNatAbs Θ - 3*(logLeNatAbs (S.finsuppStrictBound (c 1)) - logLeNatAbs (S.finsuppStrictBound (c 3))) ∨
      logLeNatAbs (S.finsuppStrictBound (c 0)) - logLeNatAbs (S.finsuppStrictBound (c 1))+7*logLeNatAbs (S.finsuppStrictBound t) ≤ 7*logLeNatAbs Θ := by
    have hL17: S.finsuppStrictBound (c 0 / c 1*t^7) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero (div_ne_zero (hL21 0) (hL21 1)) (pow_ne_zero _ htne))
    have hL: logLeNatAbs (S.finsuppStrictBound (c 0 / c 1*t^7)) =
        logLeNatAbs (S.finsuppStrictBound (c 0)) - logLeNatAbs (S.finsuppStrictBound (c 1))+7*logLeNatAbs (S.finsuppStrictBound t) := by
      rw [map_mul, map_div₀, map_pow,
        w047824 (div_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ hL81),
        w692242 (hw 0) (hw 1), w201819 hL81]
      push_cast; ring
    rcases le_max_iff.1 h7 with h | h
    · left
      have h' := w858413 hL17 h
      rw [hL, map_div₀, w692242 (mul_ne_zero (pow_ne_zero _ hL18) (pow_ne_zero _ hL4))
        (pow_ne_zero _ hq), w047824 (pow_ne_zero _ hL18) (pow_ne_zero _ hL4),
        w201819 hL18, w201819 hL4, w201819 hq,
        w692242 (hw 1) (hw 3)] at h'
      push_cast at h'; linarith
    · right
      have h' := w858413 hL17 h
      rw [hL, w201819 hL4] at h'
      push_cast at h'; linarith
  have hL78: S.finsuppStrictBound (c 0) < S.finsuppStrictBound (c 1) :=
    w982526 (hw 1) (by rcases hL90 with h | h <;> linarith)
  have hL51 := hY.1
  rw [← hmax] at hL51
  simp only [w680947, w822701, ← w839225] at hL51
  rw [if_pos hL78, hnA] at hL51
  set w253539 := w281531 D S.δ0 c (1 / 7) with w084853
  have hy0: w253539 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at hL51
    exact (mul_ne_zero (pow_ne_zero _ hL18) (pow_ne_zero _ hL4)) (le_antisymm hL51 zero_le)
  have hL41: S.finsuppStrictBound w253539 ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have hL46: 4*logLeNatAbs (S.finsuppStrictBound 2)+2*logLeNatAbs Θ ≤ logLeNatAbs (S.finsuppStrictBound (c 0))+logLeNatAbs (S.finsuppStrictBound (c 1))+4*logLeNatAbs (S.finsuppStrictBound w253539) -
      2*logLeNatAbs (S.finsuppStrictBound (c 3)) := by
    have hL0: S.finsuppStrictBound 2^4*Θ^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hL18) (pow_ne_zero _ hL4)
    have h' := w858413 hL0 hL51
    rw [map_mul, map_mul, map_pow,
      w692242 (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ hL41))
        (pow_ne_zero _ (hw 3)),
      w047824 (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ hL41),
      w047824 (hw 0) (hw 1), w201819 hL41, w201819 (hw 3),
      w047824 (pow_ne_zero _ hL18) (pow_ne_zero _ hL4), w201819 hL18,
      w201819 hL4] at h'
    push_cast at h'; linarith
  have hL66 := hL1.1
  rw [hz] at hL66
  simp only [w574720] at hL66
  rw [if_pos hL78] at hL66
  set z := v930430 D c (1 / 7) with w080598
  have w376869: S.finsuppStrictBound (8: F) = S.finsuppStrictBound 2^3 := by
    rw [← map_pow]; norm_num
  have hL61: z ≠ 0 → logLeNatAbs (S.finsuppStrictBound (c 0))+logLeNatAbs (S.finsuppStrictBound (c 1))+logLeNatAbs (S.finsuppStrictBound (c 3))+4*logLeNatAbs (S.finsuppStrictBound z) -
      3*logLeNatAbs (S.finsuppStrictBound (c 2)) ≤ 4*logLeNatAbs (S.finsuppStrictBound 2)+2*logLeNatAbs Θ := by
    intro hL22
    have hzw: S.finsuppStrictBound z ≠ 0 := (Valuation.ne_zero_iff _).2 hL22
    have hL0: S.finsuppStrictBound (c 0*c 1*c 3*z^4 / c 2^3) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hL21 0)
        (hL21 1)) (hL21 3)) (pow_ne_zero _ hL22)) (pow_ne_zero _ (hL21 2)))
    have h' := w858413 hL0 hL66
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow,
      w692242 (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3))
        (pow_ne_zero _ hzw)) (pow_ne_zero _ (hw 2)),
      w047824 (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3)) (pow_ne_zero _ hzw),
      w047824 (mul_ne_zero (hw 0) (hw 1)) (hw 3), w047824 (hw 0) (hw 1),
      w201819 hzw, w201819 (hw 2),
      w047824 (pow_ne_zero _ hL18) (pow_ne_zero _ hL4),
      w201819 hL18, w201819 hL4] at h'
    push_cast at h'; linarith
  have hA: S.finsuppStrictBound 2*S.finsuppStrictBound t < S.finsuppStrictBound w253539 := by
    apply w982526 hL41
    rw [w047824 hL18 hL81]
    rcases hL90 with h | h <;> linarith
  have hB: S.finsuppStrictBound 2*S.finsuppStrictBound z < S.finsuppStrictBound w253539 := by
    by_cases hL22: z = 0
    · rw [hL22, map_zero, mul_zero]; exact lt_of_le_of_ne zero_le (Ne.symm hL41)
    · have hzw: S.finsuppStrictBound z ≠ 0 := (Valuation.ne_zero_iff _).2 hL22
      apply w982526 hL41
      rw [w047824 hL18 hzw]
      have := hL61 hL22
      linarith
  have hL174: S.finsuppStrictBound 2*max (S.finsuppStrictBound t) (S.finsuppStrictBound z) < S.finsuppStrictBound w253539 := by
    rcases max_choice (S.finsuppStrictBound t) (S.finsuppStrictBound z) with h | h <;> rw [h]
    · exact hA
    · exact hB
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ*D g) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound g := by
    intro g; have h := hφ g; simpa only [Nat.cast_ofNat] using h
  have hquot: ∀ g, g ≠ 0 → S.finsuppStrictBound ((S.δ d g - S.δ0 g - φ*D g) / g) ≤ S.finsuppStrictBound 2 := by
    intro g hg
    have hL154: S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc S.finsuppStrictBound (S.δ d g - S.δ0 g - φ*D g)*(S.finsuppStrictBound g)⁻¹
        ≤ S.finsuppStrictBound 2*S.finsuppStrictBound g*(S.finsuppStrictBound g)⁻¹ := mul_le_mul' (hφ' g) le_rfl
      _ = S.finsuppStrictBound 2 := mul_inv_cancel_right₀ hL154 _
  have hL167: S.finsuppStrictBound (1 / 7: F) = 1 := by
    have hL156: (7: F) = 8+(-1) := by norm_num
    have hL105: S.finsuppStrictBound (-1: F) = 1 := by rw [Valuation.map_neg, map_one]
    have hL134: S.finsuppStrictBound (7: F) = 1 := by
      rw [hL156, Valuation.map_add_eq_of_lt_right, hL105]
      rw [hL105, w376869]
      exact pow_lt_one₀ zero_le hL74 (by norm_num)
    rw [map_div₀, map_one, hL134, div_one]
  have hg0: c 0 / c 1 ≠ 0 := div_ne_zero (hL21 0) (hL21 1)
  have hL123: c 1 / c 3 ≠ 0 := div_ne_zero (hL21 1) (hL21 3)
  have hbound: S.finsuppStrictBound (w281531 D (S.δ d) c (1 / 7) - w253539) ≤ S.finsuppStrictBound 2*max (S.finsuppStrictBound t) (S.finsuppStrictBound z) := by
    rw [w084853, w085773 D (S.δ d) S.δ0 φ c hL5 hg0 hL123 hl, ← w709570, ← w080598]
    have hL79: S.finsuppStrictBound (S.δ d t - S.δ0 t - φ*D t) ≤ S.finsuppStrictBound 2*max (S.finsuppStrictBound t) (S.finsuppStrictBound z) :=
      (hφ' t).trans (mul_le_mul' le_rfl (le_max_left _ _))
    have hL172: S.finsuppStrictBound ((S.δ d (c 1 / c 3) - S.δ0 (c 1 / c 3) - φ*D (c 1 / c 3)) / (c 1 / c 3) *
        (z - t)) ≤ S.finsuppStrictBound 2*max (S.finsuppStrictBound t) (S.finsuppStrictBound z) := by
      rw [map_mul, max_comm]
      exact mul_le_mul' (hquot _ hL123) (Valuation.map_sub _ _ _)
    have hL163: S.finsuppStrictBound (1 / 7*t*((S.δ d (c 0 / c 1) - S.δ0 (c 0 / c 1) - φ*D (c 0 / c 1)) /
        (c 0 / c 1))) ≤ S.finsuppStrictBound 2*max (S.finsuppStrictBound t) (S.finsuppStrictBound z) := by
      rw [map_mul, map_mul, hL167, one_mul, mul_comm]
      exact mul_le_mul' (hquot _ hg0) (le_max_left _ _)
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le hL79 hL172)) hL163)
  rw [hs, if_pos (hc.2 hL78), if_pos hL78]
  by_cases hE: w281531 D (S.δ d) c (1 / 7) - w253539 = 0
  · rw [sub_eq_zero.1 hE]
  · have hL173: S.finsuppStrictBound (w281531 D (S.δ d) c (1 / 7) - w253539) ≠ 0 := (Valuation.ne_zero_iff _).2 hE
    have key: logLeNatAbs (S.finsuppStrictBound (w281531 D (S.δ d) c (1 / 7) - w253539)) < logLeNatAbs (S.finsuppStrictBound w253539) :=
      w425041 hL173 hL41 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (hbound.trans_lt hL174)
    have hd := w934988 S d hy0 key
    rw [add_sub_cancel] at hd
    rw [← w084853]
    simp only [map_mul, map_pow, hd]
end w624849
end Arithmetic.FourTermFunctionFields
end
end

/- P.M21850 · FourTermFunctionFields.DirPointSubmodule -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w624849
theorem w753197 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (a b: F) (hb: b ≠ 0): D (a / b) = (D a*b - a*D b) / b^2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w465399 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) :
    ((w859662 w v 0 = v 0 ∧ w859662 w v 1 = v 1) ∨ (w859662 w v 0 = v 1 ∧ w859662 w v 1 = v 0)) ∧
    ((w859662 w v 2 = v 2 ∧ w859662 w v 3 = v 3) ∨ (w859662 w v 2 = v 3 ∧ w859662 w v 3 = v 2)) := by
  unfold w859662
  split_ifs <;> simp [Equiv.swap_apply_def]
theorem w791357 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (v: Fin 4 → F) (h0: v 0 ≠ 0) (h1: v 1 ≠ 0) (h3: v 3 ≠ 0) (hl: D (v 1 / v 3) ≠ 0) :
    v 0*v 1*v 3*lam D v^3*v930430 D v 1 =
      -(v 0*(D (v 1)*D (D (v 3)) - D (D (v 1))*D (v 3))
        - v 1*(D (v 0)*D (D (v 3)) - D (D (v 0))*D (v 3))
        + v 3*(D (v 0)*D (D (v 1)) - D (D (v 0))*D (v 1))) := by
  have hq: D (v 1)*v 3 - v 1*D (v 3) ≠ 0 := by
    intro h; apply hl; rw [w753197 D _ _ h3, h, zero_div]
  have hL20: lam D v = (D (v 1)*v 3 - v 1*D (v 3)) / (v 1*v 3) := by
    unfold lam subringIdentity; rw [w753197 D _ _ h3]; field_simp
  have hM: v 0*(D (v 1)*v 3 - v 1*D (v 3)) ≠ 0 := mul_ne_zero h0 hq
  have htA: w563421 D v = (D (v 0)*v 1 - v 0*D (v 1))*v 3 /
      (v 0*(D (v 1)*v 3 - v 1*D (v 3))) := by
    unfold w563421; rw [hL20]; unfold subringIdentity; rw [w753197 D _ _ h1]; field_simp
  have hL148: D (w563421 D v) = (D ((D (v 0)*v 1 - v 0*D (v 1))*v 3) *
      (v 0*(D (v 1)*v 3 - v 1*D (v 3))) - (D (v 0)*v 1 - v 0*D (v 1))*v 3 *
      D (v 0*(D (v 1)*v 3 - v 1*D (v 3)))) / (v 0*(D (v 1)*v 3 - v 1*D (v 3)))^2 := by
    rw [htA, w753197 D _ _ hM]
  have hq' : v 3*D (v 1) - v 1*D (v 3) ≠ 0 := by
    intro h; apply hq; linear_combination h
  unfold v930430
  rw [hL148, htA, hL20]
  simp only [Derivation.leibniz, map_sub, smul_eq_mul]
  field_simp [hq']
  ring
theorem w577943 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (v: Fin 4 → F) (hs: v 0+v 1+v 2+v 3 = 0) (hL0: ∀ i, v i ≠ 0)
    (hl: D (v 1 / v 3) ≠ 0) :
    v 0*v 1*v 3*v930430 D v 1^4 / v 2^3 =
      existsFrameFlat v 0*existsFrameFlat v 1*existsFrameFlat v 3*v930430 D (existsFrameFlat v) 1^4 / existsFrameFlat v 2^3 := by
  have a0: existsFrameFlat v 0 = v 2 := rfl
  have a1: existsFrameFlat v 1 = v 3 := rfl
  have a2: existsFrameFlat v 2 = v 0 := rfl
  have a3: existsFrameFlat v 3 = v 1 := rfl
  have hq: D (v 1)*v 3 - v 1*D (v 3) ≠ 0 := by
    intro h; apply hl; rw [w753197 D _ _ (hL0 3), h, zero_div]
  have hl' : D (existsFrameFlat v 1 / existsFrameFlat v 3) ≠ 0 := by
    rw [a1, a3, w753197 D _ _ (hL0 1)]
    refine div_ne_zero ?_ (pow_ne_zero _ (hL0 1))
    intro h; apply hq; linear_combination -h
  have hL20: lam D v ≠ 0 := by
    unfold lam subringIdentity; exact div_ne_zero hl (div_ne_zero (hL0 1) (hL0 3))
  have hL45: lam D (existsFrameFlat v) = -lam D v := by
    unfold lam subringIdentity
    rw [a1, a3, w753197 D _ _ (hL0 1), w753197 D _ _ (hL0 3)]
    field_simp
    ring
  have e1 := w791357 D v (hL0 0) (hL0 1) (hL0 3) hl
  have e2 := w791357 D (existsFrameFlat v) (hL0 2) (hL0 3) (hL0 1) hl'
  rw [a0, a1, a3] at e2
  have hL88: v 2 = -(v 0+v 1+v 3) := by linear_combination hs
  have hL122: D (v 2) = -(D (v 0)+D (v 1)+D (v 3)) := by
    rw [hL88]; simp only [map_neg, map_add]
  have hL133: D (D (v 2)) = -(D (D (v 0))+D (D (v 1))+D (D (v 3))) := by
    rw [hL122]; simp only [map_neg, map_add]
  rw [hL133, hL122] at e2
  have hL170: v930430 D v 1 = -(v 0*(D (v 1)*D (D (v 3)) - D (D (v 1))*D (v 3))
        - v 1*(D (v 0)*D (D (v 3)) - D (D (v 0))*D (v 3))
        + v 3*(D (v 0)*D (D (v 1)) - D (D (v 0))*D (v 1))) /
      (v 0*v 1*v 3*lam D v^3) := by
    rw [← e1]; field_simp [hL0 0, hL0 1, hL0 3, hL20]
  have hz2: v930430 D (existsFrameFlat v) 1 = -(v 2*(D (v 3)*D (D (v 1)) - D (D (v 3))*D (v 1))
        - v 3*(-(D (v 0)+D (v 1)+D (v 3))*D (D (v 1))
          - -(D (D (v 0))+D (D (v 1))+D (D (v 3)))*D (v 1))
        + v 1*(-(D (v 0)+D (v 1)+D (v 3))*D (D (v 3))
          - -(D (D (v 0))+D (D (v 1))+D (D (v 3)))*D (v 3))) /
      (v 2*v 3*v 1*lam D (existsFrameFlat v)^3) := by
    rw [← e2, hL45]; field_simp [hL0 2, hL0 1, hL0 3, hL20]
  rw [hL170, hz2, a0, a1, a2, a3, hL45]
  rw [hL88]
  have h2' : -(v 0+v 1+v 3) ≠ 0 := hL88 ▸ hL0 2
  field_simp [hL0 0, hL0 1, hL0 3, hL20, h2']
  ring
theorem w844391 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL1: w526652 u S Θ) (hY: w749538 u S Θ) (hM: ¬ MatrixAlgCondition u S) {b: Fin 4 → F}
    (hb: b ∈ [u, existsFrameFlat u]) (hmax: w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u) (d: S.Dir)
        (h3: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u)
    (hz: ¬ w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound b)) :
    S.w d (w859662 (S.w d) b 0*w859662 (S.w d) b 1*w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0)^4) =
    S.w d (w859662 S.finsuppStrictBound b 0*w859662 S.finsuppStrictBound b 1*w281531 D S.δ0 (w859662 S.finsuppStrictBound b)
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then 1 / 7 else 0)^4) := by
  exfalso
  have hO := hN.2.2.2.2.2.1
  have hL0 := hu.ne
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have h := hu.eq; simpa [Fin.sum_univ_four] using h
  have hL80: S.finsuppStrictBound (b 2+b 3) < maxCoordinateValuation S.finsuppStrictBound u := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h, show u 2+u 3 = -(u 0+u 1) by linear_combination hsum, Valuation.map_neg]
      exact hO.2.1
    · rw [List.mem_singleton.1 h]; exact hO.2.1
  have hL2: S.finsuppStrictBound (b 2) = S.finsuppStrictBound (b 3) := by
    by_contra h23
    have hL23 := Valuation.map_add_of_distinct_val S.finsuppStrictBound h23
    rw [hL23] at hL80
    rcases (w465399 S.finsuppStrictBound b).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h3 <;> rw [← h3] at hL80
    · exact absurd (le_max_right _ _) (not_le.2 hL80)
    · exact absurd (le_max_left _ _) (not_le.2 hL80)
  rcases List.mem_cons.1 hb with hbu | hbu
  · subst hbu
    unfold w476996 at hz
    rw [ite_eq_left_of_eq_true _ _ (eq_true hL2)] at hz
    exact hz rfl
  · rw [List.mem_singleton.1 hbu] at hz hL2
    have hL10: S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) := hL2
    unfold w476996 at hz
    rw [w783618] at hz
    split_ifs at hz with h23
    · apply hz
      set s := w859662 S.finsuppStrictBound u with w039754
      have hL31 := w465399 S.finsuppStrictBound u
      rw [← w039754] at hL31
      have hs0: ¬ S.finsuppStrictBound (s 0) < S.finsuppStrictBound (s 1) := by
        rcases hL31.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, hL10] <;> exact lt_irrefl _
      have hL48: ¬ S.finsuppStrictBound (existsFrameFlat s 0) < S.finsuppStrictBound (existsFrameFlat s 1) := by
        show ¬ S.finsuppStrictBound (s 2) < S.finsuppStrictBound (s 3)
        rcases hL31.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, h23] <;> exact lt_irrefl _
      have hss: s 0+s 1+s 2+s 3 = 0 := by
        rcases hL31.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hL31.2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          rw [h0, h1, h2, h3] <;> linear_combination hsum
      have hsn: ∀ i, s i ≠ 0 := by
        intro i
        rw [w039754]
        simp only [w859662, Function.comp_apply]
        exact hL0 _
      have hl: D (s 1 / s 3) ≠ 0 := by
        intro h0
        have hL22: lam D s = 0 := by unfold lam subringIdentity; rw [h0, zero_div]
        apply hN.1
        rw [← hO.1, ← w039754, hL22, map_zero]
      unfold w574720
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs0), ite_eq_right_of_eq_false _ _ (eq_false hL48)]
      exact congrArg S.finsuppStrictBound (w577943 D s hss hsn hl)
    · exact hz rfl
theorem w532358 {F: Type} [Field F] (w: Valuation F Γ) (u b: Fin 4 → F)
    (hu: ∑ i, u i = 0) (hb: b ∈ [u, existsFrameFlat u]): ∑ i, w859662 w b i = 0 := by
  have hL130: b 0+b 1+b 2+b 3 = 0 := by
    rw [Fin.sum_univ_four] at hu
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; simp only [existsFrameFlat]
      simp; linear_combination hu
  unfold w859662
  rw [Fin.sum_univ_four]
  split_ifs <;> simp [Equiv.swap_apply_def] <;> linear_combination hL130
theorem w910518 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    w (w859662 w b 0) ≤ w (w859662 w b 1) ∧ w (w859662 w b 2) ≤ w (w859662 w b 3) := by
  unfold w859662
  split_ifs with h1 h2 h2 <;> simp [Equiv.swap_apply_def] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1 | exact le_of_lt h2 | exact not_lt.1 h2
theorem w148262 {F: Type} [Field F] (w: Valuation F Γ) (a: Fin 4 → F) (i: Fin 4) :
    w (a i) ≤ maxCoordinateValuation w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
theorem w003442 {F: Type} [Field F] (w: Valuation F Γ) (u b: Fin 4 → F)
    (hu: ∑ i, u i = 0) (hb: b ∈ [u, existsFrameFlat u]) (h3: ¬ w (w859662 w b 3) = maxCoordinateValuation w u) :
    w (w859662 w b 0) = maxCoordinateValuation w u ∧ w (w859662 w b 1) = maxCoordinateValuation w u ∧ w (w859662 w b 2) < maxCoordinateValuation w u ∧
      w (w859662 w b 3) < maxCoordinateValuation w u := by
  set s := w859662 w b with hs
  have hA: maxCoordinateValuation w s = maxCoordinateValuation w u := w509598 w u b hb
  have hle: ∀ i, w (s i) ≤ maxCoordinateValuation w u := fun i => hA ▸ w148262 w s i
  obtain ⟨hL10, h23⟩ := w910518 w b
  rw [← hs] at hL10 h23
  have hL70: w (s 3) < maxCoordinateValuation w u := lt_of_le_of_ne (hle 3) h3
  have hL91: w (s 2) < maxCoordinateValuation w u := lt_of_le_of_lt h23 hL70
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (s i))
  have hi' : w (s i) = maxCoordinateValuation w u := by rw [← hA]; exact hi.symm
  have hsum: s 0+s 1+s 2+s 3 = 0 := by
    have := w532358 w u b hu hb
    rwa [Fin.sum_univ_four] at this
  have h1: w (s 1) = maxCoordinateValuation w u := by
    fin_cases i
    · exact le_antisymm (hle 1) (hi' ▸ hL10)
    · exact hi'
    · exact absurd hi' (ne_of_lt hL91)
    · exact absurd hi' (ne_of_lt hL70)
  have h0: w (s 0) = maxCoordinateValuation w u := by
    by_contra h0
    have hL9: w (s 0) < maxCoordinateValuation w u := lt_of_le_of_ne (hle 0) h0
    have he: s 1 = -(s 0+s 2+s 3) := by linear_combination hsum
    have: w (s 1) < maxCoordinateValuation w u := by
      rw [he, Valuation.map_neg]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hL9 hL91)) hL70)
    exact ne_of_lt this h1
  exact ⟨h0, h1, hL91, hL70⟩
theorem w082720 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (u b: Fin 4 → F) (hu: ∑ i, u i = 0) (hb: b ∈ [u, existsFrameFlat u])
    (hL0: ∀ i, u i ≠ 0) (h3: ¬ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (d: S.Dir) :
    S.w d (w859662 S.finsuppStrictBound b 0) = S.w d (w859662 S.finsuppStrictBound b 1) := by
  set s := w859662 S.finsuppStrictBound b with hs
  obtain ⟨h0, h1, h2, hL43⟩ := w003442 S.finsuppStrictBound u b hu hb h3
  rw [← hs] at h0 h1 h2 hL43
  have hsum: s 0+s 1+s 2+s 3 = 0 := by
    have := w532358 S.finsuppStrictBound u b hu hb
    rwa [Fin.sum_univ_four] at this
  have hnA: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    intro h
    have := w148262 S.finsuppStrictBound u 0
    rw [h] at this
    exact hL0 0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hs1: s 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact hnA h1.symm
  have hlt: S.finsuppStrictBound (-(s 2+s 3)) < S.finsuppStrictBound (-s 1) := by
    rw [Valuation.map_neg, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 hL43)
  have he: s 0 = -s 1 + -(s 2+s 3) := by linear_combination hsum
  rw [he]
  by_cases hz: -(s 2+s 3) = 0
  · rw [hz, add_zero, Valuation.map_neg]
  · rw [w934988 S d (neg_ne_zero.2 hs1)
      (w425041 ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hs1)) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt), Valuation.map_neg]
theorem w593607 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (u b: Fin 4 → F) (hu: ∑ i, u i = 0) (hb: b ∈ [u, existsFrameFlat u])
    (hL0: ∀ i, u i ≠ 0) (h3: ¬ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (d: S.Dir) :
    w859662 (S.w d) b 0 = w859662 S.finsuppStrictBound b 0 ∧ w859662 (S.w d) b 1 = w859662 S.finsuppStrictBound b 1 ∧
      ¬ S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) ∧
      ¬ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) := by
  obtain ⟨h0, h1, -, -⟩ := w003442 S.finsuppStrictBound u b hu hb h3
  have ht := w082720 S u b hu hb hL0 h3 d
  have hb01: S.finsuppStrictBound (b 0) = S.finsuppStrictBound (b 1) := by
    unfold w859662 at h0 h1
    split_ifs at h0 h1 <;> simp [Equiv.swap_apply_def] at h0 h1 <;> rw [h0, h1]
  have hL120: S.w d (b 0) = S.w d (b 1) := by
    unfold w859662 at ht
    have hn: ¬ S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 0) := by rw [hb01]; exact lt_irrefl _
    simp only [hn, ite_false] at ht
    split_ifs at ht <;> simpa [Equiv.swap_apply_def] using ht
  have hL47: ¬ S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 0) := by rw [hb01]; exact lt_irrefl _
  have hnd: ¬ S.w d (b 1) < S.w d (b 0) := by rw [hL120]; exact lt_irrefl _
  unfold w859662
  simp only [hL47, hnd, ite_false]
  split_ifs <;> simp [Equiv.swap_apply_def, hb01, hL120]
theorem w017049 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (s: Fin 4 → F) (hs: s 0+s 1+s 2+s 3 = 0) (hL0: ∀ i, s i ≠ 0)
    (hl: s 3*D (s 1) - s 1*D (s 3) ≠ 0) :
    s 0*s 1*s 3*lam D s^3*v930430 D s 1 =
      s 2*s 3*s 1*lam D (existsFrameFlat s)^3*v930430 D (existsFrameFlat s) 1 := by
  have h0: s 0 = -(s 1+s 2+s 3) := by linear_combination hs
  have hD0: D (s 0) = -(D (s 1)+D (s 2)+D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have hL145: D (D (s 0)) = -(D (D (s 1))+D (D (s 2))+D (D (s 3))) := by
    rw [hD0, map_neg, map_add, map_add]
  have hs0 := hL0 0
  have hs1 := hL0 1
  have hL48 := hL0 2
  have hL15 := hL0 3
  have hl' : s 1*D (s 3) - s 3*D (s 1) ≠ 0 := by
    intro h; apply hl; linear_combination -h
  simp only [v930430, w563421, lam, subringIdentity, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv,
    smul_eq_mul, map_sub, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  rw [hL145, hD0, h0]
  ring
theorem w299746 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ δ' : F → F) (φ: F) (s: Fin 4 → F) (h1: s 1 ≠ 0) (h3: s 3 ≠ 0) (hl: lam D s ≠ 0) :
    w281531 D δ' s 0 - w281531 D δ s 0 = (δ' (w563421 D s) - δ (w563421 D s) - φ*D (w563421 D s)) -
      (δ' (s 1 / s 3) - δ (s 1 / s 3) - φ*D (s 1 / s 3)) / (s 1 / s 3)*D (w563421 D s) /
        lam D s := by
  have hL: lam D s = D (s 1 / s 3) / (s 1 / s 3) := rfl
  have hh: s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have hD: D (s 1 / s 3) ≠ 0 := by
    intro h; apply hl; rw [hL, h, zero_div]
  simp only [w281531, zero_mul, add_zero]
  rw [hL]
  field_simp
  ring
theorem w601689 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (s: Fin 4 → F) (h1: s 1 ≠ 0) (h3: s 3 ≠ 0)
    (hl: lam D s ≠ 0) :
    S.finsuppStrictBound (w281531 D (S.δ d) s 0 - w281531 D S.δ0 s 0) ≤
      S.finsuppStrictBound 2*max (S.finsuppStrictBound (w563421 D s)) (S.finsuppStrictBound (D (w563421 D s) / lam D s)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  rw [w299746 D S.δ0 (S.δ d) φ s h1 h3 hl]
  have hh: s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have e1 := hφ (w563421 D s)
  have e2 := hφ (s 1 / s 3)
  have h2: S.finsuppStrictBound ((S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ*D (s 1 / s 3)) / (s 1 / s 3) *
      D (w563421 D s) / lam D s) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound (D (w563421 D s) / lam D s) := by
    rw [mul_div_assoc, map_mul, map_div₀ _ _ (s 1 / s 3)]
    have hw: S.finsuppStrictBound (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 hh
    have: S.finsuppStrictBound (S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ*D (s 1 / s 3)) / S.finsuppStrictBound (s 1 / s 3)
        ≤ S.finsuppStrictBound 2 := by
      rw [div_le_iff₀ (zero_lt_iff.2 hw)]
      have: ((2: ℕ): F) = 2 := by norm_num
      simpa [this] using e2
    exact mul_le_mul_left this _
  have hL16: S.finsuppStrictBound (S.δ d (w563421 D s) - S.δ0 (w563421 D s) - φ*D (w563421 D s)) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound (w563421 D s) := by
    have: ((2: ℕ): F) = 2 := by norm_num
    simpa [this] using e1
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · exact le_trans hL16 (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans h2 (mul_le_mul_right (le_max_right _ _) _)
theorem w516606 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (s: Fin 4 → F) (hs: s 0+s 1+s 2+s 3 = 0) (hL0: ∀ i, s i ≠ 0)
    (hl: s 3*D (s 1) - s 1*D (s 3) ≠ 0) :
    s 0*w563421 D s = s 2*w563421 D (existsFrameFlat s)+(s 2+s 3) := by
  have h0: s 0 = -(s 1+s 2+s 3) := by linear_combination hs
  have hD0: D (s 0) = -(D (s 1)+D (s 2)+D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have hs0: s 1+s 2+s 3 ≠ 0 := by
    intro h; apply hL0 0; rw [h0, h, neg_zero]
  have hs1 := hL0 1
  have hL48 := hL0 2
  have hL15 := hL0 3
  simp only [w563421, lam, subringIdentity, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Derivation.leibniz_div,
    smul_eq_mul]
  rw [hD0, h0]
  generalize s 1 = a at *
  generalize s 2 = b at *
  generalize s 3 = c at *
  generalize D a = A at *
  generalize D b = B at *
  generalize D c = C at *
  have hl' : a*C - c*A ≠ 0 := by intro h; apply hl; linear_combination -h
  field_simp
  ring
theorem w749077 {F: Type} [Field F] (w: Valuation F Γ) (s: Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat s) = maxCoordinateValuation w s := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [existsFrameFlat] <;> exact w148262 w s _
  · refine Finset.sup_le fun i _ => ?_
    have h := w148262 w (existsFrameFlat s)
    fin_cases i
    · simpa [existsFrameFlat] using h 2
    · simpa [existsFrameFlat] using h 3
    · simpa [existsFrameFlat] using h 0
    · simpa [existsFrameFlat] using h 1
theorem w498069 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (s: Fin 4 → F) (Θ: Γ) (hs: s 0+s 1+s 2+s 3 = 0)
    (hL0: ∀ i, s i ≠ 0) (hl: s 3*D (s 1) - s 1*D (s 3) ≠ 0)
    (h0: w (s 0) = maxCoordinateValuation w s) (h1: w (s 1) = maxCoordinateValuation w s) (h23: w (s 2) ≤ w (s 3))
    (h3: w (s 3) ≤ w (s 1)) (hH: SubDegLowFlagData D w δ (existsFrameFlat s) Θ) :
    w (w563421 D s)^7 ≤ max (w 2^7*Θ^4) (Θ^7) := by
  have hw: ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hL0 i)
  obtain ⟨-, hY, hT, -, -⟩ := hH (by rw [w749077]; exact h1)
  have hY' : w ((s 2+s 3) / s 1)^7 ≤ max (w 2^7*Θ^4) (Θ^7) := hY
  have hT' : w (s 2 / s 3)*w (w563421 D (existsFrameFlat s))^7 ≤
      max (w 2^7*Θ^4 / w (s 3 / s 1)^3) (Θ^7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hY hT
  set X := w (s 3 / s 1) with hL40
  set R := w (s 2 / s 3) with w528665
  set T := w (w563421 D (existsFrameFlat s)) with w416322
  set Y := w ((s 2+s 3) / s 1) with w948063
  set M := max (w 2^7*Θ^4) (Θ^7) with hM
  have hL24: X ≠ 0 := by rw [hL40, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1: X ≤ 1 := by
    rw [hL40, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1: R ≤ 1 := by
    rw [w528665, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have w759487 := w516606 D s hs hL0 hl
  have e: w563421 D s = s 2 / s 3*(s 3 / s 1)*w563421 D (existsFrameFlat s)*(s 1 / s 0) +
      (s 2+s 3) / s 1*(s 1 / s 0) := by
    have := hL0 0; have := hL0 1; have := hL0 3
    field_simp
    linear_combination w759487
  have hL42: w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  have hle: w (w563421 D s) ≤ max (R*X*T) Y := by
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max (le_of_eq ?_) (le_of_eq ?_)) <;>
      simp only [map_mul, hL42, mul_one] <;> rfl
  have hP: (R*X*T)^7 ≤ M := by
    have e2: (R*X*T)^7 = R^6*(X^7*(R*T^7)) := by
      rw [mul_pow, mul_pow, pow_succ R 6]
      rw [mul_assoc, mul_assoc, mul_left_comm (X^7), ← mul_assoc R]
    rw [e2]
    refine le_trans (mul_le_of_le_one_left' (pow_le_one' hR1 6)) ?_
    rcases le_max_iff.1 hT' with h | h
    · refine le_trans (mul_le_mul_right h _) ?_
      have w694113: X^7*(w 2^7*Θ^4 / X^3) = w 2^7*Θ^4*X^4 := by
        rw [show X^7 = X^4*X^3 by rw [← pow_add], mul_comm, mul_comm (X^4),
          ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 hL24)]
      rw [w694113]
      exact le_trans (mul_le_of_le_one_right' (pow_le_one' hX1 4)) (le_max_left _ _)
    · refine le_trans (mul_le_mul_right h _) ?_
      exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)
  calc w (w563421 D s)^7 ≤ (max (R*X*T) Y)^7 := pow_le_pow_left' hle 7
    _ ≤ M := by
      rcases le_total (R*X*T) Y with h | h
      · rw [max_eq_right h]; exact hY'
      · rw [max_eq_left h]; exact hP
theorem w821943 {a m Θ: Γ} (h: a^7 ≤ m) (hm: m^4 < Θ^14): a^4 < Θ^2 := by
  apply lt_of_pow_lt_pow_left₀ 7 zero_le
  rw [← pow_mul, ← pow_mul]
  calc a^(4*7) = (a^7)^4 := by rw [← pow_mul, mul_comm]
    _ ≤ m^4 := pow_le_pow_left' h 4
    _ < Θ^(2*7) := hm
theorem w802642 {c x: Γ} (hc: c < 1) (hx: x ≠ 0): c*x < x := by
  have h := mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hx)
  rwa [one_mul] at h
theorem w297111 {t Θ: Γ} (hΘ: Θ ≠ 0) (hL6: Θ < 1) (ht: t < 1) :
    (max (t^7*Θ^4) (Θ^7))^4 < Θ^14 := by
  have hL58: Θ^14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t^7*Θ^4) (Θ^7) with h | h
  · rw [max_eq_right h, ← pow_mul, show 7*4 = 14+14 by norm_num, pow_add]
    exact w802642 (pow_lt_one₀ zero_le hL6 (by norm_num)) hL58
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 4*4 = 2+14 by norm_num, pow_add, ← mul_assoc]
    apply w802642 _ hL58
    have h1: t^(7*4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2: Θ^2 ≤ 1 := pow_le_one₀ zero_le (le_of_lt hL6)
    calc t^(7*4)*Θ^2 ≤ t^(7*4) := mul_le_of_le_one_right' h2
      _ < 1 := h1
theorem w894716 {t Θ: Γ} (hΘ: Θ ≠ 0) (hL6: Θ < 1) (ht: t < 1) :
    (max (t^14*Θ^8) (Θ^14))^4 < Θ^14 := by
  have hL58: Θ^14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t^14*Θ^8) (Θ^14) with h | h
  · rw [max_eq_right h, ← pow_mul, show 14*4 = 42+14 by norm_num, pow_add]
    exact w802642 (pow_lt_one₀ zero_le hL6 (by norm_num)) hL58
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 8*4 = 18+14 by norm_num, pow_add, ← mul_assoc]
    apply w802642 _ hL58
    have h1: t^(14*4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2: Θ^18 ≤ 1 := pow_le_one₀ zero_le (le_of_lt hL6)
    calc t^(14*4)*Θ^18 ≤ t^(14*4) := mul_le_of_le_one_right' h2
      _ < 1 := h1
theorem w361131 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (s: Fin 4 → F) (h1: s 1 ≠ 0) (h3: s 3 ≠ 0): lam D (existsFrameFlat s) = -lam D s := by
  have hL142: existsFrameFlat s 1 = s 3 := rfl
  have hL157: existsFrameFlat s 3 = s 1 := rfl
  simp only [lam, subringIdentity]
  rw [hL142, hL157]
  simp only [Derivation.leibniz_div, smul_eq_mul]
  generalize s 1 = a at *
  generalize s 3 = c at *
  generalize D a = A
  generalize D c = C
  field_simp
  ring
theorem w122033 {F: Type} [Field F] (w: Valuation F Γ) (h2: w 2 < 1): w 7 = 1 := by
  have w376869: w 8 < w (-1) := by
    rw [Valuation.map_neg, map_one, show (8: F) = 2^3 by norm_num, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have := Valuation.map_add_eq_of_lt_left w w376869
  rwa [show (-1+8: F) = 7 by norm_num, Valuation.map_neg, map_one] at this
theorem w474809 {R X Z Θ t: Γ} (hR1: R ≤ 1) (hX1: X ≤ 1)
    (hz: R*X^2*Z^4 ≤ t^4*Θ^2) (ht: t < 1) (hΘ: Θ ≠ 0) :
    (R*X*Z)^4 < Θ^2 := by
  calc (R*X*Z)^4 = R^3*X^2*(R*X^2*Z^4) := by
        rw [mul_pow, mul_pow, pow_succ R 3, show X^4 = X^2*X^2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ R*X^2*Z^4 := mul_le_of_le_one_left'
        (mul_le_one' (pow_le_one' hR1 3) (pow_le_one' hX1 2))
    _ ≤ t^4*Θ^2 := hz
    _ < Θ^2 := w802642 (pow_lt_one₀ zero_le ht (by norm_num)) (pow_ne_zero _ hΘ)
end w624849
end Arithmetic.FourTermFunctionFields
end
end
end
