import Conjectures.Goldbach.AlreadFourTerm.Geometry.PowerOfTwoOrders2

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
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w880159
theorem w449423 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (hu: w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B: Set F} (hB: w257818 D u ⊆ B) (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u) {L Θ: Γ}
    (hN: ∀ x, w582286 u (C.S x) L Θ) (hL1: ∀ x, w526652 u (C.S x) Θ) (hL5: w731940) (hL13: w940889) (hL4 :
        w938812) (x: C.V) (hM: MatrixAlgCondition u (C.S x))
    (hx: ∀ y, w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u) (b: Fin 4 → F) (hb: b
        ∈ [u, existsFrameFlat u]) (d: (C.S x).Dir)
    (hlt: (C.S x).w d (b 1) < (C.S x).w d (b 3)) (hya: w680947 D ((C.S x).w d) ((C.S x).δ d) b = w580876 D
        (C.S x).finsuppStrictBound (C.S x).δ0 u) :
    ∃ (y: C.V) (d' : (C.S y).Dir), ValuationPlaceCondition (C.S y) (C.q y d') (v013067 D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
      w680947 D ((C.S y).w d') ((C.S y).δ d') b = w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u ∧
      (C.S y).w d' 2^4*Θ^2 ≤ w680947 D ((C.S y).w d') ((C.S y).δ d') b ∧ primrecSucc (w680947 D ((C.S y).w d')
          ((C.S y).δ d') b) = 0 ∧
      primrecSucc ((C.S y).w d' (w859662 ((C.S y).w d') b 0 / w859662 ((C.S y).w d') b 1)) ≠ 0 := by
  have hfin := C.finite
  have hu0: ∀ i, u i ≠ 0 := hs.ne
  have hL22 := w522311 hb
  have hL2: ∀ i, b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := (hL22 i).1; rw [hk]; exact hu0 k
  have hg: ∀ δ, b 1 / b 3 ∈ v013067 D δ u := fun δ => by
    obtain ⟨k, hk⟩ := (hL22 1).1; obtain ⟨l, hl⟩ := (hL22 3).1
    rw [hk, hl]; exact w850165 D δ hu0 k l
  have hgne: b 1 / b 3 ≠ 0 := div_ne_zero (hL2 1) (hL2 3)
  have hL41: ∀ y, (C.S y).finsuppStrictBound (u 0+u 1) < maxCoordinateValuation (C.S y).finsuppStrictBound u := fun y => (hN y).2.2.2.2.2.1.2.1
  have hL94 := w700041 hs hu hB C hN hL1 hL5 hL4 x hx
  set M := w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u with w357003
  have hL84: (C.S x).finsuppStrictBound 2^4*Θ^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 (w811713 K)))
      (pow_ne_zero _ (hN x).2.2.1)
  have hL7: M ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 hL84) hL94.1).ne'
  have hMod: primrecSucc M = 0 := w137045 _ _ _
  have hTop: ∀ y, w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u = M → w749538 u (C.S y) Θ := fun y hy =>
    w700041 hs hu hB C hN hL1 hL5 hL4 y (fun z => (hx z).trans hy.ge)
  have key: ∀ n: ℕ, ∀ (y: C.V) (e: (C.S y).Dir),
      {z | logLeNatAbs ((C.S z).finsuppStrictBound (b 1 / b 3)) < logLeNatAbs ((C.S y).finsuppStrictBound (b 1 / b 3))}.ncard < n →
      w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u = M → logLeNatAbs ((C.S y).finsuppStrictBound (b 2)) = logLeNatAbs ((C.S y).finsuppStrictBound (b 3)) →
      w680947 D ((C.S y).w e) ((C.S y).δ e) b = M → 0 < primrecSucc ((C.S y).w e (b 1 / b 3)) →
      logLeNatAbs ((C.S y).finsuppStrictBound (b 1 / b 3)) ≤ 0 →
      ∃ (y: C.V) (d' : (C.S y).Dir), ValuationPlaceCondition (C.S y) (C.q y d') (v013067 D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
        w680947 D ((C.S y).w d') ((C.S y).δ d') b = M ∧
        (C.S y).w d' 2^4*Θ^2 ≤ w680947 D ((C.S y).w d') ((C.S y).δ d') b ∧
        primrecSucc (w680947 D ((C.S y).w d') ((C.S y).δ d') b) = 0 ∧
        primrecSucc ((C.S y).w d' (w859662 ((C.S y).w d') b 0 / w859662 ((C.S y).w d') b 1)) ≠ 0 := by
    intro n
    induction n with
    | zero => intro y e hn; exact absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro y e hn hL30 hlg hya hpos hP
      rcases Classical.em (∃ e', C.Edge ⟨y, e⟩ e') with ⟨⟨y', d'⟩, he⟩ | w425667
      ·
        obtain ⟨hδ, -, len, hlen, hT⟩ := C.edge _ _ he
        obtain ⟨hL18, hL16, -⟩ := hT _ (hg _)
        dsimp only at hδ hL18 hL16
        have hL125: (0: ℝ) < primrecSucc ((C.S y).w e (b 1 / b 3)) := by exact_mod_cast hpos
        have hlt: logLeNatAbs ((C.S y').finsuppStrictBound (b 1 / b 3)) < logLeNatAbs ((C.S y).finsuppStrictBound (b 1 / b 3)) := by
          rw [← (C.S y').size d', ← (C.S y).size e, hL16]
          have := mul_pos hlen hL125
          linarith
        have hL33: (C.S y').finsuppStrictBound (b 1 / b 3) < 1 :=
          (w589295 ((map_ne_zero _).2 hgne) one_ne_zero).2 (.inl (by rw [valueEqZero_15]; linarith))
        rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (hL2 3)))] at hL33
        obtain ⟨hL124, h23⟩ := w356980 hs (C.S y') (hL41 y') hb hL33
        have hL47: w680947 D ((C.S y').w d') ((C.S y').δ d') b = M := by
          obtain ⟨len', -, hB'⟩ := w246540 hs C ⟨y, e⟩ ⟨y', d'⟩ he
          obtain ⟨w802905, l1⟩ := hB' b hb
          dsimp only at w802905 l1
          rw [hya] at w802905 l1
          have ne: w680947 D ((C.S y').w d') ((C.S y').δ d') b ≠ 0 := by
            rw [← hδ]
            exact w580226 D _ _ _ hu0 (fun i => (hL22 i).1)
              (fun k l => w899962 C hu0 he k l) (by rw [hya]; exact hL7)
          exact w089301 ne hL7 (by rw [l1, hMod]; simp) (by rw [w802905, hMod]; simp)
        have hL128: (C.S y').finsuppStrictBound 2^4*Θ^2 ≤ M := by
          rw [w891335 C he]; exact (hTop y hL30).1.trans hL30.le
        have hL79 := w291184 hs hL5 (C.S y') (hN y') (hL1 y') hL7 hMod hL128
          (hx y') hb d' hL47
        have hyy' : w580876 D (C.S y').finsuppStrictBound (C.S y').δ0 u = M :=
          le_antisymm (hx y') ((le_of_eq hL79.symm).trans (w161177 _ _ hb))
        have hL42 := hL13 K F D u hs (C.S y') L Θ (hN y') (hL1 y') (hTop y' hyy') hL124 b hb
          (hL79.trans hyy'.symm)
        obtain ⟨d'', w836134⟩ : ∃ d'', 0 < primrecSucc ((C.S y').w d'' (b 1 / b 3)) := by
          by_contra hL100
          have hcon: ∀ d, primrecSucc ((C.S y').w d (b 1 / b 3)) ≤ 0 := fun d =>
            not_lt.1 fun h => hL100 ⟨d, h⟩
          have z := w091661 (f := fun d => -primrecSucc ((C.S y').w d (b 1 / b 3)))
            (by simpa [Function.support] using (C.S y').fin (b 1 / b 3))
            (fun d => by linarith [hcon d]) (by rw [finsum_neg_distrib, (C.S y').sum]; simp) d'
          omega
        have hsub: {z | logLeNatAbs ((C.S z).finsuppStrictBound (b 1 / b 3)) < logLeNatAbs ((C.S y').finsuppStrictBound (b 1 / b 3))} ⊂
            {z | logLeNatAbs ((C.S z).finsuppStrictBound (b 1 / b 3)) < logLeNatAbs ((C.S y).finsuppStrictBound (b 1 / b 3))} :=
          (Set.ssubset_iff_of_subset fun z hz => lt_trans hz hlt).2
            ⟨y', hlt, fun h => lt_irrefl (logLeNatAbs ((C.S y').finsuppStrictBound (b 1 / b 3))) h⟩
        exact ih y' d'' (lt_of_lt_of_le (Set.ncard_lt_ncard hsub) (Nat.lt_succ_iff.1 hn)) hyy'
          (congrArg logLeNatAbs h23) ((hL42 d'').trans hyy') w836134 (by linarith)
      rcases C.kinds y e with w745764 | w559697 | hL17
      · exact absurd w745764 w425667
      ·
        exfalso
        obtain ⟨R, hR, hL58⟩ := w559697
        have hB1: ∀ i, b i ∈ B := fun i => by
          obtain ⟨k, hk⟩ := (hL22 i).1; exact hB (Or.inl (Or.inl ⟨k, hk⟩))
        have m1: b 1 / b 3 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 1)).1 (hR _ (hB1 3)).2
        have w066881: b 3 / b 1 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 3)).1 (hR _ (hB1 1)).2
        have w802905 := (hL58 _ m1).2.2.2
        have w538570 := (hL58 _ w066881).2.2.2
        rw [w870627 _ (hL2 1) (hL2 3)] at w802905 hpos
        rw [w870627 _ (hL2 3) (hL2 1)] at w538570
        omega
      ·
        refine ⟨y, e, hL17, w425667, hya, ?_, by rw [hya]; exact hMod, ?_⟩
        · rw [hya, w817716]; exact (hTop y hL30).1.trans hL30.le
        · exact w794730 hs hu hL4 (C.S y) (hN y) e (C.q y e) hL17 hb hpos
            (by rw [(C.S y).size, (C.S y).size]; exact hlg)
  have hL102 := w871859 hs (C.S x) (hL41 x) hM
  have hL28: ∀ i, (C.S x).finsuppStrictBound (b i) = maxCoordinateValuation (C.S x).finsuppStrictBound u := fun i => by
    obtain ⟨k, hk⟩ := (hL22 i).1; rw [hk]; exact hL102 k
  have hL61: ∀ i, logLeNatAbs ((C.S x).w d (b i)) = logLeNatAbs ((C.S x).finsuppStrictBound (b 3)) := fun i => by
    rw [(C.S x).size, hL28, hL28]
  have hL105: 0 < primrecSucc ((C.S x).w d (b 1 / b 3)) := by
    rw [w870627 _ (hL2 1) (hL2 3)]
    rcases (w589295 ((map_ne_zero _).2 (hL2 1)) ((map_ne_zero _).2 (hL2 3))).1 hlt with h | h
    · rw [hL61 1, hL61 3] at h; exact absurd h (lt_irrefl _)
    · exact sub_pos.2 h.2
  have hPx: logLeNatAbs ((C.S x).finsuppStrictBound (b 1 / b 3)) ≤ 0 := le_of_eq (by
    rw [map_div₀, hL28, hL28,
      div_self (by rw [← hL28 3]; exact (map_ne_zero _).2 (hL2 3)), valueEqZero_15])
  exact key _ x d (Nat.lt_succ_self _) rfl (by rw [hL28, hL28]) hya hL105 hPx
namespace w456398
theorem w763004 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w (existsFrameFlat u) = existsFrameFlat (w859662 w u) := by
  funext i
  by_cases h1: w (u 1) < w (u 0) <;> by_cases h2: w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [w859662, existsFrameFlat, h1, h2, Equiv.swap_apply_def]
theorem w803338 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) (i: Fin 4) :
    (∃ j, w859662 w b i = b j) ∧ ∃ j, w859662 w b j = b i := by
  simp only [w859662, Function.comp_apply]
  set σ1: Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2: Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩
theorem w947115 {a: Γ} (h: logLeNatAbs a < 0): a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_one
  · exact (w589295 ha one_ne_zero).2 (.inl (by rw [valueEqZero_15]; exact h))
end w456398
end w880159
end Arithmetic.FourTermFunctionFields
end
end

/- P.M22240 · FourTermFunctionFields.MatrixBound -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w880159
namespace w456398
theorem w555395 {a: Γ} (ha: a ≠ 0) (hl: 0 ≤ logLeNatAbs a) (ho: primrecSucc a = 0): 1 ≤ a := by
  refine (multiplicativeIff one_ne_zero ha).2 ?_
  rcases hl.lt_or_eq with h | h
  · exact .inl (by rw [valueEqZero_15]; exact h)
  · exact .inr ⟨by rw [valueEqZero_15]; exact h, by rw [ho, normRightCongrRight]⟩
theorem w496374 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (g: F) (h: ∀ d, 0 ≤ primrecSucc (S.w d g)) (d: S.Dir): primrecSucc (S.w d g) = 0 :=
  w091661 (S.fin g) h (S.sum g).le d
theorem w293980 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  have h := w309752 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith
theorem w316291 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) (h0: b 0 ≠ 0)
    (h1: b 1 ≠ 0): w (w859662 w b 0 / w859662 w b 1) ≤ 1 ∧
      logLeNatAbs (w (w859662 w b 0 / w859662 w b 1)) = -|logLeNatAbs (w (b 0)) - logLeNatAbs (w (b 1))| := by
  have hw0: w (b 0) ≠ 0 := (map_ne_zero w).2 h0
  have hw1: w (b 1) ≠ 0 := (map_ne_zero w).2 h1
  simp only [w859662, Function.comp_apply]
  by_cases h: w (b 1) < w (b 0)
  · have e0: ((if w (b 3) < w (b 2) then swap 2 3 else 1: Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1: ((if w (b 3) < w (b 2) then swap 2 3 else 1: Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_true, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw0.symm)).2 h.le, ?_⟩
    rw [w293980 hw1 hw0]
    have hl: logLeNatAbs (w (b 1)) ≤ logLeNatAbs (w (b 0)) := by
      rcases (multiplicativeIff hw1 hw0).1 h.le with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonneg (by linarith)]
    ring
  · have e0: ((if w (b 3) < w (b 2) then swap 2 3 else 1: Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1: ((if w (b 3) < w (b 2) then swap 2 3 else 1: Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_false, Equiv.Perm.one_apply]
    have h' : w (b 0) ≤ w (b 1) := not_lt.1 h
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw1.symm)).2 h', ?_⟩
    rw [w293980 hw0 hw1]
    have hl: logLeNatAbs (w (b 0)) ≤ logLeNatAbs (w (b 1)) := by
      rcases (multiplicativeIff hw0 hw1).1 h' with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonpos (by linarith)]
    ring
theorem w079740 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) {b: Fin 4 → F} (hb: b ∈ [u, existsFrameFlat u]) :
    (∀ k, ∃ j, b k = u j) ∧ (∀ j, ∃ k, u j = b k) ∧ b 0+b 1+b 2+b 3 = 0 ∧
      (b 0+b 1 = u 0+u 1 ∨ b 0+b 1 = -(u 0+u 1)) := by
  have he := hs.eq
  simp only [Fin.sum_univ_four] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨fun k => ⟨k, rfl⟩, fun j => ⟨j, rfl⟩, he, .inl rfl⟩
  · refine ⟨fun k => ?_, fun j => ?_, ?_, .inr ?_⟩
    · fin_cases k
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination he
    · simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination he
theorem w277158 {F: Type} [Field F] (v: Valuation F Γ) {x y z: F}
    (h: x+y+z = 0) (hx: v x < v y): v z = v y := by
  have hz: z = -(x+y) := by linear_combination h
  rw [hz, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ hx]
theorem w922020 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) {L Θ: Γ} (S: DualNumberInProof 2 K F D)
    (hN: w582286 u S L Θ) (b: Fin 4 → F) (hb: b ∈ [u, existsFrameFlat u])
    (hQ: logLeNatAbs (S.finsuppStrictBound (b 0)) ≠ logLeNatAbs (S.finsuppStrictBound (b 1))) :
    ¬ MatrixAlgCondition u S ∧ ∀ d, w859662 (S.w d) b = w859662 S.finsuppStrictBound b := by
  obtain ⟨hbu, w108786, hsum, hL104⟩ := w079740 hs hb
  have hL21: ∀ k, b k ≠ 0 := fun k => by obtain ⟨j, hj⟩ := hbu k; rw [hj]; exact hs.ne j
  have hO: S.finsuppStrictBound (u 0+u 1) < maxCoordinateValuation S.finsuppStrictBound u := hN.2.2.2.2.2.1.2.1
  have hle: ∀ k, S.finsuppStrictBound (b k) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun k => by
    obtain ⟨j, hj⟩ := hbu k
    rw [hj]
    exact Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ j)
  obtain ⟨hL91, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.finsuppStrictBound (u i)
  have hM: ∃ k, S.finsuppStrictBound (b k) = maxCoordinateValuation S.finsuppStrictBound u := by
    obtain ⟨k, hk⟩ := w108786 hL91
    exact ⟨k, by rw [← hk]; exact hj0.symm⟩
  have hL3: S.finsuppStrictBound (b 0+b 1) < maxCoordinateValuation S.finsuppStrictBound u := by
    rcases hL104 with h | h <;> rw [h]
    · exact hO
    · rwa [Valuation.map_neg]
  have hL0: S.finsuppStrictBound (b 0) ≠ S.finsuppStrictBound (b 1) := fun h => hQ (by rw [h])
  have hmax: S.finsuppStrictBound (b 0+b 1) = max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) :=
    Valuation.map_add_of_distinct_val _ hL0
  have hL2: S.finsuppStrictBound (b 0) < maxCoordinateValuation S.finsuppStrictBound u := lt_of_le_of_lt (hmax ▸ le_max_left _ _) hL3
  have hb1: S.finsuppStrictBound (b 1) < maxCoordinateValuation S.finsuppStrictBound u := lt_of_le_of_lt (hmax ▸ le_max_right _ _) hL3
  have hL68: (b 0+b 1)+b 3+b 2 = 0 := by linear_combination hsum
  have hL122: (b 0+b 1)+b 2+b 3 = 0 := by linear_combination hsum
  have h23: S.finsuppStrictBound (b 2) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (b 3) = maxCoordinateValuation S.finsuppStrictBound u := by
    obtain ⟨k, hk⟩ := hM
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk hL2.ne
    · exact absurd hk hb1.ne
    · exact ⟨hk, (w277158 _ hL122 (hk ▸ hL3)).trans hk⟩
    · exact ⟨(w277158 _ hL68 (hk ▸ hL3)).trans hk, hk⟩
  have hL95: S.finsuppStrictBound (b 0+b 1) < S.finsuppStrictBound (b 3) := h23.2 ▸ hL3
  have htop: ∀ k, S.finsuppStrictBound (b k) = maxCoordinateValuation S.finsuppStrictBound u → b k = b 2 ∨ b k = b 3 := fun k hk => by
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk hL2.ne
    · exact absurd hk hb1.ne
    · exact .inl rfl
    · exact .inr rfl
  have hpos: 0 < maxCoordinateValuation S.finsuppStrictBound u := lt_of_le_of_lt zero_le' hL2
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨hL103, hki⟩ := w108786 i
    rw [hki] at hi
    obtain ⟨hL55, hkj⟩ := w108786 j
    by_cases hjl: S.finsuppStrictBound (u j) < maxCoordinateValuation S.finsuppStrictBound u
    · refine hj 0 ?_
      rw [map_zero, sub_zero, map_div₀, hki, hi, div_lt_one₀ hpos]
      exact hjl
    · have hL121: S.finsuppStrictBound (b hL55) = maxCoordinateValuation S.finsuppStrictBound u := le_antisymm (hle hL55) (hkj ▸ not_lt.1 hjl)
      have hL96 := hL21 2
      have hL107 := hL21 3
      have hL34: S.finsuppStrictBound (b 2+b 3) < maxCoordinateValuation S.finsuppStrictBound u := by
        rw [show b 2+b 3 = -(b 0+b 1) by linear_combination hsum, Valuation.map_neg]
        exact hL3
      rw [hki, hkj] at hj
      rcases htop hL103 hi with e1 | e1 <;> rcases htop hL55 hL121 with e2 | e2 <;> rw [e1, e2] at hj
      · exact hj 1 (by rw [div_self hL96, map_one, sub_self, map_zero]; exact zero_lt_one)
      · refine hj (-1) ?_
        rw [show b 3 / b 2 - algebraMap K F (-1) = (b 2+b 3) / b 2 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.1, div_lt_one₀ hpos]
        exact hL34
      · refine hj (-1) ?_
        rw [show b 2 / b 3 - algebraMap K F (-1) = (b 2+b 3) / b 3 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.2, div_lt_one₀ hpos]
        exact hL34
      · exact hj 1 (by rw [div_self hL107, map_one, sub_self, map_zero]; exact zero_lt_one)
  · have hL71: ¬ S.finsuppStrictBound (b 3) < S.finsuppStrictBound (b 2) := by rw [h23.1, h23.2]; exact lt_irrefl _
    have hL76: ¬ S.w d (b 3) < S.w d (b 2) := by
      rw [w277158 _ hL68 (w283269                          S d hL95)]
      exact lt_irrefl _
    by_cases h: S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 0)
    · have h' : S.w d (b 1) < S.w d (b 0) := w283269          S d h
      simp only [w859662, if_pos h, if_pos h', if_neg         hL76, if_neg hL71]
    · have h'' : S.finsuppStrictBound (b 0) < S.finsuppStrictBound (b 1) := lt_of_le_of_ne (not_lt.1 h) hL0
      have h' : ¬ S.w d (b 1) < S.w d (b 0) := not_lt.2       (w283269 S d h'').le
      simp only [w859662, if_neg h, if_neg h', if_neg         hL76, if_neg hL71]
theorem w055814 {len: ℝ} {a a' b b' : Γ}
    (ha: (a = 0 ↔ a' = 0) ∧ primrecSucc a' = -primrecSucc a ∧ logLeNatAbs a' = logLeNatAbs a - len*primrecSucc a)
    (hb: (b = 0 ↔ b' = 0) ∧ primrecSucc b' = -primrecSucc b ∧ logLeNatAbs b' = logLeNatAbs b - len*primrecSucc b) :
    (a*b = 0 ↔ a' * b' = 0) ∧ primrecSucc (a' * b') = -primrecSucc (a*b) ∧
      logLeNatAbs (a' * b') = logLeNatAbs (a*b) - len*primrecSucc (a*b) := by
  by_cases h0: a = 0 ∨ b = 0
  · have hL31: a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1: a*b = 0 := mul_eq_zero.2 h0
    have e2: a' * b' = 0 := mul_eq_zero.2 hL31
    rw [e1, e2]
    simp [primrecSucc, logLeNatAbs]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have hL14: b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' hL14)⟩, ?_, ?_⟩
    · rw [w295601 na' hL14, w295601 h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [w309752 na' hL14, w309752 h0.1 h0.2, w295601 h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring
theorem w489645 {len: ℝ} {a a' : Γ}
    (ha: (a = 0 ↔ a' = 0) ∧ primrecSucc a' = -primrecSucc a ∧ logLeNatAbs a' = logLeNatAbs a - len*primrecSucc a) (n: ℕ) :
    (a^n = 0 ↔ a' ^ n = 0) ∧ primrecSucc (a' ^ n) = -primrecSucc (a^n) ∧
      logLeNatAbs (a' ^ n) = logLeNatAbs (a^n) - len*primrecSucc (a^n) := by
  induction n with
  | zero => simp [normRightCongrRight, valueEqZero_15]
  | succ n ih => rw [pow_succ, pow_succ]; exact w055814 ih ha
theorem w926800 {len: ℝ} {a a' b b' : Γ}
    (ha: (a = 0 ↔ a' = 0) ∧ primrecSucc a' = -primrecSucc a ∧ logLeNatAbs a' = logLeNatAbs a - len*primrecSucc a)
    (hb: (b = 0 ↔ b' = 0) ∧ primrecSucc b' = -primrecSucc b ∧ logLeNatAbs b' = logLeNatAbs b - len*primrecSucc b) :
    (a / b = 0 ↔ a' / b' = 0) ∧ primrecSucc (a' / b') = -primrecSucc (a / b) ∧
      logLeNatAbs (a' / b') = logLeNatAbs (a / b) - len*primrecSucc (a / b) := by
  by_cases nb: b = 0
  · rw [nb, hb.1.1 nb, div_zero, div_zero]
    simp [primrecSucc, logLeNatAbs]
  have hL14: b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv: ∀ c: Γ, c ≠ 0 → primrecSucc c⁻¹ = -primrecSucc c ∧ logLeNatAbs c⁻¹ = -logLeNatAbs c := fun c hc => by
    have h1 := w295601 (inv_ne_zero hc) hc
    have h2 := w309752 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, normRightCongrRight] at h1
    rw [inv_mul_cancel₀ hc, valueEqZero_15] at h2
    exact ⟨by linarith, by linarith⟩
  have hi: (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ primrecSucc b'⁻¹ = -primrecSucc b⁻¹ ∧
      logLeNatAbs b'⁻¹ = logLeNatAbs b⁻¹ - len*primrecSucc b⁻¹ := by
    refine ⟨by simp [nb, hL14], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' hL14).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' hL14).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact w055814 ha hi
theorem w518736 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (u: Fin 4 → F) (i j: Fin 4) :
    subringIdentity D (u i / u j) ∈ LevelSeven.rangeEqTop D δ u := by
  unfold LevelSeven.rangeEqTop
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i,
    List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))
theorem w735299 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (w w' : Valuation F Γ) (δ: F → F)
    (len: ℝ) (H: ∀ g ∈ v013067 D δ u, primrecSucc (w' g) = -primrecSucc (w g) ∧
      logLeNatAbs (w' g) = logLeNatAbs (w g) - len*primrecSucc (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b: Fin 4 → F) (hb: b ∈ [u, existsFrameFlat u]) :
    w859662 w' b = w859662 w b ∧ ∀ g ∈ [w859662 w b 0 / w859662 w b 1,
            w859662 w b 0 / w859662 w b 1*w563421 D (w859662 w b)^8,
            w859662 w b 0 / w859662 w b 1*w721339 D δ (w859662 w b)^8],
      primrecSucc (w' g) = -primrecSucc (w g) ∧ logLeNatAbs (w' g) = logLeNatAbs (w g) - len*primrecSucc (w g) := by
  have G: ∀ g ∈ v013067 D δ u, (w g = 0 ↔ w' g = 0) ∧ primrecSucc (w' g) = -primrecSucc (w g) ∧
      logLeNatAbs (w' g) = logLeNatAbs (w g) - len*primrecSucc (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu: ∀ i, u i ∈ v013067 D δ u := fun i =>
    w439672 (by norm_num) (List.mem_append_left _ (w009693 D δ u i))
  have hA: ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (w467370 (by norm_num) (List.mem_append_left _ (w009693 D δ u j))
      (List.mem_append_left _ (w009693 D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  obtain ⟨ρ, rfl⟩ : ∃ ρ: Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2*swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [existsFrameFlat, Equiv.swap_apply_def]
  have hL9: w859662 w (u ∘ ρ) = w859662 w' (u ∘ ρ) := by
    simp only [w859662, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ: Perm (Fin 4), w859662 w (u ∘ ρ) = u ∘ τ := by
    unfold w859662
    split_ifs
    · exact ⟨ρ*swap 0 1*swap 2 3, rfl⟩
    · exact ⟨ρ*swap 0 1*1, rfl⟩
    · exact ⟨ρ*1*swap 2 3, rfl⟩
    · exact ⟨ρ*1*1, rfl⟩
  refine ⟨hL9.symm, ?_⟩
  rw [hτ]
  have hL73: ∀ i j, subringIdentity D (u i / u j) ∈ v013067 D δ u := fun i j =>
    w439672 (by norm_num) (List.mem_append_left _ (w518736 D δ u i j))
  have gj: w721339 D δ (u ∘ τ) ∈ v013067 D δ u :=
    w439672 (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2 ⟨⇑τ, by simp, by simp⟩))
  have hL54 := w926800 (G _ (mu (τ 0))) (G _ (mu (τ 1)))
  have htA := w926800 (G _ (hL73 (τ 0) (τ 1))) (G _ (hL73 (τ 1) (τ 3)))
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp only [Function.comp_apply, map_div₀]
    exact hL54.2
  · simp only [w563421, lam, Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (w055814 hL54 (w489645 htA 8)).2
  · simp only [Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (w055814 hL54 (w489645 (G _ gj) 8)).2
theorem w458216 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) {B: Set F}
    (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u) (e e' : Σ x, (C.S x).Dir) (he: C.Edge e e')
    (b: Fin 4 → F) (hb: b ∈ [u, existsFrameFlat u]) :
    w859662 ((C.S e'.1).w e'.2) b = w859662 ((C.S e.1).w e.2) b ∧ (C.S e'.1).δ e'.2 = (C.S e.1).δ e.2 ∧
    ∃ len: ℝ, 0 < len ∧ ∀ g ∈ [w859662 ((C.S e.1).w e.2) b 0 / w859662 ((C.S e.1).w e.2) b 1,
        w859662 ((C.S e.1).w e.2) b 0 / w859662 ((C.S e.1).w e.2) b 1*w563421 D (w859662 ((C.S e.1).w e.2) b)^8,
        w859662 ((C.S e.1).w e.2) b 0 / w859662 ((C.S e.1).w e.2) b 1 *
          w721339 D ((C.S e.1).δ e.2) (w859662 ((C.S e.1).w e.2) b)^8],
      primrecSucc ((C.S e'.1).w e'.2 g) = -primrecSucc ((C.S e.1).w e.2 g) ∧
      logLeNatAbs ((C.S e'.1).w e'.2 g) = logLeNatAbs ((C.S e.1).w e.2 g) - len*primrecSucc ((C.S e.1).w e.2 g) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  have R := w735299 hs ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) len
    (fun g hg => H g hg) b hb
  exact ⟨R.1, hδ.symm, len, hlen, R.2⟩
theorem w224745 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (R: Subalgebra K F) (δ: F → F) (hR: ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R) (s: Fin 4 → F)
    (hs: ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl: (lam D s)⁻¹ ∈ R) :
    s 0 / s 1*w563421 D s^8 ∈ R ∧ s 0 / s 1*w721339 D δ s^8 ∈ R := by
  have hc: ∀ c: K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2' : (2: F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd: ∀ a b: F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have hL15: ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom: ∀ i j, subringIdentity D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (hL15 i j).1).1 (hL15 i j).2
  have htA: w563421 D s ∈ R := hd _ _ (hom 0 1) hl
  have hL46: w721339 D δ s ∈ R := by
    have a := hL15 0 1
    have b := hL15 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  exact ⟨R.mul_mem (hL15 0 1).1 (R.pow_mem htA 8), R.mul_mem (hL15 0 1).1 (R.pow_mem hL46 8)⟩
theorem w908609 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) {B: Set F} (hB: w257818 D u ⊆ B)
    (S: DualNumberInProof 2 K F D) (q: F → F) (d: S.Dir) (hf: SubalgebraBaseCondition S q B d) (b: Fin 4 → F)
    (hb: b ∈ [u, existsFrameFlat u]) :
    0 ≤ primrecSucc (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1*w563421 D (w859662 (S.w d) b)^8)) ∧
    0 ≤ primrecSucc (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1*w721339 D (S.δ d) (w859662 (S.w d) b)^8)) := by
  obtain ⟨R, hB', hR⟩ := hf
  have hb' : b = u ∨ b = existsFrameFlat u := by simpa using hb
  have hlist: ∀ i, ∃ k, b i = u k := fun i => by
    rcases hb' with rfl | rfl
    · exact ⟨i, rfl⟩
    · fin_cases i
      exacts [⟨2, by simp [existsFrameFlat]⟩, ⟨3, by simp [existsFrameFlat]⟩, ⟨0, by simp [existsFrameFlat]⟩,
        ⟨1, by simp [existsFrameFlat]⟩]
  have hL9: ∀ i, ∃ k, w859662 (S.w d) b i = u k := fun i => by
    simp only [w859662, Function.comp_apply]; exact hlist _
  have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
    hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
  obtain ⟨a, ha⟩ := hL9 1
  obtain ⟨c, hc⟩ := hL9 3
  have hl: lam D (w859662 (S.w d) b) = subringIdentity D (u a / u c) := by unfold lam; rw [ha, hc]
  have hm := w224745 R (S.δ d) (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1⟩)
    (w859662 (S.w d) b) (fun i => by obtain ⟨k, hk⟩ := hL9 i; rw [hk]; exact hu' k)
    (by rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2)
  exact ⟨(hR _ hm.1).2.2.2, (hR _ hm.2).2.2.2⟩
theorem w126825 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (hu: w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ: Γ} (S: DualNumberInProof 2 K F D) (hN: w582286 u S L Θ) (hL4: w938812) (d: S.Dir) (q: F → F)
    (hL17: ValuationPlaceCondition S q (v013067 D (S.δ d) u) d) (b: Fin 4 → F) (hb: b ∈ [u, existsFrameFlat u])
    (hy: w680947 D (S.w d) (S.δ d) b ≠ 0) (hy0: primrecSucc (w680947 D (S.w d) (S.δ d) b) = 0) :
    0 ≤ primrecSucc (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1*w563421 D (w859662 (S.w d) b)^8)) ∧
    0 ≤ primrecSucc (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1*w721339 D (S.δ d) (w859662 (S.w d) b)^8)) := by
  have hb' : w859662 (S.w d) b ∈ [w859662 (S.w d) u, existsFrameFlat (w859662 (S.w d) u)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr (w763004 _ _)
  have hE := (hL4 K F D u hs S L Θ hN hu d q hL17) _ hb'
  have hy' : w822701 D (S.w d) (S.δ d) (w859662 (S.w d) b) ≠ 0 := hy
  have hL83: primrecSucc (w822701 D (S.w d) (S.δ d) (w859662 (S.w d) b)) = 0 := hy0
  apply hE.2.2.1
  by_cases h0: primrecSucc (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1)) = 0
  · rw [h0]; exact dvd_zero 8
  · have w376869 := (hE.2.2.2 h0 hy' hL83).1
    rw [w376869]
theorem w751236 {a b: Γ} (ha: a ≠ 0) (h: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  have hb: b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rcases (multiplicativeIff ha hb).1 h with h | h
  · exact h.le
  · exact h.1.le
theorem w424411 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  have h := w309752 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith
theorem w334649 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    w859662 w b 0+w859662 w b 1 = b 0+b 1 := by
  by_cases h1: w (b 1) < w (b 0) <;> by_cases h2: w (b 3) < w (b 2) <;>
    simp [w859662, h1, h2, Equiv.swap_apply_def, add_comm]
theorem w528016 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    w (w859662 w b 2) ≤ w (w859662 w b 3) := by
  by_cases h1: w (b 1) < w (b 0) <;> by_cases h2: w (b 3) < w (b 2) <;>
    simp [w859662, h1, h2, Equiv.swap_apply_def]
  · exact h2.le
  · exact not_lt.1 h2
  · exact h2.le
  · exact not_lt.1 h2
theorem w731610 {F: Type} [Field F] (w: Valuation F Γ) (a b: Fin 4 → F)
    (h: ∀ i, ∃ j, a i = b j): maxCoordinateValuation w a ≤ maxCoordinateValuation w b :=
  Finset.sup_le fun i _ => by
    obtain ⟨j, hj⟩ := h i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)
theorem w898604 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) {L Θ: Γ} (S: DualNumberInProof 2 K F D)
    (hN: w582286 u S L Θ) (d: S.Dir) (b: Fin 4 → F) (hb: b ∈ [u, existsFrameFlat u])
    (h1: S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1) < 1)
    (h0: logLeNatAbs (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1)) = 0) :
    S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1*w563421 D (w859662 (S.w d) b)^8) < 1 ∧
    S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1*w721339 D (S.δ d) (w859662 (S.w d) b)^8) < 1 := by
  obtain ⟨-, -, w423507, w512097, w650868, -, hL26⟩ := hN
  obtain ⟨-, hsum, hL115, hL106⟩ := hL26 d
  have hL2: ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [existsFrameFlat, hs.ne]
  have hL129: SubDegLowFlagData D (S.w d) (S.δ d) (w859662 (S.w d) b) Θ ∧ S.w d (b 0+b 1) < maxCoordinateValuation (S.w d) b := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact ⟨hL115, hsum⟩
    · rw [List.mem_singleton.1 h, w456398.w763004]
      refine ⟨hL106, ?_⟩
      have h4 := hs.eq
      simp only [Fin.sum_univ_four] at h4
      have e1: existsFrameFlat u 0+existsFrameFlat u 1 = -(u 0+u 1) := by
        simp only [existsFrameFlat]; simp; linear_combination h4
      have e2: maxCoordinateValuation (S.w d) (existsFrameFlat u) = maxCoordinateValuation (S.w d) u := le_antisymm
        (w731610 _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
        (w731610 _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
      rw [e1, Valuation.map_neg, e2]; exact hsum
  obtain ⟨hH, hL53⟩ := hL129
  set w := S.w d with hw
  set b' := w859662 w b with hb'
  have hL37: ∀ i, b' i ≠ 0 := fun i => by
    obtain ⟨j, hj⟩ := (w456398.w803338 w b i).1
    rw [hb', hj]; exact hL2 j
  have hnA: maxCoordinateValuation w b' = maxCoordinateValuation w b := le_antisymm
    (w731610 w _ _ fun i => (w456398.w803338 w b i).1)
    (w731610 w _ _ fun i => by
      obtain ⟨j, hj⟩ := (w456398.w803338 w b i).2; exact ⟨j, hj.symm⟩)
  have hL36: w (b' 0) < w (b' 1) := by
    have hL78 := h1
    rw [map_div₀] at hL78
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hL37 1)))).1 hL78
  have hL52: w (b' 1) < maxCoordinateValuation w b' := by
    rw [← Valuation.map_add_eq_of_lt_right w hL36, hb', w334649, ← hb', hnA]
    exact hL53
  have h3: w (b' 3) = maxCoordinateValuation w b' := by
    by_contra hL0
    have hle: w (b' 3) ≤ maxCoordinateValuation w b' := Finset.le_sup (f := fun i => w (b' i)) (Finset.mem_univ 3)
    have hL66 := lt_of_le_of_ne hle hL0
    have: maxCoordinateValuation w b' < maxCoordinateValuation w b' := by
      refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hL52)).2 fun i _ => ?_
      fin_cases i
      · exact lt_trans hL36 hL52
      · exact hL52
      · exact lt_of_le_of_lt (w528016 w b) hL66
      · exact hL66
    exact lt_irrefl _ this
  obtain ⟨hc1, -, hc3, w148024, -⟩ := hH h3
  have hL69: S.finsuppStrictBound 2 ≠ 0 := (map_ne_zero _).2 (w619760 (K := K))
  have hL48: (2: F) ≠ 0 := fun h => hL69 (by rw [h, map_zero])
  have w503105: w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hL48
  have hL131: logLeNatAbs (w 2) < 0 := by
    rw [hw, S.size]
    have hL34 := S.small
    have ho := S.hPrimrecSuccEqZero 2
    simp only [Nat.cast_ofNat] at hL34
    rcases (w589295 hL69 one_ne_zero).1 hL34 with h | h
    · rwa [valueEqZero_15] at h
    · rw [normRightCongrRight, ho] at h; exact absurd h.2 (lt_irrefl 0)
  have hL136: logLeNatAbs Θ < 0 := by
    rcases (w589295 w423507 one_ne_zero).1 w650868 with h | h
    · rwa [valueEqZero_15] at h
    · rw [normRightCongrRight, w512097] at h; exact absurd h.2 (lt_irrefl 0)
  have hL6: w (b' 0 / b' 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (hL37 0) (hL37 1))
  have hL146: 0 < primrecSucc (w (b' 0 / b' 1)) := by
    rcases (w589295 hL6 one_ne_zero).1 h1 with h | h
    · rw [valueEqZero_15, h0] at h; exact absurd h (lt_irrefl 0)
    · exact h.2
  constructor
  · by_cases hX: w (b' 0 / b' 1*w563421 D b' ^ 8) = 0
    · rw [hX]; exact zero_lt_one
    have key: w (b' 0 / b' 1*w563421 D b' ^ 7)^8 =
        w (b' 0 / b' 1*w563421 D b' ^ 8)^7*w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have hT: w (b' 0 / b' 1*w563421 D b' ^ 7) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hX) hL6 k.symm
    have hl := congrArg logLeNatAbs key
    rw [w814998 hT, w309752 (pow_ne_zero _ hX) hL6, w814998 hX, h0] at hl
    have hL64: w (b' 1 / b' 3) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (div_ne_zero (hL37 1) (hL37 3))
    have hL142: logLeNatAbs Θ ≤ logLeNatAbs (w (b' 1 / b' 3)) := w751236 w423507 hc1
    have hM: logLeNatAbs (max (w 2^7*Θ^4 / w (b' 1 / b' 3)^3) (Θ^7)) < 0 := by
      rcases max_choice (w 2^7*Θ^4 / w (b' 1 / b' 3)^3) (Θ^7) with h | h <;> rw [h]
      · rw [w424411 (mul_ne_zero (pow_ne_zero _ w503105) (pow_ne_zero _ w423507))
          (pow_ne_zero _ hL64), w309752 (pow_ne_zero _ w503105) (pow_ne_zero _ w423507), w814998 w503105,
          w814998 w423507, w814998 hL64]
        push_cast; linarith
      · rw [w814998 w423507]; push_cast; linarith
    have hL40 := w751236 hT hc3
    push_cast at hl
    exact w456398.w947115 (by linarith)
  · by_cases hY: w (b' 0 / b' 1*w721339 D (S.δ d) b' ^ 8) = 0
    · rw [hY]; exact zero_lt_one
    have key: w ((b' 0 / b' 1)^2*w721339 D (S.δ d) b' ^ 14)^4 =
        w (b' 0 / b' 1*w721339 D (S.δ d) b' ^ 8)^7*w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have hL8: w ((b' 0 / b' 1)^2*w721339 D (S.δ d) b' ^ 14) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hY) hL6 k.symm
    have hl := congrArg logLeNatAbs key
    rw [w814998 hL8, w309752 (pow_ne_zero _ hY) hL6, w814998 hY, h0] at hl
    push_cast at hl
    rcases max_choice (w 2^7) (w (b' 0 / b' 1)^2) with h | h <;> rw [h] at w148024
    · have hL60 := w751236 hL8 w148024
      rw [w814998 w503105] at hL60
      push_cast at hL60
      exact w456398.w947115 (by linarith)
    · have w376869: w (b' 0 / b' 1*w721339 D (S.δ d) b' ^ 8)^7*w (b' 0 / b' 1) ≤
          w (b' 0 / b' 1)^8 := by
        rw [← key, show w (b' 0 / b' 1)^8 = (w (b' 0 / b' 1)^2)^4 by rw [← pow_mul]]
        exact pow_le_pow_left' w148024 4
      rcases (multiplicativeIff (mul_ne_zero (pow_ne_zero _ hY) hL6) (pow_ne_zero _ hL6)).1 w376869 with h | h
      · rw [w309752 (pow_ne_zero _ hY) hL6, w814998 hY, w814998 hL6, h0] at h
        push_cast at h
        exact w456398.w947115 (by linarith)
      · obtain ⟨hlg, hL20⟩ := h
        rw [w295601 (pow_ne_zero _ hY) hL6, w650837 hY, w650837 hL6] at hL20
        rw [w309752 (pow_ne_zero _ hY) hL6, w814998 hY, w814998 hL6, h0] at hlg
        push_cast at hL20 hlg
        refine (w589295 hY one_ne_zero).2 (.inr ⟨?_, ?_⟩)
        · rw [valueEqZero_15]; linarith
        · rw [normRightCongrRight]; linarith
theorem w168174 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ δ' : F → F) (ψ: F) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (h2: (2: F) ≠ 0)
    (hl: lam D u ≠ 0) :
    w721339 D δ u - w721339 D δ' u =
      (δ (u 0 / u 1) - δ' (u 0 / u 1) - ψ*D (u 0 / u 1)) / (2*(u 0 / u 1)) -
        (δ (u 1 / u 3) - δ' (u 1 / u 3) - ψ*D (u 1 / u 3)) / (2*(u 1 / u 3))*w563421 D u := by
  have hg: u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hh: u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  simp only [w721339, jjImpl, symbol, w563421, lam, subringIdentity] at hl ⊢
  generalize u 0 / u 1 = g at hg hl ⊢
  generalize u 1 / u 3 = h at hh hl ⊢
  have hL145: D h ≠ 0 := by
    intro e
    simp [e] at hl
  field_simp
  ring
theorem w724138 {F: Type} [Field F] (v: Valuation F Γ) (x g: F)
    (h: v x ≤ v 2*v g): v (x / (2*g)) ≤ 1 := by
  rw [map_div₀, map_mul]
  exact div_le_one_of_le₀ h zero_le
theorem w525491 {X T A J: Γ} (hX: X ≠ 0) (hL57: X ≤ max 1 T) (hL6: A ≠ 0)
    (hL113: primrecSucc A = 0) (hL39: primrecSucc (A*T^8) = 0) (hA: A < 1) (ht: A*T^8 < 1)
    (hj: 1 ≤ A*J^8): logLeNatAbs X < logLeNatAbs J := by
  have hL8: J ≠ 0 := by
    rintro rfl
    simp at hj
  have hL98: logLeNatAbs A < 0 := by
    rcases (w589295 hL6 one_ne_zero).1 hA with c | ⟨_, c⟩
    · simpa [valueEqZero_15] using c
    · rw [normRightCongrRight, hL113] at c
      exact absurd c (lt_irrefl 0)
  have hL109: A*J^8 ≠ 0 := mul_ne_zero hL6 (pow_ne_zero _ hL8)
  have hL45 := w814998 hL8 8
  push_cast at hL45
  have hL138: 0 ≤ logLeNatAbs A+8*logLeNatAbs J := by
    rcases (multiplicativeIff one_ne_zero hL109).1 hj with c | ⟨c, _⟩
    · rw [valueEqZero_15, w309752 hL6 (pow_ne_zero _ hL8), hL45] at c
      linarith
    · rw [valueEqZero_15, w309752 hL6 (pow_ne_zero _ hL8), hL45] at c
      linarith
  have hX1: X ≤ 1 → logLeNatAbs X ≤ 0 := by
    intro h
    rcases (multiplicativeIff hX one_ne_zero).1 h with c | ⟨c, _⟩
    · rw [valueEqZero_15] at c
      linarith
    · rw [valueEqZero_15] at c
      linarith
  by_cases hT: T = 0
  · subst hT
    rw [max_eq_left zero_le] at hL57
    have := hX1 hL57
    linarith
  · have hL118: A*T^8 ≠ 0 := mul_ne_zero hL6 (pow_ne_zero _ hT)
    have hL59 := w814998 hT 8
    push_cast at hL59
    have hL139: logLeNatAbs A+8*logLeNatAbs T < 0 := by
      rcases (w589295 hL118 one_ne_zero).1 ht with c | ⟨_, c⟩
      · rw [valueEqZero_15, w309752 hL6 (pow_ne_zero _ hT), hL59] at c
        exact c
      · rw [normRightCongrRight, hL39] at c
        exact absurd c (lt_irrefl 0)
    rcases le_max_iff.1 hL57 with h | h
    · have := hX1 h
      linarith
    · rcases (multiplicativeIff hX hT).1 h with c | ⟨c, _⟩
      · linarith
      · linarith
theorem w820001 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D :
    Derivation K F F}
    (S: DualNumberInProof 2 K F D) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (hA: S.finsuppStrictBound (u 0 / u 1) < 1)
    (ht: S.finsuppStrictBound (u 0 / u 1*w563421 D u^8) < 1) (d: S.Dir)
    (hj: 1 ≤ S.finsuppStrictBound (u 0 / u 1*w721339 D (S.δ d) u^8)) (d' : S.Dir) :
    S.w d' (u 0 / u 1*w721339 D (S.δ d') u^8) = S.w d' (u 0 / u 1*w721339 D (S.δ d) u^8) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨φ', hφ'⟩ := S.compat d'
  simp only [Nat.cast_ofNat] at hφ hφ'
  suffices key: S.w d' (w721339 D (S.δ d') u) = S.w d' (w721339 D (S.δ d) u) by
    rw [map_mul, map_mul, map_pow, map_pow, key]
  by_cases hab: w721339 D (S.δ d) u = w721339 D (S.δ d') u
  · rw [hab]
  have hL48: (2: F) ≠ 0 := by
    have e: (2: F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hl: lam D u ≠ 0 := by
    intro hl
    apply hab
    simp [w721339, hl]
  have hd := w168174 D (S.δ d) (S.δ d') (φ - φ') u hu hL48 hl
  have hL74: ∀ g, S.finsuppStrictBound (S.δ d g - S.δ d' g - (φ - φ')*D g) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound g := by
    intro g
    have e: S.δ d g - S.δ d' g - (φ - φ')*D g =
        (S.δ d g - S.δ0 g - φ*D g) - (S.δ d' g - S.δ0 g - φ' * D g) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (hφ g) (hφ' g))
  have hX: S.finsuppStrictBound (w721339 D (S.δ d) u - w721339 D (S.δ d') u) ≤ max 1 (S.finsuppStrictBound (w563421 D u)) := by
    rw [hd]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · exact w724138 _ _ _ (hL74 _)
    · rw [map_mul]
      exact mul_le_of_le_one_left'
        (w724138 _ _ _ (hL74 _))
  have hL0: w721339 D (S.δ d) u - w721339 D (S.δ d') u ≠ 0 := sub_ne_zero.2 hab
  have hL6: S.finsuppStrictBound (u 0 / u 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (hu 0) (hu 1))
  have hL39 := S.hPrimrecSuccEqZero (u 0 / u 1*w563421 D u^8)
  rw [map_mul, map_pow] at hL39 ht hj
  have hlt := w525491 ((Valuation.ne_zero_iff _).2 hL0) hX hL6 (S.hPrimrecSuccEqZero _) hL39 hA ht hj
  have ha0: w721339 D (S.δ d) u ≠ 0 := by
    intro e
    rw [e, map_zero] at hj
    simp at hj
  have hw: S.w d' (w721339 D (S.δ d) u - w721339 D (S.δ d') u) < S.w d' (w721339 D (S.δ d) u) := by
    refine (w589295 ((Valuation.ne_zero_iff _).2 hL0) ((Valuation.ne_zero_iff _).2 ha0)).2 (.inl ?_)
    rw [S.size, S.size]
    exact hlt
  have e: w721339 D (S.δ d') u = w721339 D (S.δ d) u - (w721339 D (S.δ d) u - w721339 D (S.δ d') u) := by ring
  rw [e]
  exact Valuation.map_sub_eq_of_lt_left _ hw
theorem w041613 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} {B :
    Set F}
    {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T) (P: Set C.V) (val: (Σ x, (C.S x).Dir) → Γ)
    (h1: ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ logLeNatAbs (val ⟨x, d⟩) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d'⟩) = logLeNatAbs (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ primrecSucc (val ⟨x, d'⟩)) → ∀ d', primrecSucc (val ⟨x, d'⟩) = 0))
    (h2: ∀ e e', C.Edge e e' → e.1 ∈ P → val e ≠ 0 → val e' ≠ 0 ∧ primrecSucc (val e') = -primrecSucc (val e) ∧
      ∃ l: ℝ, 0 < l ∧ logLeNatAbs (val e') = logLeNatAbs (val e) - l*primrecSucc (val e))
    (h3: ∀ x ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ primrecSucc (val ⟨x, d⟩))
    (h4: ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → val e' < 1)
    (hout: ∃ x, x ∉ P) (e: Σ x, (C.S x).Dir) (he: e.1 ∈ P) (hL0: val e ≠ 0): logLeNatAbs (val e) < 0 :=
        by
  by_contra hc
  rw [not_lt] at hc
  have := C.finite
  let A: Set C.V := {x | x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ 0 ≤ logLeNatAbs (val ⟨x, d⟩)}
  let m: C.V → ℝ := fun x => if h: x ∈ A then logLeNatAbs (val ⟨x, h.2.choose⟩) else 0
  have hm: ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ logLeNatAbs (val ⟨x, d⟩) → m x = logLeNatAbs (val ⟨x, d⟩) :=
    fun x hx d n c => by
      have h: x ∈ A := ⟨hx, d, n, c⟩
      simp only [m, dif_pos h]
      exact ((h1 x hx d n c).1 _).2
  obtain ⟨x0, ⟨hx0, d0, n1, w747348⟩, hx⟩ :=
    Set.exists_max_image A m (Set.toFinite _) ⟨e.1, he, e.2, hL0, hc⟩
  rw [hm x0 hx0 d0 n1 w747348] at hx
  set M := logLeNatAbs (val ⟨x0, d0⟩)
  have top: ∀ x ∈ P, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M ∧ primrecSucc (val ⟨x, d⟩) = 0 := by
    rintro x hxP ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x hxP d n (by rw [c]; exact w747348)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    by_cases hE: ∃ e', C.Edge ⟨x, d'⟩ e'
    · obtain ⟨e', w681963⟩ := hE
      obtain ⟨n', -, l, hl, el⟩ := h2 _ _ w681963 hxP (p d').1
      by_contra hn
      have: (primrecSucc (val ⟨x, d'⟩): ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt: M < logLeNatAbs (val e') := by rw [el, (p d').2, c]; nlinarith
      by_cases hP' : e'.1 ∈ P
      · have hL32: 0 ≤ logLeNatAbs (val ⟨e'.1, e'.2⟩) := w747348.trans lt.le
        exact absurd (hm e'.1 hP' e'.2 n' hL32 ▸ hx e'.1 ⟨hP', e'.2, n', hL32⟩) (not_le.2 lt)
      · have hL89: 1 < val e' := (w589295 one_ne_zero n').2 (.inl (by rw [valueEqZero_15]; linarith))
        exact absurd (h4 _ _ w681963 hxP hP') (not_lt.2 hL89.le)
    · exact h3 x hxP d' hE
  have all := w780093 C (fun x => x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M)
    (fun e e' w681963 h => by
      obtain ⟨n, c, o⟩ := top _ h.1 h.2 e.2
      obtain ⟨n', o', l, -, el⟩ := h2 _ _ w681963 h.1 n
      have hL65: logLeNatAbs (val e') = M := by
        rw [el, show primrecSucc (val e) = 0 from o, show logLeNatAbs (val e) = M from c]; simp
      have hP' : e'.1 ∈ P := by
        by_contra hP'
        have hL38: primrecSucc (val e') = 0 := by rw [o', show primrecSucc (val e) = 0 from o]; simp
        exact absurd (h4 _ _ w681963 h.1 hP')
          (not_lt.2 (w555395 n' (by rw [hL65]; exact w747348) hL38))
      exact ⟨hP', e'.2, n', hL65⟩) ⟨hx0, d0, n1, rfl⟩
  obtain ⟨y, hy⟩ := hout
  exact hy (all y).1
theorem w937285 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2: F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]
theorem w884286 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (g: F) (a: Fin 4 → F) :
    primrecSucc (S.finsuppStrictBound g / maxCoordinateValuation S.finsuppStrictBound a^2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4))
    Finset.univ_nonempty fun i => S.finsuppStrictBound (a i)
  unfold maxCoordinateValuation
  rw [hi, ← map_pow, ← map_div₀]
  exact S.hPrimrecSuccEqZero _
theorem w919036 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (u: Fin 4 → F): primrecSucc (w580876 D S.finsuppStrictBound S.δ0 u) = 0 := by
  unfold w580876
  rcases max_choice (w680947 D S.finsuppStrictBound S.δ0 u) (w680947 D S.finsuppStrictBound S.δ0 (existsFrameFlat u)) with h | h <;> rw [h] <;>
    · unfold w680947 w822701; exact w884286 S _ _
theorem w210381 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {B: Set F} (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u)
    (y z: C.V): (C.S y).finsuppStrictBound 2 = (C.S z).finsuppStrictBound 2 := by
  have h2 := w937285 (K := K) (F := F)
  have hc: ∀ x d, primrecSucc ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine w780093 C (fun x => (C.S x).finsuppStrictBound 2 = (C.S z).finsuppStrictBound 2) (fun e e' he h => ?_) rfl y
  have hm: (2: F) ∈ v013067 D ((C.S e.1).δ e.2) u := by
    unfold v013067
    exact w439672 (by norm_num) (List.mem_append_left _ (by unfold LevelSeven.rangeEqTop; simp))
  have n: (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := w620796 C he hm n
  rw [← h]
  refine w089301 (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).hPrimrecSuccEqZero, (C.S _).hPrimrecSuccEqZero])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp
theorem w488335 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (b: Fin 4 → F) :
    ∃ g, w680947 D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (w859662 w b i)
  unfold w680947 w822701
  refine ⟨w859662 w b 0*w859662 w b 1*w281531 D δ (w859662 w b)
    (if w (w859662 w b 0) < w (w859662 w b 1) then 1 / 7 else 0)^4 / w859662 w b j^2, ?_⟩
  rw [map_div₀, map_pow]
  unfold maxCoordinateValuation
  rw [hj]
theorem w163128 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w w' : Valuation F Γ} (δ: F → F) {b: Fin 4 → F}
    (hb: ∀ i, b i ≠ 0) (hc: ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j))
    (h: w680947 D w δ b ≠ 0): w680947 D w' δ b ≠ 0 := by
  have hs: w859662 w b = w859662 w' b := by unfold w859662; simp only [hc 1 0, hc 3 2]
  obtain ⟨hL35, e0⟩ : ∃ k, w859662 w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨w456038, e1⟩ : ∃ k, w859662 w' b 1 = b k := ⟨_, rfl⟩
  unfold w680947 w822701 at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc hL35 w456038] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold maxCoordinateValuation
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (w859662 w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb hL35
theorem w304863 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) {B: Set F}
    (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u) (e e' : Σ x, (C.S x).Dir) (he: C.Edge e e')
    (b: Fin 4 → F) (hL19: b ∈ [u, existsFrameFlat u]) {M: Γ} (hL7: M ≠ 0) (hMod: primrecSucc M = 0)
    (h: w680947 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b = M) :
    w680947 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b = M := by
  obtain ⟨len, -, hBe⟩ := w246540 hs C e e' he
  obtain ⟨hL18, hL16⟩ := hBe b hL19
  rw [h, hMod] at hL18 hL16
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at hL18 hL16
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge e e' he
  have hL50: (C.S e.1).δ e.2 = (C.S e'.1).δ e'.2 := hδ
  have hbu: ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL19
    rcases hL19 with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hL21: ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem: ∀ i j, b j / b i ∈ v013067 D ((C.S e.1).δ e.2) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact w467370 (by norm_num) (List.mem_append_left _ (w009693 D _ u k'))
      (List.mem_append_left _ (w009693 D _ u k)) (hs.ne k)
  have hcmp: ∀ i j, (C.S e.1).w e.2 (b i) < (C.S e.1).w e.2 (b j) ↔
      (C.S e'.1).w e'.2 (b i) < (C.S e'.1).w e'.2 (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hL21 i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using hL21 i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : w680947 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
    rw [← hL50]
    exact w163128 D _ hL21 hcmp (by rw [h]; exact hL7)
  exact w089301 hne' hL7 hL16 (hL18.trans hMod.symm)
theorem w329148 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u)
    (hu: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) {B: Set F} (hB: w257818 D u ⊆ B)
    (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u) {L Θ: Γ} (hN: ∀ x, w582286 u (C.S x) L Θ)
    (hL1: ∀ x, w526652 u (C.S x) Θ) (hL5: w731940) (hL13: w940889) (hL4: w938812) (x: C.V)
    (hx: ∀ y, w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u) (b: Fin 4 → F)
    (hb: b ∈ [u, existsFrameFlat u]) (z: C.V) (d0: (C.S z).Dir)
    (h0: w680947 D ((C.S z).w d0) ((C.S z).δ d0) b = w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u)
    (hQ: logLeNatAbs ((C.S z).finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S z).finsuppStrictBound (b 1))) :
    ∀ d, w680947 D ((C.S z).w d) ((C.S z).δ d) b = w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u := by
  set M := w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u with hM
  have hT := w700041 hs hu hB C hN hL1 hL5 hL4 x hx
  have h2 := w937285 (K := K) (F := F)
  have hΘ: Θ ≠ 0 := (hN x).2.2.1
  have hL27: (C.S x).finsuppStrictBound 2^4*Θ^2 ≤ M := hT.1
  have hL7: M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (by simpa using h2))
    (pow_ne_zero 2 hΘ) (le_antisymm (h0 ▸ hL27) zero_le')
  have hMod: primrecSucc M = 0 := w919036 _ u
  obtain ⟨-, Y, hL11, w691647, hL25, w427586⟩ := hL5 K F D u hs (C.S z) L Θ (hN z) (hL1 z)
  have hL24: Y < M := lt_of_lt_of_le hL25
    (max_le (hx z) (by rw [w210381 C z x]; exact hL27))
  have hL44: logLeNatAbs Y < logLeNatAbs M := by
    rcases (w589295 hL11 hL7).1 hL24 with h | ⟨-, h⟩
    · exact h
    · rw [hMod, w691647] at h
      exact absurd h (lt_irrefl _)
  have hy := w427586 d0 b hb
  rw [h0, max_eq_left hL24.le] at hy
  have hy0: Y < w680947 D (C.S z).finsuppStrictBound (C.S z).δ0 b := by
    rcases lt_or_ge Y (w680947 D (C.S z).finsuppStrictBound (C.S z).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have hL23: primrecSucc (w680947 D (C.S z).finsuppStrictBound (C.S z).δ0 b) = 0 := by
    obtain ⟨g, hg⟩ := w488335 D (C.S z).finsuppStrictBound (C.S z).δ0 b
    rw [hg]
    exact (C.S z).hPrimrecSuccEqZero g
  have heq: w680947 D (C.S z).finsuppStrictBound (C.S z).δ0 b = M :=
    w089301 (zero_le'.trans_lt hy0).ne' hL7 hy.symm (by rw [hL23, hMod])
  have hyz: w580876 D (C.S z).finsuppStrictBound (C.S z).δ0 u = M := by
    refine le_antisymm (hx z) ?_
    rw [← heq]
    have hb' := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with h | h <;> rw [h] <;> unfold w580876
    exacts [le_max_left _ _, le_max_right _ _]
  have hxz: ∀ y', w580876 D (C.S y').finsuppStrictBound (C.S y').δ0 u ≤ w580876 D (C.S z).finsuppStrictBound (C.S z).δ0 u :=
    fun y' => (hx y').trans hyz.ge
  have hL90 := w700041 hs hu hB C hN hL1 hL5 hL4 z hxz
  have hnm := (w922020 hs (C.S z) (hN z) b hb hQ).1
  intro d
  rw [← hyz]
  exact hL13 K F D u hs (C.S z) L Θ (hN z) (hL1 z) hL90 hnm b hb (heq.trans hyz.symm) d
theorem w076368 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (hu: w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B: Set F} (hB: w257818 D u ⊆ B) (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u) {L Θ: Γ}
    (hN: ∀ x, w582286 u (C.S x) L Θ) (hL1: ∀ x, w526652 u (C.S x) Θ) (hL5: w731940) (hL13: w940889) (hL4 :
        w938812)
    (x: C.V) (hx: ∀ y, w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u) (b: Fin 4 →
        F)
    (hb: b ∈ [u, existsFrameFlat u]) (y: C.V) (d' : (C.S y).Dir)
    (hya: w680947 D ((C.S y).w d') ((C.S y).δ d') b = w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u)
    (hQ: logLeNatAbs ((C.S y).finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S y).finsuppStrictBound (b 1))) :
    w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u ≠ 0 ∧ primrecSucc (w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u) = 0 ∧
    ∀ z, Relation.ReflTransGen (fun z z' : C.V => logLeNatAbs ((C.S z).finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S z).finsuppStrictBound (b 1)) ∧
      logLeNatAbs ((C.S z').finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S z').finsuppStrictBound (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩) y z →
    ∀ d, w680947 D ((C.S z).w d) ((C.S z).δ d) b = w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u := by
  have hT := w700041 hs hu hB C hN hL1 hL5 hL4 x hx
  have h2 := w937285 (K := K) (F := F)
  have hΘ: Θ ≠ 0 := (hN x).2.2.1
  have hL7: w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero 4 (by simpa using h2)) (pow_ne_zero 2 hΘ)
      (le_antisymm (h0 ▸ hT.1) zero_le')
  have hMod := w919036 (C.S x) u
  refine ⟨hL7, hMod, fun z hz => ?_⟩
  induction hz with
  | refl => exact w329148 hs hu hB C hN hL1 hL5 hL13 hL4 x hx b hb y d' hya hQ
  | tail _ hr ih =>
    obtain ⟨-, hQ', d, d'', he⟩ := hr
    exact w329148 hs hu hB C hN hL1 hL5 hL13 hL4 x hx b hb _ d''
      (w304863 hs C _ _ he b hb hL7 hMod (ih d)) hQ'
end w456398
theorem w591402 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (hu: w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B: Set F} (hB: w257818 D u ⊆ B) (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u) {L Θ: Γ}
    (hN: ∀ x, w582286 u (C.S x) L Θ) (hL1: ∀ x, w526652 u (C.S x) Θ) (hL5: w731940) (hL13: w940889) (hL4 :
        w938812) (x: C.V) (hM: MatrixAlgCondition u (C.S x))
    (hx: ∀ y, w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u) (b: Fin 4 → F) (hb: b
        ∈ [u, existsFrameFlat u]) (y: C.V) (d' : (C.S y).Dir)
    (hL17: ValuationPlaceCondition (C.S y) (C.q y d') (v013067 D ((C.S y).δ d') u) d')
    (hya: w680947 D ((C.S y).w d') ((C.S y).δ d') b = w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u)
    (hL20: primrecSucc ((C.S y).w d' (w859662 ((C.S y).w d') b 0 / w859662 ((C.S y).w d') b 1)) ≠ 0) :
    (C.S y).w d' (w859662 ((C.S y).w d') b 0 / w859662 ((C.S y).w d') b 1*w721339 D ((C.S y).δ d') (w859662 ((C.S
        y).w d') b)^8) < 1 := by
  have hL2: ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [existsFrameFlat, hs.ne]
  have hL53: ∀ (w: Valuation F Γ) i, w859662 w b i ≠ 0 := fun w i => by
    obtain ⟨j, hj⟩ := (w456398.w803338 w b i).1
    rw [hj]; exact hL2 j
  have hL49: ∀ z (d: (C.S z).Dir), logLeNatAbs ((C.S z).w d (w859662 ((C.S z).w d) b 0 / w859662 ((C.S z).w d) b 1))
      =
      -|logLeNatAbs ((C.S z).finsuppStrictBound (b 0)) - logLeNatAbs ((C.S z).finsuppStrictBound (b 1))| := fun z d => by
    rw [(w456398.w316291 _ b (hL2 0) (hL2 1)).2, (C.S z).size, (C.S z).size]
  have hL33: ∀ z (d: (C.S z).Dir), primrecSucc ((C.S z).w d (w859662 ((C.S z).w d) b 0 / w859662 ((C.S z).w d) b
      1)) ≠ 0 →
      (C.S z).w d (w859662 ((C.S z).w d) b 0 / w859662 ((C.S z).w d) b 1) < 1 := fun z d h =>
    lt_of_le_of_ne (w456398.w316291 _ b (hL2 0) (hL2 1)).1 fun e => h (by rw [e,
        normRightCongrRight])
  by_cases hL51: logLeNatAbs ((C.S y).finsuppStrictBound (b 0)) = logLeNatAbs ((C.S y).finsuppStrictBound (b 1))
  · refine (w456398.w898604 hs (C.S y) (hN y) d' b hb (hL33 y d' hL20) ?_).2
    rw [hL49, hL51, sub_self, abs_zero, neg_zero]
  obtain ⟨hL11, w691647, w660042⟩ := w456398.w076368 hs hu hB C hN hL1 hL5 hL13 hL4 x
      hx b hb y d' hya hL51
  set R: C.V → C.V → Prop := fun z z' => logLeNatAbs ((C.S z).finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S z).finsuppStrictBound (b 1)) ∧
    logLeNatAbs ((C.S z').finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S z').finsuppStrictBound (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩ with hR
  set P: Set C.V := {z | Relation.ReflTransGen R y z} with hP
  have hPQ: ∀ z ∈ P, logLeNatAbs ((C.S z).finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S z).finsuppStrictBound (b 1)) := fun z hz => by
    induction hz with
    | refl => exact hL51
    | tail _ h _ => exact h.2.1
  have hxP: x ∉ P := fun h => (w456398.w922020 hs (C.S x) (hN x) b hb (hPQ x
      h)).1 hM
  let hL10: (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (w859662 ((C.S e.1).w e.2) b 0 / w859662 ((C.S e.1).w e.2) b 1*w563421 D (w859662 ((C.S e.1).w e.2) b)^8)
  let hL12: (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (w859662 ((C.S e.1).w e.2) b 0 / w859662 ((C.S e.1).w e.2) b 1 *
      w721339 D ((C.S e.1).δ e.2) (w859662 ((C.S e.1).w e.2) b)^8)
  have hL117: ∀ e e', C.Edge e e' → e.1 ∈ P → hL10 e ≠ 0 → hL10 e' ≠ 0 ∧ primrecSucc (hL10 e') = -primrecSucc (hL10 e)
      ∧
      ∃ l: ℝ, 0 < l ∧ logLeNatAbs (hL10 e') = logLeNatAbs (hL10 e) - l*primrecSucc (hL10 e) := fun e e' he _ hL0 => by
    obtain ⟨hL9, -, l, hl, hg⟩ := w456398.w458216 hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [hL10] at hL0 ⊢
    rw [hL9]
    exact ⟨by simpa using hL0, this.1, l, hl, this.2⟩
  have hL108: ∀ e e', C.Edge e e' → e.1 ∈ P → hL12 e ≠ 0 → hL12 e' ≠ 0 ∧ primrecSucc (hL12 e') = -primrecSucc (hL12 e)
      ∧
      ∃ l: ℝ, 0 < l ∧ logLeNatAbs (hL12 e') = logLeNatAbs (hL12 e) - l*primrecSucc (hL12 e) := fun e e' he _ hL0 => by
    obtain ⟨hL9, hδ, l, hl, hg⟩ := w456398.w458216 hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [hL12] at hL0 ⊢
    rw [hL9, hδ]
    exact ⟨by simpa using hL0, this.1, l, hl, this.2⟩
  have h3: ∀ z ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨z, d⟩ e') → 0 ≤ primrecSucc (hL10 ⟨z, d⟩) ∧ 0 ≤ primrecSucc (hL12 ⟨z, d⟩)
      :=
      fun z hz d hno => by
    rcases C.kinds z d with h | h | h
    · exact absurd h hno
    · exact w456398.w908609 hs hB (C.S z) (C.q z d) d h b hb
    · exact w456398.w126825 hs hu (C.S z) (hN z) hL4 d (C.q z d) h b hb
        (by rw [w660042 z hz d]; exact hL11) (by rw [w660042 z hz d]; exact w691647)
  have h4: ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → hL10 e' < 1 ∧ hL12 e' < 1 := fun e e' he hP1
      hP2 => by
    have hQ' : logLeNatAbs ((C.S e'.1).finsuppStrictBound (b 0)) = logLeNatAbs ((C.S e'.1).finsuppStrictBound (b 1)) := by
      by_contra hL0
      exact hP2 (Relation.ReflTransGen.tail hP1 ⟨hPQ _ hP1, hL0, e.2, e'.2, he⟩)
    obtain ⟨hL9, -, l, hl, hg⟩ := w456398.w458216 hs C e e' he b hb
    obtain ⟨ho, hlg⟩ := hg _ (List.mem_cons_self ..)
    have h0: logLeNatAbs ((C.S e'.1).w e'.2 (w859662 ((C.S e'.1).w e'.2) b 0 / w859662 ((C.S e'.1).w e'.2) b 1)) = 0
        := by
      rw [hL49, hQ', sub_self, abs_zero, neg_zero]
    have hneg: logLeNatAbs ((C.S e.1).w e.2 (w859662 ((C.S e.1).w e.2) b 0 / w859662 ((C.S e.1).w e.2) b 1)) < 0 :=
        by
      rw [hL49]; exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hP1)))
    have hL18: primrecSucc ((C.S e'.1).w e'.2 (w859662 ((C.S e'.1).w e'.2) b 0 / w859662 ((C.S e'.1).w e'.2) b 1)) ≠
        0 := by
      rw [hL9, ho]
      intro h
      rw [neg_eq_zero] at h
      have hL31 := h0
      rw [hL9, hlg, h] at hL31
      simp only [Int.cast_zero, mul_zero, sub_zero] at hL31
      linarith
    exact w456398.w898604 hs (C.S e'.1) (hN e'.1) e'.2 b hb (hL33 _ _ hL18) h0
  have hT: ∀ e: Σ z, (C.S z).Dir, e.1 ∈ P → hL10 e ≠ 0 → logLeNatAbs (hL10 e) < 0 := by
    refine w456398.w041613 C P hL10 (fun z hz d hL0 _ => ?_) hL117 (fun z hz d hno
        => (h3 z hz d hno).1)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).1) ⟨x, hxP⟩
    have hc := (w456398.w922020 hs (C.S z) (hN z) b hb (hPQ z hz)).2
    have w573381: ∀ d', hL10 ⟨z, d'⟩ = (C.S z).w d' (w859662 (C.S z).finsuppStrictBound b 0 / w859662 (C.S z).finsuppStrictBound b 1 *
        w563421 D (w859662 (C.S z).finsuppStrictBound b)^8) := fun d' => by simp only [hL10]; rw [hc d']
    simp only [w573381] at hL0 ⊢
    exact ⟨fun d' => ⟨by simpa using hL0, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => w456398.w496374 (C.S z) _ h⟩
  have hL8: ∀ e: Σ z, (C.S z).Dir, e.1 ∈ P → hL12 e ≠ 0 → logLeNatAbs (hL12 e) < 0 := by
    refine w456398.w041613 C P hL12 (fun z hz d hL0 hlg => ?_) hL108 (fun z hz d
        hno => (h3 z hz d hno).2)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).2) ⟨x, hxP⟩
    have hc := (w456398.w922020 hs (C.S z) (hN z) b hb (hPQ z hz)).2
    set b' := w859662 (C.S z).finsuppStrictBound b with hb'
    have w573381: ∀ d', hL12 ⟨z, d'⟩ = (C.S z).w d' (b' 0 / b' 1*w721339 D ((C.S z).δ d') b' ^ 8) := fun d'
        => by
      simp only [hL12]; rw [hc d']
    have hA: (C.S z).finsuppStrictBound (b' 0 / b' 1) < 1 := by
      refine w456398.w947115 ?_
      rw [(w456398.w316291 _ b (hL2 0) (hL2 1)).2]
      exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hz)))
    have ht: (C.S z).finsuppStrictBound (b' 0 / b' 1*w563421 D b' ^ 8) < 1 := by
      by_cases h0: b' 0 / b' 1*w563421 D b' ^ 8 = 0
      · rw [h0, map_zero]; exact zero_lt_one
      have hL72: hL10 ⟨z, d⟩ = (C.S z).w d (b' 0 / b' 1*w563421 D b' ^ 8) := by simp only [hL10]; rw
          [hc d]
      have := hT ⟨z, d⟩ hz (by rw [hL72]; simpa using h0)
      rw [hL72, (C.S z).size] at this
      exact w456398.w947115 this
    rw [w573381] at hL0 hlg
    have hj: 1 ≤ (C.S z).finsuppStrictBound (b' 0 / b' 1*w721339 D ((C.S z).δ d) b' ^ 8) :=
      w456398.w555395 (by simpa using hL0) (by rw [← (C.S z).size d]; exact
          hlg) ((C.S z).hPrimrecSuccEqZero _)
    have hu' : ∀ i, b' i ≠ 0 := hL53 _
    have key := w456398.w820001 (C.S z) b' hu' hA ht d hj
    simp only [w573381, key]
    exact ⟨fun d' => ⟨by simpa using hL0, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => w456398.w496374 (C.S z) _ h⟩
  have hL123: y ∈ P := Relation.ReflTransGen.refl
  show hL12 ⟨y, d'⟩ < 1
  by_cases h0: hL12 ⟨y, d'⟩ = 0
  · rw [h0]; exact zero_lt_one
  · exact w456398.w947115 (hL8 ⟨y, d'⟩ hL123 h0)
theorem w428486 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  have := w309752 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  linarith
theorem w547587 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a / b) = primrecSucc a - primrecSucc b := by
  have := w295601 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  omega
theorem w780984 {a0 a1 a3 T J t Θ Y Z: Γ} (h0: a0 ≠ 0) (h1: a1 ≠ 0) (h3: a3 ≠ 0)
    (hT: T ≠ 0) (hL8: J ≠ 0) (ht: t ≠ 0) (hΘ: Θ ≠ 0) (hL143: primrecSucc t = 0) (hL141: primrecSucc Θ = 0)
    (hY: Y = a0*a1*(T*J / t^2)^4 / a3^2)
    (hL1: Z = a0*a1*(T^2 / t^3)^4 / a3^2)
    (hq: a1 / a3 = Θ) (hj: a0 / a1*J^8 < 1) (hL116: Z ≤ (t^3)^4*Θ^2)
    (hL29: t^4*Θ^2 ≤ Y) (hL133: primrecSucc Y = 0): False := by
  have nz: ∀ {x: Γ}, x ≠ 0 → ∀ n: ℕ, x^n ≠ 0 := fun h n => pow_ne_zero n h
  have hL132: logLeNatAbs Y = logLeNatAbs a0+logLeNatAbs a1+4*(logLeNatAbs T+logLeNatAbs J - 2*logLeNatAbs t) - 2*logLeNatAbs a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, hL8, ht]) only [w428486, w309752, w814998]
    push_cast; ring
  have hL148: primrecSucc Y = primrecSucc a0+primrecSucc a1+4*(primrecSucc T+primrecSucc J - 2*primrecSucc t) - 2*primrecSucc a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, hL8, ht]) only [w547587, w295601, w650837]
    push_cast; ring
  have hL144: logLeNatAbs Z = logLeNatAbs a0+logLeNatAbs a1+4*(2*logLeNatAbs T - 3*logLeNatAbs t) - 2*logLeNatAbs a3 := by
    rw [hL1]
    simp (disch := simp [h0, h1, h3, hT, hL8, ht]) only [w428486, w309752, w814998]
    push_cast; ring
  have hL140: primrecSucc Z = primrecSucc a0+primrecSucc a1+4*(2*primrecSucc T - 3*primrecSucc t) - 2*primrecSucc a3 := by
    rw [hL1]
    simp (disch := simp [h0, h1, h3, hT, hL8, ht]) only [w547587, w295601, w650837]
    push_cast; ring
  have hlq: logLeNatAbs Θ = logLeNatAbs a1 - logLeNatAbs a3 := by rw [← hq, w428486 h1 h3]
  have hL130: primrecSucc Θ = primrecSucc a1 - primrecSucc a3 := by rw [← hq, w547587 h1 h3]
  have hL6: a0 / a1*J^8 ≠ 0 := mul_ne_zero (div_ne_zero h0 h1) (nz hL8 _)
  have hL98: logLeNatAbs (a0 / a1*J^8) = logLeNatAbs a0 - logLeNatAbs a1+8*logLeNatAbs J := by
    simp (disch := simp [h0, h1, h3, hT, hL8, ht]) only [w428486, w309752, w814998]
    push_cast; ring
  have hL134: primrecSucc (a0 / a1*J^8) = primrecSucc a0 - primrecSucc a1+8*primrecSucc J := by
    simp (disch := simp [h0, h1, h3, hT, hL8, ht]) only [w547587, w295601, w650837]
    push_cast; ring
  have hL119: (t^3)^4*Θ^2 ≠ 0 := mul_ne_zero (nz (nz ht _) _) (nz hΘ _)
  have hB0: t^4*Θ^2 ≠ 0 := mul_ne_zero (nz ht _) (nz hΘ _)
  have hL11: Y ≠ 0 := by
    rw [hY]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (mul_ne_zero hT hL8) (nz ht _)) _)) (nz h3 _)
  have hL81: Z ≠ 0 := by
    rw [hL1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (nz hT _) (nz ht _)) _)) (nz h3 _)
  have hL137: logLeNatAbs ((t^3)^4*Θ^2) = 12*logLeNatAbs t+2*logLeNatAbs Θ := by
    simp (disch := simp [ht, hΘ]) only [w309752, w814998]
    push_cast; ring
  have hL135: primrecSucc ((t^3)^4*Θ^2) = 12*primrecSucc t+2*primrecSucc Θ := by
    simp (disch := simp [ht, hΘ]) only [w295601, w650837]
    push_cast; ring
  have hL147: logLeNatAbs (t^4*Θ^2) = 4*logLeNatAbs t+2*logLeNatAbs Θ := by
    simp (disch := simp [ht, hΘ]) only [w309752, w814998]
    push_cast; ring
  have e1 := (multiplicativeIff hL81 hL119).1 hL116
  have e2 := (multiplicativeIff hB0 hL11).1 hL29
  have w694113 := (w589295 hL6 one_ne_zero).1 hj
  rw [valueEqZero_15, normRightCongrRight] at w694113
  rcases e1 with e1 | ⟨e1, f1⟩ <;> rcases e2 with e2 | ⟨e2, -⟩ <;> rcases w694113 with w694113 | ⟨w694113, w207706⟩ <;>
    linarith
theorem w529519 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w (existsFrameFlat u) = existsFrameFlat (w859662 w u) := by
  funext i
  by_cases h1: w (u 1) < w (u 0) <;> by_cases h2: w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [w859662, existsFrameFlat, h1, h2, Equiv.swap_apply_def]
theorem w809465 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) (i: Fin 4) :
    (∃ j, w859662 w b i = b j) ∧ ∃ j, w859662 w b j = b i := by
  simp only [w859662, Function.comp_apply]
  set σ1: Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2: Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩
theorem w733170 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    w (w859662 w b 0) ≤ w (w859662 w b 1) ∧ w (w859662 w b 2) ≤ w (w859662 w b 3) ∧
      w859662 w b 0+w859662 w b 1 = b 0+b 1 := by
  simp only [w859662, Function.comp_apply]
  by_cases h1: w (b 1) < w (b 0) <;> by_cases h2: w (b 3) < w (b 2) <;>
    simp [h1, h2, Equiv.swap_apply_def, le_of_lt, not_lt.1, add_comm]
theorem w522572 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (hu: w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ: Γ} (S: DualNumberInProof 2 K F D) (hN: w582286 u S L Θ) (hL4: w938812)
    (b: Fin 4 → F) (hb: b ∈ [u, existsFrameFlat u]) (d: S.Dir) (q: F → F) (hL17: ValuationPlaceCondition S q (v013067 D (S.δ
        d) u) d)
    (hL101: w026054 u S Θ d)
    (hL29: S.w d 2^4*Θ^2 ≤ w680947 D (S.w d) (S.δ d) b) (hL23: primrecSucc (w680947 D (S.w d) (S.δ d) b) = 0)
    (hL20: primrecSucc (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1)) ≠ 0)
    (hj: S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1*w721339 D (S.δ d) (w859662 (S.w d) b)^8) < 1): False
        := by
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN' := hN
  obtain ⟨-, -, w423507, w512097, -, -, hL41⟩ := hN'
  obtain ⟨-, hL36, hH, w837062⟩ := hL41 d
  have hE := (hL4 K F D u hs S L Θ hN hu d q hL17)
  have hL120: S.finsuppStrictBound 8 = S.w d 8 := by
    have hL70: (8: F) ≠ 0 := by norm_num
    refine w089301 (by simp [hL70]) (by simp [hL70]) (S.size d 8).symm ?_
    have := S.const d 8
    rw [map_ofNat] at this
    rw [S.hPrimrecSuccEqZero, this]
  have hL114: primrecSucc (S.w d 2) = 0 := by
    have := S.const d 2
    rwa [map_ofNat] at this
  set w := S.w d with hw
  set δ := S.δ d with hδ
  set c := w859662 w b with hc
  have hmem: c ∈ [w859662 w u, existsFrameFlat (w859662 w u)] := by
    rcases List.mem_pair.1 hb with h | h
    · rw [hc, h]; exact List.mem_cons_self
    · rw [hc, h, w529519]; simp
  have hL85: SubDegLowFlagData D w δ c Θ := by
    rcases List.mem_pair.1 hmem with h | h <;> rw [h] <;> assumption
  have hL126: ∀ i, ∃ k, c i = u k := fun i => by
    obtain ⟨j, hj⟩ := (w809465 w b i).1
    rw [show c i = b j from hj]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · exact ⟨j, rfl⟩
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hL127: ∀ k, ∃ i, c i = u k := fun k => by
    rcases List.mem_pair.1 hb with h | h
    · obtain ⟨i, hi⟩ := (w809465 w b k).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h])⟩
    · obtain ⟨i, hi⟩ := (w809465 w b (![2, 3, 0, 1] k)).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h]; fin_cases k <;> rfl)⟩
  have hL0: ∀ i, w (c i) ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hL126 i
    rw [hk, Valuation.ne_zero_iff]
    exact hs.ne k
  obtain ⟨hL3, h23, hsum⟩ := w733170 w b
  have hlt: w (c 0) < w (c 1) := by
    refine lt_of_le_of_ne hL3 fun h => hL20 ?_
    rw [map_div₀, h, div_self (hL0 1), normRightCongrRight]
  have hL62: w (c 0+c 1) = w (c 1) := Valuation.map_add_eq_of_lt_right _ hlt
  have hsum' : w (c 0+c 1) = w (u 0+u 1) := by
    rw [hc, hsum]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · have e := hs.eq
      rw [Fin.sum_univ_four] at e
      have e' : existsFrameFlat u 0+existsFrameFlat u 1 = -(u 0+u 1) := by
        simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination e
      rw [e', Valuation.map_neg]
  have h13: w (c 1) ≤ w (c 3) := by
    by_contra h
    rw [not_le] at h
    have hmax: maxCoordinateValuation w u ≤ w (c 1) := Finset.sup_le fun k _ => by
      obtain ⟨i, hi⟩ := hL127 k
      rw [← hi]
      fin_cases i
      exacts [hL3, le_rfl, h23.trans h.le, h.le]
    rw [← hsum', hL62] at hL36
    exact absurd (hL36.trans_le hmax) (lt_irrefl _)
  have h3: w (c 3) = maxCoordinateValuation w c :=
    le_antisymm (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3))
      (Finset.sup_le fun i _ => by fin_cases i; exacts [hL3.trans h13, h13, h23, le_rfl])
  have hq: w (c 1 / c 3) = Θ := by
    have := (hL85 h3).2.2.2.2
    rwa [if_neg (by rw [hL62]; exact lt_irrefl _)] at this
  have h2: w 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have hL11: w822701 D w δ c ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ w423507))) hL29).ne'
  obtain ⟨-, -, -, w376869⟩ := hE c hmem
  obtain ⟨hL87, w107729⟩ := w376869 hL20 hL11 hL23
  have hL110 := hL101 c hmem hL87
  have h4: w 4 = w 2^2 := by rw [← map_pow]; norm_num
  have hL67: w 8 = w 2^3 := by rw [← map_pow]; norm_num
  have hT: w (w563421 D c) ≠ 0 := fun h => hL11 (by rw [w107729]; simp [h])
  have hL8: w (w721339 D δ c) ≠ 0 := fun h => hL11 (by rw [w107729]; simp [h])
  refine w780984 (Y := w822701 D w δ c) (Z := w (c 0*c 1*(w563421 D c^2 / 8)^4 / c 3^2))
      (hL0 0) (hL0 1) (hL0 3) hT hL8 h2 w423507
    hL114 w512097 ?_ ?_
    (by rw [← map_div₀]; exact hq) ?_ ?_ hL29 hL23
  · rw [w107729]; simp only [map_mul, map_div₀, map_pow, h4]
  · simp only [map_mul, map_div₀, map_pow, hL67]
  · simpa only [map_mul, map_div₀, map_pow] using hj
  · rwa [hL120, hL67] at hL110
end w880159
theorem w868370: w892027 := by
  intro hL5 hL13 w245214 hL4 K F _ _ _ _ _ D u hs hu B hB C L Θ hL26
  have hN: ∀ x, w582286 u (C.S x) L Θ := fun x => (hL26 x).1
  have hL1: ∀ x, w526652 u (C.S x) Θ := fun x => (hL26 x).2.1
  obtain ⟨x, hM, hx⟩ := w880159.w802862 hs hu hB C hN hL1 hL5 hL13 hL4
  have hT := w880159.w700041 hs hu hB C hN hL1 hL5 hL4 x hx
  obtain ⟨b, hb, d, hlt, hya⟩ := w245214 K F D u hs (C.S x) L Θ (hN x) (hL1 x) hT hM
  obtain ⟨y, d', hL17, w425667, hL47, hL29, hL23, hL20⟩ :=
    w880159.w449423 hs hu hB C hN hL1 hL5 hL13 hL4 x hM hx b hb d hlt hya
  exact w880159.w522572 hs hu (C.S y) (hN y) hL4 b hb d' (C.q y d') hL17
    (((hL26 y).2.2 d').resolve_left w425667) hL29 hL23 hL20
    (w880159.w591402 hs hu hB C hN hL1 hL5 hL13 hL4 x hM hx b hb y d' hL17 hL47 hL20)
end Arithmetic.FourTermFunctionFields
end
end

/- P.M75578 · FourTermFunctionFields.SwapApplyDefSwap -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w818691
def v115716 (γ: Γ): ℝ := if γ = 0 then 0 else Real.exp (logLeNatAbs γ)
def w392675 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (δ: F → F)
    (U g: F): F :=
  δ g - δ U / U*D g / subringIdentity D U
def w755224 {F: Type} [Field F] (N: F → ℝ) (δ: F → F): Prop :=
  (∀ g h, N (δ (g+h) - δ g - δ h) ≤ N 2*max (N g) (N h)) ∧
  (∀ g h, N (δ (g*h) - g*δ h - h*δ g) ≤ N 2*(N g*N h)) ∧ N (δ 2 - 2) ≤ N 2*N 2
def wt {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F): ℝ :=
  (v115716 (w (b 0))*v115716 (w (b 1)))^(1 / 4: ℝ) / v115716 (maxCoordinateValuation w b)^(1 / 2: ℝ)
def w927159 (t θ: ℝ): ℝ := max (max (t*θ^(1 / 7: ℝ)) θ) t
def w372297 {F: Type} [Field F] (N: F → ℝ) (b: Fin 4 → F): F :=
  if N (b 0) < N (b 1) then 1 / 7 else 0
def w737117 {K F: Type} [Field K] [Field F] [Algebra K F] (N: F → ℝ) (D: Derivation K F F)
    (δ: F → F) (b: Fin 4 → F) (ω ω' t θ: ℝ): ℝ :=
  max (t*θ) (max (ω*N (w281531 D δ b (w372297 N b))) (ω' * N (w281531 D δ (existsFrameFlat b) (w372297 N (existsFrameFlat b)))))
def w991617 {K F: Type} [Field K] [Field F] [Algebra K F] (N: F → ℝ) (D: Derivation K F F)
    (δ: F → F) (b: Fin 4 → F) (ω ω' t θ κ: ℝ): Prop :=
  lam D b ≠ 0 ∧ ω*N (w563421 D b) ≤ κ*θ ∧
  ω*N (v930430 D b (if N (b 0) < N (b 1) then 1 / 7 else 1)) ≤ κ*θ ∧
  (N (b 0) = N (b 1) → N (w563421 D b) < 1 ∧ N (2*w721339 D δ b) ≤ t) ∧
  (N (b 2) = N (b 3) → N (w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t ∧
    ω*N (w563421 D b) ≤ κ*ω')
theorem w059259 {γ: Γ} (h: γ ≠ 0) :
    ∃ r: ℝ, ∃ n: ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl
theorem w269270 (r: ℝ) (n: ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) = r := by
  simp [logLeNatAbs]
theorem w631425 (r: ℝ) (n: ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) = -n := by
  simp [primrecSucc]
theorem w535358 (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')): Multiplicative (ℝ ×ₗ ℤ)): Γ) =
      ((Multiplicative.ofAdd (toLex (r+r', n+n')): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl
theorem w787825 {γ η: Γ} (hγ: γ ≠ 0) (hη: η ≠ 0): logLeNatAbs (γ*η) = logLeNatAbs γ+logLeNatAbs η := by
  obtain ⟨r, n, rfl⟩ := w059259 hγ
  obtain ⟨r', n', rfl⟩ := w059259 hη
  rw [w535358, w269270, w269270, w269270]
theorem w868172 (a b: Γ): v115716 (a*b) = v115716 a*v115716 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [v115716]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [v115716]
  rw [v115716, v115716, v115716, if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, w787825 ha hb,
    Real.exp_add]
theorem w012925: v115716 (1: Γ) = 1 := by
  have h := w868172 1 1
  rw [one_mul] at h
  have hp: v115716 (1: Γ) ≠ 0 := by
    rw [v115716, if_neg one_ne_zero]
    exact Real.exp_ne_zero _
  exact mul_left_cancel₀ hp (h.symm.trans (mul_one _).symm)
theorem w750608 (a b: Γ): v115716 (a / b) = v115716 a / v115716 b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [v115716]
  have hi: v115716 b⁻¹*v115716 b = 1 := by
    rw [← w868172, inv_mul_cancel₀ hb, w012925]
  rw [div_eq_mul_inv, w868172, div_eq_mul_inv, eq_inv_of_mul_eq_one_left hi]
theorem w666158 (a: Γ) (n: ℕ): v115716 (a^n) = v115716 a^n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w012925]
  | succ n ih => rw [pow_succ, pow_succ, w868172, ih]
theorem w688421 (a: Γ): 0 ≤ v115716 a := by
  unfold v115716
  split_ifs
  · exact le_refl 0
  · exact (Real.exp_pos _).le
theorem w775428 (a: Γ): v115716 a = 0 ↔ a = 0 := by
  unfold v115716
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (Real.exp_ne_zero _), fun e => absurd e h⟩
theorem w082499 {γ η: Γ} (hγ: γ ≠ 0) (hη: η ≠ 0) (h: γ ≤ η): logLeNatAbs γ ≤ logLeNatAbs η := by
  obtain ⟨r, n, rfl⟩ := w059259 hγ
  obtain ⟨r', n', rfl⟩ := w059259 hη
  rw [w269270, w269270]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem w522399 {a b: Γ} (h: a ≤ b): v115716 a ≤ v115716 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [(w775428 0).2 rfl]
    exact w688421 b
  have hb: b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le)
  rw [v115716, v115716, if_neg ha, if_neg hb]
  exact Real.exp_le_exp.2 (w082499 ha hb h)
theorem w590286 {a b: Γ} (h: v115716 a < v115716 b): a < b :=
  not_le.1 fun h' => absurd h (not_lt.2 (w522399 h'))
theorem w058730 (a b: Γ): v115716 (max a b) = max (v115716 a) (v115716 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (w522399 h)]
  · rw [max_eq_left h, max_eq_left (w522399 h)]
theorem w925986 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs a = logLeNatAbs b ↔ v115716 a = v115716 b := by
  rw [v115716, v115716, if_neg ha, if_neg hb]
  exact Real.exp_eq_exp.symm
theorem w735151 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (ho: primrecSucc a = primrecSucc b)
    (hs: v115716 a ≤ v115716 b): a ≤ b := by
  rw [v115716, v115716, if_neg ha, if_neg hb, Real.exp_le_exp] at hs
  obtain ⟨r, n, rfl⟩ := w059259 ha
  obtain ⟨r', n', rfl⟩ := w059259 hb
  rw [w269270, w269270] at hs
  rw [w631425, w631425] at ho
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases hs.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩
theorem w247844 (r: ℝ) (hr: 0 < r): ∃ a: Γ, a ≠ 0 ∧ primrecSucc a = 0 ∧ v115716 a = r := by
  refine ⟨((Multiplicative.ofAdd (toLex (Real.log r, (0: ℤ))): Multiplicative (ℝ ×ₗ ℤ)): Γ),
    WithZero.coe_ne_zero, ?_, ?_⟩
  · rw [w631425, neg_zero]
  · rw [v115716, if_neg WithZero.coe_ne_zero, w269270, Real.exp_log hr]
theorem w028079 {F: Type} [Field F] (w: Valuation F Γ) (g h: F) :
    v115716 (w (g+h)) ≤ max (v115716 (w g)) (v115716 (w h)) := by
  rw [← w058730]
  exact w522399 (w.map_add g h)
theorem w438196 (F: Type) [Field F] (w: Valuation F Γ) :
    ∃ N: AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = v115716 (w g) := by
  refine ⟨{ toFun := fun g => v115716 (w g)
            map_mul' := fun g h => by
              show v115716 (w (g*h)) = v115716 (w g)*v115716 (w h)
              rw [w.map_mul, w868172]
            nonneg' := fun g => w688421 _
            eq_zero' := fun g => by
              show v115716 (w g) = 0 ↔ g = 0
              rw [w775428, Valuation.zero_iff]
          , add_le' := fun g h => by
              show v115716 (w (g+h)) ≤ v115716 (w g)+v115716 (w h)
              exact (w028079 w g h).trans
                (max_le_add_of_nonneg (w688421 _) (w688421 _)) },
    fun g h => w028079 w g h, fun g => rfl⟩
theorem w741066 (F: Type) [Field F] (w: Valuation F Γ) (δ: F → F)
    (hA: IsHomogeneousSubalgebraCondition 2 w δ): w755224 (fun g => v115716 (w g)) δ := by
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := w522399 (hA.add g h)
    simp only [Nat.cast_ofNat] at this
    rwa [w868172, w058730] at this
  · have := w522399 (hA.mul g h)
    simp only [Nat.cast_ofNat] at this
    rwa [w868172, w868172] at this
  · have := w522399 hA.prime
    simp only [Nat.cast_ofNat] at this
    rwa [w868172] at this
theorem w634197 (F: Type) [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    (∃ i, maxCoordinateValuation w b = w (b i)) ∧ ∀ j, w (b j) ≤ maxCoordinateValuation w b := by
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (b i))
    exact ⟨i, hi⟩
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)
theorem w022986 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (g: F): v115716 (S.w d g) = v115716 (S.finsuppStrictBound g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [v115716, v115716, if_neg ((Valuation.ne_zero_iff _).2 hg), if_neg ((Valuation.ne_zero_iff _).2 hg),
    S.size d g]
theorem w921634 :
    (∀ a b: Γ, v115716 (a*b) = v115716 a*v115716 b) ∧ (∀ a b: Γ, v115716 (a / b) = v115716 a / v115716 b) ∧
    (∀ (a: Γ) (n: ℕ), v115716 (a^n) = v115716 a^n) ∧ (∀ a: Γ, 0 ≤ v115716 a) ∧
    (∀ a: Γ, v115716 a = 0 ↔ a = 0) ∧ (∀ a b: Γ, a ≤ b → v115716 a ≤ v115716 b) ∧
    (∀ a b: Γ, v115716 a < v115716 b → a < b) ∧ (∀ a b: Γ, v115716 (max a b) = max (v115716 a) (v115716 b)) ∧
    (∀ a b: Γ, a ≠ 0 → b ≠ 0 → (logLeNatAbs a = logLeNatAbs b ↔ v115716 a = v115716 b)) ∧
    (∀ a b: Γ, a ≠ 0 → b ≠ 0 → primrecSucc a = primrecSucc b → v115716 a ≤ v115716 b → a ≤ b) ∧
    (∀ r: ℝ, 0 < r → ∃ a: Γ, a ≠ 0 ∧ primrecSucc a = 0 ∧ v115716 a = r) ∧
    (∀ (F: Type) [Field F] (w: Valuation F Γ),
      ∃ N: AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = v115716 (w g)) ∧
    (∀ (F: Type) [Field F] (w: Valuation F Γ) (δ: F → F),
      IsHomogeneousSubalgebraCondition 2 w δ → w755224 (fun g => v115716 (w g)) δ) ∧
    (∀ (F: Type) [Field F] (w: Valuation F Γ) (b: Fin 4 → F),
      (∃ i, maxCoordinateValuation w b = w (b i)) ∧ ∀ j, w (b j) ≤ maxCoordinateValuation w b) ∧
    (∀ (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
      (S: DualNumberInProof 2 K F D) d g, v115716 (S.w d g) = v115716 (S.finsuppStrictBound g)) := by
  exact ⟨w868172, w750608, w666158, w688421,
    w775428, fun _ _ h => w522399 h, fun _ _ h => w590286 h,
    w058730, fun _ _ ha hb => w925986 ha hb,
    fun _ _ ha hb ho hs => w735151 ha hb ho hs, w247844,
    fun F _ w => w438196 F w, fun F _ w δ hA => w741066 F w δ hA,
    fun F _ w b => w634197 F w b, fun K F _ _ _ D S d g => w022986 K F D S d g⟩
theorem w239565 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (a b: F): N (a - b) ≤ max (N a) (N b) := by
  rw [sub_eq_add_neg, ← AbsoluteValue.map_neg N b]
  exact hN a (-b)
theorem w053398 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (δ: F → F)
    (hδ: w755224 N δ): δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g)+δ g) ≤ N 2*N g := by
  have h0: δ 0 = 0 := by
    have h := hδ.2.1 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact N.eq_zero.1 (le_antisymm h (N.nonneg _))
  refine ⟨h0, ?_, ?_⟩
  · have h := hδ.2.1 1 1
    have e: δ (1*1) - 1*δ 1 - 1*δ 1 = -δ 1 := by rw [mul_one]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_one, mul_one, mul_one] at h
    exact h
  · intro g
    have h := hδ.1 g (-g)
    have e: δ (g + -g) - δ g - δ (-g) = -(δ (-g)+δ g) := by rw [add_neg_cancel, h0]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_neg, max_self] at h
    exact h
theorem w552666 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (δ: F → F) (hδ: w755224 N δ) (U: F) (hU: U ≠ 0): N (U*δ U⁻¹+δ U / U) ≤ N 2 := by
  have h := hδ.2.1 U U⁻¹
  rw [mul_inv_cancel₀ hU, ← map_mul N, mul_inv_cancel₀ hU, AbsoluteValue.map_one,
    mul_one] at h
  have e: U*δ U⁻¹+δ U / U = δ 1 - (δ 1 - U*δ U⁻¹ - U⁻¹*δ U) := by
    rw [div_eq_inv_mul]; ring
  rw [e]
  exact (w239565 N hN _ _).trans (max_le (w053398 N δ hδ).2.1 h)
theorem w090861 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (U: F) (hU: U ≠ 0): subringIdentity D U⁻¹ = -subringIdentity D U := by
  unfold subringIdentity
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp
theorem w968394 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (b: Fin 4 → F) (c: F) (h2: (2: F) ≠ 0) (hb: ∀ i, b i ≠ 0)
    (hl: lam D b ≠ 0) :
    w281531 D δ b c = δ (w563421 D b) - δ (b 1 / b 3) / (b 1 / b 3)*D (w563421 D b) / lam D b +
      c*w563421 D b*(δ (b 0 / b 1) / (b 0 / b 1) - w563421 D b*(δ (b 1 / b 3) / (b 1 / b 3))) := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hL55: D (b 1 / b 3) = lam D b*(b 1 / b 3) := by
    unfold lam subringIdentity; field_simp
  have hL69: D (b 0 / b 1) = w563421 D b*lam D b*(b 0 / b 1) := by
    unfold w563421 subringIdentity; field_simp
  unfold w281531 w721339 jjImpl symbol
  rw [hL55, hL69]
  field_simp
theorem w398865 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ δ' : F → F) (φ: F) (b: Fin 4 → F) (c: F) (h2: (2: F) ≠ 0) (hb: ∀ i, b i ≠ 0)
    (hl: lam D b ≠ 0) :
    w281531 D δ' b c - w281531 D δ b c =
      (δ' (w563421 D b) - δ (w563421 D b) - φ*D (w563421 D b)) +
      c*w563421 D b*((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ*D (b 0 / b 1)) / (b 0 / b 1)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ*D (b 1 / b 3)) / (b 1 / b 3) *
        (v930430 D b c - w563421 D b) := by
  rw [w968394 D δ' b c h2 hb hl, w968394 D δ b c h2 hb hl]
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hL55: D (b 1 / b 3) = lam D b*(b 1 / b 3) := by
    unfold lam subringIdentity; field_simp
  have hL69: D (b 0 / b 1) = w563421 D b*lam D b*(b 0 / b 1) := by
    unfold w563421 subringIdentity; field_simp
  unfold v930430
  rw [hL55, hL69]
  field_simp
  ring
theorem w641377 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N) (δ: F → F) (hδ: w755224 N δ) :
    (δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g)+δ g) ≤ N 2*N g) ∧
    (∀ U g h, N (w392675 D δ U (g*h) - g*w392675 D δ U h - h*w392675 D δ U g) ≤ N 2*(N g*N h)) ∧
    (∀ U g h, N (w392675 D δ U (g+h) - w392675 D δ U g - w392675 D δ U h) ≤ N 2*max (N g) (N h)) ∧
    (∀ U, U ≠ 0 → subringIdentity D U ≠ 0 → w392675 D δ U U = 0) ∧
    (∀ U g, U ≠ 0 → subringIdentity D U ≠ 0 → N (w392675 D δ U⁻¹ g - w392675 D δ U g) ≤ N 2*N (D g / subringIdentity D U)) ∧
    (∀ (δ' : F → F) (φ: F) (b: Fin 4 → F) (c: F), (∀ g, N (δ' g - δ g - φ*D g) ≤ N 2*N g) →
      (∀ i, b i ≠ 0) → lam D b ≠ 0 → N c ≤ 1 →
      N (w281531 D δ' b c - w281531 D δ b c) ≤ N 2*max (N (w563421 D b)) (N (v930430 D b c))) ∧
    (∀ b: Fin 4 → F, (∀ i, b i ≠ 0) → lam D b ≠ 0 →
      N (w392675 D δ (b 1 / b 3) (subringIdentity D (b 2 / b 3) / lam D b)+w281531 D δ (existsFrameFlat b) 0) ≤
        N 2*max (N (subringIdentity D (b 2 / b 3) / lam D b))
          (N (D (subringIdentity D (b 2 / b 3) / lam D b) / lam D b))) := by
  obtain ⟨h0, h1, hneg⟩ := w053398 N δ hδ
  refine ⟨⟨h0, h1, hneg⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U g h
    have e: w392675 D δ U (g*h) - g*w392675 D δ U h - h*w392675 D δ U g =
        δ (g*h) - g*δ h - h*δ g := by
      unfold w392675; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact hδ.2.1 g h
  · intro U g h
    have e: w392675 D δ U (g+h) - w392675 D δ U g - w392675 D δ U h = δ (g+h) - δ g - δ h := by
      unfold w392675; rw [map_add]; ring
    rw [e]; exact hδ.1 g h
  · intro U hU hom
    have hD: D U ≠ 0 := by intro h; apply hom; unfold subringIdentity; rw [h, zero_div]
    unfold w392675 subringIdentity
    field_simp
    ring
  · intro U g hU hom
    have e: w392675 D δ U⁻¹ g - w392675 D δ U g = (U*δ U⁻¹+δ U / U)*(D g / subringIdentity D U) := by
      unfold w392675; rw [w090861 D U hU, div_inv_eq_mul]; ring
    rw [e, map_mul]
    exact mul_le_mul_of_nonneg_right (w552666 N hN δ hδ U hU) (N.nonneg _)
  · intro δ' φ b c hφ hb hl hc
    have hr: ∀ g, g ≠ 0 → N ((δ' g - δ g - φ*D g) / g) ≤ N 2 := by
      intro g hg
      rw [map_div₀, div_le_iff₀ (N.pos hg)]
      exact hφ g
    have hL94: 0 ≤ N 2 := N.nonneg 2
    by_cases h2: (2: F) = 0
    · have hN2: N 2 = 0 := by rw [h2, map_zero]
      have hL102: ∀ g, δ' g = δ g+φ*D g := by
        intro g
        have h := hφ g
        rw [hN2, zero_mul] at h
        have h' := N.eq_zero.1 (le_antisymm h (N.nonneg _))
        linear_combination h'
      have hx: b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have hb1 := hb 1
      have hL83 := hb 3
      have hL55: D (b 1 / b 3) = lam D b*(b 1 / b 3) := by
        unfold lam subringIdentity; field_simp
      have e: w281531 D δ' b c - w281531 D δ b c = 0 := by
        unfold w281531
        simp only [hL102, h2, mul_zero, zero_mul, add_zero]
        rw [hL55]
        field_simp
        ring
      rw [e, map_zero, hN2, zero_mul]
    · rw [w398865 D δ δ' φ b c h2 hb hl]
      have hx: b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have ha: b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
      have hA := hφ (w563421 D b)
      have hB := hr _ ha
      have hC := hr _ hx
      have hL19 := w239565 N hN (v930430 D b c) (w563421 D b)
      refine (w239565 N hN _ _).trans (max_le ((hN _ _).trans (max_le ?_ ?_)) ?_)
      · exact hA.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hL94)
      · rw [map_mul, map_mul]
        calc N c*N (w563421 D b)*N ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ*D (b 0 / b 1)) /
              (b 0 / b 1)) ≤ 1*N (w563421 D b)*N 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc (N.nonneg _)) hB (N.nonneg _)
                (mul_nonneg zero_le_one (N.nonneg _))
          _ = N 2*N (w563421 D b) := by ring
          _ ≤ N 2*max (N (w563421 D b)) (N (v930430 D b c)) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) hL94
      · rw [map_mul]
        calc _ ≤ N 2*max (N (v930430 D b c)) (N (w563421 D b)) := mul_le_mul hC hL19 (N.nonneg _) hL94
          _ = _ := by rw [max_comm]
  · intro b hb hl
    have hx: b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
    have hx' : existsFrameFlat b 1 / existsFrameFlat b 3 = (b 1 / b 3)⁻¹ := by simp [existsFrameFlat]
    have ha' : existsFrameFlat b 0 / existsFrameFlat b 1 = b 2 / b 3 := by simp [existsFrameFlat]
    have hL125: lam D (existsFrameFlat b) = -lam D b := by
      unfold lam; rw [hx', w090861 D _ hx]
    have hL11: w563421 D (existsFrameFlat b) = -(subringIdentity D (b 2 / b 3) / lam D b) := by
      unfold w563421; rw [ha', hL125, div_neg]
    have e: w392675 D δ (b 1 / b 3) (subringIdentity D (b 2 / b 3) / lam D b)+w281531 D δ (existsFrameFlat b) 0 =
        (δ (-(subringIdentity D (b 2 / b 3) / lam D b))+δ (subringIdentity D (b 2 / b 3) / lam D b)) -
        ((b 1 / b 3)*δ (b 1 / b 3)⁻¹+δ (b 1 / b 3) / (b 1 / b 3)) *
          (D (subringIdentity D (b 2 / b 3) / lam D b) / lam D b) := by
      unfold w392675 w281531
      rw [hL11, hx', hL125, map_neg, div_inv_eq_mul, show subringIdentity D (b 1 / b 3) = lam D b from rfl]
      ring
    rw [e]
    refine (w239565 N hN _ _).trans (max_le ?_ ?_)
    · exact (hneg _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
    · rw [map_mul]
      exact mul_le_mul (w552666 N hN δ hδ _ hx) (le_max_right _ _) (N.nonneg _)
        (N.nonneg _)
theorem w585055 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g h: F) (hh: h ≠ 0): D (g / h) = (D g*h - g*D h) / h^2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w198157 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (b: Fin 4 → F) (hb: ∀ i, b i ≠ 0) :
    lam D b = (D (b 1)*b 3 - b 1*D (b 3)) / (b 1*b 3) ∧
    w563421 D b = (D (b 0)*b 1 - b 0*D (b 1))*b 3 / (b 0*(D (b 1)*b 3 - b 1*D (b 3))) ∧
    D (w563421 D b) = (((D (D (b 0))*b 1 - b 0*D (D (b 1)))*b 3 +
        (D (b 0)*b 1 - b 0*D (b 1))*D (b 3))*(b 0*(D (b 1)*b 3 - b 1*D (b 3))) -
      (D (b 0)*b 1 - b 0*D (b 1))*b 3*(D (b 0)*(D (b 1)*b 3 - b 1*D (b 3)) +
        b 0*(D (D (b 1))*b 3 - b 1*D (D (b 3))))) /
      (b 0*(D (b 1)*b 3 - b 1*D (b 3)))^2 := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hl: lam D b = (D (b 1)*b 3 - b 1*D (b 3)) / (b 1*b 3) := by
    unfold lam subringIdentity
    rw [w585055 D _ _ h3]
    field_simp
  have ht: w563421 D b =
      (D (b 0)*b 1 - b 0*D (b 1))*b 3 / (b 0*(D (b 1)*b 3 - b 1*D (b 3))) := by
    unfold w563421
    rw [hl]
    unfold subringIdentity
    rw [w585055 D _ _ h1]
    by_cases hQ: D (b 1)*b 3 - b 1*D (b 3) = 0
    · rw [hQ]; simp
    · field_simp
  refine ⟨hl, ht, ?_⟩
  rw [ht]
  by_cases hQ: D (b 1)*b 3 - b 1*D (b 3) = 0
  · rw [hQ]; simp
  · have hM: b 0*(D (b 1)*b 3 - b 1*D (b 3)) ≠ 0 := mul_ne_zero h0 hQ
    rw [w585055 D _ _ hM]
    simp only [Derivation.leibniz, map_sub, smul_eq_mul]
    ring
theorem w840019 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (b: Fin 4 → F) (c: F) (hb: ∀ i, b i ≠ 0) (hl: lam D b ≠ 0) :
    (∑ i, b i = 0 → w563421 D (existsFrameFlat b) = (b 0*w563421 D b+(b 0+b 1)) / b 2 ∧
      v930430 D (existsFrameFlat b) 1 = -(b 0 / b 2)*v930430 D b 1) ∧
    (1+w563421 D b ≠ 0 → w563421 D (b ∘ Equiv.swap (0: Fin 4) 1) = -(w563421 D b / (1+w563421 D b)) ∧
      v930430 D (b ∘ Equiv.swap (0: Fin 4) 1) c =
        -(v930430 D b 1 / (1+w563421 D b)^3)+(c - 1)*(w563421 D b / (1+w563421 D b))^2) ∧
    (1 - subringIdentity D (b 2 / b 3) / lam D b ≠ 0 →
      w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) = w563421 D b / (1 - subringIdentity D (b 2 / b 3) / lam D b) ∧
      v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c =
        (v930430 D b c - w563421 D b*(subringIdentity D (b 2 / b 3) / lam D b) +
          w563421 D b*(D (subringIdentity D (b 2 / b 3) / lam D b) / lam D b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) /
          (1 - subringIdentity D (b 2 / b 3) / lam D b)^2) ∧
    (b 0+b 1 ≠ 0 →
      b 1*nonnegativeMaxNonnegative D δ b / lam D b = -(w392675 D δ (b 1 / b 3) ((b 0+b 1) / b 3)) / 2) := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  obtain ⟨hL49, t0, d0⟩ := w198157 D b hb
  have ha: ∀ i, existsFrameFlat b i ≠ 0 := by
    intro i; fin_cases i <;> simp [existsFrameFlat, hb]
  obtain ⟨l1, t1, d1⟩ := w198157 D (existsFrameFlat b) ha
  have hL218: existsFrameFlat b 0 = b 2 := rfl
  have hL172: existsFrameFlat b 1 = b 3 := rfl
  have hL179: existsFrameFlat b 3 = b 1 := rfl
  rw [hL218, hL172, hL179] at t1 d1
  rw [hL172, hL179] at l1
  obtain ⟨q, w146431⟩ : ∃ q, q = D (b 1)*b 3 - b 1*D (b 3) := ⟨_, rfl⟩
  have hqa: D (b 3)*b 1 - b 3*D (b 1) = -q := by rw [w146431]; ring
  rw [← w146431] at hL49 t0 d0
  rw [hqa] at l1 t1 d1
  have hq: q ≠ 0 := by
    intro h; apply hl; rw [hL49, h, zero_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    rw [Fin.sum_univ_four] at hs
    have hd: D (b 0)+D (b 1)+D (b 2)+D (b 3) = 0 := by
      have := congrArg D hs
      simpa [map_add] using this
    have he: D (D (b 0))+D (D (b 1))+D (D (b 2))+D (D (b 3)) = 0 := by
      have := congrArg D hd
      simpa [map_add] using this
    have hx2: b 2 = -(b 0+b 1+b 3) := by linear_combination hs
    have hL156: D (b 2) = -(D (b 0)+D (b 1)+D (b 3)) := by linear_combination hd
    have hL221: D (D (b 2)) = -(D (D (b 0))+D (D (b 1))+D (D (b 3))) := by
      linear_combination he
    unfold v930430
    rw [d1, d0, t1, t0, l1, hL49]
    constructor
    · field_simp
      rw [w146431, hL156, hx2]
      ring
    · field_simp
      rw [w146431, hL221, hL156, hx2]
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (0: Fin 4) 1) i ≠ 0 := fun i => hb _
    obtain ⟨l2Impl, t2, d2⟩ := w198157 D (b ∘ Equiv.swap (0: Fin 4) 1) hs'
    have hL98: (b ∘ Equiv.swap (0: Fin 4) 1) 0 = b 1 := by simp
    have hL66: (b ∘ Equiv.swap (0: Fin 4) 1) 1 = b 0 := by simp
    have hL70: (b ∘ Equiv.swap (0: Fin 4) 1) 3 = b 3 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    rw [hL98, hL66, hL70] at t2 d2
    rw [hL66, hL70] at l2Impl
    obtain ⟨r, hrd⟩ : ∃ r, r = D (b 0)*b 3 - b 0*D (b 3) := ⟨_, rfl⟩
    rw [← hrd] at t2 d2 l2Impl
    have hL139: 1+w563421 D b = b 1*r / (b 0*q) := by
      rw [t0]
      field_simp
      rw [hrd, w146431]
      ring
    have hr: r ≠ 0 := by
      intro h; apply h1t; rw [hL139, h, mul_zero, zero_div]
    unfold v930430
    rw [hL139, d2, d0, t2, t0, l2Impl, hL49]
    constructor
    · field_simp
      subst w146431 hrd
      ring
    · field_simp
      subst w146431 hrd
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (2: Fin 4) 3) i ≠ 0 := fun i => hb _
    obtain ⟨expLeNorm, w823203, d3⟩ := w198157 D (b ∘ Equiv.swap (2: Fin 4) 3) hs'
    have hL98: (b ∘ Equiv.swap (2: Fin 4) 3) 0 = b 0 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have hL66: (b ∘ Equiv.swap (2: Fin 4) 3) 1 = b 1 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have hL70: (b ∘ Equiv.swap (2: Fin 4) 3) 3 = b 2 := by simp
    rw [hL98, hL66, hL70] at w823203 d3
    rw [hL66, hL70] at expLeNorm
    obtain ⟨s, w361782⟩ : ∃ s, s = D (b 1)*b 2 - b 1*D (b 2) := ⟨_, rfl⟩
    rw [← w361782] at w823203 d3 expLeNorm
    have hL36: subringIdentity D (b 2 / b 3) / lam D b = -w563421 D (existsFrameFlat b) := by
      rw [t1, hL49]
      unfold subringIdentity
      rw [w585055 D _ _ h3]
      field_simp
    have h1B: 1 - subringIdentity D (b 2 / b 3) / lam D b = b 3*s / (b 2*q) := by
      rw [hL36, t1]
      field_simp
      rw [w361782, w146431]
      ring
    have hs0: s ≠ 0 := by
      intro h; apply h1t; rw [h1B, h, mul_zero, zero_div]
    unfold v930430
    rw [h1B, hL36, map_neg, d3, d1, d0, w823203, t1, t0, expLeNorm, hL49]
    constructor
    · field_simp
    · field_simp
      subst w146431 w361782
      ring
  · intro hL4
    have hU: D (b 1 / b 3) ≠ 0 := by
      intro h; apply hl; unfold lam subringIdentity; rw [h, zero_div]
    unfold nonnegativeMaxNonnegative jjImpl symbol w392675 lam subringIdentity
    field_simp
    ring
theorem w189908 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    {x y: F} {B: ℝ} (hx: N x ≤ B) (hy: N y ≤ B): N (x+y) ≤ B ∧ N (x - y) ≤ B :=
  ⟨(hN x y).trans (max_le hx hy), by
    rw [sub_eq_add_neg]; exact (hN x (-y)).trans (max_le hx (by rwa [AbsoluteValue.map_neg]))⟩
theorem w841432 {F: Type} [Field F] (m: F → F) (U s v0 v2 w563421 w420775 Y Y' : F)
    (hL181: v0 = s - U) (hL47: v2 = -(1+s)) (hU: m U = 0) (hY: Y = m w563421) (h0: m 0 = 0)
    (hG: v2*w420775 = v0*w563421+s) :
    U*Y - Y' - (1+w563421+w420775)*m s - s*(Y+Y') =
      (1+s)*(m w420775 - Y') +
        w420775*(m 1+(m (v2+(1+s)) - m v2 - m (1+s))+(m (1+s) - m 1 - m s)) -
        (m (v2*w420775) - v2*m w420775 - w420775*m v2) - w563421*(m (v0+U) - m v0 - m U) +
        (m (v0*w563421) - v0*m w563421 - w563421*m v0)+(m (v0*w563421+s) - m (v0*w563421) - m s) := by
  have e1: m (v2*w420775) = m (v0*w563421+s) := by rw [hG]
  have e2: m (v0+U) = m s := by rw [hL181, sub_add_cancel]
  have w694113: m (v2+(1+s)) = 0 := by rw [hL47, neg_add_cancel, h0]
  rw [e1, e2, w694113, hU, hY]
  subst hL181 hL47
  ring
theorem w936757 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N) (δ: F → F) (hδ: w755224 N δ)
    (u: Fin 4 → F) (hs: ∑ i, u i = 0) (hu: ∀ i, u i ≠ 0) (hn: ∀ i, N (u i) = N (u 3))
    (hl: lam D u ≠ 0) :
    N (u 1 / u 3*w281531 D δ u 0 - w281531 D δ (existsFrameFlat u) 0 -
        (1+w563421 D u+w563421 D (existsFrameFlat u))*w392675 D δ (u 1 / u 3) ((u 0+u 1) / u 3) -
        (u 0+u 1) / u 3*(w281531 D δ u 0+w281531 D δ (existsFrameFlat u) 0)) ≤
      N 2*max (max (N (w563421 D u)) (N (w563421 D (existsFrameFlat u))))
        (max (N ((u 0+u 1) / u 3)) (N (D (w563421 D (existsFrameFlat u)) / lam D u))) := by
  obtain ⟨⟨hL61, hδ1, -⟩, hmul, hL14, hL104, hinv, -, -⟩ := w641377 D N hN δ hδ
  obtain ⟨hC, -, -, -⟩ := w840019 D δ u 0 hu hl
  have hL145: 0 < N (u 3) := N.pos (hu 3)
  have hq: ∀ i, N (u i / u 3) = 1 := fun i => by
    rw [map_div₀, hn i, div_self hL145.ne']
  have hs1: N ((u 0+u 1) / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one hL145]
    exact (hN _ _).trans (max_le (hn 0).le (hn 1).le)
  have h1s: N (1+(u 0+u 1) / u 3) ≤ 1 :=
    (hN _ _).trans (max_le (by rw [map_one]) hs1)
  have hL48: u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hsum: u 0+u 1+u 2+u 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hY' : w281531 D δ (existsFrameFlat u) 0 = w392675 D δ (u 1 / u 3)⁻¹ (w563421 D (existsFrameFlat u)) := by
    have a1: existsFrameFlat u 1 = u 3 := rfl
    have a3: existsFrameFlat u 3 = u 1 := rfl
    simp only [w281531, w392675, lam, a1, a3, inv_div, zero_mul, add_zero]
  have key := w841432 (w392675 D δ (u 1 / u 3)) (u 1 / u 3) ((u 0+u 1) / u 3) (u 0 / u 3)
    (u 2 / u 3) (w563421 D u) (w563421 D (existsFrameFlat u)) (w281531 D δ u 0) (w281531 D δ (existsFrameFlat u) 0)
    (by rw [add_div]; ring)
    (by field_simp [hu 3]; linear_combination hsum)
    (hL104 _ hL48 hl)
    (by simp only [w281531, w392675, lam, zero_mul, add_zero])
    (by simp only [w392675, hL61, map_zero, zero_div, mul_zero, sub_zero])
    (by rw [(hC hs).1]; field_simp [hu 2, hu 3])
  rw [key]
  set M := max (max (N (w563421 D u)) (N (w563421 D (existsFrameFlat u))))
    (max (N ((u 0+u 1) / u 3)) (N (D (w563421 D (existsFrameFlat u)) / lam D u))) with hM
  have t0: 0 ≤ N 2 := N.nonneg 2
  have hA: N (w563421 D u) ≤ M := le_max_left _ _ |>.trans (le_max_left _ _)
  have hA' : N (w563421 D (existsFrameFlat u)) ≤ M := le_max_right _ _ |>.trans (le_max_left _ _)
  have hS: N ((u 0+u 1) / u 3) ≤ M := le_max_left _ _ |>.trans (le_max_right _ _)
  have hL190: N (D (w563421 D (existsFrameFlat u)) / lam D u) ≤ M := le_max_right _ _ |>.trans (le_max_right _ _)
  have hL168: 0 ≤ M := (N.nonneg _).trans hA
  have T1: N ((1+(u 0+u 1) / u 3) *
      (w392675 D δ (u 1 / u 3) (w563421 D (existsFrameFlat u)) - w281531 D δ (existsFrameFlat u) 0)) ≤ N 2*M := by
    rw [map_mul, hY', AbsoluteValue.map_sub]
    have := hinv (u 1 / u 3) (w563421 D (existsFrameFlat u)) hL48 hl
    calc _ ≤ 1*(N 2*M) := by
          apply mul_le_mul h1s (this.trans (mul_le_mul_of_nonneg_left hL190 t0))
            (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have hm1: N (w392675 D δ (u 1 / u 3) 1) ≤ N 2 := by
    simp only [w392675, Derivation.map_one_eq_zero, mul_zero, zero_div, sub_zero]
    exact hδ1
  have hL191: N (w563421 D (existsFrameFlat u)*(w392675 D δ (u 1 / u 3) 1 +
      (w392675 D δ (u 1 / u 3) (u 2 / u 3+(1+(u 0+u 1) / u 3)) -
        w392675 D δ (u 1 / u 3) (u 2 / u 3) -
        w392675 D δ (u 1 / u 3) (1+(u 0+u 1) / u 3)) +
      (w392675 D δ (u 1 / u 3) (1+(u 0+u 1) / u 3) - w392675 D δ (u 1 / u 3) 1 -
        w392675 D δ (u 1 / u 3) ((u 0+u 1) / u 3)))) ≤ N 2*M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA' ?_ (N.nonneg _) hL168
    have hL228 := (hL14 (u 1 / u 3) (u 2 / u 3) (1+(u 0+u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (hq 2).le h1s))
    have hL244 := (hL14 (u 1 / u 3) 1 ((u 0+u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (map_one N).le hs1))
    exact (w189908 N hN (w189908 N hN hm1 hL228).1 hL244).1
  have hL227: N (w392675 D δ (u 1 / u 3) (u 2 / u 3*w563421 D (existsFrameFlat u)) -
      u 2 / u 3*w392675 D δ (u 1 / u 3) (w563421 D (existsFrameFlat u)) -
      w563421 D (existsFrameFlat u)*w392675 D δ (u 1 / u 3) (u 2 / u 3)) ≤ N 2*M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 2, one_mul]; exact hA'
  have hL210: N (w563421 D u*(w392675 D δ (u 1 / u 3) (u 0 / u 3+u 1 / u 3) -
      w392675 D δ (u 1 / u 3) (u 0 / u 3) - w392675 D δ (u 1 / u 3) (u 1 / u 3))) ≤ N 2*M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA ?_ (N.nonneg _) hL168
    exact (hL14 _ _ _).trans (mul_le_of_le_one_right t0 (max_le (hq 0).le (hq 1).le))
  have T5: N (w392675 D δ (u 1 / u 3) (u 0 / u 3*w563421 D u) -
      u 0 / u 3*w392675 D δ (u 1 / u 3) (w563421 D u) - w563421 D u*w392675 D δ (u 1 / u 3) (u 0 / u 3)) ≤
      N 2*M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 0, one_mul]; exact hA
  have hL251: N (w392675 D δ (u 1 / u 3) (u 0 / u 3*w563421 D u+(u 0+u 1) / u 3) -
      w392675 D δ (u 1 / u 3) (u 0 / u 3*w563421 D u) - w392675 D δ (u 1 / u 3) ((u 0+u 1) / u 3)) ≤
      N 2*M := by
    refine (hL14 _ _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ hS) t0)
    rw [map_mul, hq 0, one_mul]; exact hA
  exact (w189908 N hN (w189908 N hN (w189908 N hN (w189908 N hN
    (w189908 N hN T1 hL191).1 hL227).2 hL210).2 T5).1 hL251).1
theorem w711849 {F: Type} [Field F] {N: AbsoluteValue F ℝ} (hN: IsNonarchimedean N)
    {x y: F} {B: ℝ} (hx: N x ≤ B) (hy: N y ≤ B): N (x+y) ≤ B :=
  (hN x y).trans (sup_le hx hy)
theorem w892251 {F: Type} [Field F] {N: AbsoluteValue F ℝ} (hN: IsNonarchimedean N)
    {x y: F} {B: ℝ} (hx: N x ≤ B) (hy: N y ≤ B): N (x - y) ≤ B := by
  rw [sub_eq_add_neg]
  exact w711849 hN hx (by rwa [AbsoluteValue.map_neg])
theorem w486951 {F: Type} [Field F] {N: AbsoluteValue F ℝ} (hN: IsNonarchimedean N)
    {t: F} (ht: N t < 1): N (1+t) = 1 := by
  apply le_antisymm
  · exact (hN 1 t).trans (sup_le (by simp) ht.le)
  · by_contra h0
    have h := not_le.mp h0
    have h1 := hN (1+t) (-t)
    simp only [add_neg_cancel_right, AbsoluteValue.map_neg, AbsoluteValue.map_one] at h1
    exact absurd h1 (not_le.mpr (max_lt h ht))
theorem w153034 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) (hL268: D h ≠ 0) (h2: (2: F) ≠ 0) :
    2*(jjImpl D δ g h / subringIdentity D h) = δ g / g - δ h / h*(subringIdentity D g / subringIdentity D h) := by
  unfold jjImpl symbol subringIdentity
  field_simp
theorem w599290 {F: Type} [Field F] {N: AbsoluteValue F ℝ} {δ: F → F}
    (hδ: w755224 N δ): N (δ 1) ≤ N 2 := by
  have h := hδ.2.1 1 1
  simp only [one_mul, AbsoluteValue.map_one, mul_one] at h
  rwa [sub_self, zero_sub, AbsoluteValue.map_neg] at h
theorem w611374 {F: Type} [Field F] {N: AbsoluteValue F ℝ} {δ: F → F}
    (hδ: w755224 N δ) (g: F): N (δ (-g)+δ g) ≤ N 2*N g := by
  have h0: δ 0 = 0 := by
    have h := hδ.1 0 0
    simp only [add_zero, AbsoluteValue.map_zero, max_self, mul_zero] at h
    have h' : δ 0 - δ 0 - δ 0 = 0 := (AbsoluteValue.nonpos_iff N).mp h
    linear_combination -h'
  have h := hδ.1 g (-g)
  rw [add_neg_cancel, h0, AbsoluteValue.map_neg, max_self] at h
  calc N (δ (-g)+δ g) = N (0 - δ g - δ (-g)) := by
        rw [← AbsoluteValue.map_neg]; congr 1; ring
    _ ≤ N 2*N g := h
theorem w931306 {F: Type} [Field F] {N: AbsoluteValue F ℝ} {δ: F → F}
    (hδ: w755224 N δ) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    N (δ (g*h) / (g*h) - δ g / g - δ h / h) ≤ N 2 := by
  have e: δ (g*h) / (g*h) - δ g / g - δ h / h =
      (δ (g*h) - g*δ h - h*δ g) / (g*h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, div_le_iff₀ (mul_pos (N.pos hg) (N.pos hh))]
  exact hδ.2.1 g h
theorem w646962 {F: Type} [Field F] {N: AbsoluteValue F ℝ} (hN: IsNonarchimedean N)
    {δ: F → F} (hδ: w755224 N δ) {g: F} (hg: g ≠ 0) :
    N (δ g⁻¹ / g⁻¹+δ g / g) ≤ N 2 := by
  have h := hδ.2.1 g g⁻¹
  rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((N.pos hg).ne'), mul_one] at h
  have e: δ g⁻¹ / g⁻¹+δ g / g = δ 1 - (δ 1 - g*δ g⁻¹ - g⁻¹*δ g) := by
    field_simp
    ring
  rw [e]
  exact w892251 hN (w599290 hδ) h
theorem w871178 {F: Type} [Field F] {N: AbsoluteValue F ℝ} (hN: IsNonarchimedean N)
    {δ: F → F} (hδ: w755224 N δ) {t: F} (ht: N t < 1) :
    N (δ (-t / (1+t))+δ t / (1+t)^2) ≤ N 2*N t := by
  have hs := w486951 hN ht
  have hs0: (1+t) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have hi: N (1+t)⁻¹ = 1 := by rw [map_inv₀, hs, inv_one]
  have hL0: 0 ≤ N t := N.nonneg t
  have hL3: N t ≤ 1 := ht.le
  have hL180 := hδ.2.1 (-t) (1+t)⁻¹
  rw [AbsoluteValue.map_neg, hi, mul_one] at hL180
  have E2 := w611374 hδ t
  have w209888 := w646962 hN hδ hs0
  have hL165 := hδ.1 1 t
  rw [AbsoluteValue.map_one, max_eq_left hL3, mul_one] at hL165
  have hL207 := w599290 hδ
  have key: δ (-t / (1+t))+δ t / (1+t)^2 =
      (δ (-t*(1+t)⁻¹) - -t*δ (1+t)⁻¹ - (1+t)⁻¹*δ (-t)) +
      (1+t)⁻¹*(δ (-t)+δ t) -
      t*(1+t)⁻¹*(δ (1+t)⁻¹ / (1+t)⁻¹+δ (1+t) / (1+t)) +
      t*(1+t)⁻¹^2*((δ (1+t) - δ 1 - δ t)+δ 1) := by
    rw [div_eq_mul_inv (-t)]
    generalize δ (-t*(1+t)⁻¹) = A
    generalize δ (1+t)⁻¹ = C
    generalize δ (-t) = B
    generalize δ (1+t) = S
    generalize δ t = T
    generalize δ 1 = O
    field_simp
    ring
  rw [key]
  refine w711849 hN (w892251 hN (w711849 hN hL180 ?_) ?_) ?_
  · rw [map_mul, hi, one_mul]
    exact E2
  · rw [map_mul, map_mul, hi, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left w209888 hL0
  · rw [map_mul, map_mul, map_pow, hi, one_pow, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left (w711849 hN hL165 hL207) hL0
theorem w744399 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N) (δ: F → F) (hδ: w755224 N δ)
    (b: Fin 4 → F) (c c' : F) (hb: ∀ i, b i ≠ 0) (hl: lam D b ≠ 0) (ht: N (w563421 D b) < 1)
    (hc: N c' ≤ 1) (h2: 0 < N 2) :
    N (w281531 D δ (b ∘ Equiv.swap (0: Fin 4) 1) c' +
        (w281531 D δ b c - 2*w721339 D δ b*(D (w563421 D b) / (lam D b*(1+w563421 D b))+(c+c')*w563421 D b)) /
          (1+w563421 D b)^2) ≤
      N 2*max (N (w563421 D b)) (N (v930430 D (b ∘ Equiv.swap (0: Fin 4) 1) c')) := by
  have h2' : (2: F) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at h2
    exact lt_irrefl _ h2
  have hL85 := hb 0
  have hb1 := hb 1
  have hL83 := hb 3
  have hs := w486951 hN ht
  have hs0: 1+w563421 D b ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have hL245: (b ∘ Equiv.swap (0: Fin 4) 1) 0 = b 1 := by simp
  have hσ1: (b ∘ Equiv.swap (0: Fin 4) 1) 1 = b 0 := by simp
  have hL239: (b ∘ Equiv.swap (0: Fin 4) 1) 3 = b 3 := by
    simp [Equiv.swap_apply_of_ne_of_ne (show (3: Fin 4) ≠ 0 by decide)
      (show (3: Fin 4) ≠ 1 by decide)]
  have ha0: b 0 / b 1 ≠ 0 := div_ne_zero hL85 hb1
  have hL48: b 1 / b 3 ≠ 0 := div_ne_zero hb1 hL83
  have hA: (b ∘ Equiv.swap (0: Fin 4) 1) 0 / (b ∘ Equiv.swap (0: Fin 4) 1) 1 =
      (b 0 / b 1)⁻¹ := by rw [hL245, hσ1, inv_div]
  have hU: (b ∘ Equiv.swap (0: Fin 4) 1) 1 / (b ∘ Equiv.swap (0: Fin 4) 1) 3 =
      b 0 / b 1*(b 1 / b 3) := by
    rw [hσ1, hL239]
    field_simp
  have hL64: D (b 1 / b 3) ≠ 0 := by
    intro h
    apply hl
    show D (b 1 / b 3) / (b 1 / b 3) = 0
    rw [h, zero_div]
  have hL20: lam D (b ∘ Equiv.swap (0: Fin 4) 1) = lam D b*(1+w563421 D b) := by
    show subringIdentity D (_ / _) = subringIdentity D (b 1 / b 3)*(1+subringIdentity D (b 0 / b 1) / subringIdentity D (b 1 / b 3))
    rw [hU]
    unfold subringIdentity
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
  have hl' : lam D (b ∘ Equiv.swap (0: Fin 4) 1) ≠ 0 := by
    rw [hL20]
    exact mul_ne_zero hl hs0
  have hL237: D (b 0 / b 1*(b 1 / b 3)) ≠ 0 := by
    intro h
    apply hl'
    show D (_ / _) / (_ / _) = 0
    rw [hU, h, zero_div]
  have hL185: subringIdentity D (b 0 / b 1)⁻¹ = -subringIdentity D (b 0 / b 1) := by
    unfold subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have htA: w563421 D (b ∘ Equiv.swap (0: Fin 4) 1) = -w563421 D b / (1+w563421 D b) := by
    show subringIdentity D (_ / _) / lam D (b ∘ Equiv.swap (0: Fin 4) 1) = _
    rw [hA, hL185, hL20]
    show -subringIdentity D (b 0 / b 1) / (lam D b*(1+w563421 D b)) =
      -(subringIdentity D (b 0 / b 1) / lam D b) / (1+w563421 D b)
    rw [neg_div, neg_div, div_div]
  have hL225: D (w563421 D (b ∘ Equiv.swap (0: Fin 4) 1)) = -D (w563421 D b) / (1+w563421 D b)^2 := by
    rw [htA, Derivation.leibniz_div]
    simp only [smul_eq_mul, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hL211: 2*w721339 D δ b = δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1 / b 3) / (b 1 / b 3)*w563421 D b :=
    w153034 D δ _ _ ha0 hL48 hL64 h2'
  have hL249: 2*w721339 D δ (b ∘ Equiv.swap (0: Fin 4) 1) = δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ -
      δ (b 0 / b 1*(b 1 / b 3)) / (b 0 / b 1*(b 1 / b 3)) *
        w563421 D (b ∘ Equiv.swap (0: Fin 4) 1) := by
    show 2*(jjImpl D δ (_ / _) (_ / _) / subringIdentity D (_ / _)) = _ - _*(subringIdentity D (_ / _) / subringIdentity D (_ / _))
    rw [hA, hU]
    exact w153034 D δ _ _ (inv_ne_zero ha0) (mul_ne_zero ha0 hL48) hL237 h2'
  have hyc: w281531 D δ b c = δ (w563421 D b) - δ (b 1 / b 3) / (b 1 / b 3)*D (w563421 D b) / lam D b +
      c*w563421 D b*(2*w721339 D δ b) := by
    unfold w281531
    ring
  have hL246: w281531 D δ (b ∘ Equiv.swap (0: Fin 4) 1) c' =
      δ (w563421 D (b ∘ Equiv.swap (0: Fin 4) 1)) -
        δ (b 0 / b 1*(b 1 / b 3)) / (b 0 / b 1*(b 1 / b 3)) *
          (D (w563421 D (b ∘ Equiv.swap (0: Fin 4) 1)) / lam D (b ∘ Equiv.swap (0: Fin 4) 1)) +
      c' * w563421 D (b ∘ Equiv.swap (0: Fin 4) 1)*(2*w721339 D δ (b ∘ Equiv.swap (0: Fin 4) 1)) := by
    unfold w281531
    rw [hU]
    ring
  have hL29: v930430 D (b ∘ Equiv.swap (0: Fin 4) 1) c' = w563421 D (b ∘ Equiv.swap (0: Fin 4) 1) +
      D (w563421 D (b ∘ Equiv.swap (0: Fin 4) 1)) / lam D (b ∘ Equiv.swap (0: Fin 4) 1) +
      c' * w563421 D (b ∘ Equiv.swap (0: Fin 4) 1)^2 := rfl
  have hX: D (w563421 D (b ∘ Equiv.swap (0: Fin 4) 1)) / lam D (b ∘ Equiv.swap (0: Fin 4) 1) =
      -D (w563421 D b) / (1+w563421 D b)^2 / (lam D b*(1+w563421 D b)) := by rw [hL225, hL20]
  have e1 := w871178 hN hδ ht
  have e2 := w931306 hδ ha0 hL48
  have w694113 := w646962 hN hδ ha0
  rw [hL246, hyc, hL249, hL211, hL29]
  generalize D (w563421 D (b ∘ Equiv.swap (0: Fin 4) 1)) / lam D (b ∘ Equiv.swap (0: Fin 4) 1) = X
    at hX ⊢
  rw [htA]
  generalize δ (-w563421 D b / (1+w563421 D b)) = hL192 at e1 ⊢
  generalize δ (b 0 / b 1*(b 1 / b 3)) / (b 0 / b 1*(b 1 / b 3)) = P at e2 ⊢
  generalize δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ = Q at w694113 ⊢
  generalize δ (b 0 / b 1) / (b 0 / b 1) = α at e2 w694113 ⊢
  generalize δ (b 1 / b 3) / (b 1 / b 3) = β at e2 ⊢
  generalize δ (w563421 D b) = dt at e1 ⊢
  generalize D (w563421 D b) = d at hX ⊢
  generalize lam D b = l at hl hX ⊢
  generalize w563421 D b = t at ht hs hs0 hX e1 ⊢
  subst hX
  have hN2: 0 ≤ N 2 := N.nonneg 2
  have hL0: 0 ≤ N t := N.nonneg t
  have hc0: 0 ≤ N c' := N.nonneg c'
  have hT: N (-t / (1+t)) = N t := by rw [map_div₀, AbsoluteValue.map_neg, hs, div_one]
  have key: -t / (1+t) + -d / (1+t)^2 / (l*(1+t))+c' * (-t / (1+t))^2 -
      (-t / (1+t)) - c' * (-t / (1+t))^2 = -d / (1+t)^2 / (l*(1+t)) := by ring
  have hL248: N (-d / (1+t)^2 / (l*(1+t))) ≤
      max (N t)
        (N (-t / (1+t) + -d / (1+t)^2 / (l*(1+t))+c' * (-t / (1+t))^2)) := by
    conv_lhs => rw [← key]
    refine w892251 hN (w892251 hN (le_max_right _ _) ?_) ?_
    · rw [hT]
      exact le_max_left _ _
    · rw [map_mul, map_pow, hT]
      refine le_trans ?_ (le_max_left _ _)
      nlinarith [mul_le_mul hc ((pow_le_one₀ hL0 ht.le: N t^2 ≤ 1)) (sq_nonneg (N t))
          zero_le_one,
        mul_le_mul_of_nonneg_left (ht.le: N t ≤ 1) hL0]
  calc _ = N ((hL192+dt / (1+t)^2) - (P - α - β)*(-d / (1+t)^2 / (l*(1+t))) +
        c' * (-t / (1+t))*((Q+α) - (P - α - β)*(-t / (1+t)))) := by
        congr 1
        field_simp
        ring
    _ ≤ _ := by
      refine w711849 hN (w892251 hN ?_ ?_) ?_
      · exact e1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hN2)
      · rw [map_mul]
        exact mul_le_mul e2 hL248 (N.nonneg _) hN2
      · rw [map_mul, map_mul, hT]
        have h3: N (Q+α - (P - α - β)*(-t / (1+t))) ≤ N 2 := by
          refine w892251 hN w694113 ?_
          rw [map_mul, hT]
          nlinarith [mul_le_mul_of_nonneg_left (ht.le: N t ≤ 1) (N.nonneg (P - α - β))]
        calc N c' * N t*N (Q+α - (P - α - β)*(-t / (1+t))) ≤ 1*N t*N 2 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hc hL0) h3 (N.nonneg _)
              positivity
          _ ≤ _ := by
              rw [one_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) hN2
end w818691
end Arithmetic.FourTermFunctionFields
end
end
end
