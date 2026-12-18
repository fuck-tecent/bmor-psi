import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalSeventhPowers1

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
namespace w768261
namespace w348434
namespace w464482
theorem w585144: primrecSucc (0: Γ) = 0 := by
  unfold primrecSucc; rw [dif_pos rfl]
theorem w716812 {a b: Γ} (ha: primrecSucc a = 0) (hb: primrecSucc b = 0) :
    primrecSucc (a*b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]; exact w585144
  rcases eq_or_ne b 0 with rfl | w055743
  · rw [mul_zero]; exact w585144
  rw [w295601 ha0 w055743, ha, hb, add_zero]
theorem w207303 {a b: Γ} (ha: primrecSucc a = 0) (hb: primrecSucc b = 0) :
    primrecSucc (a / b) = 0 := by
  rw [div_eq_mul_inv]
  refine w716812 ha ?_
  rcases eq_or_ne b 0 with rfl | w055743
  · rw [inv_zero]; exact w585144
  rw [w651007 w055743, hb, neg_zero]
theorem w534217 {a: Γ} (ha: primrecSucc a = 0) (n: ℕ): primrecSucc (a^n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact normRightCongrRight
  | succ n ih => rw [pow_succ]; exact w716812 ih ha
theorem w368295 {a b: Γ} (ha: primrecSucc a = 0) (hb: primrecSucc b = 0) :
    primrecSucc (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption
theorem w062773 {a b: Γ} (ha: primrecSucc a = 0) (hb: primrecSucc b = 0) :
    primrecSucc (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption
theorem w906963 {ι: Type} (s: Finset ι) (f: ι → Γ)
    (h: ∀ i, primrecSucc (f i) = 0) :
    primrecSucc (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun x => primrecSucc x = 0) ?_
    (fun a ha b hb => w368295 ha hb) (fun i _ => h i)
  show primrecSucc (⊥ : Γ) = 0
  rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le']
  exact w585144
theorem w774534 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (hw: ∀ g, primrecSucc (w g) = 0) (δ: F → F)
    (u: Fin 4 → F): primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ u) = 0 := by
  have hA: ∀ v: Fin 4 → F, primrecSucc (maxCoordinateValuation w v) = 0 := fun v =>
    w906963 _ _ fun i => hw _
  have hp: ∀ (v: Fin 4 → F) i j, primrecSucc (Arithmetic.LevelSeven.pp D w v i j) = 0 := fun v i j =>
    w207303 (hw _) (w534217 (hA v) 2)
  have he: ∀ v: Fin 4 → F, primrecSucc (Arithmetic.LevelSeven.maxWronskianRatio D w v) = 0 := fun v =>
    w906963 _ _ fun c => hp v _ _
  have hn: ∀ v: Fin 4 → F, primrecSucc (Arithmetic.LevelSeven.pairedWronskianRatio D w v) = 0 := fun v =>
    w368295 (hp v _ _) (hp v _ _)
  have hs: ∀ v: Fin 4 → F, primrecSucc (smallerPairValuationRatio w v) = 0 := fun v =>
    w207303 (w062773 (w368295 (hw _)
      (hw _)) (w368295 (hw _) (hw _))) (hA v)
  have hk: ∀ v: Fin 4 → F, primrecSucc (Arithmetic.LevelSeven.matrixIdentityEqToP D w δ v) = 0 := fun v =>
    w207303 (hw _) (w534217 (hA v) 4)
  have hj: ∀ v: Fin 4 → F, primrecSucc (Arithmetic.LevelSeven.maxNonnegative D w δ v) = 0 := by
    intro v
    unfold Arithmetic.LevelSeven.maxNonnegative
    split_ifs
    · exact w716812 (hw _) (w534217 (hA v) 3)
    · exact hk v
    · exact hk _
  have hz: ∀ v: Fin 4 → F, primrecSucc (Arithmetic.LevelSeven.maxNonnegative_2 D w δ v) = 0 := by
    intro v
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    refine w368295 (w368295 ?_ ?_)
      (w368295 ?_ ?_)
    · exact w534217 (w716812 (he v) (hn v)) 7
    · refine w534217 (w207303
        (w716812 ?_ (w534217 (he v) 2))
        (w534217 (hs v) 5)) 7
      exact w534217 (w207303 (hw _) (hA v)) 7
    · exact w716812 (w534217
        (w716812 (hs v) (he v)) 6) (w534217 (hj v) 8)
    · exact w534217 (hj v) 14
  unfold Arithmetic.LevelSeven.dEqAdd
  split_ifs
  · exact hz _
  · exact w534217 (w368295 (he u)
      (w906963 _ _ fun k => hk _)) 14
theorem w718423 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Perm (Fin 4)) (E: F) :
    isUnitIffEval w (u ∘ σ) E = (w ((∏ i, u i)^2 / u (σ 0))*w E^7)^7 := by
  unfold isUnitIffEval
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring
theorem w104829 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (s: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w836904 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (B: Set F) (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (x: C.V)
    (d: (C.S x).Dir) :
    SubmoduleCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u := by
  obtain ⟨t, ht, -⟩ := C.levelSeven x
  have hL18: (C.S x).finsuppStrictBound 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, w190203⟩ := hG.1.1.1 K F D u hL0 (C.S x).finsuppStrictBound (C.S x).δ0 t hL18 (C.S x).subgroupEquivIdentity ht.1
  have w503105: (C.S x).w d 2 < 1 := by
    have := w101069 (C.S x) d (show (C.S x).finsuppStrictBound 2 < (C.S x).finsuppStrictBound 1 by rw [Valuation.map_one]; exact hL18)
    rwa [Valuation.map_one] at this
  have hcont := hG.1.2.2.1 K F D u hL0 (C.S x) q0 (C.q x) ⟨t, ht⟩ w190203 (C.frob x) d
  have hsy := hG.1.2.1 K F D u hL0 ((C.S x).w d) ((C.S x).δ d) (C.q x d) w503105 ((C.S x).ap d)
    (C.frob x d)
  have hL123 := hG.1.2.1 K F D u hL0 (C.S x).finsuppStrictBound (C.S x).δ0 q0 hL18 (C.S x).subgroupEquivIdentity w190203
  have hL12: primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S x).w d) ((C.S x).δ d) u) = 0 := (hT.2 x).1 d
  have hL31: Arithmetic.LevelSeven.dEqAdd D ((C.S x).w d) ((C.S x).δ d) u =
      Arithmetic.LevelSeven.dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 u :=
    w089301 hsy.1 hL123.1 hcont
      (by rw [hL12, w774534 D (C.S x).finsuppStrictBound (C.S x).hPrimrecSuccEqZero])
  intro σ E hE
  obtain ⟨Y, -, hY, w297935⟩ := ((hT.2 x).2 (σ 0) d).2 (by simp)
  have hex: ∃ c: Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      GamEquivCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold normedFieldEqNorm at hY
  rw [dif_pos hex] at hY
  obtain ⟨hL140, hτ⟩ := hex.choose_spec
  set τ := hex.choose.1
  set E' := hex.choose.2
  have hL162 := (hG.1.2.2.2.1 K F D (u ∘ τ) (w104829 hL0 τ) ((C.S x).w d)
    ((C.S x).δ d) (C.q x d) w503105 ((C.S x).ap d) (C.frob x d)).2 E' hτ
  have hcomp: (u ∘ τ) ∘ ⇑(τ.symm*σ) = u ∘ σ := by
    ext i; simp
  have hdiff := hL162.2 (τ.symm*σ) E (by rw [Perm.mul_apply, ← hL140]; simp)
    (by rw [hcomp]; exact hE)
  rw [(hG.1.2.1 K F D u hL0 ((C.S x).w d) ((C.S x).δ d) (C.q x d) w503105 ((C.S x).ap d)
    (C.frob x d)).2.1 τ, hL31] at hdiff
  rw [hL31]
  set R := Arithmetic.LevelSeven.dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 u
  have hL45: R ≠ 0 := hL123.1
  set w := (C.S x).w d
  rw [w718423] at hY hdiff ⊢
  rw [hL140] at hY hdiff
  set A := w ((∏ i, u i)^2 / u (σ 0))
  have hL211: w 2^49*R < R := by
    have h1: w 2^49 < 1 := pow_lt_one₀ zero_le' w503105 (by norm_num)
    calc w 2^49*R < 1*R := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hL45)
      _ = R := one_mul R
  have hmono: ∀ a b: Γ, a ≤ b → (A*a^7)^7 ≤ (A*b^7)^7 := fun a b h =>
    pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) A) 7
  have hL33: w E ≤ max (w E') (w (E' - E)) := by
    have := Valuation.map_sub w E' (E' - E)
    rwa [sub_sub_cancel] at this
  calc (A*w E^7)^7 ≤ (A*max (w E') (w (E' - E))^7)^7 := hmono _ _ hL33
    _ = max ((A*w E' ^ 7)^7) ((A*w (E' - E)^7)^7) := by
      rcases le_total (w E') (w (E' - E)) with h | h
      · rw [max_eq_right h, max_eq_right (hmono _ _ h)]
      · rw [max_eq_left h, max_eq_left (hmono _ _ h)]
    _ < R := max_lt (hY.trans_lt w297935) (hdiff.trans_lt hL211)
theorem w591075 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {p: ℕ} (S: DualNumberInProof p K F D) (u: Fin 4 → F) (a b c e: Fin 4)
    (h: pp D S.finsuppStrictBound u a b < pp D S.finsuppStrictBound u c e) (d: S.Dir) :
    pp D (S.w d) u a b < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
  have h0: S.finsuppStrictBound (u a*u b*subringIdentity D (u a / u b)^7) < S.finsuppStrictBound (u c*u e*subringIdentity D (u c / u e)^7) := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (maxCoordinateValuation S.finsuppStrictBound u^2)⁻¹
    simp only [pp] at h
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hm
    exact absurd h (not_lt.2 hm)
  have h1 := w101069 S d h0
  have hN: maxCoordinateValuation (S.w d) u ≠ 0 := by
    intro hz
    have hc: S.w d (u c) ≤ 0 := Finset.sup_le_iff.1 (le_of_eq hz) c (Finset.mem_univ c)
    have hc0: u c = 0 := (Valuation.zero_iff _).1 (le_antisymm hc zero_le')
    rw [hc0] at h1
    simp at h1
  have h2: pp D (S.w d) u a b < pp D (S.w d) u c e := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (maxCoordinateValuation (S.w d) u^2)
    simp only [pp] at hm
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at hm
    exact absurd h1 (not_lt.2 hm)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (c, e)))
theorem w049962 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {p: ℕ} (S: DualNumberInProof p K F D) (u: Fin 4 → F) (σ: Perm (Fin 4))
    (hz: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir) :
    Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio at hz ⊢
  rw [w385867, w385867] at hz ⊢
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
  have hc' : Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u c.1 c.2 := hc
  rw [hc', max_lt_iff] at hz
  exact max_lt (w591075 S u _ _ _ _ hz.1 d)
    (w591075 S u _ _ _ _ hz.2 d)
theorem w870941: ∀ σ: Perm (Fin 4), ∃ i: Fin 3, ∃ a b c: Bool,
    σ = swap 1 i.succ*((if a then swap 0 1 else 1)*(if b then swap 2 3 else 1) *
      (if c then swap 0 2*swap 1 3 else 1)) := by
  decide
theorem w572047 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (a: Fin 4 → F) (i j: Fin 4) :
    pp D w a i j = pp D w a j i := by
  have h: subringIdentity D (a j / a i) = -subringIdentity D (a i / a j) := by
    rw [← inv_div]
    unfold subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    rcases eq_or_ne (a i / a j) 0 with h0 | h0
    · simp [h0]
    · field_simp
  unfold pp
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (a j) (a i)]
theorem w333695 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (a: Fin 4 → F) (π: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (a ∘ π) = Arithmetic.LevelSeven.maxWronskianRatio D w a := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    show pp D w (a ∘ π) c.1 c.2 ≤ _
    rw [w385867]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [w385867] using h
theorem w027619 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (y: Fin 4 → F) :
    (smallerPairValuationRatio w (y ∘ swap 0 1) = smallerPairValuationRatio w y ∧ Arithmetic.LevelSeven.pairedWronskianRatio D w (y ∘ swap 0 1) = Arithmetic.LevelSeven.pairedWronskianRatio D w y) ∧
    (smallerPairValuationRatio w (y ∘ swap 2 3) = smallerPairValuationRatio w y ∧ Arithmetic.LevelSeven.pairedWronskianRatio D w (y ∘ swap 2 3) = Arithmetic.LevelSeven.pairedWronskianRatio D w y) ∧
    (smallerPairValuationRatio w (y ∘ ⇑(swap 0 2*swap 1 3: Perm (Fin 4))) = smallerPairValuationRatio w y ∧
      Arithmetic.LevelSeven.pairedWronskianRatio D w (y ∘ ⇑(swap 0 2*swap 1 3: Perm (Fin 4))) = Arithmetic.LevelSeven.pairedWronskianRatio D w y) := by
  have a0: (swap (0: Fin 4) 1) 0 = 1 := by decide
  have a1: (swap (0: Fin 4) 1) 1 = 0 := by decide
  have a2: (swap (0: Fin 4) 1) 2 = 2 := by decide
  have a3: (swap (0: Fin 4) 1) 3 = 3 := by decide
  have hL68: (swap (2: Fin 4) 3) 0 = 0 := by decide
  have w747348: (swap (2: Fin 4) 3) 1 = 1 := by decide
  have hL143: (swap (2: Fin 4) 3) 2 = 3 := by decide
  have hL138: (swap (2: Fin 4) 3) 3 = 2 := by decide
  have c0: (swap (0: Fin 4) 2*swap 1 3: Perm (Fin 4)) 0 = 2 := by decide
  have c1: (swap (0: Fin 4) 2*swap 1 3: Perm (Fin 4)) 1 = 3 := by decide
  have c2: (swap (0: Fin 4) 2*swap 1 3: Perm (Fin 4)) 2 = 0 := by decide
  have hL36: (swap (0: Fin 4) 2*swap 1 3: Perm (Fin 4)) 3 = 1 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold smallerPairValuationRatio
    rw [w388916]
    simp only [Function.comp_apply, a0, a1, a2, a3]
    rw [max_comm (w (y 1))]
  · unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [w385867, w385867, a0, a1, a2, a3, w572047 D w y 1 0]
  · unfold smallerPairValuationRatio
    rw [w388916]
    simp only [Function.comp_apply, hL68, w747348, hL143, hL138]
    rw [max_comm (w (y 3))]
  · unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [w385867, w385867, hL68, w747348, hL143, hL138, w572047 D w y 3 2]
  · unfold smallerPairValuationRatio
    rw [w388916]
    simp only [Function.comp_apply, c0, c1, c2, hL36]
    rw [min_comm]
  · unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [w385867, w385867, c0, c1, c2, hL36, max_comm]
theorem w618890 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (y: Fin 4 → F) (a b c: Bool) :
    smallerPairValuationRatio w (y ∘ ⇑((if a then swap 0 1 else 1)*(if b then swap 2 3 else 1) *
      (if c then swap 0 2*swap 1 3 else 1): Perm (Fin 4))) = smallerPairValuationRatio w y ∧
    Arithmetic.LevelSeven.pairedWronskianRatio D w (y ∘ ⇑((if a then swap 0 1 else 1)*(if b then swap 2 3 else 1) *
      (if c then swap 0 2*swap 1 3 else 1): Perm (Fin 4))) = Arithmetic.LevelSeven.pairedWronskianRatio D w y := by
  have e: ∀ (g: Perm (Fin 4)) (t: Bool), (∀ z: Fin 4 → F, smallerPairValuationRatio w (z ∘ g) = smallerPairValuationRatio w z ∧
      Arithmetic.LevelSeven.pairedWronskianRatio D w (z ∘ g) = Arithmetic.LevelSeven.pairedWronskianRatio D w z) → ∀ z: Fin 4 → F,
      smallerPairValuationRatio w (z ∘ ⇑(if t then g else 1)) = smallerPairValuationRatio w z ∧
      Arithmetic.LevelSeven.pairedWronskianRatio D w (z ∘ ⇑(if t then g else 1)) = Arithmetic.LevelSeven.pairedWronskianRatio D w z := by
    intro g t h z
    cases t
    · simp
    · simpa using h z
  have g1 := e _ a fun z => (w027619 D w z).1
  have g2 := e _ b fun z => (w027619 D w z).2.1
  have w731638 := e _ c fun z => (w027619 D w z).2.2
  rw [Perm.coe_mul, Perm.coe_mul, ← Function.comp_assoc, ← Function.comp_assoc]
  exact ⟨((w731638 _).1.trans (g2 _).1).trans (g1 _).1, ((w731638 _).2.trans (g2 _).2).trans (g1 _).2⟩
theorem w853234 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (π: Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ π) where
  eq := by rw [← hL0.eq]; exact Equiv.sum_comp π u
  ne k := hL0.ne (π k)
  off k l h := hL0.off (π k) (π l) (π.injective.ne h)
  atTopAlgebraMap := by
    obtain ⟨k, l, h⟩ := hL0.atTopAlgebraMap
    exact ⟨π.symm k, π.symm l, by simpa using h⟩
theorem w120969 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {w: Valuation F Γ} {δ q: F → F} {u: Fin 4 → F}
    (hl: SubmoduleCondition D w δ q u) (π: Perm (Fin 4)) (hR: dEqAdd D w δ (u ∘ π) = dEqAdd D w δ u) :
    SubmoduleCondition D w δ q (u ∘ π) := by
  intro σ E hE
  rw [hR]
  exact hl (π*σ) E hE
theorem w447256 {F: Type} [Field F] {N: ℕ} {L: List F} {g a: F}
    (hg: g ∈ univImage N L) (ha: a ∈ L) (h0: a ≠ 0) (n: ℤ) :
    g*a^n ∈ univImage (N+n.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨t, rfl⟩ := List.get_of_mem ha
  refine ⟨(e+Pi.single t n: Fin L.length → ℤ), fun s => ?_, ?_⟩
  · have h1 := he s
    have h2: |(Pi.single t n: Fin L.length → ℤ) s| ≤ |n| := by
      rw [Pi.single_apply]; split_ifs <;> simp
    rw [Pi.add_apply, Nat.cast_add, Int.natCast_natAbs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have h3: ∀ s, L.get s^((e+Pi.single t n: Fin L.length → ℤ) s) =
        L.get s^e s*L.get s^(Pi.single t n: Fin L.length → ℤ) s := by
      intro s
      by_cases hs: s = t
      · subst hs; rw [Pi.add_apply, zpow_add₀ h0]
      · simp [hs]
    rw [Finset.prod_congr rfl fun s _ => h3 s, Finset.prod_mul_distrib,
      Finset.prod_eq_single (f := fun s => L.get s^(Pi.single t n: Fin L.length → ℤ) s) t
        (fun s _ hs => by simp [hs]) (by simp)]
    simp
theorem w608030 {F: Type} [Field F] {N M: ℕ} {L: List F} (h: N ≤ M)
    {g: F} (hg: g ∈ univImage N L): g ∈ univImage M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun s => (he s).trans (by exact_mod_cast h), rfl⟩
theorem w007480 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    primrecSucc (a / b) = primrecSucc a - primrecSucc b := by
  rw [div_eq_mul_inv, w348434.w295601 ha (inv_ne_zero hb), w651007 hb]; ring
theorem w354286 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: ∀ k, u k ≠ 0) (w: Valuation F Γ) (δ q: F → F)
    (i: Fin 3)
    (hz: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u))
    (hL110: dEqAdd D w δ (toFunInvFun i u) ≠ 0) (hL12: primrecSucc (dEqAdd D w δ (toFunInvFun i u)) = 0)
    (hNN: ¬ CondSuccCondition D w (toFunInvFun i u) →
      dEqAdd D w δ (toFunInvFun i u) = (smallerPairValuationRatio w (toFunInvFun i u)*Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u))^14)
    (hL85: CondSuccCondition D w (toFunInvFun i u) →
      dEqAdd D w δ (toFunInvFun i u) = (smallerPairValuationRatio w (toFunInvFun i u)*Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u))^6 *
        Arithmetic.LevelSeven.maxNonnegative D w δ (toFunInvFun i u)^8 ∧
      Arithmetic.LevelSeven.maxNonnegative D w δ (toFunInvFun i u) < smallerPairValuationRatio w (toFunInvFun i u)*Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u))
    (hL78: (∃ R: Subalgebra K F, (∀ g ∈ Arithmetic.LevelSeven.algebraMapIdentity u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ primrecSucc (w g)) ∨
      ∀ g ∈ univImageUniv D δ q u, g ≠ 0 → w g ≤ 1 → 0 ≤ primrecSucc (w g)) :
    0 ≤ primrecSucc (smallerPairValuationRatio w (toFunInvFun i u) / Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u)) := by
  have hu' : ∀ k, toFunInvFun i u k ≠ 0 := fun k => hu _
  have hw: ∀ k, w (toFunInvFun i u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (hu' k)
  have hL71: Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hz)
  have hL53: smallerPairValuationRatio w (toFunInvFun i u) ≠ 0 := w561816 w _ hu'
  have hL41: smallerPairValuationRatio w (toFunInvFun i u)*Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u) ≠ 0 := mul_ne_zero hL53 hL71
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun l => w (toFunInvFun i u l))
  have hnA: maxCoordinateValuation w (toFunInvFun i u) = w (toFunInvFun i u k) := hk
  obtain ⟨p, hp⟩ : ∃ p, min (max (w (toFunInvFun i u 0)) (w (toFunInvFun i u 1)))
      (max (w (toFunInvFun i u 2)) (w (toFunInvFun i u 3))) = w (toFunInvFun i u p) := by
    rcases min_choice (max (w (toFunInvFun i u 0)) (w (toFunInvFun i u 1)))
      (max (w (toFunInvFun i u 2)) (w (toFunInvFun i u 3))) with h | h <;> rw [h]
    · rcases max_choice (w (toFunInvFun i u 0)) (w (toFunInvFun i u 1)) with h' | h' <;> rw [h']
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · rcases max_choice (w (toFunInvFun i u 2)) (w (toFunInvFun i u 3)) with h' | h' <;> rw [h']
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
  have hL131: smallerPairValuationRatio w (toFunInvFun i u) = w (toFunInvFun i u p / toFunInvFun i u k) := by
    rw [smallerPairValuationRatio, hp, hnA, map_div₀]
  have hL256: w (toFunInvFun i u p / toFunInvFun i u k) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (hw k)), ← hnA]
    exact Finset.le_sup (f := fun l => w (toFunInvFun i u l)) (Finset.mem_univ p)
  obtain ⟨⟨i1Impl, hL9⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c: Fin 4 × Fin 4 => pp D w (toFunInvFun i u) c.1 c.2)
  have hL116: Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u) = w (toFunInvFun i u i1Impl*toFunInvFun i u hL9 *
      subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u hL9)^7 / toFunInvFun i u k^2) := by
    have e: Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u) = pp D w (toFunInvFun i u) i1Impl hL9 := hij
    rw [e, pp, hnA, map_div₀, map_pow]
  have hom: subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u hL9) ≠ 0 := by
    intro h0; apply hL71; rw [hL116, h0]; simp
  have hL8: 0 ≤ primrecSucc (smallerPairValuationRatio w (toFunInvFun i u)) := by
    rw [hL131]
    rcases hL78 with ⟨R, hb, hc⟩ | hg
    · refine (hc _ ?_).2.2
      rw [div_eq_mul_inv]
      exact R.mul_mem (hb _ (Or.inl ⟨_, rfl⟩)).1 (hb _ (Or.inl ⟨_, rfl⟩)).2
    · exact hg _ (w348434.w067933 D u hu _ _ δ q) (div_ne_zero (hu' p) (hu' k)) hL256
  have hL42: primrecSucc (smallerPairValuationRatio w (toFunInvFun i u)*Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u)) ≤ 0 := by
    by_cases hN: CondSuccCondition D w (toFunInvFun i u)
    · obtain ⟨hR, hlt⟩ := hL85 hN
      have hL25: Arithmetic.LevelSeven.maxNonnegative D w δ (toFunInvFun i u) ≠ 0 := by
        intro h0; apply hL110; rw [hR, h0]; simp
      rw [hR, w348434.w295601 (pow_ne_zero _ hL41) (pow_ne_zero _ hL25), w586990 hL41,
        w586990 hL25] at hL12
      push_cast at hL12
      have hL111: Arithmetic.LevelSeven.maxNonnegative D w δ (toFunInvFun i u) =
          w ((∏ l, toFunInvFun i u l)*Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u)^7*toFunInvFun i u k^3) := by
        rw [Arithmetic.LevelSeven.maxNonnegative, if_pos hN, hnA, ← map_pow, ← Valuation.map_mul]
      have hL213: Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u) ≠ 0 := by
        intro h0; apply hL25; rw [hL111, h0]; simp
      rcases hL78 with ⟨R, hb, hc⟩ | hg
      · have hU: ∀ l, toFunInvFun i u l ∈ R ∧ (toFunInvFun i u l)⁻¹ ∈ R := fun l => hb _ (Or.inl ⟨_, rfl⟩)
        have hS: toFunInvFun i u 0+toFunInvFun i u 1 ∈ R ∧ (toFunInvFun i u 0+toFunInvFun i u 1)⁻¹ ∈ R :=
          hb _ (Or.inr ⟨_, _, rfl⟩)
        have hL6: ∀ a b: F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb' => by
          rw [div_eq_mul_inv]; exact R.mul_mem ha hb'
        have h2: (2: F)⁻¹ ∈ R := by
          have := R.algebraMap_mem ((2: K)⁻¹); rwa [map_inv₀, map_ofNat] at this
        have hg1: toFunInvFun i u 1 / toFunInvFun i u 3 ∈ R := hL6 _ _ (hU 1).1 (hU 3).2
        have hL177: (toFunInvFun i u 1 / toFunInvFun i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact hL6 _ _ (hU 3).1 (hU 1).2
        have hL34: (toFunInvFun i u 0+toFunInvFun i u 1) / toFunInvFun i u 3 ∈ R := hL6 _ _ hS.1 (hU 3).2
        have hL202: ((toFunInvFun i u 0+toFunInvFun i u 1) / toFunInvFun i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact hL6 _ _ (hU 3).1 hS.2
        have hL216: Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u) ∈ R := by
          unfold Arithmetic.LevelSeven.nonnegativeMaxNonnegative Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
          refine hL6 _ _ (R.mul_mem hS.1 (hL6 _ _ (hL6 _ _ (R.sub_mem
            (R.mul_mem (hc _ hg1).2.1 (hc _ hL34).1) (R.mul_mem (hc _ hL34).2.1 (hc _ hg1).1)) ?_)
            h2)) ?_
          · rw [mul_inv]; exact R.mul_mem hL177 hL202
          · rw [mul_inv]; exact R.mul_mem (hU 1).2 (hU 3).2
        have hj: 0 ≤ primrecSucc (Arithmetic.LevelSeven.maxNonnegative D w δ (toFunInvFun i u)) := by
          rw [hL111]
          exact (hc _ (R.mul_mem (R.mul_mem (R.prod_mem fun l _ => (hU l).1) (R.pow_mem hL216 _))
            (R.pow_mem (hU k).1 _))).2.2
        omega
      · have hL: ∀ l, toFunInvFun i u l ∈
            (Arithmetic.LevelSeven.rangeEqTop D δ u ++ (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => Arithmetic.LevelSeven.gamEquiv D δ q (u ∘ σ)) :=
          fun l => List.mem_append_left _ (w348434.w009693 D δ u _)
        have hL204: Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u) ∈
            (Arithmetic.LevelSeven.rangeEqTop D δ u ++ (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => Arithmetic.LevelSeven.gamEquiv D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold Arithmetic.LevelSeven.rangeEqTop
          exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)
        have hL248: subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u hL9) ∈
            (Arithmetic.LevelSeven.rangeEqTop D δ u ++ (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => Arithmetic.LevelSeven.gamEquiv D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold Arithmetic.LevelSeven.rangeEqTop
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨(swap 1 i.succ) i1Impl, List.mem_finRange _, ?_⟩))
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_ofFn.2 ⟨(swap 1 i.succ) hL9, rfl⟩))
        have h1: (1: F) ∈ univImage 0
            (Arithmetic.LevelSeven.rangeEqTop D δ u ++ (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => Arithmetic.LevelSeven.gamEquiv D δ q (u ∘ σ)) :=
          ⟨0, fun s => by simp, by simp⟩
        have hm0 := w447256 h1 (hL 0) (hu' 0) 1
        have hm1 := w447256 hm0 (hL 1) (hu' 1) 1
        have hL46 := w447256 hm1 (hL 2) (hu' 2) 1
        have hL164 := w447256 hL46 (hL 3) (hu' 3) 1
        have hL93 := w447256 hL164 hL204 hL213 7
        have hL196 := w447256 hL93 (hL k) (hu' k) 6
        have hL254 := w447256 hL196 (hL p) (hu' p) (-1)
        have hL185 := w447256 hL254 (hL i1Impl) (hu' i1Impl) (-1)
        have hL236 := w447256 hL185 (hL hL9) (hu' hL9) (-1)
        have hm := w447256 hL236 hL248 hom (-7)
        have hL93 := w608030 (M := 400) (by norm_num) hm
        have heq: (1: F)*toFunInvFun i u 0^(1: ℤ)*toFunInvFun i u 1^(1: ℤ)*toFunInvFun i u 2^(1: ℤ) *
            toFunInvFun i u 3^(1: ℤ)*Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u)^(7: ℤ) *
            toFunInvFun i u k^(6: ℤ)*toFunInvFun i u p^(-1: ℤ)*toFunInvFun i u i1Impl^(-1: ℤ) *
            toFunInvFun i u hL9^(-1: ℤ)*subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u hL9)^(-7: ℤ) =
            ((∏ l, toFunInvFun i u l)*Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u)^7*toFunInvFun i u k^3) /
            (toFunInvFun i u p / toFunInvFun i u k*(toFunInvFun i u i1Impl*toFunInvFun i u hL9 *
              subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u hL9)^7 / toFunInvFun i u k^2)) := by
          rw [Fin.prod_univ_four]
          have := hu' 0; have := hu' 1; have := hu' 2; have := hu' 3; have := hu' k
          have := hu' p; have := hu' i1Impl; have := hu' hL9
          simp only [zpow_neg, zpow_ofNat]
          field_simp
        have hL77: w (((∏ l, toFunInvFun i u l)*Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u)^7*toFunInvFun i u k^3) /
            (toFunInvFun i u p / toFunInvFun i u k*(toFunInvFun i u i1Impl*toFunInvFun i u hL9 *
              subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u hL9)^7 / toFunInvFun i u k^2))) =
            Arithmetic.LevelSeven.maxNonnegative D w δ (toFunInvFun i u) / (smallerPairValuationRatio w (toFunInvFun i u)*Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u)) := by
          rw [map_div₀, ← hL111, Valuation.map_mul, ← hL131, ← hL116]
        have hL66 := hlt
        rw [← div_lt_one₀ (zero_lt_iff.2 hL41), ← hL77] at hL66
        have hg0: ((∏ l, toFunInvFun i u l)*Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u)^7*toFunInvFun i u k^3) /
            (toFunInvFun i u p / toFunInvFun i u k*(toFunInvFun i u i1Impl*toFunInvFun i u hL9 *
              subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u hL9)^7 / toFunInvFun i u k^2)) ≠ 0 := by
          intro h0; rw [h0, map_zero] at hL77; exact div_ne_zero hL25 hL41 hL77.symm
        have hL20 := hg _ (by rw [← heq]; exact hL93) hg0 hL66.le
        rw [hL77, w007480 hL25 hL41] at hL20
        omega
    · have hR := hNN hN
      rw [hR, w586990 hL41] at hL12
      push_cast at hL12
      omega
  rw [w007480 hL53 hL71]
  rw [w348434.w295601 hL53 hL71] at hL42
  omega
theorem w777026 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (σ: Perm (Fin 4)) (x: C.V)
    (d: (C.S x).Dir) (hd: ¬ ∃ e', C.Edge ⟨x, d⟩ e')
    (hL2: SubmoduleCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u)
    (hz: Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S x).w d) (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) u) :
    0 ≤ primrecSucc (smallerPairValuationRatio ((C.S x).w d) (u ∘ σ) / Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) (u ∘ σ)) := by
  obtain ⟨-, w607907, -, -, -, w664087⟩ := hG.1
  have hu: ∀ k, u k ≠ 0 := hL0.ne
  have w503105: (C.S x).w d 2 < 1 := by
    have h := w348434.w101069 (C.S x) d (g := (2: F)) (h := 1)
      (by simpa using (C.S x).small)
    simpa using h
  obtain ⟨i, a, b, c, hσ⟩ := w870941 σ
  obtain ⟨hL209, w711125⟩ := w618890 D ((C.S x).w d) (toFunInvFun i u) a b c
  have hcomp: u ∘ ⇑σ = toFunInvFun i u ∘ ⇑((if a then swap 0 1 else 1)*(if b then swap 2 3 else 1) *
      (if c then swap 0 2*swap 1 3 else 1): Perm (Fin 4)) := by
    rw [hσ, Perm.coe_mul]; rfl
  have hτ: toFunInvFun i u = u ∘ ⇑(swap 1 i.succ: Perm (Fin 4)) := rfl
  have hL200: Arithmetic.LevelSeven.SubMatrixRelEqCases D (toFunInvFun i u) := by
    rw [hτ]; exact w853234 hL0 _
  have hL190: Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) (toFunInvFun i u) = Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) u := by
    rw [hτ]; exact w333695 D _ u _
  have hS := w607907 K F D u hL0 ((C.S x).w d) ((C.S x).δ d) (C.q x d) w503105 ((C.S x).ap d)
    (C.frob x d)
  have hL31: dEqAdd D ((C.S x).w d) ((C.S x).δ d) (toFunInvFun i u) = dEqAdd D ((C.S x).w d) ((C.S x).δ d) u := by
    rw [hτ]; exact hS.2.1 _
  have hz' : Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S x).w d) (toFunInvFun i u) <
      Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) (toFunInvFun i u) := by
    rw [hL190, ← w711125, ← hcomp]; exact hz
  have hL169: SubmoduleCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (toFunInvFun i u) :=
    w120969 hL2 (swap 1 i.succ) (hS.2.1 _)
  obtain ⟨-, hNN, hL85⟩ := w664087 K F D (toFunInvFun i u) hL200 _ _ _ w503105 ((C.S x).ap d) (C.frob x d)
    hL169 hz'
  have hL12: primrecSucc (dEqAdd D ((C.S x).w d) ((C.S x).δ d) (toFunInvFun i u)) = 0 := by
    rw [hL31]; exact (hT.2 x).1 d
  have hL110: dEqAdd D ((C.S x).w d) ((C.S x).δ d) (toFunInvFun i u) ≠ 0 := by rw [hL31]; exact hS.1
  have hL78: (∃ R: Subalgebra K F, (∀ g ∈ Arithmetic.LevelSeven.algebraMapIdentity u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ d g ∈ R ∧ 0 ≤ primrecSucc ((C.S x).w d g)) ∨
      ∀ g ∈ univImageUniv D ((C.S x).δ d) (C.q x d) u, g ≠ 0 → (C.S x).w d g ≤ 1 →
        0 ≤ primrecSucc ((C.S x).w d g) := by
    rcases C.kinds x d with hE | ⟨R, hb, hc⟩ | ⟨v, w573381, -, -, -, hL40⟩
    · exact absurd hE hd
    · exact .inl ⟨R, fun g hg => hb g (hB hg),
        fun g hg => ⟨(hc g hg).1, (hc g hg).2.1, (hc g hg).2.2.2⟩⟩
    · refine .inr fun g hg hg0 hle => ?_
      obtain ⟨h1, h2⟩ := hL40 g hg
      have hL260: v g ≠ 0 := (Valuation.ne_zero_iff _).2 hg0
      have hv1 := h2 hle
      rw [h1]
      rw [w348434.multiplicativeIff hL260 one_ne_zero] at hv1
      rcases hv1 with h | ⟨-, h⟩
      · rw [w573381.1 g, w348434.valueEqZero_15] at h; exact absurd h (lt_irrefl _)
      · rwa [w348434.normRightCongrRight] at h
  have hL191 := w354286 D u hu ((C.S x).w d) ((C.S x).δ d) (C.q x d) i hz'
    hL110 hL12 (fun h => (hNN h).2) (fun h => ⟨(hL85 h).1, (hL85 h).2.1⟩) hL78
  rw [hcomp, hL209, w333695]
  exact hL191
theorem w224969 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w149146 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Valuation F Γ) (a: Fin 4 → F) (ha: ∀ k, a k ≠ 0)
    (k l: Fin 4) :
    pp D v a k l = v (a k)*v (a l)*v (subringIdentity D (a k) - subringIdentity D (a l))^7 / maxCoordinateValuation v a^2 := by
  unfold pp
  rw [w224969 D (ha k) (ha l), Valuation.map_mul, Valuation.map_mul,
    Valuation.map_pow]
theorem w770962 {F: Type} [Field F] (v: Valuation F Γ) (a: Fin 4 → F) :
    maxCoordinateValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
theorem w628882 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Valuation F Γ) (a: Fin 4 → F) (ha: ∀ k, a k ≠ 0)
    (h1: v (subringIdentity D (a 2) - subringIdentity D (a 3)) < v (subringIdentity D (a 1) - subringIdentity D (a 3)))
    (h2: v (subringIdentity D (a 0) - subringIdentity D (a 1)) < v (subringIdentity D (a 1) - subringIdentity D (a 3)))
    (h3: v (a 0*a 1*(subringIdentity D (a 0) - subringIdentity D (a 1))^7) <
      v (a 1*a 3*(subringIdentity D (a 1) - subringIdentity D (a 3))^7))
    (h4: v (a 2*a 3*(subringIdentity D (a 2) - subringIdentity D (a 3))^7) <
      v (a 1*a 3*(subringIdentity D (a 1) - subringIdentity D (a 3))^7)) :
    Arithmetic.LevelSeven.maxWronskianRatio D v a = smallerPairValuationRatio v a*v (subringIdentity D (a 1) - subringIdentity D (a 3))^7 := by
  obtain ⟨m, hm⟩ : ∃ m, v (subringIdentity D (a 1) - subringIdentity D (a 3)) = m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, max (v (a 0)) (v (a 1)) = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, max (v (a 2)) (v (a 3)) = Q := ⟨_, rfl⟩
  have hN: maxCoordinateValuation v a = max P Q := by rw [w770962, hP, hQ]
  have hL183: Q ≠ 0 := by
    rw [← hQ]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (ha 2)))
      (le_max_left _ _))
  have hL228: max P Q ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hL183) (le_max_right _ _))
  have hL13: maxCoordinateValuation v a ≠ 0 := by rw [hN]; exact hL228
  have hL55: v (subringIdentity D (a 1) - subringIdentity D (a 2)) = m := by
    rw [show subringIdentity D (a 1) - subringIdentity D (a 2) = (subringIdentity D (a 1) - subringIdentity D (a 3)) - (subringIdentity D (a 2) - subringIdentity D (a 3))
      by ring, Valuation.map_sub_eq_of_lt_left v h1, hm]
  have hL92: v (subringIdentity D (a 0) - subringIdentity D (a 3)) = m := by
    rw [show subringIdentity D (a 0) - subringIdentity D (a 3) = (subringIdentity D (a 0) - subringIdentity D (a 1))+(subringIdentity D (a 1) - subringIdentity D (a 3))
      by ring, Valuation.map_add_eq_of_lt_right v h2, hm]
  have hL87: v (subringIdentity D (a 0) - subringIdentity D (a 2)) = m := by
    rw [show subringIdentity D (a 0) - subringIdentity D (a 2) = (subringIdentity D (a 0) - subringIdentity D (a 1))+(subringIdentity D (a 1) - subringIdentity D (a 2))
      by ring, Valuation.map_add_eq_of_lt_right v (by rw [hL55, ← hm]; exact h2), hL55]
  have hL255: v (subringIdentity D (a 2) - subringIdentity D (a 0)) = m := by rw [Valuation.map_sub_swap, hL87]
  have hL194: v (subringIdentity D (a 3) - subringIdentity D (a 0)) = m := by rw [Valuation.map_sub_swap, hL92]
  have hL233: v (subringIdentity D (a 2) - subringIdentity D (a 1)) = m := by rw [Valuation.map_sub_swap, hL55]
  have hL222: v (subringIdentity D (a 3) - subringIdentity D (a 1)) = m := by rw [Valuation.map_sub_swap, hm]
  have hL179: v (subringIdentity D (a 1) - subringIdentity D (a 0)) = v (subringIdentity D (a 0) - subringIdentity D (a 1)) :=
    Valuation.map_sub_swap _ _ _
  have hL245: v (subringIdentity D (a 3) - subringIdentity D (a 2)) = v (subringIdentity D (a 2) - subringIdentity D (a 3)) :=
    Valuation.map_sub_swap _ _ _
  simp only [Valuation.map_mul, Valuation.map_pow, hm] at h3 h4
  have p0: v (a 0) ≤ P := hP ▸ le_max_left _ _
  have p1: v (a 1) ≤ P := hP ▸ le_max_right _ _
  have hL59: v (a 2) ≤ Q := hQ ▸ le_max_left _ _
  have hL97: v (a 3) ≤ Q := hQ ▸ le_max_right _ _
  have h13: v (a 1)*v (a 3)*m^7 ≤ P*Q*m^7 := mul_le_mul' (mul_le_mul' p1 hL97) le_rfl
  have hX: ∀ k l: Fin 4,
      v (a k)*v (a l)*v (subringIdentity D (a k) - subringIdentity D (a l))^7 ≤ P*Q*m^7 := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le)
      | exact (h3.trans_le h13).le
      | (rw [hL179, mul_comm (v (a 1))]; exact (h3.trans_le h13).le)
      | exact (h4.trans_le h13).le
      | (rw [hL245, mul_comm (v (a 3))]; exact (h4.trans_le h13).le)
      | (rw [hL87]; exact mul_le_mul' (mul_le_mul' p0 hL59) le_rfl)
      | (rw [hL92]; exact mul_le_mul' (mul_le_mul' p0 hL97) le_rfl)
      | (rw [hL55]; exact mul_le_mul' (mul_le_mul' p1 hL59) le_rfl)
      | (rw [hm]; exact h13)
      | (rw [hL255, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p0 hL59) le_rfl)
      | (rw [hL194, mul_comm (v (a 3))]; exact mul_le_mul' (mul_le_mul' p0 hL97) le_rfl)
      | (rw [hL233, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p1 hL59) le_rfl)
      | (rw [hL222, mul_comm (v (a 3))]; exact h13)
  have hL8: smallerPairValuationRatio v a*m^7 = P*Q*m^7 / maxCoordinateValuation v a^2 := by
    unfold smallerPairValuationRatio
    rw [hP, hQ, hN, ← min_mul_max P Q]
    field_simp
  rw [hm, hL8]
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w149146 D v a ha]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hL13))).2 (hX c.1 c.2)
  · rcases max_choice (v (a 0)) (v (a 1)) with hi | hi <;> rw [hP] at hi <;>
    rcases max_choice (v (a 2)) (v (a 3)) with hj | hj <;> rw [hQ] at hj
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 2): Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 2
      rw [w149146 D v a ha, hL87, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 3): Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 3
      rw [w149146 D v a ha, hL92, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 2): Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 2
      rw [w149146 D v a ha, hL55, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 3): Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 3
      rw [w149146 D v a ha, hm, ← hi, ← hj]
theorem w954566 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Valuation F Γ) (a: Fin 4 → F) (ha: ∀ k, a k ≠ 0)
    (hL4: v (a 0) = v (a 1)) (hL15: v (a 0) < maxCoordinateValuation v a) (h2: v (a 2) = maxCoordinateValuation v a)
    (h3: v (a 3) = maxCoordinateValuation v a)
    (ht: Arithmetic.LevelSeven.pairedWronskianRatio D v a < smallerPairValuationRatio v a^2*Arithmetic.LevelSeven.maxWronskianRatio D v a) :
    v (subringIdentity D (a 2) - subringIdentity D (a 3)) < v (subringIdentity D (a 1) - subringIdentity D (a 3)) ∧
    v (subringIdentity D (a 0) - subringIdentity D (a 1)) < v (subringIdentity D (a 1) - subringIdentity D (a 3)) ∧
    v (a 0*a 1*(subringIdentity D (a 0) - subringIdentity D (a 1))^7) <
      v (a 1*a 3*(subringIdentity D (a 1) - subringIdentity D (a 3))^7) ∧
    v (a 2*a 3*(subringIdentity D (a 2) - subringIdentity D (a 3))^7) <
      v (a 1*a 3*(subringIdentity D (a 1) - subringIdentity D (a 3))^7) := by
  have hpp := w149146 D v a ha
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation v a = N := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, v (a 0) = s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, v (subringIdentity D (a 1) - subringIdentity D (a 3)) = B := ⟨_, rfl⟩
  obtain ⟨hL26, hL33⟩ : ∃ E, v (subringIdentity D (a 0) - subringIdentity D (a 1)) = E := ⟨_, rfl⟩
  obtain ⟨E2, hL65⟩ : ∃ E, v (subringIdentity D (a 2) - subringIdentity D (a 3)) = E := ⟨_, rfl⟩
  rw [hN] at hL15 h2 h3 hpp
  rw [hs] at hL4 hL15
  have hL13: N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff v).2 (ha 2)
  have hs0: s ≠ 0 := by rw [← hs]; exact (Valuation.ne_zero_iff v).2 (ha 0)
  have hL181: 0 < N := zero_lt_iff.2 hL13
  have hL8: smallerPairValuationRatio v a = s / N := by
    unfold smallerPairValuationRatio
    rw [hs, ← hL4, h2, h3, max_self, max_self, min_eq_left hL15.le, hN]
  have hr1: s / N ≤ 1 := (div_le_one₀ hL181).2 hL15.le
  have hL176: pp D v a 0 1 = (s / N)^2*hL26^7 := by
    rw [hpp, hs, ← hL4, hL33]; field_simp
  have hL167: pp D v a 1 0 = pp D v a 0 1 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 1))]
  have hL259: pp D v a 2 3 = E2^7 := by
    rw [hpp, h2, h3, hL65]; field_simp
  have hL261: pp D v a 3 2 = pp D v a 2 3 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 3))]
  obtain ⟨μ, hμ⟩ : ∃ μ, max B (max hL26 E2) = μ := ⟨_, rfl⟩
  have hL99: B ≤ μ := hμ ▸ le_max_left _ _
  have hL129: hL26 ≤ μ := hμ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hL172: E2 ≤ μ := hμ ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hL102: v (subringIdentity D (a 1) - subringIdentity D (a 2)) ≤ μ := by
    rw [show subringIdentity D (a 1) - subringIdentity D (a 2) = (subringIdentity D (a 1) - subringIdentity D (a 3)) - (subringIdentity D (a 2) - subringIdentity D (a 3))
      by ring]
    exact (Valuation.map_sub v _ _).trans (max_le (hB ▸ hL99) (hL65 ▸ hL172))
  have hL117: v (subringIdentity D (a 0) - subringIdentity D (a 3)) ≤ μ := by
    rw [show subringIdentity D (a 0) - subringIdentity D (a 3) = (subringIdentity D (a 0) - subringIdentity D (a 1))+(subringIdentity D (a 1) - subringIdentity D (a 3))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (hL33 ▸ hL129) (hB ▸ hL99))
  have hL142: v (subringIdentity D (a 0) - subringIdentity D (a 2)) ≤ μ := by
    rw [show subringIdentity D (a 0) - subringIdentity D (a 2) = (subringIdentity D (a 0) - subringIdentity D (a 1))+(subringIdentity D (a 1) - subringIdentity D (a 2))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (hL33 ▸ hL129) hL102)
  have hL145: v (subringIdentity D (a 1) - subringIdentity D (a 3)) ≤ μ := hB ▸ hL99
  have cr: ∀ k l: Fin 4, v (a k)*v (a l) = s*N →
      pp D v a k l = s / N*v (subringIdentity D (a k) - subringIdentity D (a l))^7 := by
    intro k l e
    rw [hpp, e]; field_simp
  have hL43: ∀ k l: Fin 4, v (subringIdentity D (a k) - subringIdentity D (a l)) ≤ μ → v (a k)*v (a l) = s*N →
      pp D v a k l ≤ max (Arithmetic.LevelSeven.pairedWronskianRatio D v a) (s / N*μ^7) := by
    intro k l z e
    rw [cr k l e]
    exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left' z 7))
  have hL83: ∀ k l: Fin 4, v (subringIdentity D (a l) - subringIdentity D (a k)) ≤ μ → v (a l)*v (a k) = s*N →
      pp D v a k l ≤ max (Arithmetic.LevelSeven.pairedWronskianRatio D v a) (s / N*μ^7) := by
    intro k l z e
    exact hL43 k l (by rw [Valuation.map_sub_swap]; exact z) (by rw [mul_comm]; exact e)
  have hL134: v (a 0)*v (a 2) = s*N := by rw [hs, h2]
  have hL156: v (a 0)*v (a 3) = s*N := by rw [hs, h3]
  have hL153: v (a 1)*v (a 2) = s*N := by rw [← hL4, h2]
  have hL139: v (a 1)*v (a 3) = s*N := by rw [← hL4, h3]
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D v a ≤ max (Arithmetic.LevelSeven.pairedWronskianRatio D v a) (s / N*μ^7) := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨k, l⟩ := c
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [hpp, sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero, zero_div]
         exact zero_le)
      | exact le_max_of_le_left (le_max_left _ _)
      | (rw [hL167]; exact le_max_of_le_left (le_max_left _ _))
      | exact le_max_of_le_left (le_max_right _ _)
      | (rw [hL261]; exact le_max_of_le_left (le_max_right _ _))
      | exact hL43 0 2 hL142 hL134
      | exact hL43 0 3 hL117 hL156
      | exact hL43 1 2 hL102 hL153
      | exact hL43 1 3 hL145 hL139
      | exact hL83 2 0 hL142 hL134
      | exact hL83 3 0 hL117 hL156
      | exact hL83 2 1 hL102 hL153
      | exact hL83 3 1 hL145 hL139
  have hsq: (s / N)^2 ≤ 1 := pow_le_one₀ zero_le hr1
  have hL237: Arithmetic.LevelSeven.pairedWronskianRatio D v a < Arithmetic.LevelSeven.maxWronskianRatio D v a :=
    ht.trans_le (by rw [hL8]; exact mul_le_of_le_one_left zero_le hsq)
  have hL262: Arithmetic.LevelSeven.maxWronskianRatio D v a ≤ s / N*μ^7 := by
    rcases le_max_iff.1 hep with h | h
    · exact absurd (hL237.trans_le h) (lt_irrefl _)
    · exact h
  have hnn: Arithmetic.LevelSeven.pairedWronskianRatio D v a < (s / N)^2*(s / N*μ^7) := by
    calc Arithmetic.LevelSeven.pairedWronskianRatio D v a < smallerPairValuationRatio v a^2*Arithmetic.LevelSeven.maxWronskianRatio D v a := ht
      _ ≤ (s / N)^2*(s / N*μ^7) := by rw [hL8]; exact mul_le_mul' le_rfl hL262
  have h23: E2^7 < (s / N)^2*(s / N*μ^7) := by
    rw [← hL259]; exact (le_max_right _ _).trans_lt hnn
  have hL253: (s / N)^2*hL26^7 < (s / N)^2*(s / N*μ^7) := by
    rw [← hL176]; exact (le_max_left _ _).trans_lt hnn
  have hL201: hL26^7 < s / N*μ^7 := lt_of_mul_lt_mul_left' hL253
  have hL104: E2^7 < s / N*μ^7 :=
    h23.trans_le (mul_le_of_le_one_left zero_le hsq)
  have hL70: hL26 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (hL201.trans_le (mul_le_of_le_one_left zero_le hr1))
  have hL107: E2 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (hL104.trans_le (mul_le_of_le_one_left zero_le hr1))
  have hμB: μ = B := by
    rcases le_total B (max hL26 E2) with h | h
    · have hm: max hL26 E2 < μ := max_lt hL70 hL107
      rw [← hμ, max_eq_right h] at hm
      exact absurd hm (lt_irrefl _)
    · rw [← hμ, max_eq_left h]
  rw [hμB] at hL70 hL107 hL104
  refine ⟨by rw [hL65, hB]; exact hL107, by rw [hL33, hB]; exact hL70, ?_, ?_⟩
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [hs, ← hL4, hL33, h3, hB]
    calc s*s*hL26^7 < s*s*B^7 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hL70 zero_le (by norm_num))
            (zero_lt_iff.2 (mul_ne_zero hs0 hs0))
      _ ≤ s*N*B^7 := mul_le_mul' (mul_le_mul' le_rfl hL15.le) le_rfl
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [hL65, h2, h3, ← hL4, hB]
    calc N*N*E2^7 < N*N*(s / N*B^7) :=
          mul_lt_mul_of_pos_left hL104 (zero_lt_iff.2 (mul_ne_zero hL13 hL13))
      _ = s*N*B^7 := by field_simp
theorem w810233 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4))
    (ht: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < smallerPairValuationRatio S.finsuppStrictBound (u ∘ σ)^2*Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (u ∘ σ))
    (hx: w806043 K S.finsuppStrictBound u σ) (d: S.Dir) :
    Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) (u ∘ σ) = smallerPairValuationRatio (S.w d) (u ∘ σ)*S.w d (subringIdentity D (u (σ 1) / u (σ 3)))^7 := by
  have ha: ∀ k, (u ∘ σ) k ≠ 0 := fun k => hL0.ne (σ k)
  obtain ⟨h2, h3, -⟩ := w104051 D u hL0 S.finsuppStrictBound σ hx
  obtain ⟨hL4, hL15, -⟩ := hx
  have hn: maxCoordinateValuation S.finsuppStrictBound (u ∘ σ) = maxCoordinateValuation S.finsuppStrictBound u := w388916 S.finsuppStrictBound u σ
  obtain ⟨c1, c2, hL36, w905775⟩ := w954566 D S.finsuppStrictBound (u ∘ σ) ha hL4
    (by rw [hn]; exact hL15) (by rw [hn]; exact h2) (by rw [hn]; exact h3) ht
  rw [w224969 D (hL0.ne (σ 1)) (hL0.ne (σ 3))]
  exact w628882 D (S.w d) (u ∘ σ) ha (w101069 S d c1) (w101069 S d c2)
    (w101069 S d hL36) (w101069 S d w905775)
end w464482
theorem w464482 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x: C.V) (hx: w806043 K (C.S x).finsuppStrictBound u σ) :
    ∀ d, primrecSucc ((C.S x).w d ((u (σ 0)+u (σ 1)) / u (σ 3))) = 0 := by
  have hu: ∀ k, u k ≠ 0 := hL0.ne
  have ha: ∀ k, (u ∘ σ) k ≠ 0 := fun k => hL0.ne (σ k)
  have ht: ∀ y: C.V, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound (u ∘ σ) <
      smallerPairValuationRatio (C.S y).finsuppStrictBound (u ∘ σ)^2*Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound (u ∘ σ) := fun y => by
    obtain ⟨q0, hq, hl⟩ := hL2 y
    exact w464482.w912766 hG u hL0 (C.S y).finsuppStrictBound (C.S y).δ0 q0
      (by simpa using (C.S y).small) (C.S y).subgroupEquivIdentity hq hl σ (hz y)
  choose g hg0 w783857 using fun y => w464482.w136589 (C.S y) (u ∘ σ) ha (ht y)
  have key: ∀ (w: Valuation F Γ) (i j: Fin 4), w464482.v692232 D w (u ∘ σ) i j →
      smallerPairValuationRatio w (u ∘ σ) / Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = w ((subringIdentity D ((u ∘ σ) i / (u ∘ σ) j)^7)⁻¹) := by
    intro w i j h
    rw [w464482.w254198 D w (u ∘ σ) ha i j h, map_inv₀, map_pow,
      div_mul_eq_div_div, div_self (w464482.w561816 w _ ha), one_div]
  let val: (Σ y, (C.S y).Dir) → Γ := fun e =>
    smallerPairValuationRatio ((C.S e.1).w e.2) (u ∘ σ) / Arithmetic.LevelSeven.maxWronskianRatio D ((C.S e.1).w e.2) (u ∘ σ)
  have hL51: ∀ y, (g y^7)⁻¹ ≠ 0 := fun y => inv_ne_zero (pow_ne_zero _ (hg0 y))
  have hL38: ∀ y d, val ⟨y, d⟩ = (C.S y).w d ((g y^7)⁻¹) := by
    intro y d
    obtain ⟨i, j, hc, he⟩ := w783857 y d
    show smallerPairValuationRatio ((C.S y).w d) (u ∘ σ) / Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) (u ∘ σ) = _
    rw [key _ i j hc, map_inv₀, map_pow, he, map_inv₀, map_pow]
  have h1: ∀ y d, val ⟨y, d⟩ ≠ 0 → (fun _: ℝ => True) (logLeNatAbs (val ⟨y, d⟩)) →
      (∀ d', val ⟨y, d'⟩ ≠ 0 ∧ logLeNatAbs (val ⟨y, d'⟩) = logLeNatAbs (val ⟨y, d⟩)) ∧
      ((∀ d', 0 ≤ primrecSucc (val ⟨y, d'⟩)) → ∀ d', primrecSucc (val ⟨y, d'⟩) = 0) := by
    intro y d _ _
    refine ⟨fun d' => ⟨?_, ?_⟩, fun hpos d' => ?_⟩
    · rw [hL38]; exact (Valuation.ne_zero_iff _).2 (hL51 y)
    · rw [hL38, hL38, (C.S y).size, (C.S y).size]
    · rw [hL38]
      exact w464482.w091661 (f := fun d'' => primrecSucc ((C.S y).w d'' ((g y^7)⁻¹)))
        ((C.S y).fin _) (fun d'' => by have := hpos d''; rwa [hL38] at this)
        (le_of_eq ((C.S y).sum _)) d'
  have h2: ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l: ℝ, 0 < l ∧
      logLeNatAbs (val e') = logLeNatAbs (val e) - l*primrecSucc (val e) := by
    intro e e' he _
    obtain ⟨i, j, hc, he1⟩ := w783857 e.1 e.2
    have hom: subringIdentity D (u (σ i) / u (σ j)) ≠ 0 := by
      intro h0
      apply hg0 e.1
      rw [← Valuation.zero_iff ((C.S e.1).w e.2), ← he1]
      show (C.S e.1).w e.2 (subringIdentity D (u (σ i) / u (σ j))) = 0
      rw [h0, Valuation.map_zero]
    have hc' := w464482.w968189 u hu C σ he i j hc hom
    have hL187: val e = (C.S e.1).w e.2 ((subringIdentity D (u (σ i) / u (σ j))^7)⁻¹) := key _ i j hc
    have ve' : val e' = (C.S e'.1).w e'.2 ((subringIdentity D (u (σ i) / u (σ j))^7)⁻¹) := key _ i j hc'
    obtain ⟨-, -, l, hl, hT'⟩ := C.edge e e' he
    have hlg := (hT' _ (w464482.w710519 D u (σ i) (σ j) _ _)).2.1
    have n1: (C.S e.1).w e.2 (subringIdentity D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    have w570428: (C.S e'.1).w e'.2 (subringIdentity D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    refine ⟨by rw [ve']; exact (Valuation.ne_zero_iff _).2 (inv_ne_zero (pow_ne_zero _ hom)), l, hl, ?_⟩
    rw [hL187, ve', map_inv₀, map_inv₀, map_pow, map_pow, w464482.w592753 (pow_ne_zero _ n1),
      w464482.w592753 (pow_ne_zero _ w570428), w464482.w651007 (pow_ne_zero _ n1),
      w464482.w269595 n1, w464482.w269595 w570428, w464482.w586990 n1, hlg]
    push_cast; ring
  have h3: ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (val e) := by
    intro e
    by_cases hE: ∃ e', C.Edge e e'
    · exact .inl hE
    · exact .inr (w464482.w777026 hG K F D u hL0 hL3 B hB C hT σ e.1 e.2 hE
        (w464482.w836904 hG K F D u hL0 B C hT e.1 e.2)
        (w464482.w049962 (C.S e.1) u σ (hz e.1) e.2))
  obtain ⟨d0⟩ := w464482.w547232 C hL0 hB x
  obtain ⟨Y, hL24, w691647, hY⟩ := w464482.w073671 C val (fun _ => True) (fun _ _ _ _ => trivial)
    h1 h2 h3 (e0 := ⟨x, d0⟩) (by rw [hL38]; exact (Valuation.ne_zero_iff _).2 (hL51 x)) trivial
  intro d
  have hH := w464482.w810233 (C.S x) u hL0 σ (ht x) hx d
  have hL224: val ⟨x, d⟩ = ((C.S x).w d (subringIdentity D (u (σ 1) / u (σ 3)))^7)⁻¹ := by
    show smallerPairValuationRatio ((C.S x).w d) (u ∘ σ) / Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) (u ∘ σ) = _
    rw [hH, div_mul_eq_div_div, div_self (w464482.w561816 _ _ ha), one_div]
  have hL61 := hY ⟨x, d⟩
  rw [hL224] at hL61
  have ho: (C.S x).w d (subringIdentity D (u (σ 1) / u (σ 3))) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), inv_zero] at hL61; exact hL24 hL61.symm
  have hL20: primrecSucc ((C.S x).w d (subringIdentity D (u (σ 1) / u (σ 3)))) = 0 := by
    have := congrArg primrecSucc hL61
    rw [w691647, w464482.w651007 (pow_ne_zero _ ho), w464482.w586990 ho] at this
    omega
  have hL126: (C.S x).w d ((u (σ 0)+u (σ 1)) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hL0.off _ _ (σ.injective.ne (by decide))) (hL0.ne _))
  have hA := w638998 hG K F D u hL0 B C hT σ hz hL2 x hx d
  rw [Valuation.map_mul, map_pow, map_pow, w295601 (pow_ne_zero _ ho) (pow_ne_zero _ hL126),
    w464482.w586990 ho, w464482.w586990 hL126, hL20] at hA
  omega
theorem w058249 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (σ: Perm (Fin 4))
    (hx: w806043 K S.finsuppStrictBound u σ) (hL1: K)
    (hka: S.finsuppStrictBound ((u (σ 0)+u (σ 1)) / (algebraMap K F hL1*u (σ 3)) - 1) < 1) (d: S.Dir) :
    primrecSucc (S.w d (u (σ 0) / (algebraMap K F hL1*u (σ 3)) - 1)) = primrecSucc (S.w d (u (σ 1) / u (σ 3))) := by
  obtain ⟨hg1, -⟩ := w560397 D u hL0 S.finsuppStrictBound σ hx hL1 hka
  have hL79: hL1 ≠ 0 := by
    rintro rfl
    rw [RingHom.map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have hL28: algebraMap K F hL1 ≠ 0 := (map_ne_zero _).2 hL79
  have hu3: u (σ 3) ≠ 0 := hL0.ne (σ 3)
  have hu0: u (σ 0) ≠ 0 := hL0.ne (σ 0)
  have hu1: u (σ 1) ≠ 0 := hL0.ne (σ 1)
  have h1: S.finsuppStrictBound (u (σ 1) / (algebraMap K F hL1*u (σ 3))) = 1 := by
    rw [map_div₀] at hg1 ⊢; rw [← hx.1]; exact hg1
  have e: u (σ 0) / (algebraMap K F hL1*u (σ 3)) - 1 =
      -(u (σ 1) / (algebraMap K F hL1*u (σ 3))) +
        ((u (σ 0)+u (σ 1)) / (algebraMap K F hL1*u (σ 3)) - 1) := by
    field_simp; ring
  have hlt: S.w d ((u (σ 0)+u (σ 1)) / (algebraMap K F hL1*u (σ 3)) - 1) <
      S.w d (-(u (σ 1) / (algebraMap K F hL1*u (σ 3)))) := by
    refine w101069 S d ?_
    rw [Valuation.map_neg, h1]; exact hka
  have e2: u (σ 1) / (algebraMap K F hL1*u (σ 3)) =
      u (σ 1) / u (σ 3)*algebraMap K F hL1⁻¹ := by
    rw [map_inv₀]; field_simp
  have hn1: S.w d (u (σ 1) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero hu1 hu3)
  have hn2: S.w d (algebraMap K F hL1⁻¹) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (inv_ne_zero hL79))
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg, e2, Valuation.map_mul,
    w295601 hn1 hn2, S.const, add_zero]
end w348434
end w768261
end Arithmetic.LevelSeven
end
end

/- P.M41015 · DirectionalValuations.Below -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w768261
namespace w348434
theorem w393744 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (σ: Perm (Fin 4))
    (hx: w806043 K S.finsuppStrictBound u σ) (d: S.Dir) :
    primrecSucc (S.w d (u (σ 0) / u (σ 2))) = primrecSucc (S.w d (u (σ 0) / u (σ 3))) := by
  obtain ⟨h2, h3, hL4⟩ := w104051 D u hL0 S.finsuppStrictBound σ hx
  have hs: u (σ 0)+u (σ 1)+u (σ 2)+u (σ 3) = 0 := by
    have h := hL0.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  have w570428: u (σ 2) ≠ 0 := hL0.ne _
  have hL163: u (σ 3) ≠ 0 := hL0.ne _
  have e: u (σ 2) / u (σ 3) = -1 + -((u (σ 0)+u (σ 1)) / u (σ 3)) := by
    field_simp
    linear_combination hs
  have hL95: S.finsuppStrictBound (-((u (σ 0)+u (σ 1)) / u (σ 3))) < S.finsuppStrictBound (-1) := by
    rw [Valuation.map_neg, Valuation.map_neg, Valuation.map_one, map_div₀, hL4, h3]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hL163) |>.trans_eq h3)).2 hx.2.1
  have hw: S.w d (u (σ 2) / u (σ 3)) = 1 := by
    rw [e, Valuation.map_add_eq_of_lt_left _ (w101069 S d hL95), Valuation.map_neg,
      Valuation.map_one]
  have e2: u (σ 0) / u (σ 2) = u (σ 0) / u (σ 3) / (u (σ 2) / u (σ 3)) := by
    field_simp
  rw [e2, map_div₀, hw, div_one]
theorem w441909 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (σ: Perm (Fin 4)) (hL1: K)
    (hka: S.finsuppStrictBound ((u (σ 0)+u (σ 1)) / (algebraMap K F hL1*u (σ 3)) - 1) < 1) (d: S.Dir) :
    primrecSucc (S.w d (u (σ 0) / (algebraMap K F hL1*u (σ 3)))) = primrecSucc (S.w d (u (σ 0) / u (σ 3))) := by
  have hL79: hL1 ≠ 0 := by
    rintro rfl
    rw [(algebraMap K F).map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have hk: algebraMap K F hL1 ≠ 0 := (map_ne_zero _).2 hL79
  by_cases h0: u (σ 0) = 0
  · simp [h0]
  by_cases h3: u (σ 3) = 0
  · simp [h3]
  have e: u (σ 0) / u (σ 3) = u (σ 0) / (algebraMap K F hL1*u (σ 3))*algebraMap K F hL1 := by
    field_simp
  rw [e, Valuation.map_mul, w295601, S.const d hL1, add_zero]
  · exact (Valuation.ne_zero_iff _).2 (div_ne_zero h0 (mul_ne_zero hk h3))
  · exact (Valuation.ne_zero_iff _).2 hk
theorem w492316 {F: Type} [Field F] (w: Valuation F Γ) {a b: F} (ha: a ≠ 0)
    (hb: b ≠ 0): primrecSucc (w (a / b)) = primrecSucc (w a) - primrecSucc (w b) := by
  have h := w295601 ((Valuation.ne_zero_iff w).2 (div_ne_zero ha hb))
    ((Valuation.ne_zero_iff w).2 hb)
  rw [← Valuation.map_mul, div_mul_cancel₀ _ hb] at h
  omega
theorem w205441 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)) :
    u (σ 0)+u (σ 1)+u (σ 2)+u (σ 3) = 0 := by
  have h := hL0.eq
  rw [← Equiv.sum_comp σ] at h
  simpa [Fin.sum_univ_four] using h
theorem w089261 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hL0.eq
  ne i := hL0.ne (σ i)
  off i j h := hL0.off (σ i) (σ j) (σ.injective.ne h)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hL0.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w203349 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w u ≤ Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
    (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
  simpa [w385867] using h
theorem w245798 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S: DualNumberInProof 2 K F D) (σ: Perm (Fin 4)) (q0: F → F) (hf: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hl: SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hz: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u)
    (hL4: S.finsuppStrictBound (u (σ 0)) ≤ S.finsuppStrictBound (u (σ 1)))
    (hs: S.finsuppStrictBound (u (σ 0)+u (σ 1)) = S.finsuppStrictBound (u (σ 1))) :
    S.finsuppStrictBound (u (σ 0)+u (σ 1)) < S.finsuppStrictBound (u (σ 3)) := by
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL217 := w089261 hL0 σ
  have hR := (hG.1.2.1 K F D u hL0 S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hf).2.1 σ
  have hL189: SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) := by
    intro τ E hE
    rw [hR]
    exact hl (σ*τ) E hE
  have hT := hG.1.2.2.2.2.2 K F D (u ∘ σ) hL217 S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hf hL189
    (lt_of_lt_of_le hz (w203349 D S.finsuppStrictBound u σ))
  have hL246: ¬ CondSuccCondition D S.finsuppStrictBound (u ∘ σ) := fun h => by
    have h' := h.2.1
    simp only [Function.comp_apply] at h'
    rw [hs] at h'
    exact lt_irrefl _ h'
  have hL8 := (hT.2.1 hL246).1
  unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio at hL8
  simp only [Function.comp_apply, w388916] at hL8
  have hN: 0 < maxCoordinateValuation S.finsuppStrictBound u := lt_of_lt_of_le ((Valuation.pos_iff _).2 (hL0.ne (σ 1)))
    (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ _))
  rw [div_lt_one₀ hN] at hL8
  have hsum := w205441 hL0 σ
  have e2: u (σ 2) = -(u (σ 0)+u (σ 1)) - u (σ 3) := by linear_combination hsum
  have hL199: u (σ 2)+u (σ 3) = -(u (σ 0)+u (σ 1)) := by linear_combination hsum
  by_contra hL23
  push_neg at hL23
  have a3: S.finsuppStrictBound (u (σ 3)) ≤ S.finsuppStrictBound (u (σ 1)) := hs ▸ hL23
  have a2: S.finsuppStrictBound (u (σ 2)) ≤ S.finsuppStrictBound (u (σ 1)) := by
    rw [e2]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg, hs]) a3
  have hL17: ∀ j, S.finsuppStrictBound (u (σ j)) ≤ S.finsuppStrictBound (u (σ 1)) := by
    intro j
    fin_cases j
    · exact hL4
    · exact le_rfl
    · exact a2
    · exact a3
  have hL148: maxCoordinateValuation S.finsuppStrictBound u ≤ S.finsuppStrictBound (u (σ 1)) := Finset.sup_le fun i _ => by
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact hL17 j
  rw [max_eq_right hL4, min_lt_iff] at hL8
  rcases hL8 with h | h
  · exact lt_irrefl _ (lt_of_lt_of_le h hL148)
  · have h' : S.finsuppStrictBound (u (σ 2)+u (σ 3)) < S.finsuppStrictBound (u (σ 1)) :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (lt_of_lt_of_le h hL148)
    rw [hL199, Valuation.map_neg, hs] at h'
    exact lt_irrefl _ h'
theorem w992597 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S: DualNumberInProof 2 K F D) (σ: Perm (Fin 4)) (q0: F → F) (hf: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hl: SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hz: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u)
    (h: S.finsuppStrictBound (u (σ 0)) < S.finsuppStrictBound (u (σ 1))) (d: S.Dir) :
    S.w d (u (σ 0)) < S.w d (u (σ 1)) ∧ S.w d (u (σ 0)+u (σ 1)) < S.w d (u (σ 3)) :=
  ⟨w101069 S d h, w101069 S d (w245798 hG K F D u hL0 S σ q0 hf hl hz h.le
    (Valuation.map_add_eq_of_lt_right _ h))⟩
theorem w108974 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S: DualNumberInProof 2 K F D) (σ: Perm (Fin 4)) (q0: F → F) (hf: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hl: SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hz: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u)
    (heq: S.finsuppStrictBound (u (σ 0)) = S.finsuppStrictBound (u (σ 1))) (e: S.Dir)
    (he: S.w e (u (σ 0)) < S.w e (u (σ 1))): w806043 K S.finsuppStrictBound u σ := by
  have h1 := hL0.ne (σ 1)
  have hg1: S.finsuppStrictBound (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 h1)]
  have hL23: S.w e (u (σ 0) / u (σ 1)) < 1 := by
    rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 h1)]
    exact he
  have hnc: ∀ c: K, ¬ S.finsuppStrictBound (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
    intro c hc
    have hL90: S.finsuppStrictBound (algebraMap K F c) = 1 := by
      have h' := Valuation.map_eq_of_sub_lt S.finsuppStrictBound (show S.finsuppStrictBound (algebraMap K F c - u (σ 0) / u (σ 1)) <
        S.finsuppStrictBound (u (σ 0) / u (σ 1)) by rw [Valuation.map_sub_swap, hg1]; exact hc)
      rw [h', hg1]
    have hc0: algebraMap K F c ≠ 0 := fun z => by
      rw [z, Valuation.map_zero] at hL90
      exact zero_ne_one hL90
    have hL235: S.w e (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
      have h' := w101069 S e (show S.finsuppStrictBound (u (σ 0) / u (σ 1) - algebraMap K F c) < S.finsuppStrictBound 1 by
        rw [Valuation.map_one]; exact hc)
      rwa [Valuation.map_one] at h'
    have hlt: S.w e (algebraMap K F c) < 1 := by
      have h' : algebraMap K F c = u (σ 0) / u (σ 1) - (u (σ 0) / u (σ 1) - algebraMap K F c) := by
        ring
      rw [h']
      exact Valuation.map_sub_lt _ hL23 hL235
    have hL184: S.w e (algebraMap K F c) = 1 :=
      w089301 ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero
      (by rw [S.size, hL90]) (by rw [S.const, normRightCongrRight])
    exact ne_of_lt hlt hL184
  have hsum: S.finsuppStrictBound (u (σ 0)+u (σ 1)) = S.finsuppStrictBound (u (σ 1)) := by
    have e1: u (σ 0)+u (σ 1) = (u (σ 0) / u (σ 1)+1)*u (σ 1) := by field_simp
    rw [e1, Valuation.map_mul]
    have h' : S.finsuppStrictBound (u (σ 0) / u (σ 1)+1) = 1 := by
      apply le_antisymm
      · exact Valuation.map_add_le _ hg1.le (by rw [Valuation.map_one])
      · by_contra hlt
        push_neg at hlt
        apply hnc (-1)
        simpa [sub_eq_add_neg] using hlt
    rw [h', one_mul]
  have hlt := w245798 hG K F D u hL0 S σ q0 hf hl hz heq.le hsum
  refine ⟨heq, ?_, hnc⟩
  rw [heq, ← hsum]
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ _))
theorem w918408 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x: C.V) (hx: w806043 K (C.S x).finsuppStrictBound u σ) (d: (C.S x).Dir)
    (hpos: 0 < primrecSucc ((C.S x).w d (u (σ 0) / u (σ 3)))) :
    (C.S x).w d (u (σ 0)) < (C.S x).w d (u (σ 1)) ∧
      (C.S x).w d (u (σ 0)+u (σ 1)) < (C.S x).w d (u (σ 3)) := by
  obtain ⟨-, w492195, hbe⟩ := w104051 D u hL0 (C.S x).finsuppStrictBound σ hx
  have hL250 := w464482 hG K F D u hL0 hL3 B hB C hT σ hz hL2 x hx d
  have h3 := hL0.ne (σ 3)
  have hs0: u (σ 0)+u (σ 1) ≠ 0 := hL0.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  refine ⟨?_, w101069 (C.S x) d (by rw [hbe, w492195]; exact hx.2.1)⟩
  have hw0: (C.S x).finsuppStrictBound (u (σ 0) / u (σ 3)) = (C.S x).finsuppStrictBound ((u (σ 0)+u (σ 1)) / u (σ 3)) := by
    rw [map_div₀, map_div₀, hbe]
  have hab: (C.S x).w d (u (σ 0) / u (σ 3)) < (C.S x).w d ((u (σ 0)+u (σ 1)) / u (σ 3)) := by
    rw [w589295 ((Valuation.ne_zero_iff _).2 (div_ne_zero (hL0.ne _) h3))
      ((Valuation.ne_zero_iff _).2 (div_ne_zero hs0 h3))]
    exact Or.inr ⟨by rw [(C.S x).size, (C.S x).size, hw0], by rw [hL250]; exact hpos⟩
  rw [map_div₀, map_div₀, div_lt_div_iff_of_pos_right ((Valuation.pos_iff _).2 h3)] at hab
  have e1: (C.S x).w d (u (σ 1)) = (C.S x).w d (u (σ 0)+u (σ 1)) := by
    have h' := Valuation.map_sub_eq_of_lt_left _ hab
    rwa [add_sub_cancel_left] at h'
  rw [e1]
  exact hab
theorem w773233 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (B: Set F) (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x: C.V) (hL11: ∀ y, w806043 K (C.S y).finsuppStrictBound u σ → C.height x ≤ C.height y) (y z: C.V)
    (f: (C.S y).Dir) (e' : (C.S z).Dir) (hE: C.Edge ⟨y, f⟩ ⟨z, e'⟩)
    (hzy: C.height z < C.height y) (hyx: C.height y ≤ C.height x)
    (h1: (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1))) :
    (C.S z).finsuppStrictBound (u (σ 0)) < (C.S z).finsuppStrictBound (u (σ 1)) := by
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ hE
  have ht := (t _ (w067933 D u hL0.ne (σ 1) (σ 0) ((C.S y).δ f) (C.q y f))).2.2
  have p0 := hL0.ne (σ 0)
  have hL56: (C.S z).w e' (u (σ 0)) < (C.S z).w e' (u (σ 1)) := by
    by_contra hn
    push_neg at hn
    have h' : (C.S z).w e' (u (σ 1) / u (σ 0)) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)]
      exact hn
    have h'' := ht.2 h'
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)] at h''
    exact absurd h1 (not_lt.2 h'')
  rcases lt_trichotomy ((C.S z).finsuppStrictBound (u (σ 0))) ((C.S z).finsuppStrictBound (u (σ 1))) with h | h | h
  · exact h
  · exfalso
    obtain ⟨q0, hf, hl⟩ := hL2 z
    have hb := w108974 hG K F D u hL0 (C.S z) σ q0 hf hl (hz z) h e' hL56
    have := hL11 z hb
    omega
  · exact absurd hL56 (not_lt.2 (w101069 (C.S z) e' h).le)
theorem w084898 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (k: Fin 4 → ℕ) (hL6: v445937 u C k) (σ: Perm (Fin 4))
    (y: C.V) (f: (C.S y).Dir) (h1: (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1)))
    (h2: (C.S y).w f (u (σ 0)+u (σ 1)) < (C.S y).w f (u (σ 3)))
    (hL14: ¬ ∃ e', C.Edge ⟨y, f⟩ e') :
    (k (σ 0): ℤ) ∣ primrecSucc ((C.S y).w f (u (σ 0) / u (σ 3))) := by
  rw [w492316 _ (hL0.ne _) (hL0.ne _)]
  rcases (C.kinds y f).resolve_left hL14 with hF | hE
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0: ∀ i, primrecSucc ((C.S y).w f (u i)) = 0 := by
      intro i
      have hm: u i ∈ B := hB (Or.inl ⟨i, rfl⟩)
      have a := (hR' _ (hR _ hm).1).2.2.2
      have b := (hR' _ (hR _ hm).2).2.2.2
      have c := w295601 ((Valuation.ne_zero_iff ((C.S y).w f)).2 (hL0.ne i))
        ((Valuation.ne_zero_iff ((C.S y).w f)).2 (inv_ne_zero (hL0.ne i)))
      rw [← Valuation.map_mul, mul_inv_cancel₀ (hL0.ne i), Valuation.map_one, normRightCongrRight] at c
      omega
    rw [h0, h0]
    simp
  · have hd := hL6 y f hE (σ 0)
    have e1: (C.S y).w f (u (σ 0)+u (σ 1)) = (C.S y).w f (u (σ 1)) :=
      Valuation.map_add_eq_of_lt_right _ h1
    have a1: (C.S y).w f (u (σ 1)) < (C.S y).w f (u (σ 3)) := lt_of_eq_of_lt e1.symm h2
    have a2: (C.S y).w f (u (σ 2)) ≤ (C.S y).w f (u (σ 3)) := by
      rw [show u (σ 2) = -(u (σ 0)+u (σ 1)) - u (σ 3) by
        linear_combination w205441 hL0 σ]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2.le) le_rfl
    have hL17: ∀ j, (C.S y).w f (u (σ j)) ≤ (C.S y).w f (u (σ 3)) := by
      intro j
      fin_cases j
      · exact (h1.trans a1).le
      · exact a1.le
      · exact a2
      · exact le_rfl
    have hN: maxCoordinateValuation ((C.S y).w f) u = (C.S y).w f (u (σ 3)) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => (C.S y).w f (u i)) (Finset.mem_univ _))
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact hL17 j
    unfold Arithmetic.LevelSeven.valuationIdentity at hd
    rw [hN] at hd
    exact hd
theorem w066008 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (k: Fin 4 → ℕ)
    (hodd: ∀ i, Odd (k i)) (hL6: v445937 u C k) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x: C.V) (hx: w806043 K (C.S x).finsuppStrictBound u σ)
    (hL11: ∀ y, w806043 K (C.S y).finsuppStrictBound u σ → C.height x ≤ C.height y) (hL1: K)
    (hka: (C.S x).finsuppStrictBound ((u (σ 0)+u (σ 1)) / (algebraMap K F hL1*u (σ 3)) - 1) < 1)
    (d: (C.S x).Dir) (hd: d ∉ C.evalInProof_2 x)
    (hpos: 0 < primrecSucc ((C.S x).w d (u (σ 0) / u (σ 3)))) (e: Σ y, (C.S y).Dir) (he: w098372 C x d e)
    (hL14: ¬ ∃ e', C.Edge e e') :
    (k (σ 0): ℤ) ∣ primrecSucc ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) := by
  have key: ∀ e, w098372 C x d e → ((C.S e.1).w e.2 (u (σ 0)) < (C.S e.1).w e.2 (u (σ 1)) ∧
      (C.S e.1).w e.2 (u (σ 0)+u (σ 1)) < (C.S e.1).w e.2 (u (σ 3))) ∧
      C.height e.1 ≤ C.height x := by
    intro e he
    induction he with
    | refl =>
      exact ⟨w918408 hG K F D u hL0 hL3 B hB C hT σ hz hL2 x hx d hpos, le_rfl⟩
    | @tail b c _ hr ih =>
      obtain ⟨⟨z, e'⟩, hE, hlt, hc⟩ := hr
      obtain ⟨y, f⟩ := b
      obtain ⟨z', g⟩ := c
      obtain rfl: z = z' := hc.symm
      obtain ⟨⟨h1, -⟩, hyx⟩ := ih
      have w573381 := w773233 hG K F D u hL0 B C σ hz hL2 x hL11 y z f e' hE hlt hyx h1
      obtain ⟨q0, hf, hl⟩ := hL2 z
      exact ⟨w992597 hG K F D u hL0 (C.S z) σ q0 hf hl (hz z) w573381 g,
        (lt_of_lt_of_le hlt hyx).le⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := key e he
  obtain ⟨y, f⟩ := e
  exact w084898 D u hL0 B hB C k hL6 σ y f h1 h2 hL14
theorem w007311 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F) (hg: g ≠ 0): subringIdentity D g⁻¹ = -subringIdentity D g := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp
theorem w353898 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (i j: Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div],
    w007311 D _ (div_ne_zero (hu i) (hu j)),
    show u j*u i*(-subringIdentity D (u i / u j))^7 = -(u i*u j*subringIdentity D (u i / u j)^7) by ring,
    Valuation.map_neg]
theorem w299186 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ ((σ*swap 0 1: Perm (Fin 4)): Fin 4 → Fin 4)) =
      Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  rw [w385867, w385867, w385867, w385867]
  have h0: (swap (0: Fin 4) 1) 0 = 1 := by decide
  have h1: (swap (0: Fin 4) 1) 1 = 0 := by decide
  have h2: (swap (0: Fin 4) 1) 2 = 2 := by decide
  have h3: (swap (0: Fin 4) 1) 3 = 3 := by decide
  simp only [Perm.coe_mul, Function.comp_apply, h0, h1, h2, h3]
  rw [w353898 D w u hu (σ 1) (σ 0)]
theorem w706176 {K F: Type} [Field K] [Field F] [Algebra K F]
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) (hx: w806043 K w u σ) :
    w806043 K w u (σ*swap 0 1) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have e0: (σ*swap 0 1: Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1: (σ*swap 0 1: Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  refine ⟨by rw [e0, e1, h1], by rw [e0, ← h1]; exact h2, fun c hc => ?_⟩
  rw [e0, e1] at hc
  have n1: u (σ 1) ≠ 0 := fun z => h3 0 (by simp [z])
  have n0: u (σ 0) ≠ 0 := fun z => h3 0 (by simp [z])
  have hr: w (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have hr' : w (u (σ 1) / u (σ 0)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have hL32: w (algebraMap K F c) = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := u (σ 1) / u (σ 0)) (by
      rw [Valuation.map_sub_swap, hr']; exact hc), hr']
  have ac: algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hL32; exact zero_ne_one hL32
  apply h3 c⁻¹
  have key: u (σ 0) / u (σ 1) - algebraMap K F c⁻¹ =
      -(u (σ 0) / u (σ 1)*(algebraMap K F c)⁻¹ *
        (u (σ 1) / u (σ 0) - algebraMap K F c)) := by
    rw [map_inv₀]; field_simp; ring
  rw [key, Valuation.map_neg, map_mul, map_mul, hr, map_inv₀, hL32]
  simpa using hc
theorem w674761 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (k: Fin 4 → ℕ)
    (hodd: ∀ i, Odd (k i)) (hL6: v445937 u C k) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x: C.V) (hx: w806043 K (C.S x).finsuppStrictBound u σ)
    (hL11: ∀ y, w806043 K (C.S y).finsuppStrictBound u σ → C.height x ≤ C.height y) (hL1: K)
    (hka: (C.S x).finsuppStrictBound ((u (σ 0)+u (σ 1)) / (algebraMap K F hL1*u (σ 3)) - 1) < 1)
    (d: (C.S x).Dir) (hd: d ∉ C.evalInProof_2 x)
    (hpos: 0 < primrecSucc ((C.S x).w d (u (σ 1) / u (σ 3)))) (e: Σ y, (C.S y).Dir) (he: w098372 C x d e)
    (hL14: ¬ ∃ e', C.Edge e e') :
    (k (σ 1): ℤ) ∣ primrecSucc ((C.S e.1).w e.2 (u (σ 1) / u (σ 3))) := by
  have hu: ∀ i, u i ≠ 0 := hL0.ne
  have e0: (σ*swap 0 1: Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1: (σ*swap 0 1: Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  have w694113: (σ*swap 0 1: Perm (Fin 4)) 3 = σ 3 := by
    simp only [Perm.mul_apply]; rw [show (swap (0: Fin 4) 1) 3 = 3 by decide]
  have h := w066008 hG K F D u hL0 hL3 B hB C hT k hodd hL6 (σ*swap 0 1)
    (fun y => by rw [w299186 D _ u hu σ]; exact hz y) hL2 x
    (w706176 _ u σ hx)
    (fun y hy => hL11 y (by
      have := w706176 _ u _ hy
      rwa [mul_assoc, swap_mul_self, mul_one] at this)) hL1
    (by rw [e0, e1, w694113, add_comm]; exact hka) d hd (by rw [e0, w694113]; exact hpos) e he hL14
  rw [e0, w694113] at h
  exact h
theorem w159499 {F: Type} [Field F] (w: Valuation F Γ) {a b: F} (ha: a ≠ 0)
    (hb: b ≠ 0): primrecSucc (w (a / b)) = primrecSucc (w a) - primrecSucc (w b) := by
  have hab: w (a / b) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero ha hb)
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have h := w295601 hab hb'
  rw [← Valuation.map_mul, div_mul_cancel₀ a hb] at h
  omega
theorem w642747 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (σ: Perm (Fin 4)) (hx: w806043 K S.finsuppStrictBound u σ) (d: S.Dir)
    (hb: primrecSucc (S.w d ((u (σ 0)+u (σ 1)) / u (σ 3))) = 0)
    (hneg: primrecSucc (S.w d (u (σ 0) / u (σ 3))) < 0): S.w d (u (σ 0)) = S.w d (u (σ 1)) := by
  obtain ⟨-, -, hbe⟩ := w104051 D u hL0 S.finsuppStrictBound σ hx
  have h0 := hL0.ne (σ 0)
  have h3 := hL0.ne (σ 3)
  have hs := hL0.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have hr0: (u (σ 0)+u (σ 1)) / u (σ 0) ≠ 0 := div_ne_zero hs h0
  have hlg: logLeNatAbs (S.w d ((u (σ 0)+u (σ 1)) / u (σ 0))) = 0 := by
    rw [S.size, map_div₀, hbe, div_self ((Valuation.ne_zero_iff _).2 h0), valueEqZero_15]
  have hL20: 0 < primrecSucc (S.w d ((u (σ 0)+u (σ 1)) / u (σ 0))) := by
    have e: (u (σ 0)+u (σ 1)) / u (σ 0) =
        ((u (σ 0)+u (σ 1)) / u (σ 3)) / (u (σ 0) / u (σ 3)) := by
      field_simp
    rw [e, w159499 _ (div_ne_zero hs h3) (div_ne_zero h0 h3), hb]
    omega
  have hlt: S.w d ((u (σ 0)+u (σ 1)) / u (σ 0)) < 1 := by
    rw [w589295 ((Valuation.ne_zero_iff _).2 hr0) one_ne_zero, valueEqZero_15, normRightCongrRight]
    exact .inr ⟨hlg, hL20⟩
  have e1: u (σ 1) / u (σ 0) = -(1 + -((u (σ 0)+u (σ 1)) / u (σ 0))) := by
    field_simp; ring
  have hw: S.w d (u (σ 1) / u (σ 0)) = 1 := by
    rw [e1, Valuation.map_neg]
    exact Valuation.map_one_add_of_lt _ (by rw [Valuation.map_neg]; exact hlt)
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 h0)] at hw
  exact hw.symm
theorem w777315 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) {a b: F} (ha: a ≠ 0) (hb: b ≠ 0)
    (hab: S.finsuppStrictBound a = S.finsuppStrictBound b) (c: K) (hc: S.finsuppStrictBound (a / b - algebraMap K F c) < 1) (d: S.Dir) :
    S.w d a = S.w d b := by
  have hwb: S.finsuppStrictBound b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h1: S.finsuppStrictBound (a / b) = 1 := by rw [map_div₀, hab, div_self hwb]
  have hL32: S.finsuppStrictBound (algebraMap K F c) = 1 := by
    have hsub: S.finsuppStrictBound (algebraMap K F c - a / b) < S.finsuppStrictBound (a / b) := by
      rw [h1, ← Valuation.map_neg, neg_sub]; exact hc
    rw [Valuation.map_eq_of_sub_lt _ hsub, h1]
  have hc0: algebraMap K F c ≠ 0 := fun z => by
    rw [z, Valuation.map_zero] at hL32; exact zero_ne_one hL32
  have hcd: S.w d (algebraMap K F c) = 1 := by
    refine w089301 ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero ?_ ?_
    · rw [S.size, hL32]
    · rw [S.const, normRightCongrRight]
  have hlt: S.w d (a / b - algebraMap K F c) < 1 := by
    have := w101069 S d (show S.finsuppStrictBound (a / b - algebraMap K F c) < S.finsuppStrictBound 1 by rwa [Valuation.map_one])
    rwa [Valuation.map_one] at this
  have hq: S.w d (a / b) = 1 := by
    have hsub: S.w d (a / b - algebraMap K F c) < S.w d (algebraMap K F c) := by
      rw [hcd]; exact hlt
    have := Valuation.map_eq_of_sub_lt _ hsub
    rwa [hcd] at this
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hb)] at hq
  exact hq
theorem w846935 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (π: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ π) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w768261.w385867]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [w768261.w385867] using h
theorem w128870 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S: DualNumberInProof 2 K F D) (σ: Perm (Fin 4))
    (hz: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) (q0: F → F)
    (hfr: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hL2: SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hnb: ¬ w806043 K S.finsuppStrictBound u σ)
    (heq: S.finsuppStrictBound (u (σ 0)) = S.finsuppStrictBound (u (σ 1))) :
    ∃ c: K, S.finsuppStrictBound (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
  by_contra hno
  have hnc: ∀ c: K, ¬ S.finsuppStrictBound (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun c h => hno ⟨c, h⟩
  have hu := hL0.ne
  have hle: ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have h0: S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u :=
    le_antisymm (hle _) (not_lt.1 fun h => hnb ⟨heq, h, hnc⟩)
  have hL57: ¬ S.finsuppStrictBound (u (σ 0)+u (σ 1)) < S.finsuppStrictBound (u (σ 1)) := fun h => by
    apply hnc (-1)
    have e: u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0)+u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; have := hu (σ 1); field_simp; ring
    rw [e, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))).2 h
  have hs: u (σ 0)+u (σ 1)+u (σ 2)+u (σ 3) = 0 := by
    have h := hL0.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  by_cases hA: max (S.finsuppStrictBound (u (σ 2))) (S.finsuppStrictBound (u (σ 3))) < maxCoordinateValuation S.finsuppStrictBound u
  · apply hL57
    have e: u (σ 0)+u (σ 1) = -(u (σ 2)+u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg, ← heq, h0]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) hA
  · have hB' : max (S.finsuppStrictBound (u (σ 2))) (S.finsuppStrictBound (u (σ 3))) = maxCoordinateValuation S.finsuppStrictBound u :=
      le_antisymm (max_le (hle _) (hle _)) (not_lt.1 hA)
    have hL13: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
      rw [← h0]; exact (Valuation.ne_zero_iff _).2 (hu _)
    have hL8: smallerPairValuationRatio S.finsuppStrictBound (u ∘ σ) = 1 := by
      unfold smallerPairValuationRatio
      rw [w768261.w388916]
      simp only [Function.comp_apply]
      rw [hB', ← heq, max_self, h0, min_self, div_self hL13]
    have hL86: Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) :=
      { eq := (Equiv.sum_comp σ u).trans hL0.eq
        ne := fun _ => hL0.ne _
        off := fun _ _ h => hL0.off _ _ (σ.injective.ne h)
        atTopAlgebraMap := have ⟨i, j, h⟩ := hL0.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
    have hL18: S.finsuppStrictBound 2 < 1 := by simpa using S.small
    have hL31 := (hG.1.2.1 K F D u hL0 S.finsuppStrictBound S.δ0 q0 hL18 S.subgroupEquivIdentity hfr).2.1 σ
    have hL100: SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) := by
      intro σ' E hE
      rw [hL31]
      exact hL2 (σ*σ') E hE
    have hL96: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (u ∘ σ) := by
      rw [w846935]; exact hz
    obtain ⟨-, hnN, hN⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) hL86 S.finsuppStrictBound S.δ0 q0 hL18 S.subgroupEquivIdentity hfr hL100 hL96
    by_cases hn: CondSuccCondition D S.finsuppStrictBound (u ∘ σ)
    · exact hL57 hn.2.1
    · have := (hnN hn).1
      rw [hL8] at this
      exact lt_irrefl _ this
theorem w858947 {γ: Γ} (h: γ ≠ 0) (n: ℕ): primrecSucc (γ^n) = n*primrecSucc γ := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ, w295601 (pow_ne_zero _ h) h, ih]; push_cast; ring
namespace w573090
theorem w216105 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (B: Set F)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (y: C.V) (d: (C.S y).Dir) :
    Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u = Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u := by
  have h2: (C.S y).w d 2 < 1 := by
    have h := w101069 (C.S y) d (g := (2: F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hL241: (C.S y).finsuppStrictBound 2 < 1 := by simpa using (C.S y).small
  obtain ⟨q0, w998595, -⟩ := hL2 y
  have hL91 := (hG.1.2.1 K F D u hL0 _ _ _ hL241 (C.S y).subgroupEquivIdentity w998595).1
  have hnd := (hG.1.2.1 K F D u hL0 _ _ _ h2 ((C.S y).ap d) (C.frob y d)).1
  obtain ⟨t, ht, -⟩ := C.levelSeven y
  have hlg := hG.1.2.2.1 K F D u hL0 (C.S y) q0 (C.q y) ⟨t, ht⟩ w998595 (C.frob y) d
  obtain ⟨g, -, hg, -⟩ := (hG.2.2.2.2.2.2.2.2.2 K F D u hL0 (C.S y).finsuppStrictBound (C.S y).finsuppStrictBound
    (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
  have hL12: primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  refine w089301 hnd hL91 hlg ?_
  rw [hL12, hg, (C.S y).hPrimrecSuccEqZero]
theorem w296999 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    {E E' : F} (h: w E ≤ w E'): isUnitIffEval w v E ≤ isUnitIffEval w v E' := by
  unfold isUnitIffEval
  refine pow_le_pow_left' ?_ 7
  simp only [map_div₀, map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl
theorem w251628 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    {π π' : Perm (Fin 4)} (h: π 0 = π' 0) (E: F): isUnitIffEval w (u ∘ π) E = isUnitIffEval w (u ∘ π') E := by
  have hp: ∀ ρ: Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  unfold isUnitIffEval
  rw [hp π, hp π', Function.comp_apply, Function.comp_apply, h]
theorem w518486 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (B: Set F)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (y: C.V) (d: (C.S y).Dir) :
    SubmoduleCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u := by
  intro σ E hE
  have h2: (C.S y).w d 2 < 1 := by
    have h := w101069 (C.S y) d (g := (2: F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  obtain ⟨hL30, w729358, -⟩ := hG.1.2.1 K F D u hL0 _ _ _ h2 hap hfr
  have hA := w216105 hG K F D u hL0 B C hT hL2 y d
  obtain ⟨Y, -, hY, w297935⟩ := ((hT.2 y).2 (σ 0) d).2 (Set.notMem_empty _)
  have hex: ∃ c: Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      GamEquivCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold normedFieldEqNorm at hY
  rw [dif_pos hex] at hY
  have hc := hex.choose_spec
  generalize hex.choose = ch at hY hc
  have hL206: Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ ch.1) :=
    { eq := (Equiv.sum_comp ch.1 u).trans hL0.eq
      ne := fun _ => hL0.ne _
      off := fun _ _ h => hL0.off _ _ (ch.1.injective.ne h)
      atTopAlgebraMap := have ⟨i, j, h⟩ := hL0.atTopAlgebraMap
        ⟨ch.1.symm i, ch.1.symm j, by simpa using h⟩ }
  have hL171 := (hG.1.2.2.2.1 K F D (u ∘ ch.1) hL206 _ _ _ h2 hap hfr).2 _ hc.2
  have hdiff := hL171.2 (ch.1⁻¹*σ) E
    (by rw [Perm.mul_apply, ← hc.1]; simp)
    (by
      have e: (u ∘ ch.1) ∘ (ch.1⁻¹*σ) = u ∘ σ := by
        funext i; simp [Perm.mul_apply]
      rw [e]; exact hE)
  rw [w729358] at hdiff
  rw [w251628 _ u hc.1] at hY hdiff
  have hL60: (C.S y).w d E ≤ max ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) := by
    have := Valuation.map_sub ((C.S y).w d) ch.2 (ch.2 - E)
    rwa [sub_sub_cancel] at this
  have hL45: (0: Γ) < Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.2 hL30
  have hL18: (C.S y).w d 2^49*Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u <
      Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u :=
    mul_lt_of_lt_one_left hL45 (pow_lt_one' h2 (by norm_num))
  rcases le_total ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) with hm | hm
  · rw [max_eq_right hm] at hL60
    exact lt_of_le_of_lt (w296999 _ _ hL60) (lt_of_le_of_lt hdiff hL18)
  · rw [max_eq_left hm] at hL60
    exact lt_of_le_of_lt (w296999 _ _ hL60) (lt_of_le_of_lt hY (hA ▸ w297935))
theorem w392574 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: u 0 ≠ 0) (i j k l: Fin 4) :
    Arithmetic.LevelSeven.pp D w u i j < Arithmetic.LevelSeven.pp D w u k l ↔
      w (u i*u j*subringIdentity D (u i / u j)^7) < w (u k*u l*subringIdentity D (u k / u l)^7) := by
  have h0: 0 < maxCoordinateValuation w u := lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold Arithmetic.LevelSeven.pp
  exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
theorem w394444 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: u 0 ≠ 0) (S: DualNumberInProof 2 K F D) (i j: Fin 4)
    (h: Arithmetic.LevelSeven.pp D S.finsuppStrictBound u i j < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir) :
    Arithmetic.LevelSeven.pp D (S.w d) u i j < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D S.finsuppStrictBound u c.1 c.2
  have h1: Arithmetic.LevelSeven.pp D S.finsuppStrictBound u i j < Arithmetic.LevelSeven.pp D S.finsuppStrictBound u c.1 c.2 := by
    rw [← hc]; exact h
  rw [w392574 D _ u hu] at h1
  have h2 := (w392574 D (S.w d) u hu i j c.1 c.2).2 (w101069 S d h1)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))
theorem w804292 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (σ: Perm (Fin 4)) (hz: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir) :
    Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
  have hu := hL0.ne 0
  have key: ∀ w: Valuation F Γ, Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) =
      max (Arithmetic.LevelSeven.pp D w u (σ 0) (σ 1)) (Arithmetic.LevelSeven.pp D w u (σ 2) (σ 3)) := fun w => by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio; rw [w385867, w385867]
  rw [key] at hz ⊢
  exact max_lt (w394444 D u hu S _ _ (lt_of_le_of_lt (le_max_left _ _) hz) d)
    (w394444 D u hu S _ _ (lt_of_le_of_lt (le_max_right _ _) hz) d)
theorem w702888 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (B: Set F)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (σ: Perm (Fin 4)) (y: C.V) (d: (C.S y).Dir)
    (hE: ValuationPlaceCondition (C.S y) (C.q y d) (univImageUniv D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ primrecSucc (smallerPairValuationRatio ((C.S y).w d) (u ∘ σ)) := by
  have hu: ∀ i, u i ≠ 0 := hL0.ne
  obtain ⟨v, w573381, -, -, -, hL39⟩ := hE
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4)) Finset.univ_nonempty
    (fun i => (C.S y).w d ((u ∘ σ) i))
  have hk: ∃ k, min (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) = (C.S y).w d ((u ∘ σ) k) := by
    rcases min_choice (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) with h | h <;> rw [h]
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hk
  have hL8: smallerPairValuationRatio ((C.S y).w d) (u ∘ σ) = (C.S y).w d (u (σ k) / u (σ m)) := by
    unfold smallerPairValuationRatio maxCoordinateValuation
    rw [hk, hm, Valuation.map_div]
    rfl
  have hmem := w348434.w067933 D u hu (σ k) (σ m) ((C.S y).δ d) (C.q y d)
  obtain ⟨hL20, hle⟩ := hL39 _ hmem
  have hw1: (C.S y).w d (u (σ k) / u (σ m)) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))]
    have h := Finset.le_sup (f := fun i => (C.S y).w d ((u ∘ σ) i)) (Finset.mem_univ k)
    rw [hm] at h
    simpa using h
  have hv1 := hle hw1
  have hL7: v (u (σ k) / u (σ m)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hu _) (hu _))
  rw [w348434.multiplicativeIff hL7 one_ne_zero, w573381.1, w348434.valueEqZero_15,
    w348434.normRightCongrRight] at hv1
  rw [hL8, hL20]
  rcases hv1 with h | ⟨-, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h
theorem w505028 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (i j: Fin 4) (δ q: F → F) :
    subringIdentity D (u i / u j) ∈ univImageUniv D δ q u := by
  unfold univImageUniv
  refine w439672 (by norm_num) (List.mem_append_left _ ?_)
  unfold rangeEqTop
  refine List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))
theorem w622226 (hL47 w476852 e: ℤ) (hi: hL47 = 0 ∨ 7 ≤ hL47) (hj: w476852 = 0 ∨ 7 ≤ w476852)
    (h0: hL47 = w476852 → 0 ≤ e) (h1: -1 ≤ e): 0 ≤ hL47+w476852+7*e := by
  by_cases h: hL47 = w476852
  · have := h0 h
    omega
  · omega
theorem w805966 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (y: C.V) (d: (C.S y).Dir)
    (hE: ValuationPlaceCondition (C.S y) (C.q y d) (univImageUniv D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ primrecSucc (Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) := by
  obtain ⟨v, hP, ht, w197245, -, hL39⟩ := hE
  set w := (C.S y).w d with hw
  have hu := hL0.ne
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  rw [hc]
  obtain ⟨i, j⟩ := c
  dsimp only
  by_cases h0: pp D w u i j = 0
  · rw [h0]; simp [primrecSucc]
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4))
    Finset.univ_nonempty fun k => w (u k)
  have hnA: maxCoordinateValuation w u = w (u m) := hm
  have hom: subringIdentity D (u i / u j) ≠ 0 := by
    intro h
    apply h0
    simp [pp, h]
  have hL141: w (u m) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu m)
  have hX: u i*u j*subringIdentity D (u i / u j)^7 =
      (u i / u m)*(u j / u m)*subringIdentity D (u i / u j)^7*u m^2 := by
    field_simp [hu m]
  have hpp: pp D w u i j = w ((u i / u m)*(u j / u m)*subringIdentity D (u i / u j)^7) := by
    unfold pp
    rw [hnA, hX, Valuation.map_mul (v := w) _ (u m^2), Valuation.map_pow (v := w) (u m),
      mul_div_cancel_right₀ _ (pow_ne_zero _ hL141)]
  have hL7: ∀ a b: F, a ≠ 0 → b ≠ 0 → w a ≠ 0 ∧ w b ≠ 0 := fun a b ha hb =>
    ⟨(Valuation.ne_zero_iff _).2 ha, (Valuation.ne_zero_iff _).2 hb⟩
  have hL76 := div_ne_zero (hu i) (hu m)
  have hjm := div_ne_zero (hu j) (hu m)
  rw [hpp, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    w295601 (mul_ne_zero (hL7 _ _ hL76 hjm).1 (hL7 _ _ hL76 hjm).2)
      (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hom)),
    w295601 (hL7 _ _ hL76 hjm).1 (hL7 _ _ hL76 hjm).2,
    w858947 ((Valuation.ne_zero_iff _).2 hom)]
  have hT := fun a b => w067933 D u hu a b ((C.S y).δ d) (C.q y d)
  rw [(hL39 _ (hT i m)).1, (hL39 _ (hT j m)).1,
    (hL39 _ (w505028 D u i j _ _)).1]
  have hL173: ∀ k, v (u k) ≤ v (u m) := by
    intro k
    have h1: w (u k / u m) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hL141), ← hnA]
      exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)
    have h2 := (hL39 _ (hT k m)).2 h1
    have e: u k = u k / u m*u m := by field_simp [hu m]
    rw [e, Valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  have hL160: maxCoordinateValuation v u = v (u m) := le_antisymm (Finset.sup_le fun k _ => hL173 k)
    (Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ m))
  have hL74: ∀ k, primrecSucc (v (u k / u m)) = valuationIdentity v u k := by
    intro k
    unfold valuationIdentity
    rw [hL160, w159499 v (hu k) (hu m)]
  rw [hL74 i, hL74 j]
  have hg := div_ne_zero (hu i) (hu j)
  have hL122: D (u i / u j) ≠ 0 := by
    intro h; apply hom; simp [subringIdentity, h]
  obtain ⟨hL218, w110546⟩ := w197245 _ hL122
  have hL113: primrecSucc (v (subringIdentity D (u i / u j))) = primrecSucc (v (D (u i / u j))) - primrecSucc (v (u i / u j)) := by
    unfold subringIdentity
    exact w159499 v hL122 hg
  have hL175: primrecSucc (v (u i / u j)) = valuationIdentity v u i - valuationIdentity v u j := by
    rw [← hL74 i, ← hL74 j, w159499 v (hu i) (hu j),
      w159499 v (hu i) (hu m), w159499 v (hu j) (hu m)]
    ring
  have key := w622226 (valuationIdentity v u i) (valuationIdentity v u j) (primrecSucc (v (subringIdentity D (u i / u j))))
    (hL3 v hP ht i) (hL3 v hP ht j)
    (fun e => by rw [hL113]; have := hL218 (by rw [hL175, e, sub_self]); omega)
    (by rw [hL113]; omega)
  push_cast
  linarith
def w872155: Fin 8 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3],
  ![0, 1, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 0, 1], ![2, 3, 1, 0], ![3, 2, 1, 0]]
theorem w581287: ∀ σ: Perm (Fin 4), ∃ i: Fin 3, ∃ n: Fin 8,
    ∀ k, Equiv.swap (1: Fin 4) i.succ k = σ (w872155 n k) := by
  decide
theorem w527406 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g: F} (hg: g ≠ 0): subringIdentity D g⁻¹ = -subringIdentity D g := by
  have h := D.leibniz g g⁻¹
  rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  show D g⁻¹ / g⁻¹ = -(D g / g)
  rw [div_inv_eq_mul, div_eq_mul_inv]
  linear_combination -h
theorem w208549 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (i j: Fin 4): Arithmetic.LevelSeven.pp D w u i j = Arithmetic.LevelSeven.pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  have e: u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [e, w527406 D (div_ne_zero (hu i) (hu j)),
    Odd.neg_pow (by decide: Odd 7), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]
theorem w020442 {F: Type} [Field F] (u: Fin 4 → F) (σ π: Perm (Fin 4))
    (n: Fin 8) (hπ: ∀ k, π k = σ (w872155 n k)) :
    u (π 0)+u (π 1) = u (σ 0)+u (σ 1) ∨ u (π 0)+u (π 1) = u (σ 2)+u (σ 3) := by
  simp only [hπ]
  fin_cases n <;> simp [w872155, add_comm]
theorem w885606 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ π: Perm (Fin 4)) (n: Fin 8) (hπ: ∀ k, π k = σ (w872155 n k))
    (hL4: w (u (σ 0)) = w (u (σ 1))) (h23: w (u (σ 2)) = w (u (σ 3))) :
    w (u (π 0)) = w (u (π 1)) ∧ w (u (π 2)) = w (u (π 3)) := by
  simp only [hπ]
  fin_cases n <;> simp [w872155, hL4, h23]
theorem w588810 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (σ π: Perm (Fin 4)) (n: Fin 8) (hπ: ∀ k, π k = σ (w872155 n k)) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ π) = Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  simp only [w768261.w385867, hπ]
  have hL247 := w208549 D w u hu (σ 1) (σ 0)
  have h32 := w208549 D w u hu (σ 3) (σ 2)
  fin_cases n <;> simp [w872155, hL247, h32, max_comm]
theorem w060342 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ π: Perm (Fin 4)) (n: Fin 8) (hπ: ∀ k, π k = σ (w872155 n k)) :
    smallerPairValuationRatio w (u ∘ π) = smallerPairValuationRatio w (u ∘ σ) := by
  unfold smallerPairValuationRatio
  rw [w768261.w388916, w768261.w388916]
  simp only [Function.comp_apply, hπ]
  fin_cases n <;> simp [w872155, max_comm, min_comm]
theorem w279064 {K F: Type} [Field K] [Field F] [Algebra K F]
    {v: Valuation F Γ} (w573381: PlaceImpl K v) {x: F} (hx: x ≠ 0): v x ≤ 1 ↔ 0 ≤ primrecSucc (v x) := by
  rw [multiplicativeIff ((Valuation.ne_zero_iff v).2 hx) one_ne_zero, w573381.1 x, valueEqZero_15, normRightCongrRight]
  simp
theorem w958727 {K F: Type} [Field K] [Field F] [Algebra K F]
    {v: Valuation F Γ} (w573381: PlaceImpl K v) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    v x ≤ v y ↔ primrecSucc (v y) ≤ primrecSucc (v x) := by
  rw [multiplicativeIff ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy), w573381.1 x, w573381.1 y]
  simp
theorem w604374 {F: Type} [Field F] (w: Valuation F Γ) {x y: F} (hx: x ≠ 0)
    (hy: y ≠ 0): primrecSucc (w (x*y)) = primrecSucc (w x)+primrecSucc (w y) := by
  rw [Valuation.map_mul, w295601 ((Valuation.ne_zero_iff w).2 hx) ((Valuation.ne_zero_iff w).2 hy)]
theorem w102059 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) {v: Valuation F Γ} (w573381: PlaceImpl K v) {t: F}
    (ht: primrecSucc (v t) = 1)
    (hD: ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (hδ: ∀ g, v (δ g) ≤ v g) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) (hX: jjImpl D δ g h ≠ 0) :
    -1 ≤ primrecSucc (v (jjImpl D δ g h)) ∧ (primrecSucc (v g) = 0 → primrecSucc (v h) = 0 → 0 ≤ primrecSucc (v (jjImpl D δ g h))) := by
  have hL81: t ≠ 0 := by rintro rfl; simp [primrecSucc] at ht
  have h2: (2: F) ≠ 0 := by intro h2; apply hX; simp [jjImpl, h2]
  have hL135: v (2: F) = 1 := by
    refine w089301 ((Valuation.ne_zero_iff v).2 h2) one_ne_zero (by rw [w573381.1, valueEqZero_15]) ?_
    rw [normRightCongrRight, show (2: F) = algebraMap K F 2 from (map_ofNat _ 2).symm, w573381.2]
  have e: jjImpl D δ g h = (δ g / g*(D h / h) - δ h / h*(D g / g)) / 2 := by
    simp only [jjImpl, symbol]; field_simp
  have hA: ∀ x, x ≠ 0 → v (δ x / x) ≤ 1 := fun x hx => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hδ x) zero_le'
  have hB: ∀ x, x ≠ 0 → v (D x / x*t) ≤ 1 := fun x hx => by
    by_cases hL21: D x = 0
    · simp [hL21]
    rw [w279064 w573381 (mul_ne_zero (div_ne_zero hL21 hx) hL81),
      w604374 v (div_ne_zero hL21 hx) hL81, w159499 v hL21 hx, ht]
    have := (hD x hL21).2; omega
  have hB0: ∀ x, x ≠ 0 → primrecSucc (v x) = 0 → v (D x / x) ≤ 1 := fun x hx h0 => by
    by_cases hL21: D x = 0
    · simp [hL21]
    rw [w279064 w573381 (div_ne_zero hL21 hx), w159499 v hL21 hx, h0]
    have := (hD x hL21).1 (le_of_eq h0.symm); omega
  constructor
  · have hle: v (jjImpl D δ g h*t) ≤ 1 := by
      have e' : jjImpl D δ g h*t = (δ g / g*(D h / h*t) - δ h / h*(D g / g*t)) / 2 := by
        rw [e]; ring
      rw [e', map_div₀, hL135, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB h hh)
      · exact mul_le_one' (hA h hh) (hB g hg)
    rw [w279064 w573381 (mul_ne_zero hX hL81), w604374 v hX hL81,
      ht] at hle
    omega
  · intro hg0 hL109
    have hle: v (jjImpl D δ g h) ≤ 1 := by
      rw [e, map_div₀, hL135, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB0 h hh hL109)
      · exact mul_le_one' (hA h hh) (hB0 g hg hg0)
    exact (w279064 w573381 hX).1 hle
theorem w844951 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (u: Fin 4 → F) (a b: Fin 4) :
    u a+u b ∈ rangeEqTop D δ u := by
  unfold rangeEqTop
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨a, List.mem_finRange a,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨b, rfl⟩))⟩))
theorem w117371 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (u: Fin 4 → F) (i: Fin 3) :
    nonnegativeMaxNonnegative D δ (toFunInvFun i u) ∈ rangeEqTop D δ u := by
  unfold rangeEqTop
  exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)
end w573090
end w348434
end w768261
end Arithmetic.LevelSeven
end
end
end
