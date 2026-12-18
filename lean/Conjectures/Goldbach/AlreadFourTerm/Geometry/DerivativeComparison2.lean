import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData
import Conjectures.Goldbach.AlreadFourTerm.Geometry.DerivativeComparison1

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
theorem w190315 (hL: Loc) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (q0: F → F) (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hF0: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hF: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (hL10: SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u)
    (hL3: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) (η: F) (hS: DepTauCardDepData D S.finsuppStrictBound u η)
    (hL7: ∀ k, matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ swap 0 k) ≤ maxWronskianRatio D S.finsuppStrictBound u): v721114 D S q u η := by
  intro hL1 σ d
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hL61: (2: F) ≠ 0 := two_ne_zero
  have hL25: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  obtain ⟨N, w070265⟩ : ∃ N, maxCoordinateValuation S.finsuppStrictBound u = N := ⟨_, rfl⟩
  have hf: ∀ k, S.finsuppStrictBound (u k) = N := fun k => (hL1 k).trans w070265
  have hN: N ≠ 0 := by
    rw [← hf 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  obtain ⟨m, w424745⟩ : ∃ m, S.finsuppStrictBound η*N = m := ⟨_, rfl⟩
  have hL79: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have s1: S.finsuppStrictBound (u 0+u 1) = N := (hS.1 1 (by decide)).trans w070265
  have s2: S.finsuppStrictBound (u 0+u 2) = N := (hS.1 2 (by decide)).trans w070265
  have hL150: S.finsuppStrictBound (u 0+u 3) = N := (hS.1 3 (by decide)).trans w070265
  have hsum: ∀ a c: Fin 4, a ≠ c → S.finsuppStrictBound (u a+u c) = N := by
    have hL302: S.finsuppStrictBound (u 1+u 0) = N := by rw [add_comm]; exact s1
    have hL307: S.finsuppStrictBound (u 2+u 0) = N := by rw [add_comm]; exact s2
    have hL301: S.finsuppStrictBound (u 3+u 0) = N := by rw [add_comm]; exact hL150
    have hL109: S.finsuppStrictBound (u 1+u 2) = N := by
      rw [show u 1+u 2 = -(u 0+u 3) by linear_combination hL79, Valuation.map_neg]; exact hL150
    have hL106: S.finsuppStrictBound (u 1+u 3) = N := by
      rw [show u 1+u 3 = -(u 0+u 2) by linear_combination hL79, Valuation.map_neg]; exact s2
    have hL165: S.finsuppStrictBound (u 2+u 3) = N := by
      rw [show u 2+u 3 = -(u 0+u 1) by linear_combination hL79, Valuation.map_neg]; exact s1
    have hL308: S.finsuppStrictBound (u 2+u 1) = N := by rw [add_comm]; exact hL109
    have hL304: S.finsuppStrictBound (u 3+u 1) = N := by rw [add_comm]; exact hL106
    have f32: S.finsuppStrictBound (u 3+u 2) = N := by rw [add_comm]; exact hL165
    intro a c hac
    fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | assumption
  have hom: ∀ a c: Fin 4, a ≠ c → S.finsuppStrictBound (subringIdentity D (u a / u c)) = m := by
    intro a c hac
    have h := hS.2.1 a c hac (hL1 a) (hL1 c)
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul, hsum a c hac, w424745]
  have hm: m ≠ 0 := by
    have h := hS.2.1 0 1 (by decide) (hL1 0) (hL1 1)
    have h' := (zero_le.trans_lt h).ne'
    rwa [map_mul, hsum 0 1 (by decide), w424745] at h'
  have hnA: ∀ f: Fin 4 → Fin 4, maxCoordinateValuation S.finsuppStrictBound (u ∘ f) = N := fun f =>
    (Finset.sup_congr rfl (fun i _ => hf (f i))).trans (Finset.sup_const Finset.univ_nonempty N)
  have hL14: ∀ f: Fin 4 → Fin 4, S.finsuppStrictBound (∏ i, (u ∘ f) i) = N^4 := by
    intro f
    rw [map_prod]
    exact (Finset.prod_congr rfl (fun i _ => hf (f i))).trans (by simp)
  have hpp: ∀ f: Fin 4 → Fin 4, Function.Injective f → ∀ i j: Fin 4, i ≠ j →
      pp D S.finsuppStrictBound (u ∘ f) i j = m^7 := by
    intro f hfi i j hij
    unfold pp
    rw [hnA f]
    simp only [Function.comp_apply]
    rw [map_mul, map_mul, map_pow, hom _ _ (hfi.ne hij), hf, hf, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have hL216: ∀ f: Fin 4 → Fin 4, ∀ i, pp D S.finsuppStrictBound (u ∘ f) i i = 0 := by
    intro f i
    simp [pp, subringIdentity, div_self (hu.ne (f i))]
  have hep: ∀ f: Fin 4 → Fin 4, Function.Injective f → maxWronskianRatio D S.finsuppStrictBound (u ∘ f) = m^7 := by
    intro f hfi
    unfold maxWronskianRatio
    apply le_antisymm
    · apply Finset.sup_le
      intro c _
      by_cases hc: c.1 = c.2
      · rw [hc, hL216]
        exact zero_le
      · rw [hpp f hfi _ _ hc]
    · rw [← hpp f hfi 0 1 (by decide)]
      exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound (u ∘ f) c.1 c.2)
        (Finset.mem_univ (0, 1))
  have hL50: maxWronskianRatio D S.finsuppStrictBound u = m^7 := hep id Function.injective_id
  have hL31: dEqAdd D S.finsuppStrictBound S.δ0 u = m^98 := by
    unfold dEqAdd
    rw [dif_neg hL3, max_eq_left (Finset.sup_le fun k _ => hL7 k), hL50, ← pow_mul]
  have key: ∀ f: Fin 4 → Fin 4, Function.Injective f →
      ¬ pairedWronskianRatio D S.finsuppStrictBound (u ∘ f) < maxWronskianRatio D S.finsuppStrictBound (u ∘ f) := by
    intro f hfi
    unfold pairedWronskianRatio
    rw [hpp f hfi 0 1 (by decide), hpp f hfi 2 3 (by decide), max_self, hep f hfi]
    exact lt_irrefl _
  have hjk: ∀ k: Fin 4, S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ m := by
    intro k
    have h := hL7 k
    unfold matrixIdentityEqToP at h
    rw [hL50, hnA, map_mul, hL14, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero 4 hN)] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have P0: S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ m := hjk 0
  have colIdentityMemValuationSubring: S.finsuppStrictBound (jjImpl D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ m := hjk 1
  have BinaryPolynomialImpl: S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ m := hjk 2
  have hL259: S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 0) (u 2 / u 0)) ≤ m := hjk 3
  have hL24: ∀ a b c: Fin 4, S.finsuppStrictBound (jjImpl D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.finsuppStrictBound (jjImpl D S.δ0 (u b / u c) (u a / u c)) ≤ m := by
    intro a b c h
    have e: jjImpl D S.δ0 (u b / u c) (u a / u c) = -jjImpl D S.δ0 (u a / u c) (u b / u c) := by
      simp only [jjImpl, symbol]
      ring
    rwa [e, Valuation.map_neg]
  have hL291: ∀ a b c: Fin 4, a ≠ b → b ≠ c → a ≠ c →
      S.finsuppStrictBound (jjImpl D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.finsuppStrictBound (jjImpl D S.δ0 (u b / u a) (u c / u a)) ≤ m := by
    intro a b c hab hbc hac h
    have hx: u a / u c ≠ 0 := div_ne_zero (hu.ne a) (hu.ne c)
    have hy: u b / u c ≠ 0 := div_ne_zero (hu.ne b) (hu.ne c)
    have e1: u b / u a = (u b / u c) / (u a / u c) := by
      field_simp [hu.ne a, hu.ne c]
    have e2: u c / u a = 1 / (u a / u c) := (one_div_div _ _).symm
    have hd := w898463 (w := S.finsuppStrictBound) hL61
      (w928067 D S.subgroupEquivIdentity hx hy (hom a c hac).le (by rw [← e1]; exact (hom b a hab.symm).le))
    rw [e1, e2]
    have w694113: jjImpl D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) =
        (jjImpl D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) -
          jjImpl D S.δ0 (u a / u c) (u b / u c))+jjImpl D S.δ0 (u a / u c) (u b / u c) := by ring
    rw [w694113]
    exact Valuation.map_add_le _ hd h
  have hP := w365826
    (P := fun a b c => S.finsuppStrictBound (jjImpl D S.δ0 (u a / u c) (u b / u c)) ≤ m) hL24 hL291 P0 colIdentityMemValuationSubring BinaryPolynomialImpl hL259
  have w573381: ∀ i, (u ∘ σ) i ≠ 0 := fun i => hu.ne (σ i)
  have hL38: S.finsuppStrictBound (prodMemF D S.δ0 q0 (u ∘ σ)) < m^2 := by
    have hN' : ∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)) := fun i hN =>
      key (σ ∘ swap 1 i.succ) (σ.injective.comp (swap 1 i.succ).injective) hN.1
    have hIs: GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) (prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) :=
      Or.inr ⟨hN', Or.inl ⟨(hf (σ 0)).trans (hnA σ).symm, rfl⟩⟩
    have h := hL10 σ _ hIs
    rw [hL31] at h
    unfold isUnitIffEval at h
    have e: (∏ i, (u ∘ σ) i)^2*(prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0)^7 / (u ∘ σ) 0 =
        prodMemF D S.δ0 q0 (u ∘ σ)^7*((∏ i, (u ∘ σ) i)^2 / (u ∘ σ) 0^8) := by
      field_simp [w573381 0]
    have hL268: (N^4)^2 / N^8 = 1 := by
      rw [← pow_mul]
      exact div_self (pow_ne_zero _ hN)
    rw [e, map_mul, map_pow, map_div₀, map_pow, map_pow, hL14] at h
    simp only [Function.comp_apply] at h
    rw [hf (σ 0), hL268, mul_one, ← pow_mul] at h
    have h' : S.finsuppStrictBound (prodMemF D S.δ0 q0 (u ∘ σ))^49 < (m^2)^49 := by
      rw [← pow_mul]
      exact h
    exact lt_of_pow_lt_pow_left' 49 h'
  have h13: σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23: σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  have h12: σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hx: (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (w573381 1) (w573381 3)
  have hy: (u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (w573381 2) (w573381 3)
  have hL128: S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)) = m := hom _ _ h13
  have hL146: S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 2 / (u ∘ σ) 3)) = m := hom _ _ h23
  have hL120: ∀ z: F, subringIdentity D (-z) = subringIdentity D z := fun z => by simp [subringIdentity, neg_div_neg_eq]
  have hL244: S.finsuppStrictBound (jjImpl D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3))) ≤ m := by
    have hd := w898463 (w := S.finsuppStrictBound) hL61 (w412076 D S.subgroupEquivIdentity hx hy hL128.le hL146.le)
    have hb: S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m :=
      hP (σ 1) (σ 2) (σ 3) h12 h23 h13
    have e: jjImpl D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) =
        (jjImpl D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) -
          jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) +
          jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) := by ring
    rw [e]
    exact Valuation.map_add_le _ hd hb
  have hL207: size D S.finsuppStrictBound S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m := by
    unfold size
    rw [hL120, hL120]
    exact max_le hL244 (max_le hL128.le hL146.le)
  have hU := hL.1.2.2.2 K F D u hu S q0 q hB hF0 hF d _ _ (neg_ne_zero.mpr hx)
    (neg_ne_zero.mpr hy)
  have hdiff: S.finsuppStrictBound (prodMemF D (S.δ d) (q d) (u ∘ σ) - prodMemF D S.δ0 q0 (u ∘ σ)) < m^2 := by
    unfold prodMemF
    rw [neg_div, neg_div]
    refine lt_of_le_of_lt hU ?_
    calc S.finsuppStrictBound 2*size D S.finsuppStrictBound S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3))^2
        ≤ S.finsuppStrictBound 2*m^2 := mul_le_mul' le_rfl (pow_le_pow_left' hL207 2)
      _ < m^2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hm)) hL25
  rw [map_mul, hf 0, w424745]
  have e: prodMemF D (S.δ d) (q d) (u ∘ σ) =
      (prodMemF D (S.δ d) (q d) (u ∘ σ) - prodMemF D S.δ0 q0 (u ∘ σ))+prodMemF D S.δ0 q0 (u ∘ σ) := by ring
  rw [e]
  exact Valuation.map_add_lt _ hdiff hL38
theorem w717493 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ: F → F) (η: F) (hS: DepTauCardDepData D w u η)
    (hL3: ¬ NonnegativeMaxNonnegativeCondition D w u) (hL7: ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u) (m: Fin 4)
    (hm: m ≠ 0): w (w334975 u η m) = dEqAdd D w δ u := by
  have h4: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN: maxCoordinateValuation w u ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact hu.ne 0 this
  have hL20: ∀ k l: Fin 4, k ≠ l → w (u k+u l) = maxCoordinateValuation w u := by
    have h1: w (u 0+u 1) = maxCoordinateValuation w u := hS.1 1 (by decide)
    have h2: w (u 0+u 2) = maxCoordinateValuation w u := hS.1 2 (by decide)
    have h3: w (u 0+u 3) = maxCoordinateValuation w u := hS.1 3 (by decide)
    have h12: w (u 1+u 2) = maxCoordinateValuation w u := by
      rw [show u 1+u 2 = -(u 0+u 3) by linear_combination h4, Valuation.map_neg, h3]
    have h13: w (u 1+u 3) = maxCoordinateValuation w u := by
      rw [show u 1+u 3 = -(u 0+u 2) by linear_combination h4, Valuation.map_neg, h2]
    have h23: w (u 2+u 3) = maxCoordinateValuation w u := by
      rw [show u 2+u 3 = -(u 0+u 1) by linear_combination h4, Valuation.map_neg, h1]
    intro k l hL2
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl hL2
      | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23)
  have hom: ∀ k l: Fin 4, k ≠ l → w (u k) = maxCoordinateValuation w u → w (u l) = maxCoordinateValuation w u →
      w (subringIdentity D (u k / u l)) = w η*maxCoordinateValuation w u := by
    intro k l hL2 hk hl
    rw [Valuation.map_eq_of_sub_lt w (hS.2.1 k l hL2 hk hl), Valuation.map_mul, hL20 k l hL2]
  have hL172: ∀ k l: Fin 4, k ≠ l → w (u k) = maxCoordinateValuation w u → w (u l) = maxCoordinateValuation w u →
      pp D w u k l = (w η*maxCoordinateValuation w u)^7 := by
    intro k l hL2 hk hl
    unfold pp
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hk, hl, hom k l hL2 hk hl, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have hL289: ∀ k, pp D w u k k = 0 := by
    intro k
    simp [pp, subringIdentity, div_self (hu.ne k)]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hi' : maxCoordinateValuation w u = w (u i) := hi
  have hL228: ∃ j, j ≠ i ∧ w (u j) = maxCoordinateValuation w u := by
    by_contra hL0
    push Not at hL0
    have hlt: ∀ j ∈ Finset.univ.erase i, w (u j) < maxCoordinateValuation w u := fun j hj =>
      lt_of_le_of_ne (hle j) (hL0 j (Finset.ne_of_mem_erase hj))
    have hs := Valuation.map_sum_lt w hN hlt
    have he: u i = -∑ j ∈ Finset.univ.erase i, u j := by
      rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hu.eq
    have h' : w (u i) < maxCoordinateValuation w u := by
      rw [he, Valuation.map_neg]
      exact hs
    exact h'.ne hi'.symm
  have hX: maxWronskianRatio D w u = (w η*maxCoordinateValuation w u)^7 := by
    obtain ⟨j, hji, hj⟩ := hL228
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hc' : maxWronskianRatio D w u = pp D w u c.1 c.2 := hc
      by_cases h12: c.1 = c.2
      · rw [hc', h12, hL289]
        exact zero_le
      by_cases hf: w (u c.1) = maxCoordinateValuation w u ∧ w (u c.2) = maxCoordinateValuation w u
      · rw [hc', hL172 _ _ h12 hf.1 hf.2]
      · have hL25: w (u c.1) < maxCoordinateValuation w u ∨ w (u c.2) < maxCoordinateValuation w u := by
          by_contra h
          push Not at h
          exact hf ⟨le_antisymm (hle _) h.1, le_antisymm (hle _) h.2⟩
        exact absurd hc' (hS.2.2 _ _ h12 hL25).ne'
    · rw [← hL172 j i hji hj hi'.symm]
      exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (j, i))
  have hR: dEqAdd D w δ u = maxWronskianRatio D w u^14 := by
    unfold dEqAdd
    rw [dif_neg hL3, max_eq_left (Finset.sup_le fun k _ => hL7 k)]
  rw [hR, hX]
  simp only [w334975, Valuation.map_mul, Valuation.map_pow, hL20 0 1 (by decide),
    hL20 0 2 (by decide), hL20 0 3 (by decide), hL20 0 m hm.symm]
  simp only [← pow_mul, mul_pow, mul_assoc, ← pow_add]
theorem w415594 {k l m m' : Fin 4} (hL2: k ≠ l) (hL15: k ≠ m) (hkm' : k ≠ m')
    (hlm: l ≠ m) (hL186: l ≠ m') (hmm' : m ≠ m') :
    (Finset.univ: Finset (Fin 4)) = {k, l, m, m'} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem (by simp [hL2, hL15, hkm']),
    Finset.card_insert_of_notMem (by simp [hlm, hL186]), Finset.card_pair hmm']
  rfl
theorem w006320 (k l: Fin 4) (h: k ≠ l) :
    ∃ m m' : Fin 4, k ≠ m ∧ k ≠ m' ∧ l ≠ m ∧ l ≠ m' ∧ m ≠ m' := by
  revert k l
  decide
theorem w271823 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hsum: ∑ i, u i = 0) (k l: Fin 4) (h: k ≠ l) :
    ∃ y: Fin 4, y ≠ 0 ∧ w (u k+u l) = w (u 0+u y) := by
  rw [Fin.sum_univ_four] at hsum
  have e: ∀ a b c d: F, a+b = -(c+d) → w (a+b) = w (c+d) := fun a b c d h =>
    by rw [h, Valuation.map_neg]
  fin_cases k <;> fin_cases l <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at h ⊢
  all_goals first
    | exact absurd rfl h
    | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩ | exact ⟨3, by decide, rfl⟩
    | (refine ⟨1, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨2, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨3, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨1, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨2, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨3, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
theorem w735730 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hsum: ∑ i, u i = 0) (hL0: ∀ i, u i ≠ 0) :
    ∃ k l: Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0+u y) ≤ w (u k)) ∧
      (∃ y, y ≠ 0 ∧ w (u 0+u y) ≤ w (u l)) ∧
      (w (u 0+u 1)*w (u 0+u 2)*w (u 0+u 3))^2 *
        max (w (u 0+u 1)) (max (w (u 0+u 2)) (w (u 0+u 3)))*maxCoordinateValuation w u^2 ≤
        w (u k)*w (u l)*w (u k+u l)^7 := by
  set A := maxCoordinateValuation w u with hA
  set S := max (w (u 0+u 1)) (max (w (u 0+u 2)) (w (u 0+u 3))) with hS
  have hxA: ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsA: ∀ y, w (u 0+u y) ≤ A := fun y =>
    (Valuation.map_add w _ _).trans (max_le (hxA 0) (hxA y))
  have hSA: S ≤ A := max_le (hsA 1) (max_le (hsA 2) (hsA 3))
  have hs1: w (u 0+u 1) ≤ S := le_max_left _ _
  have hL64: w (u 0+u 2) ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hL45: w (u 0+u 3) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hL5: A ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hL0 0))) (hxA 0))
  have hL14: ∀ y: Fin 4, y ≠ 0 →
      w (u 0+u 1)*w (u 0+u 2)*w (u 0+u 3) ≤ w (u 0+u y)*(A*A) := by
    intro y hy
    fin_cases y
    · exact absurd rfl hy
    · calc _ = w (u 0+u 1)*(w (u 0+u 2)*w (u 0+u 3)) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 2) (hsA 3))
    · calc _ = w (u 0+u 2)*(w (u 0+u 1)*w (u 0+u 3)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 3))
    · calc _ = w (u 0+u 3)*(w (u 0+u 1)*w (u 0+u 2)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 2))
  have C1: ∀ k l y: Fin 4, k ≠ l → w (u k) = A → y ≠ 0 → w (u 0+u y) ≤ w (u l) →
      w (u k+u l) = A → ∃ k l: Fin 4, k ≠ l ∧
        (∃ y, y ≠ 0 ∧ w (u 0+u y) ≤ w (u k)) ∧ (∃ y, y ≠ 0 ∧ w (u 0+u y) ≤ w (u l)) ∧
        (w (u 0+u 1)*w (u 0+u 2)*w (u 0+u 3))^2*S*A^2 ≤
          w (u k)*w (u l)*w (u k+u l)^7 := by
    intro k l y hL2 hk hy w352298 ht
    refine ⟨k, l, hL2, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨y, hy, w352298⟩, ?_⟩
    rw [hk, ht]
    calc _ ≤ (w (u 0+u y)*(A*A))^2*A*A^2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hL14 y hy) 2) hSA) le_rfl
      _ = w (u 0+u y)*w (u 0+u y)*A^7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w (u l)*A*A^7 := mul_le_mul' (mul_le_mul' w352298 (hsA y)) le_rfl
      _ = A*w (u l)*A^7 := by rw [mul_comm (w (u l)) A]
  have hL196: ∀ k l: Fin 4, k ≠ l → w (u k) = A → w (u l) = A → w (u k+u l) = S →
      ∃ k l: Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0+u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0+u y) ≤ w (u l)) ∧
        (w (u 0+u 1)*w (u 0+u 2)*w (u 0+u 3))^2*S*A^2 ≤
          w (u k)*w (u l)*w (u k+u l)^7 := by
    intro k l hL2 hk hl ht
    refine ⟨k, l, hL2, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨1, by decide, hl ▸ hsA 1⟩, ?_⟩
    rw [hk, hl, ht]
    have hP: w (u 0+u 1)*w (u 0+u 2)*w (u 0+u 3) ≤ S*S*S :=
      mul_le_mul' (mul_le_mul' hs1 hL64) hL45
    calc _ ≤ (S*S*S)^2*S*A^2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) le_rfl) le_rfl
      _ = A*A*S^7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hk' : w (u k) = A := hk.symm
  have two: ∃ l, l ≠ k ∧ w (u l) = A := by
    by_contra hc
    push Not at hc
    have hlt: ∀ i ∈ Finset.univ.erase k, w (u i) < A := fun i hi =>
      lt_of_le_of_ne (hxA i) (hc i (Finset.ne_of_mem_erase hi))
    have := Valuation.map_sum_lt w hL5 hlt
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hsum, zero_sub, Valuation.map_neg] at this
    exact absurd hk' this.ne
  obtain ⟨l, hlk, hl⟩ := two
  have hL2: k ≠ l := hlk.symm
  obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := w006320 k l hL2
  have hU := w415594 hL2 h1 h2 h3 h4 h5
  have hL87: u k+u l+u m+u m' = 0 := by
    have hs := hsum
    rw [hU, Finset.sum_insert (by simp [hL2, h1, h2]), Finset.sum_insert (by simp [h3, h4]),
      Finset.sum_pair h5] at hs
    linear_combination hs
  by_cases ht: w (u k+u l) = A
  · exact C1 k l 1 hL2 hk' (by decide) (hl ▸ hsA 1) ht
  have hL218: w (u k+u l) < A :=
    lt_of_le_of_ne ((Valuation.map_add w _ _).trans (max_le (hxA k) (hxA l))) ht
  have hmm: w (u m+u m') = w (u k+u l) := by
    rw [show u m+u m' = -(u k+u l) by linear_combination hL87, Valuation.map_neg]
  obtain ⟨y, hy, hL219⟩ := w271823 w u hsum k l hL2
  have R: ∀ a b: Fin 4, k ≠ a → l ≠ a → u k+u l+u a+u b = 0 →
      (Finset.univ: Finset (Fin 4)) = {k, l, a, b} → w (u k+u l) ≤ w (u a) →
      ∃ k l: Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0+u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0+u y) ≤ w (u l)) ∧
        (w (u 0+u 1)*w (u 0+u 2)*w (u 0+u 3))^2*S*A^2 ≤
          w (u k)*w (u l)*w (u k+u l)^7 := by
    intro a b hka hla hab w771119 w630299
    by_cases hxa: w (u a) = A
    · have hb: w (u b) = A := by
        rw [show u b = -((u k+u l)+u a) by linear_combination hab, Valuation.map_neg,
          Valuation.map_add_eq_of_lt_right w (by rw [hxa]; exact hL218), hxa]
      have hL32: ∀ i, w (u i) = A := by
        intro i
        have hi: i ∈ ({k, l, a, b}: Finset (Fin 4)) := w771119 ▸ Finset.mem_univ i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact hk'
        · exact hl
        · exact hxa
        · exact hb
      have hmax: ∃ y: Fin 4, y ≠ 0 ∧ w (u 0+u y) = S := by
        rcases max_choice (w (u 0+u 2)) (w (u 0+u 3)) with h23 | h23 <;>
        rcases max_choice (w (u 0+u 1)) (max (w (u 0+u 2)) (w (u 0+u 3))) with h | h
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨2, by decide, (h.trans h23).symm⟩
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨3, by decide, (h.trans h23).symm⟩
      obtain ⟨y', hy', w047883⟩ := hmax
      exact hL196 0 y' hy'.symm (hL32 0) (hL32 y') w047883
    · have hL217: w (u a) < A := lt_of_le_of_ne (hxA a) hxa
      have hL203: w (u k+u a) = A := by
        rw [Valuation.map_add_eq_of_lt_left w (by rw [hk']; exact hL217), hk']
      exact C1 k a y hka hk' hy (hL219 ▸ w630299) hL203
  rcases Valuation.map_add' w (u m) (u m') with h | h <;> rw [hmm] at h
  · exact R m m' h1 h3 hL87 hU h
  · exact R m' m h2 h4 (by linear_combination hL87) (by rw [hU, Finset.pair_comm]) h
theorem w151508 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (η: F) (hS: DepTauCardDepData D S.finsuppStrictBound u η)
    (d: S.Dir): V (S.w d) u η ≤ maxWronskianRatio D (S.w d) u^14 := by
  obtain ⟨hS1, hS2, -⟩ := hS
  have hN: ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have hL1: ∀ i, (∃ y, y ≠ 0 ∧ S.w d (u 0+u y) ≤ S.w d (u i)) →
      S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u := by
    rintro i ⟨y, hy, h⟩
    refine le_antisymm (hN i) (not_lt.mp fun hlt => ?_)
    rw [← hS1 y hy] at hlt
    exact absurd (w899637 S d hlt) (not_lt.mpr h)
  obtain ⟨k, l, hL2, hk, hl, hP⟩ := w735730 (S.w d) u hu.eq hu.ne
  have hom: S.w d (subringIdentity D (u k / u l)) = S.w d η*S.w d (u k+u l) := by
    rw [← map_mul]
    exact Valuation.map_eq_of_sub_lt _ (w899637 S d (hS2 k l hL2 (hL1 k hk) (hL1 l hl)))
  have hpp: pp D (S.w d) u k l ≤ maxWronskianRatio D (S.w d) u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  refine le_trans ?_ (pow_le_pow_left' hpp 14)
  have hL5: (0: Γ) < maxCoordinateValuation (S.w d) u^2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.2 (((S.w d).ne_zero_iff).2 (hu.ne 0))) ?_) 2
    exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0)
  have hV: V (S.w d) u η = (S.w d η^7*((S.w d (u 0+u 1)*S.w d (u 0+u 2) *
      S.w d (u 0+u 3))^2*max (S.w d (u 0+u 1))
        (max (S.w d (u 0+u 2)) (S.w d (u 0+u 3)))))^14 := by
    simp only [V, mul_pow, ← pow_mul, mul_assoc]
  rw [hV]
  apply pow_le_pow_left'
  unfold pp
  rw [map_mul, map_mul, map_pow, hom, le_div_iff₀ hL5]
  calc _ = S.w d η^7*((S.w d (u 0+u 1)*S.w d (u 0+u 2)*S.w d (u 0+u 3))^2 *
        max (S.w d (u 0+u 1)) (max (S.w d (u 0+u 2)) (S.w d (u 0+u 3))) *
          maxCoordinateValuation (S.w d) u^2) := by ac_rfl
    _ ≤ S.w d η^7*(S.w d (u k)*S.w d (u l)*S.w d (u k+u l)^7) :=
        mul_le_mul' le_rfl hP
    _ = _ := by rw [mul_pow]; ac_rfl
theorem w259779 {p q r: Γ} (h: q ≤ max r p) (hr: r < q): q ≤ p := by
  rcases le_max_iff.mp h with h | h
  · exact absurd h (not_le.mpr hr)
  · exact h
theorem w444005 {F: Type} [Field F] (w: Valuation F Γ) (g h: F) :
    w g ≤ max (w (g+h)) (w h) := by
  have := w.map_sub (g+h) h
  rwa [add_sub_cancel_right] at this
theorem w754737 {F: Type} [Field F] (w: Valuation F Γ) (a b c: F) :
    w (a - b - c) ≤ max (w a) (max (w b) (w c)) := by
  calc w (a - b - c) ≤ max (w (a - b)) (w c) := w.map_sub _ _
    _ ≤ max (max (w a) (w b)) (w c) := max_le_max (w.map_sub _ _) le_rfl
    _ = max (w a) (max (w b) (w c)) := max_assoc _ _ _
theorem w982737 {N a e: Γ} (hN: N ≠ 0) (ha: a ≠ 0) (he: e ≠ 0) :
    N*a*(e*N)^7 / N^2 = e^7*N^6*a := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel
set_option maxRecDepth 6000 in
theorem w225635 {N x e: Γ} (hN: N ≠ 0) (hx: x ≠ 0) (he: e ≠ 0) :
    e^98*(x*N*N)^28*N^14 = (e^14*x^4*N^10)^7 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel
theorem w670168 {N x e: Γ} (hN: N ≠ 0) (hx: x ≠ 0) (he: e ≠ 0) :
    (x / N)^7*(e^7*N^6*x)^2 / (x / N)^5 = e^14*x^4*N^10 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel
theorem w138635 {N z e: Γ} (hN: N ≠ 0) (hz: z ≠ 0) (he: e ≠ 0) :
    N*(e*z)^7 = e^7*z*(N*z^6) ∧ z*(e*N)^7 = e^7*z*(N*N^6) := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨z', rfl⟩ := WithZero.ne_zero_iff_exists.mp hz
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  constructor <;> congr 1 <;> apply Multiplicative.toAdd.injective <;>
    simp only [toAdd_mul, toAdd_div, toAdd_pow] <;> abel
theorem w183027 {e N v v' : Γ} (hN: N ≠ 0) (h: v ≤ v') :
    (e*v)^7 / N^2 ≤ (e*v')^7 / N^2 :=
  div_le_div₀ zero_le (pow_le_pow_left' (mul_le_mul_right h e) 7)
    (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl
theorem w754450 {e N z p: Γ} (hN: N ≠ 0) (hz: z ≠ 0) (he: e ≠ 0) (hL283: z ≤ N)
    (hL177: z ≤ p): N*N*((e*z)^7 / N^2) ≤ N*p*((e*N)^7 / N^2) := by
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_right
  have h1: N*(e*z)^7 ≤ z*(e*N)^7 := by
    rw [(w138635 hN hz he).1, (w138635 hN hz he).2]
    exact mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hL283 6) N) _
  calc N*((e*z)^7 / N^2) = N*(e*z)^7 / N^2 := (mul_div_assoc _ _ _).symm
    _ ≤ z*(e*N)^7 / N^2 :=
      div_le_div₀ zero_le h1 (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl
    _ = z*((e*N)^7 / N^2) := mul_div_assoc _ _ _
    _ ≤ p*((e*N)^7 / N^2) := mul_le_mul_left hL177 _
theorem w057280 {a b c d x y z N: Γ} (ha: a ≤ N)
    (hex: a = N ∨ b = N ∨ c = N ∨ d = N)
    (t1: a ≤ max x b) (hL221: b ≤ max x a) (hL269: c ≤ max y a)
    (w823203: a ≤ max z d) (hL262: d ≤ max z a) (hL77: b ≤ x ∨ d ≤ x) :
    ¬ (x < N ∧ y < N ∧ z < N) := by
  rintro ⟨hx, hy, hz⟩
  have hA: a = N := by
    rcases hex with h | h | h | h
    · exact h
    · have := w259779 hL221 (by rw [h]; exact hx)
      rw [h] at this
      exact le_antisymm ha this
    · have := w259779 hL269 (by rw [h]; exact hy)
      rw [h] at this
      exact le_antisymm ha this
    · have := w259779 hL262 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  subst hA
  have hB := w259779 t1 hx
  have hD := w259779 w823203 hz
  rcases hL77 with h | h
  · exact absurd (hB.trans h) (not_le.mpr hx)
  · exact absurd (hD.trans h) (not_le.mpr hx)
theorem w369189 {a b c d z N e: Γ} (hN: N ≠ 0) (he: e ≠ 0) (hL63: z ≠ 0)
    (ha: a ≤ N) (hb: b ≤ N) (hc: c ≤ N) (hd: d ≤ N)
    (hex: a = N ∨ b = N ∨ c = N ∨ d = N) (hz: z < N)
    (t1: a ≤ max z d) (t2: d ≤ max z a) (w823203: b ≤ max z c) (w748634: c ≤ max z b)
    (hL285: z ≤ max b c) (hL261: z ≤ max a d) :
    a*c*((e*N)^7 / N^2) ≤ max (a*b) (c*d)*((e*N)^7 / N^2) ∧
    b*d*((e*N)^7 / N^2) ≤ max (a*b) (c*d)*((e*N)^7 / N^2) ∧
    a*d*((e*z)^7 / N^2) ≤ max (a*b) (c*d)*((e*N)^7 / N^2) ∧
    b*c*((e*z)^7 / N^2) ≤ max (a*b) (c*d)*((e*N)^7 / N^2) := by
  have hC := w183027 (e := e) hN hz.le
  have key: (a = N ∧ d = N) ∨ (b = N ∧ c = N) := by
    rcases hex with h | h | h | h
    · refine Or.inl ⟨h, ?_⟩
      have := w259779 t1 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hd this
    · refine Or.inr ⟨h, ?_⟩
      have := w259779 w823203 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hc this
    · refine Or.inr ⟨?_, h⟩
      have := w259779 w748634 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hb this
    · refine Or.inl ⟨?_, h⟩
      have := w259779 t2 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  rcases key with ⟨ha', hd'⟩ | ⟨hb', hc'⟩
  · rw [ha', hd'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_comm N c]
      exact mul_le_mul_left (le_max_right _ _) _
    · rw [mul_comm b N]
      exact mul_le_mul_left (le_max_left _ _) _
    · rcases le_max_iff.mp hL285 with h | h
      · exact (w754450 hN hL63 he hz.le h).trans
          (mul_le_mul_left (le_max_left _ _) _)
      · refine (w754450 hN hL63 he hz.le h).trans ?_
        rw [mul_comm N c]
        exact mul_le_mul_left (le_max_right _ _) _
    · calc b*c*((e*z)^7 / N^2) ≤ b*N*((e*N)^7 / N^2) :=
            mul_le_mul' (mul_le_mul_right hc b) hC
        _ = N*b*((e*N)^7 / N^2) := by rw [mul_comm b N]
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  · rw [hb', hc'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mul_le_mul_left (le_max_left _ _) _
    · exact mul_le_mul_left (le_max_right _ _) _
    · exact (mul_le_mul' (mul_le_mul_right hd a) hC).trans
        (mul_le_mul_left (le_max_left _ _) _)
    · rcases le_max_iff.mp hL261 with h | h
      · refine (w754450 hN hL63 he hz.le h).trans ?_
        rw [mul_comm N a]
        exact mul_le_mul_left (le_max_left _ _) _
      · exact (w754450 hN hL63 he hz.le h).trans
          (mul_le_mul_left (le_max_right _ _) _)
theorem w157746 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {a b: F} (h: S.w d a ≤ S.w d b): S.finsuppStrictBound a ≤ S.finsuppStrictBound b :=
  not_lt.mp fun h' => not_le.mpr (w899637 S d h') h
theorem w421779 {a b N: Γ} (ha: a ≤ N) (hb: b ≤ N) (hN: N ≠ 0)
    (h: a < N ∨ b < N): a*b < N*N := by
  have hp: 0 < N := pos_iff_ne_zero.mpr hN
  rcases h with h | h
  · exact (mul_le_mul_right hb a).trans_lt (mul_lt_mul_of_pos_right h hp)
  · exact (mul_le_mul_left ha b).trans_lt (mul_lt_mul_of_pos_left h hp)
theorem w270376 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hsum: u 0+u 1+u 2+u 3 = 0) (C: Γ → Γ) (M: Γ)
    (hL6: w (u 0)*w (u 1)*C (w (u 0+u 1)) ≤ M)
    (h23: w (u 2)*w (u 3)*C (w (u 0+u 1)) ≤ M)
    (hL8: w (u 0)*w (u 2)*C (w (u 0+u 2)) ≤ M)
    (h13: w (u 1)*w (u 3)*C (w (u 0+u 2)) ≤ M)
    (hL9: w (u 0)*w (u 3)*C (w (u 0+u 3)) ≤ M)
    (h12: w (u 1)*w (u 2)*C (w (u 0+u 3)) ≤ M) :
    ∀ k l, k ≠ l → w (u k)*w (u l)*C (w (u k+u l)) ≤ M := by
  have hL12: w (u 2+u 3) = w (u 0+u 1) := by
    rw [show u 2+u 3 = -(u 0+u 1) by linear_combination hsum, Valuation.map_neg]
  have hL13: w (u 1+u 3) = w (u 0+u 2) := by
    rw [show u 1+u 3 = -(u 0+u 2) by linear_combination hsum, Valuation.map_neg]
  have hL19: w (u 1+u 2) = w (u 0+u 3) := by
    rw [show u 1+u 2 = -(u 0+u 3) by linear_combination hsum, Valuation.map_neg]
  intro k l hL2
  fin_cases k <;> fin_cases l
  all_goals (try simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at hL2 ⊢)
  all_goals first
    | exact absurd rfl hL2
    | exact hL6
    | exact hL8
    | exact hL9
    | (rw [hL19]; exact h12)
    | (rw [hL13]; exact h13)
    | (rw [hL12]; exact h23)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact hL6)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact hL8)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact hL9)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), hL19]; exact h12)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), hL13]; exact h13)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), hL12]; exact h23)
theorem w764533 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (η: F) (hS: DepTauCardDepData D S.finsuppStrictBound u η)
    (d: S.Dir) (hn: pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u) (hN: ¬ CondSuccCondition D (S.w d) u) :
    V (S.w d) u η ≤ maxNonnegative_2 D (S.w d) (S.δ d) u := by
  classical
  obtain ⟨hS1, hS2, w578794⟩ := hS
  by_cases hη: η = 0
  · have h0: V (S.w d) u η = 0 := by simp [V, hη]
    rw [h0]
    exact zero_le
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hL0 := hu.ne
  have hL11: ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have hle: ∀ i, S.w d (u i) ≤ maxCoordinateValuation (S.w d) u := fun i =>
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ i)
  obtain ⟨i0, -, w802658⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (u i))
  obtain ⟨hL88, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (u i))
  change maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u i0) at w802658
  change maxCoordinateValuation (S.w d) u = S.w d (u hL88) at hj0
  have hex: S.w d (u 0) = maxCoordinateValuation (S.w d) u ∨ S.w d (u 1) = maxCoordinateValuation (S.w d) u ∨
      S.w d (u 2) = maxCoordinateValuation (S.w d) u ∨ S.w d (u 3) = maxCoordinateValuation (S.w d) u := by
    fin_cases hL88
    · exact Or.inl hj0.symm
    · exact Or.inr (Or.inl hj0.symm)
    · exact Or.inr (Or.inr (Or.inl hj0.symm))
    · exact Or.inr (Or.inr (Or.inr hj0.symm))
  have hw0: ∀ g: F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hai: ∀ i, S.w d (u i) ≠ 0 := fun i => hw0 _ (hL0 i)
  have hL29: maxCoordinateValuation (S.w d) u ≠ 0 := hj0 ▸ hai hL88
  have hL113: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := w802658 ▸ (Valuation.ne_zero_iff _).mpr (hL0 i0)
  have hL17: 0 < maxCoordinateValuation (S.w d) u^2 := pow_pos (pos_iff_ne_zero.mpr hL29) 2
  have hL204: 0 < maxCoordinateValuation S.finsuppStrictBound u^2 := pow_pos (pos_iff_ne_zero.mpr hL113) 2
  have he: S.w d η ≠ 0 := hw0 _ hη
  have hX: ∀ k, k ≠ 0 → S.w d (u 0+u k) ≠ 0 := fun k hk => hw0 _ (hu.off 0 k (Ne.symm hk))
  have hL156: u 2+u 3 = -(u 0+u 1) := by linear_combination hsum
  have hL159: u 1+u 3 = -(u 0+u 2) := by linear_combination hsum
  have hL133: u 1+u 2 = -(u 0+u 3) := by linear_combination hsum
  have hL12: S.w d (u 2+u 3) = S.w d (u 0+u 1) := by rw [hL156, Valuation.map_neg]
  have hL13: S.w d (u 1+u 3) = S.w d (u 0+u 2) := by rw [hL159, Valuation.map_neg]
  have hL19: S.w d (u 1+u 2) = S.w d (u 0+u 3) := by rw [hL133, Valuation.map_neg]
  have hL26: S.finsuppStrictBound (u 0+u 1) = maxCoordinateValuation S.finsuppStrictBound u := hS1 1 (by decide)
  have hL148: S.finsuppStrictBound (u 0+u 2) = maxCoordinateValuation S.finsuppStrictBound u := hS1 2 (by decide)
  have hL153: S.finsuppStrictBound (u 0+u 3) = maxCoordinateValuation S.finsuppStrictBound u := hS1 3 (by decide)
  have hL165: S.finsuppStrictBound (u 2+u 3) = maxCoordinateValuation S.finsuppStrictBound u := by rw [hL156, Valuation.map_neg, hL26]
  have hL106: S.finsuppStrictBound (u 1+u 3) = maxCoordinateValuation S.finsuppStrictBound u := by rw [hL159, Valuation.map_neg, hL148]
  have hL109: S.finsuppStrictBound (u 1+u 2) = maxCoordinateValuation S.finsuppStrictBound u := by rw [hL133, Valuation.map_neg, hL153]
  have hL23: ∀ (g: F) k, S.finsuppStrictBound g = maxCoordinateValuation S.finsuppStrictBound u → S.w d g ≤ S.w d (u k) →
      S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := fun g k hg h =>
    le_antisymm (hL11 k) (hg ▸ w157746 S d h)
  have hL34: ∀ k, S.w d (u k) = maxCoordinateValuation (S.w d) u → S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := fun k h =>
    hL23 (u i0) k w802658.symm (h ▸ hle i0)
  have w998640: ∀ (g: F) k, S.finsuppStrictBound (g+u k) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound g < maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := by
    intro g k hs hg
    have := S.finsuppStrictBound.map_add g (u k)
    rw [hs] at this
    exact le_antisymm (hL11 k) (w259779 this hg)
  have hpp: ∀ k l, k ≠ l → S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u →
      pp D (S.w d) u k l = S.w d (u k)*S.w d (u l) *
        ((S.w d η*S.w d (u k+u l))^7 / maxCoordinateValuation (S.w d) u^2) := by
    intro k l hL2 hk hl
    have h := w899637 S d (hS2 k l hL2 hk hl)
    have hom: S.w d (subringIdentity D (u k / u l)) = S.w d η*S.w d (u k+u l) := by
      rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
    simp only [pp, map_mul, map_pow, hom, mul_div_assoc]
  have hL125: ∀ k l, pp D (S.w d) u k l ≤ maxWronskianRatio D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  obtain ⟨⟨w456038, l1⟩, -, hep⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c: Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  change maxWronskianRatio D (S.w d) u = pp D (S.w d) u w456038 l1 at hep
  have hL112: w456038 ≠ l1 := by
    rintro rfl
    have h0: pp D (S.w d) u w456038 w456038 = 0 := by
      simp [pp, subringIdentity, div_self (hL0 w456038)]
    rw [hep, h0] at hn
    exact absurd hn (not_lt.mpr zero_le)
  have hL144: S.finsuppStrictBound (u w456038) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u l1) = maxCoordinateValuation S.finsuppStrictBound u := by
    by_contra hc
    have hlt: S.finsuppStrictBound (u w456038) < maxCoordinateValuation S.finsuppStrictBound u ∨ S.finsuppStrictBound (u l1) < maxCoordinateValuation S.finsuppStrictBound u := by
      rcases not_and_or.mp hc with h | h
      · exact Or.inl (lt_of_le_of_ne (hL11 w456038) h)
      · exact Or.inr (lt_of_le_of_ne (hL11 l1) h)
    have h3 := w578794 w456038 l1 hL112 hlt
    obtain ⟨⟨w475049, l2Impl⟩, -, hL50⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
    change maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u w475049 l2Impl at hL50
    rw [hL50] at h3
    simp only [pp] at h3
    have h4 := w899637 S d ((div_lt_div_iff_of_pos_right hL204).mp h3)
    have h5: pp D (S.w d) u w456038 l1 < pp D (S.w d) u w475049 l2Impl := by
      simp only [pp]
      exact (div_lt_div_iff_of_pos_right hL17).mpr h4
    exact absurd (hep ▸ hL125 w475049 l2Impl) (not_le.mpr h5)
  have hNN: max (S.w d (u 0)*S.w d (u 1)) (S.w d (u 2)*S.w d (u 3)) *
      ((S.w d η*S.w d (u 0+u 1))^7 / maxCoordinateValuation (S.w d) u^2) ≤ pairedWronskianRatio D (S.w d) u := by
    unfold pairedWronskianRatio
    by_cases hA: S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u
    · by_cases hB: S.finsuppStrictBound (u 2) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u
      · rw [hpp 0 1 (by decide) hA.1 hA.2, hpp 2 3 (by decide) hB.1 hB.2, hL12]
        rcases le_total (S.w d (u 0)*S.w d (u 1)) (S.w d (u 2)*S.w d (u 3)) with h | h
        · rw [max_eq_right h]
          exact le_max_right _ _
        · rw [max_eq_left h]
          exact le_max_left _ _
      · have hlt: S.finsuppStrictBound (u 2*u 3) < S.finsuppStrictBound (u 0*u 1) := by
          rw [map_mul, map_mul, hA.1, hA.2]
          refine w421779 (hL11 2) (hL11 3) hL113 ?_
          rcases not_and_or.mp hB with h | h
          · exact Or.inl (lt_of_le_of_ne (hL11 2) h)
          · exact Or.inr (lt_of_le_of_ne (hL11 3) h)
        have h := w899637 S d hlt
        rw [map_mul, map_mul] at h
        rw [max_eq_left h.le, hpp 0 1 (by decide) hA.1 hA.2]
        exact le_max_left _ _
    · have hB: S.finsuppStrictBound (u 2) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := by
        rcases not_and_or.mp hA with h | h
        · have h' := lt_of_le_of_ne (hL11 0) h
          exact ⟨w998640 _ 2 hL148 h', w998640 _ 3 hL153 h'⟩
        · have h' := lt_of_le_of_ne (hL11 1) h
          exact ⟨w998640 _ 2 hL109 h', w998640 _ 3 hL106 h'⟩
      have hlt: S.finsuppStrictBound (u 0*u 1) < S.finsuppStrictBound (u 2*u 3) := by
        rw [map_mul, map_mul, hB.1, hB.2]
        refine w421779 (hL11 0) (hL11 1) hL113 ?_
        rcases not_and_or.mp hA with h | h
        · exact Or.inl (lt_of_le_of_ne (hL11 0) h)
        · exact Or.inr (lt_of_le_of_ne (hL11 1) h)
      have h := w899637 S d hlt
      rw [map_mul, map_mul] at h
      rw [max_eq_right h.le, hpp 2 3 (by decide) hB.1 hB.2, hL12]
      exact le_max_right _ _
  have hcontra: ∀ M, (∀ k l, k ≠ l → S.w d (u k)*S.w d (u l) *
      ((S.w d η*S.w d (u k+u l))^7 / maxCoordinateValuation (S.w d) u^2) ≤ M) →
      M ≤ pairedWronskianRatio D (S.w d) u → False := by
    intro M hM w509288
    have := hM w456038 l1 hL112
    rw [← hpp w456038 l1 hL112 hL144.1 hL144.2, ← hep] at this
    exact absurd (this.trans w509288) (not_le.mpr hn)
  have tr: ∀ k l, S.w d (u k) ≤ max (S.w d (u k+u l)) (S.w d (u l)) := fun k l =>
    w444005 _ _ _
  have hL145 := tr 0 1
  have t10: S.w d (u 1) ≤ max (S.w d (u 0+u 1)) (S.w d (u 0)) := by
    have := tr 1 0; rwa [add_comm (u 1) (u 0)] at this
  have hL250 := tr 0 2
  have hL137: S.w d (u 2) ≤ max (S.w d (u 0+u 2)) (S.w d (u 0)) := by
    have := tr 2 0; rwa [add_comm (u 2) (u 0)] at this
  have hL171 := tr 0 3
  have hL155: S.w d (u 3) ≤ max (S.w d (u 0+u 3)) (S.w d (u 0)) := by
    have := tr 3 0; rwa [add_comm (u 3) (u 0)] at this
  have hL255: S.w d (u 2) ≤ max (S.w d (u 0+u 1)) (S.w d (u 3)) := by
    have := tr 2 3; rwa [hL12] at this
  have hL299: S.w d (u 3) ≤ max (S.w d (u 0+u 1)) (S.w d (u 2)) := by
    have := tr 3 2; rwa [add_comm (u 3) (u 2), hL12] at this
  have hL190: S.w d (u 1) ≤ max (S.w d (u 0+u 2)) (S.w d (u 3)) := by
    have := tr 1 3; rwa [hL13] at this
  have hL198: S.w d (u 3) ≤ max (S.w d (u 0+u 2)) (S.w d (u 1)) := by
    have := tr 3 1; rwa [add_comm (u 3) (u 1), hL13] at this
  have hL185: S.w d (u 1) ≤ max (S.w d (u 0+u 3)) (S.w d (u 2)) := by
    have := tr 1 2; rwa [hL19] at this
  have hL211: S.w d (u 2) ≤ max (S.w d (u 0+u 3)) (S.w d (u 1)) := by
    have := tr 2 1; rwa [add_comm (u 2) (u 1), hL19] at this
  have hL168: S.w d (u 0+u 1) ≤ max (S.w d (u 2)) (S.w d (u 3)) := by
    rw [← hL12]; exact (S.w d).map_add _ _
  have hL226: S.w d (u 0+u 2) ≤ max (S.w d (u 1)) (S.w d (u 3)) := by
    rw [← hL13]; exact (S.w d).map_add _ _
  have hL294: S.w d (u 0+u 3) ≤ max (S.w d (u 1)) (S.w d (u 2)) := by
    rw [← hL19]; exact (S.w d).map_add _ _
  have hL136: S.w d (u 0+u 1) ≤ max (S.w d (u 0)) (S.w d (u 1)) := (S.w d).map_add _ _
  have hL287: S.w d (u 0+u 2) ≤ max (S.w d (u 0)) (S.w d (u 2)) := (S.w d).map_add _ _
  have hL271: S.w d (u 0+u 3) ≤ max (S.w d (u 0)) (S.w d (u 3)) := (S.w d).map_add _ _
  have hL39: ∀ k, S.w d (u 0+u k) ≤ maxCoordinateValuation (S.w d) u := fun k =>
    ((S.w d).map_add _ _).trans (max_le (hle 0) (hle k))
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have ht: ∀ k, k ≠ 0 → S.w d (2*u 0) < S.w d (u 0+u k) := by
    intro k hk
    apply w899637 S d
    rw [map_mul, hS1 k hk]
    exact (mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr
      ((Valuation.ne_zero_iff _).mpr (hL0 0))) h2).trans_le (hL11 0)
  have m1: S.w d (u 0+u 1) ≤
      max (S.w d (2*u 0)) (max (S.w d (u 0+u 2)) (S.w d (u 0+u 3))) := by
    rw [show u 0+u 1 = 2*u 0 - (u 0+u 2) - (u 0+u 3) by linear_combination hsum]
    exact w754737 _ _ _ _
  have w066881: S.w d (u 0+u 2) ≤
      max (S.w d (2*u 0)) (max (S.w d (u 0+u 1)) (S.w d (u 0+u 3))) := by
    rw [show u 0+u 2 = 2*u 0 - (u 0+u 1) - (u 0+u 3) by linear_combination hsum]
    exact w754737 _ _ _ _
  have hL288: S.w d (u 0+u 3) ≤
      max (S.w d (2*u 0)) (max (S.w d (u 0+u 1)) (S.w d (u 0+u 2))) := by
    rw [show u 0+u 3 = 2*u 0 - (u 0+u 1) - (u 0+u 2) by linear_combination hsum]
    exact w754737 _ _ _ _
  have hL77: S.w d (u 1) ≤ S.w d (u 0+u 1) ∨ S.w d (u 3) ≤ S.w d (u 0+u 1) := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  have hA1 := w057280 (hle 0) hex hL145 t10 hL137 hL171 hL155 hL77
  have hL200: S.w d (u 0+u 2) < maxCoordinateValuation (S.w d) u → S.w d (u 0+u 1) = maxCoordinateValuation (S.w d) u →
      S.w d (u 0+u 3) = maxCoordinateValuation (S.w d) u → False := by
    intro hz h1 h3
    have hex' : S.w d (u 0) = maxCoordinateValuation (S.w d) u ∨ S.w d (u 1) = maxCoordinateValuation (S.w d) u ∨
        S.w d (u 3) = maxCoordinateValuation (S.w d) u ∨ S.w d (u 2) = maxCoordinateValuation (S.w d) u := by
      rcases hex with h | h | h | h <;> simp [h]
    have w042391 := w369189 (e := S.w d η) hL29 he (hX 2 (by decide)) (hle 0) (hle 1)
      (hle 3) (hle 2) hex' hz hL250 hL137 hL190 hL198 hL226 hL287
    rw [mul_comm (S.w d (u 3)) (S.w d (u 2))] at w042391
    refine hcontra _ (w270376 (S.w d) u hsum
      (fun v => (S.w d η*v)^7 / maxCoordinateValuation (S.w d) u^2) _ ?_ ?_ w042391.2.2.1 w042391.2.2.2 ?_ ?_) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h3]; exact w042391.1
    · simp only [h3]; exact w042391.2.1
    · rw [h1] at hNN; exact hNN
  have hL293: S.w d (u 0+u 3) < maxCoordinateValuation (S.w d) u → S.w d (u 0+u 1) = maxCoordinateValuation (S.w d) u →
      S.w d (u 0+u 2) = maxCoordinateValuation (S.w d) u → False := by
    intro hz h1 h2'
    have w042391 := w369189 (e := S.w d η) hL29 he (hX 3 (by decide)) (hle 0) (hle 1)
      (hle 2) (hle 3) hex hz hL171 hL155 hL185 hL211 hL294 hL271
    refine hcontra _ (w270376 (S.w d) u hsum
      (fun v => (S.w d η*v)^7 / maxCoordinateValuation (S.w d) u^2) _ ?_ ?_ ?_ ?_ w042391.2.2.1 w042391.2.2.2) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h2']; exact w042391.1
    · simp only [h2']; exact w042391.2.1
    · rw [h1] at hNN; exact hNN
  have hX2: S.w d (u 0+u 2) = maxCoordinateValuation (S.w d) u := by
    by_contra hL65
    have hL18 := lt_of_le_of_ne (hL39 2) hL65
    have hX1: S.w d (u 0+u 1) = maxCoordinateValuation (S.w d) u := by
      by_contra hL82
      have hL41 := lt_of_le_of_ne (hL39 1) hL82
      have hL42: S.w d (u 0+u 3) < maxCoordinateValuation (S.w d) u := by
        refine lt_of_le_of_ne (hL39 3) fun h3 => ?_
        have := hL288.trans_lt (max_lt ((ht 1 (by decide)).trans hL41) (max_lt hL41 hL18))
        exact absurd h3 this.ne
      exact hA1 ⟨hL41, hL18, hL42⟩
    have hL36: S.w d (u 0+u 3) = maxCoordinateValuation (S.w d) u := by
      by_contra hL100
      have hL42 := lt_of_le_of_ne (hL39 3) hL100
      have := m1.trans_lt (max_lt ((ht 2 (by decide)).trans hL18) (max_lt hL18 hL42))
      exact absurd hX1 this.ne
    exact hL200 hL18 hX1 hL36
  have hL36: S.w d (u 0+u 3) = maxCoordinateValuation (S.w d) u := by
    by_contra hL100
    have hL42 := lt_of_le_of_ne (hL39 3) hL100
    have hX1: S.w d (u 0+u 1) = maxCoordinateValuation (S.w d) u := by
      by_contra hL82
      have hL41 := lt_of_le_of_ne (hL39 1) hL82
      have := w066881.trans_lt (max_lt ((ht 1 (by decide)).trans hL41) (max_lt hL41 hL42))
      exact absurd hX2 this.ne
    exact hL293 hL42 hX1 hX2
  have hL201: min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) ≤
      S.w d (u 0+u 1) := by
    rcases hL77 with h | h
    · exact min_le_of_left_le (max_le (hL145.trans (max_le le_rfl h)) h)
    · exact min_le_of_right_le (max_le (hL255.trans (max_le le_rfl h)) h)
  have hL33: ∀ k l, k ≠ l → S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u →
      S.w d (u k+u l) = maxCoordinateValuation (S.w d) u → S.w d (u k) = maxCoordinateValuation (S.w d) u →
      S.w d (u 0+u 1) ≤ S.w d (u l) →
      S.w d η^7*maxCoordinateValuation (S.w d) u^6*S.w d (u 0+u 1) ≤ maxWronskianRatio D (S.w d) u := by
    intro k l hL2 hk hl hs w844260 w168011
    calc S.w d η^7*maxCoordinateValuation (S.w d) u^6*S.w d (u 0+u 1)
        ≤ S.w d η^7*maxCoordinateValuation (S.w d) u^6*S.w d (u l) := mul_le_mul_right w168011 _
      _ = S.w d (u k)*S.w d (u l) *
          ((S.w d η*S.w d (u k+u l))^7 / maxCoordinateValuation (S.w d) u^2) := by
        rw [hs, w844260, ← mul_div_assoc]
        exact (w982737 hL29 (hai l) he).symm
      _ = pp D (S.w d) u k l := (hpp k l hL2 hk hl).symm
      _ ≤ maxWronskianRatio D (S.w d) u := hL125 k l
  have hL309: S.w d (u 1+u 0) = S.w d (u 0+u 1) := by rw [add_comm (u 1) (u 0)]
  have hL257: S.w d (u 2+u 0) = S.w d (u 0+u 2) := by rw [add_comm (u 2) (u 0)]
  have hL209: S.w d (u 3+u 0) = S.w d (u 0+u 3) := by rw [add_comm (u 3) (u 0)]
  have hL206: S.w d (u 2+u 1) = S.w d (u 0+u 3) := by rw [add_comm (u 2) (u 1), hL19]
  have hL249: S.w d (u 3+u 1) = S.w d (u 0+u 2) := by rw [add_comm (u 3) (u 1), hL13]
  have hL205: S.w d η^7*maxCoordinateValuation (S.w d) u^6*S.w d (u 0+u 1) ≤ maxWronskianRatio D (S.w d) u := by
    rcases hex with h | h | h | h
    · rcases le_max_iff.mp hL168 with h' | h'
      · exact hL33 0 2 (by decide) (hL34 0 h) (hL23 _ 2 hL26 h') hX2 h h'
      · exact hL33 0 3 (by decide) (hL34 0 h) (hL23 _ 3 hL26 h') hL36 h h'
    · rcases le_max_iff.mp hL168 with h' | h'
      · exact hL33 1 2 (by decide) (hL34 1 h) (hL23 _ 2 hL26 h') (hL19.trans hL36) h h'
      · exact hL33 1 3 (by decide) (hL34 1 h) (hL23 _ 3 hL26 h') (hL13.trans hX2) h h'
    · rcases le_max_iff.mp hL136 with h' | h'
      · exact hL33 2 0 (by decide) (hL34 2 h) (hL23 _ 0 hL26 h') (hL257.trans hX2) h h'
      · exact hL33 2 1 (by decide) (hL34 2 h) (hL23 _ 1 hL26 h') (hL206.trans hL36) h h'
    · rcases le_max_iff.mp hL136 with h' | h'
      · exact hL33 3 0 (by decide) (hL34 3 h) (hL23 _ 0 hL26 h') (hL209.trans hL36) h h'
      · exact hL33 3 1 (by decide) (hL34 3 h) (hL23 _ 1 hL26 h') (hL249.trans hX2) h h'
  have hL142 := hX 1 (by decide)
  have hL235: 0 < smallerPairValuationRatio (S.w d) u := by
    unfold smallerPairValuationRatio
    refine div_pos (lt_min ?_ ?_) (pos_iff_ne_zero.mpr hL29)
    · exact (pos_iff_ne_zero.mpr (hai 0)).trans_le (le_max_left _ _)
    · exact (pos_iff_ne_zero.mpr (hai 2)).trans_le (le_max_left _ _)
  have hL110: smallerPairValuationRatio (S.w d) u ≤ S.w d (u 0+u 1) / maxCoordinateValuation (S.w d) u := by
    unfold smallerPairValuationRatio
    exact div_le_div₀ zero_le hL201 (pos_iff_ne_zero.mpr hL29) le_rfl
  have hV: V (S.w d) u η =
      (S.w d η^14*S.w d (u 0+u 1)^4*maxCoordinateValuation (S.w d) u^10)^7 := by
    unfold V
    rw [hX2, hL36, max_self, max_eq_right (hL39 1)]
    exact w225635 hL29 hL142 he
  have hL3: S.w d η^14*S.w d (u 0+u 1)^4*maxCoordinateValuation (S.w d) u^10 ≤
      (S.w d (u 0+u 1) / maxCoordinateValuation (S.w d) u)^7*maxWronskianRatio D (S.w d) u^2 / smallerPairValuationRatio (S.w d) u^5 := by
    rw [← w670168 hL29 hL142 he]
    exact div_le_div₀ zero_le (mul_le_mul_right (pow_le_pow_left' hL205 2) _)
      (pow_pos hL235 5) (pow_le_pow_left' hL110 5)
  unfold maxNonnegative_2
  refine le_max_of_le_left (le_max_of_le_right ?_)
  rw [hV]
  exact pow_le_pow_left' hL3 7
theorem w391815 {a b c: Γ} (hc: c ≠ 0) (h: a < b): a*c < b*c :=
  lt_of_not_ge fun h' => h.not_ge (by simpa [mul_inv_cancel_right₀ hc] using mul_le_mul_left h' c⁻¹)
theorem w524862 {a b c d: Γ} (h1: a < b) (h2: c ≤ d) (hd: d ≠ 0): a*c < b*d :=
  (mul_le_mul_right h2 a).trans_lt (w391815 hd h1)
theorem w800311 {a b c: Γ} (h: a*c < b*c): a < b :=
  lt_of_not_ge fun h' => h.not_ge (mul_le_mul_left h' c)
theorem w468118 {a b c: Γ} (hc: c ≠ 0) (h: a*c = b*c): a = b := by
  simpa [mul_inv_cancel_right₀ hc] using congrArg (· * c⁻¹) h
theorem w102820 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {a b: F} (h: S.w d a ≤ S.w d b): S.finsuppStrictBound a ≤ S.finsuppStrictBound b := by
  by_cases ha: a = 0
  · simp [ha]
  have hb: b ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hlg: logLeNatAbs (S.w d a) ≤ logLeNatAbs (S.w d b) := by
    rcases (v171196 (by simpa using ha) (by simpa using hb)).mp h with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  rw [S.size, S.size] at hlg
  rw [v171196 (by simpa using ha) (by simpa using hb), S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]
  rcases hlg.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩
theorem w096152 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (finsuppStrictBound W: Valuation F Γ)
    (hdn: ∀ a b, W a ≤ W b → finsuppStrictBound a ≤ finsuppStrictBound b) (η: F) (hS: DepTauCardDepData D finsuppStrictBound u η)
    (h1: W (u 0+u 1) < W (u 1)) (h3: W (u 0+u 1) < W (u 3)) :
    (∀ k, finsuppStrictBound (u k) = maxCoordinateValuation finsuppStrictBound u) ∧ W (u 0) = W (u 1) ∧ W (u 2) = W (u 3) := by
  have hle: ∀ k, finsuppStrictBound (u k) ≤ maxCoordinateValuation finsuppStrictBound u := fun k =>
    Finset.le_sup (f := fun i => finsuppStrictBound (u i)) (Finset.mem_univ k)
  have hs1: finsuppStrictBound (u 0+u 1) = maxCoordinateValuation finsuppStrictBound u := hS.1 1 (by decide)
  have e0: W (u 0) = W (u 1) := by
    have: u 0 = (u 0+u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2: W (u 2) = W (u 3) := by
    have hsum := hu.eq
    simp only [Fin.sum_univ_four] at hsum
    have: u 2 = -((u 0+u 1)+u 3) := by linear_combination hsum
    rw [this, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ h3]
  have f1: finsuppStrictBound (u 1) = maxCoordinateValuation finsuppStrictBound u := le_antisymm (hle 1) (by rw [← hs1]; exact hdn _ _ h1.le)
  have hL127: finsuppStrictBound (u 3) = maxCoordinateValuation finsuppStrictBound u := le_antisymm (hle 3) (by rw [← hs1]; exact hdn _ _ h3.le)
  have hL187: finsuppStrictBound (u 0) = maxCoordinateValuation finsuppStrictBound u := by
    rw [← f1]; exact le_antisymm (hdn _ _ e0.le) (hdn _ _ e0.ge)
  have f2: finsuppStrictBound (u 2) = maxCoordinateValuation finsuppStrictBound u := by
    rw [← hL127]; exact le_antisymm (hdn _ _ e2.le) (hdn _ _ e2.ge)
  refine ⟨fun k => ?_, e0, e2⟩
  match k with
  | 0 => exact hL187
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact hL127
theorem w020440 {F: Type} [Field F] (v: Valuation F Γ) {x y: F} {L: Γ}
    (hx: v x < L) (hy: v y < L): v (x - y) < L := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])
theorem w397777 {a c: Γ} (hc: c ≠ 0) (h: a ≤ c): a / c ≤ 1 := by
  rw [div_eq_mul_inv]
  calc a*c⁻¹ ≤ c*c⁻¹ := mul_le_mul_left h _
    _ = 1 := mul_inv_cancel₀ hc
theorem w871833 {a b c: Γ} (hc: c ≠ 0) (h: a*c ≤ b*c): a ≤ b :=
  le_of_not_gt fun h' => h.not_gt (w391815 hc h')
theorem w276703 {a b: Γ} (h: a < b): a^2 < b^2 := by
  rw [sq, sq]
  exact w524862 h h.le (zero_le.trans_lt h).ne'
theorem w911042 {F: Type} [Field F] (finsuppStrictBound W: Valuation F Γ) (a b: F) {L: Γ}
    (ha: finsuppStrictBound a ≤ L) (hb: finsuppStrictBound b ≤ L): ∃ z, W z = max (W a) (W b) ∧ finsuppStrictBound z ≤ L := by
  rcases le_total (W a) (W b) with h | h
  · exact ⟨b, (max_eq_right h).symm, hb⟩
  · exact ⟨a, (max_eq_left h).symm, ha⟩
theorem w549272 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x: F): subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w675441 {F: Type} [Field F] (finsuppStrictBound: Valuation F Γ) (h2: finsuppStrictBound 2 < 1) {a: F}
    {L: Γ} (hL: L ≠ 0) (ha: finsuppStrictBound a ≤ finsuppStrictBound 2*L): finsuppStrictBound a < L :=
  ha.trans_lt (by simpa using w391815 hL h2)
theorem w625953 {F: Type} [Field F] (W: Valuation F Γ) {X Y c P Q z: F}
    (hX: X*z = c*P) (hY: Y*z = c*Q) (hc: c ≠ 0) (h: W P < W Q): W X < W Y := by
  refine w800311 (c := W z) ?_
  rw [← map_mul, ← map_mul, hX, hY, map_mul, map_mul, mul_comm (W c), mul_comm (W c)]
  exact w391815 (by simpa using hc) h
theorem w855934 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (W: Valuation F Γ) (η: F)
    (hL0: ∀ k, u k ≠ 0) (hsum: u 0+u 1+u 2+u 3 = 0)
    (hom: ∀ k l, k ≠ l → W (subringIdentity D (u k / u l)) = W η*W (u k+u l))
    (w573381: ∀ k, W (u k) = W (u 1)) (h2u: W (2*u 0) < W (u 0+u 1))
    (hn: pairedWronskianRatio D W u < maxWronskianRatio D W u): W (u 0+u 1) < W (u 1+u 3) := by
  by_contra hc
  rw [not_lt] at hc
  have hL45: W (u 0+u 3) ≤ W (u 0+u 1) := by
    have e: u 0+u 3 = 2*u 0 - (u 0+u 1)+(u 1+u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_sub _ _ _).trans (max_le h2u.le le_rfl)) hc)
  have hL20: ∀ i j: Fin 4, i ≠ j → W (u i+u j) ≤ W (u 0+u 1) := by
    intro i j hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 1, 1 => exact absurd rfl hij
    | 2, 2 => exact absurd rfl hij
    | 3, 3 => exact absurd rfl hij
    | 0, 1 => exact le_rfl
    | 1, 0 => rw [add_comm]
    | 2, 3 =>
      rw [show u 2+u 3 = -(u 0+u 1) by linear_combination hsum, Valuation.map_neg]
    | 3, 2 =>
      rw [show u 3+u 2 = -(u 0+u 1) by linear_combination hsum, Valuation.map_neg]
    | 0, 2 =>
      rw [show u 0+u 2 = -(u 1+u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 2, 0 =>
      rw [show u 2+u 0 = -(u 1+u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 1, 3 => exact hc
    | 3, 1 => rw [add_comm]; exact hc
    | 0, 3 => exact hL45
    | 3, 0 => rw [add_comm]; exact hL45
    | 1, 2 =>
      rw [show u 1+u 2 = -(u 0+u 3) by linear_combination hsum, Valuation.map_neg]
      exact hL45
    | 2, 1 =>
      rw [show u 2+u 1 = -(u 0+u 3) by linear_combination hsum, Valuation.map_neg]
      exact hL45
  have hL174: ∀ i j: Fin 4, W (subringIdentity D (u i / u j)) ≤ W η*W (u 0+u 1) := by
    intro i j
    by_cases hij: i = j
    · subst hij
      rw [div_self (hL0 i)]
      simp [subringIdentity]
    · rw [hom i j hij]
      exact mul_le_mul_right (hL20 i j hij) _
  have hpp: ∀ i j, pp D W u i j ≤ pp D W u 0 1 := by
    intro i j
    unfold pp
    rw [div_eq_mul_inv _ (maxCoordinateValuation W u^2), div_eq_mul_inv _ (maxCoordinateValuation W u^2)]
    refine mul_le_mul_left ?_ _
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, w573381 i, w573381 j, w573381 0,
      hom 0 1 (by decide)]
    exact mul_le_mul_right (pow_le_pow_left' (hL174 i j) 7) _
  have hle: maxWronskianRatio D W u ≤ pairedWronskianRatio D W u :=
    (Finset.sup_le fun c _ => hpp c.1 c.2).trans (le_max_left _ _)
  exact absurd hn (not_lt.mpr hle)
theorem w580326 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (finsuppStrictBound W: Valuation F Γ) (δ q: F → F) (η: F)
    (hL21: ∀ a b, finsuppStrictBound a < finsuppStrictBound b → W a < W b) (hdn: ∀ a b, W a ≤ W b → finsuppStrictBound a ≤ finsuppStrictBound b)
    (h2: finsuppStrictBound 2 < 1) (hL4: (2: F) ≠ 0) (hS: DepTauCardDepData D finsuppStrictBound u η)
    (hL1: ∀ k, finsuppStrictBound (u k) = maxCoordinateValuation finsuppStrictBound u) (e0: W (u 0) = W (u 1)) (e2: W (u 2) = W (u 3))
    (hN: CondSuccCondition D W u) (hH: finsuppStrictBound (prodMemF D δ q u) < finsuppStrictBound (η*u 0)^2)
    (hA: IsHomogeneousSubalgebraCondition 2 W δ) (hq: ∀ g, W (q g) ≤ W g^2)
    (hL138: ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      W (natDegreeIdentity D δ q (g*g') h - natDegreeIdentity D δ q g h - natDegreeIdentity D δ q g' h) ≤
        W 2*max (size D W δ g h) (size D W δ g' h)^2 ∧
      W (natDegreeIdentity D δ q (-1) h - subringIdentity D h^2) ≤ W 2*W (subringIdentity D h)^2 ∧
      W (natDegreeIdentity D δ q h h - subringIdentity D h^2) ≤ W 2*W (subringIdentity D h)^2 ∧ (W h ≤ 1 → W (1+h) = 1 →
        W ((1+h)^2*natDegreeIdentity D δ q g (1+h) - h^2*natDegreeIdentity D δ q g h -
          h*subringIdentity D g*(subringIdentity D h - subringIdentity D g)) ≤
        W 2*max (W (jjImpl D δ g (1+h))) (W (subringIdentity D g))*W (subringIdentity D g))) :
    W (η^2*(u 0+u 1))*min (W (u 0+u 2)) (W (u 0+u 3)) ≤
      W (nonnegativeMaxNonnegative D δ u)^2*W (u 1*u 3) := by
  have hL0 := hu.ne
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hs1: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := hL0 0
  have hu1 := hL0 1
  have hu2 := hL0 2
  have hu3 := hL0 3
  have hL30: maxCoordinateValuation finsuppStrictBound u ≠ 0 := by rw [← hL1 0]; simpa using hu0
  have hL56: finsuppStrictBound (u 0+u 1) = maxCoordinateValuation finsuppStrictBound u := hS.1 1 (by decide)
  have hL295: finsuppStrictBound (u 0+u 2) = maxCoordinateValuation finsuppStrictBound u := hS.1 2 (by decide)
  have hL111: finsuppStrictBound (u 1+u 3) = maxCoordinateValuation finsuppStrictBound u := by
    rw [show u 1+u 3 = -(u 0+u 2) by linear_combination hsum, Valuation.map_neg, hL295]
  have hL169: finsuppStrictBound (u 2+u 3) = maxCoordinateValuation finsuppStrictBound u := by
    rw [show u 2+u 3 = -(u 0+u 1) by linear_combination hsum, Valuation.map_neg, hL56]
  have hL53: ∀ k l, k ≠ l → finsuppStrictBound (subringIdentity D (u k / u l) - η*(u k+u l)) < finsuppStrictBound (η*(u k+u l)) :=
    fun k l hL2 => hS.2.1 k l hL2 (hL1 k) (hL1 l)
  have hη: η ≠ 0 := by
    intro h
    have := hL53 0 1 (by decide)
    rw [h, zero_mul, map_zero] at this
    exact absurd this (not_lt.mpr zero_le)
  have hL54: finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u ≠ 0 := mul_ne_zero (by simpa using hη) hL30
  have hom: ∀ k l, k ≠ l → W (subringIdentity D (u k / u l)) = W η*W (u k+u l) := fun k l hL2 => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (hL21 _ _ (hL53 k l hL2))
  have hL43: ∀ k l, k ≠ l → finsuppStrictBound (subringIdentity D (u k / u l)) = finsuppStrictBound η*finsuppStrictBound (u k+u l) := fun k l hL2 => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (hL53 k l hL2)
  obtain ⟨U, hU⟩ : ∃ U, U = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0+u 1) / u 3 := ⟨_, rfl⟩
  have hL51: U ≠ 0 := by rw [hU]; exact div_ne_zero hu1 hu3
  have hL35: b ≠ 0 := by rw [hb]; exact div_ne_zero hs1 hu3
  have hB: 1+b = -u 2 / u 3 := by
    rw [hb]; field_simp; linear_combination hsum
  have hB0: 1+b ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have hL141: subringIdentity D (1+b) = subringIdentity D (u 2 / u 3) := by rw [hB, neg_div, w549272]
  have hL282: D b = -D (u 2 / u 3) := by
    have: b = -(u 2 / u 3) - 1 := by linear_combination hB
    rw [this, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have hL246: subringIdentity D b = -(subringIdentity D (u 2 / u 3))*u 2 / (u 0+u 1) := by
    unfold subringIdentity
    rw [hL282, hb]
    field_simp
    try ring
  have hL13: finsuppStrictBound (subringIdentity D U - η*(u 1+u 3)) < finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u := by
    have := hL53 1 3 (by decide); rwa [map_mul, hL111, ← hU] at this
  have hL12: finsuppStrictBound (subringIdentity D (u 2 / u 3) - η*(u 2+u 3)) < finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u := by
    have := hL53 2 3 (by decide); rwa [map_mul, hL169] at this
  have hL227: subringIdentity D b - η*u 2 =
      -(subringIdentity D (u 2 / u 3) - η*(u 2+u 3))*u 2 / (u 0+u 1) := by
    rw [hL246, show u 2+u 3 = -(u 0+u 1) by linear_combination hsum]
    field_simp
    ring
  have hL278: finsuppStrictBound (subringIdentity D b - η*u 2) < finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u := by
    rw [hL227, map_div₀, map_mul, Valuation.map_neg, hL1 2, hL56, mul_div_cancel_right₀ _ hL30]
    exact hL12
  have hL300: finsuppStrictBound (subringIdentity D b - subringIdentity D U - η*u 0) < finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u := by
    have e: subringIdentity D b - subringIdentity D U - η*u 0 =
        (subringIdentity D b - η*u 2) - (subringIdentity D U - η*(u 1+u 3))+2*(η*u 2) := by
      linear_combination (-η)*hsum
    rw [e]
    refine Valuation.map_add_lt _ (w020440 _ hL278 hL13) ?_
    apply w675441 finsuppStrictBound h2 hL54
    rw [map_mul, map_mul, hL1 2]
  have hL49: finsuppStrictBound (subringIdentity D U) = finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u := by rw [hU, hL43 1 3 (by decide), hL111]
  have hL47: finsuppStrictBound (subringIdentity D (1+b)) = finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u := by
    rw [hL141, hL43 2 3 (by decide), hL169]
  have hL81: W (subringIdentity D U) = W η*W (u 1+u 3) := by rw [hU]; exact hom 1 3 (by decide)
  have hL279: W (subringIdentity D (1+b)) = W η*W (u 0+u 1) := by
    rw [hL141, hom 2 3 (by decide), show u 2+u 3 = -(u 0+u 1) by linear_combination hsum,
      Valuation.map_neg]
  have hL134: W (subringIdentity D b) = W (η*u 3) := by
    have: W (subringIdentity D b) = W (η*u 2) :=
      Valuation.map_eq_of_sub_lt _ (hL21 _ _ (by rwa [map_mul, hL1 2]))
    rw [this, map_mul, map_mul, e2]
  have hL248: W (subringIdentity D b - subringIdentity D U) = W (η*u 0) :=
    Valuation.map_eq_of_sub_lt _ (hL21 _ _ (by rwa [map_mul, hL1 0]))
  have hL161: W (1+b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, e2, div_self (by simpa using hu3)]
  have hL260: W b ≤ 1 := by
    rw [hb, map_div₀]; exact w397777 (by simpa using hu3) hN.2.2.le
  have hL237: finsuppStrictBound (1+b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, hL1 2, hL1 3, div_self hL30]
  have hL223: finsuppStrictBound b = 1 := by rw [hb, map_div₀, hL56, hL1 3, div_self hL30]
  have h2u: W (2*u 0) < W (u 0+u 1) :=
    hL21 _ _ (by rw [hL56]; exact w675441 finsuppStrictBound h2 hL30 (by rw [map_mul, hL1 0]))
  have hK: W (u 0+u 1)*W (u 3) < W (u 1+u 3)*W (u 0) := by
    rw [e0]
    rcases lt_trichotomy (W (u 1)) (W (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h, mul_comm (W (u 3))]
      exact w391815 (by simpa using hu3) hN.2.1
    · have w573381: ∀ k, W (u k) = W (u 1) := by
        intro k
        match k with
        | 0 => exact e0
        | 1 => rfl
        | 2 => rw [e2, h]
        | 3 => rw [h]
      have hz := w855934 D u W η hL0 hsum hom w573381 h2u hN.1
      rw [← h]
      exact w391815 (by simpa using hu1) hz
    · rw [Valuation.map_add_eq_of_lt_left _ h]
      exact w524862 hN.2.1 h.le (by simpa using hu1)
  have hK2: W (u 0+u 1)*W (u 1+u 3) < W (u 3)*W (u 0) := by
    rw [e0]
    rcases le_total (W (u 1)) (W (u 3)) with h | h
    · have hL173: W (u 1+u 3) ≤ W (u 3) := (Valuation.map_add _ _ _).trans (max_le h le_rfl)
      rw [mul_comm (W (u 3))]
      exact w524862 hN.2.1 hL173 (by simpa using hu3)
    · have hL176: W (u 1+u 3) ≤ W (u 1) := (Valuation.map_add _ _ _).trans (max_le le_rfl h)
      exact w524862 hN.2.2 hL176 (by simpa using hu1)
  have hL179: W (u 0+u 1) < W (u 0) := by rw [e0]; exact hN.2.1
  obtain ⟨M', hM'⟩ : ∃ M', M' = b*(η*(u 1+u 3))*(η*u 0) := ⟨_, rfl⟩
  have hL162: W (b*subringIdentity D U*(subringIdentity D b - subringIdentity D U)) = W M' := by
    rw [hM']; simp only [map_mul, hL81, hL248]
  have hL57: finsuppStrictBound M' = (finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u)^2 := by
    rw [hM']; simp only [map_mul, hL223, hL111, hL1 0, one_mul, sq]
  have hL76: M' * u 3 = η^2*(u 0+u 1)*((u 1+u 3)*u 0) := by
    rw [hM', hb]; field_simp; try ring
  have hL193: M' * u 3^2 = η^2*(u 0+u 1)*(u 1+u 3)*(u 3*u 0) := by
    rw [hM', hb]; field_simp; try ring
  have hL292: M' * u 3 = η^2*(u 0+u 1)*(u 1+u 3)*u 0 := by
    rw [hL76]; ring
  have hc1: η^2*(u 0+u 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hη) hs1
  have hL55: η^2*(u 0+u 1)*(u 1+u 3) ≠ 0 := mul_ne_zero hc1 (hu.off 1 3 (by decide))
  have hqW: ∀ g, g ≠ 0 → W (q g / g^2) ≤ 1 := fun g hg => by
    rw [map_div₀, map_pow]; exact w397777 (pow_ne_zero 2 (by simpa using hg)) (hq g)
  have hqd0: ∀ g y, g ≠ 0 → finsuppStrictBound (q g / g^2*y) ≤ finsuppStrictBound y := fun g y hg => by
    rw [map_mul]
    have h1: finsuppStrictBound (q g) ≤ finsuppStrictBound (g^2) := hdn _ _ (by rw [map_pow]; exact hq g)
    have h3: finsuppStrictBound (q g / g^2) ≤ 1 := by
      rw [map_div₀]; exact w397777 (by simpa using pow_ne_zero 2 hg) h1
    exact (mul_le_mul_left h3 _).trans_eq (one_mul _)
  have hL182: W ((1+b)^2*subringIdentity D (1+b)^2) < W M' := by
    have e: W ((1+b)^2*subringIdentity D (1+b)^2) = W ((η*(u 0+u 1))^2) := by
      simp only [map_mul, map_pow, hL161, hL279, one_pow, one_mul]
    rw [e]
    refine w625953 W (z := u 3) (P := (u 0+u 1)*u 3) (Q := (u 1+u 3)*u 0)
      (by ring) hL76 hc1 ?_
    rw [map_mul, map_mul]; exact hK
  have hL281: W (b^2*(q U / U^2*subringIdentity D b^2)) < W M' := by
    have e: W (b^2*(q U / U^2*subringIdentity D b^2)) ≤ W (b^2*(η*u 3)^2) := by
      rw [map_mul W (b^2), map_mul W (q U / U^2), map_pow W (subringIdentity D b), hL134,
        map_mul W (b^2), map_pow W (η*u 3)]
      exact mul_le_mul_right ((mul_le_mul_left (hqW U hL51) _).trans_eq (one_mul _)) _
    refine e.trans_lt (w625953 W (z := u 3) (P := (u 0+u 1)*u 3)
      (Q := (u 1+u 3)*u 0) ?_ hL76 hc1 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK
  have hL230: W (b^2*(q b / b^2*subringIdentity D U^2)) < W M' := by
    have e: W (b^2*(q b / b^2*subringIdentity D U^2)) ≤ W (b^2*(η*(u 1+u 3))^2) := by
      rw [map_mul W (b^2), map_mul W (q b / b^2), map_pow W (subringIdentity D U), hL81,
        map_mul W (b^2), map_pow W (η*(u 1+u 3)), map_mul W η]
      exact mul_le_mul_right ((mul_le_mul_left (hqW b hL35) _).trans_eq (one_mul _)) _
    refine e.trans_lt (w625953 W (z := u 3^2) (P := (u 0+u 1)*(u 1+u 3))
      (Q := u 3*u 0) ?_ hL193 hL55 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK2
  have hL263: W (b^2*(subringIdentity D U*subringIdentity D b)) < W M' := by
    have e: W (b^2*(subringIdentity D U*subringIdentity D b)) = W (b^2*((η*(u 1+u 3))*(η*u 3))) := by
      rw [map_mul W (b^2), map_mul W (subringIdentity D U), hL81, hL134, ← map_mul W η (u 1+u 3),
        ← map_mul W (η*(u 1+u 3)) (η*u 3), ← map_mul W (b^2)]
    rw [e]
    refine w625953 W (z := u 3) (P := u 0+u 1) (Q := u 0) ?_ hL292 hL55 hL179
    rw [hb]; field_simp; try ring
  have hL163: prodMemF D δ q u = natDegreeIdentity D δ q (-1*U) (1+b) := by
    unfold prodMemF; rw [hB, hU, neg_one_mul, neg_div, neg_div]
  obtain ⟨hL27, w521698⟩ : ∃ E, E = natDegreeIdentity D δ q (-1*U) (1+b) - natDegreeIdentity D δ q (-1) (1+b) -
      natDegreeIdentity D δ q U (1+b) := ⟨_, rfl⟩
  obtain ⟨E2, w923551⟩ : ∃ E, E = natDegreeIdentity D δ q (-1) (1+b) - subringIdentity D (1+b)^2 := ⟨_, rfl⟩
  obtain ⟨hL99, w510014⟩ : ∃ E, E = (1+b)^2*natDegreeIdentity D δ q U (1+b) - b^2*natDegreeIdentity D δ q U b -
      b*subringIdentity D U*(subringIdentity D b - subringIdentity D U) := ⟨_, rfl⟩
  obtain ⟨c1, c2, -, -⟩ := hL138 (-1) (1+b) U (by norm_num) hB0 hL51
  obtain ⟨-, -, -, w905775⟩ := hL138 U b U hL51 hL35 hL51
  have hL78 := w905775 hL260 hL161
  rw [← w521698] at c1
  rw [← w923551] at c2
  rw [← w510014] at hL78
  simp only [size] at c1
  have hL242: δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)
  have hδ1: W (δ 1) ≤ W 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hL265: W (δ (-1)) ≤ W 2 := by
    have := hA.add 1 (-1)
    simp only [add_neg_cancel, hL242, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (by rwa [Valuation.map_neg]) hδ1)
  have hjm: jjImpl D δ (-1) (1+b)*2 = -δ (-1)*subringIdentity D (1+b) := by
    unfold jjImpl symbol subringIdentity
    rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    try ring
  have hL274: W (jjImpl D δ (-1) (1+b)) ≤ W (subringIdentity D (1+b)) := by
    refine w871833 (c := W 2) (by simpa using hL4) ?_
    rw [← map_mul, hjm, map_mul, Valuation.map_neg, mul_comm (W (subringIdentity D (1+b)))]
    exact mul_le_mul_left hL265 _
  have hL181: finsuppStrictBound (subringIdentity D (-1)) = 0 := by simp [subringIdentity]
  have hL66: ∀ L', finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u ≤ L' → finsuppStrictBound (jjImpl D δ U (1+b)) ≤ L' → finsuppStrictBound hL27 ≤ finsuppStrictBound 2*L' ^ 2 := by
    intro L' hL hj
    have hL86: finsuppStrictBound (subringIdentity D (1+b)) ≤ L' := hL47.le.trans hL
    obtain ⟨hL256, w922698, w050641⟩ := w911042 finsuppStrictBound W (subringIdentity D (-1)) (subringIdentity D (1+b))
      (by rw [hL181]; exact zero_le) hL86
    obtain ⟨hL175, hz2, w382720⟩ := w911042 finsuppStrictBound W (jjImpl D δ (-1) (1+b)) hL256
      ((hdn _ _ hL274).trans hL86) w050641
    obtain ⟨w209388, hz3, w280657⟩ := w911042 finsuppStrictBound W (subringIdentity D U) (subringIdentity D (1+b))
      (hL49.le.trans hL) hL86
    obtain ⟨w574720, w188328, w749645⟩ := w911042 finsuppStrictBound W (jjImpl D δ U (1+b)) w209388 hj w280657
    obtain ⟨hL210, w083673, w167423⟩ := w911042 finsuppStrictBound W hL175 w574720 w382720 w749645
    rw [← w922698, ← hz2, ← hz3, ← w188328, ← w083673] at c1
    have := hdn _ _ (c1.trans_eq (by rw [map_mul, map_pow]): _ ≤ W (2*hL210^2))
    rw [map_mul, map_pow] at this
    exact this.trans (mul_le_mul_right (pow_le_pow_left' w167423 2) _)
  have hL58: finsuppStrictBound E2 ≤ finsuppStrictBound 2*(finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u)^2 := by
    have := hdn _ _ (c2.trans_eq (by rw [map_mul, map_pow]): _ ≤ W (2*subringIdentity D (1+b)^2))
    rwa [map_mul, map_pow, hL47] at this
  have hL222: ∀ L', finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u ≤ L' → finsuppStrictBound (jjImpl D δ U (1+b)) ≤ L' →
      finsuppStrictBound hL99 ≤ finsuppStrictBound 2*L' * (finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u) := by
    intro L' hL hj
    obtain ⟨hL258, w007056, w102761⟩ := w911042 finsuppStrictBound W (jjImpl D δ U (1+b)) (subringIdentity D U) hj
      (hL49.le.trans hL)
    rw [← w007056] at hL78
    have := hdn _ _ (hL78.trans_eq (by rw [map_mul, map_mul]): _ ≤ W (2*hL258*subringIdentity D U))
    rw [map_mul, map_mul, hL49] at this
    exact this.trans (mul_le_mul_left (mul_le_mul_right w102761 _) _)
  have hL121: finsuppStrictBound (prodMemF D δ q u) < (finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u)^2 := by
    have := hH; rwa [map_mul, hL1 0] at this
  have hL115: finsuppStrictBound (jjImpl D δ U (1+b)) ≤ finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u := by
    by_contra hc
    rw [not_le] at hc
    have hj0: finsuppStrictBound (jjImpl D δ U (1+b)) ≠ 0 := (zero_le.trans_lt hc).ne'
    have hsq: (finsuppStrictBound η*maxCoordinateValuation finsuppStrictBound u)^2 < finsuppStrictBound (jjImpl D δ U (1+b))^2 := w276703 hc
    have e: jjImpl D δ U (1+b)^2 = prodMemF D δ q u - hL27 - subringIdentity D (1+b)^2 - E2 -
        (q U / U^2*subringIdentity D (1+b)^2+q (1+b) / (1+b)^2*subringIdentity D U^2 +
          subringIdentity D U*subringIdentity D (1+b)) := by
      rw [w521698, w923551, hL163]; unfold natDegreeIdentity; ring
    have hlt: finsuppStrictBound (jjImpl D δ U (1+b)^2) < finsuppStrictBound (jjImpl D δ U (1+b))^2 := by
      rw [e]
      refine w020440 _ (w020440 _ (w020440 _
        (w020440 _ (hL121.trans hsq) ?_) ?_) ?_) ?_
      · exact w675441 finsuppStrictBound h2 (pow_ne_zero 2 hj0) (hL66 _ hc.le le_rfl)
      · rw [map_pow, hL47]; exact hsq
      · exact (w675441 finsuppStrictBound h2 (pow_ne_zero 2 hL54) hL58).trans hsq
      · refine lt_of_le_of_lt ?_ hsq
        refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
        · exact (hqd0 _ _ hL51).trans (le_of_eq (by rw [map_pow, hL47]))
        · exact (hqd0 _ _ hB0).trans (le_of_eq (by rw [map_pow, hL49]))
        · exact le_of_eq (by rw [map_mul, hL49, hL47, sq])
    rw [map_pow] at hlt
    exact lt_irrefl _ hlt
  have w759487: b^2*jjImpl D δ U b^2 = -(b*subringIdentity D U*(subringIdentity D b - subringIdentity D U)) +
      ((1+b)^2*prodMemF D δ q u - (1+b)^2*hL27 - (1+b)^2*subringIdentity D (1+b)^2 -
        (1+b)^2*E2 - hL99 - b^2*(q U / U^2*subringIdentity D b^2) -
        b^2*(q b / b^2*subringIdentity D U^2) - b^2*(subringIdentity D U*subringIdentity D b)) := by
    rw [w521698, w923551, w510014, hL163]; unfold natDegreeIdentity; ring
  have hL104: ∀ x, finsuppStrictBound ((1+b)^2*x) = finsuppStrictBound x := fun x => by
    rw [map_mul, map_pow, hL237, one_pow, one_mul]
  have T1: W ((1+b)^2*prodMemF D δ q u) < W M' :=
    hL21 _ _ (by rw [hL104, hL57]; exact hL121)
  have hL214: W ((1+b)^2*hL27) < W M' := by
    refine hL21 _ _ ?_
    rw [hL104, hL57]
    exact w675441 finsuppStrictBound h2 (pow_ne_zero 2 hL54) (hL66 _ le_rfl hL115)
  have hL247: W ((1+b)^2*E2) < W M' :=
    hL21 _ _ (by rw [hL104, hL57]; exact w675441 finsuppStrictBound h2 (pow_ne_zero 2 hL54) hL58)
  have T5: W hL99 < W M' :=
    hL21 _ _ (by
      rw [hL57]
      exact w675441 finsuppStrictBound h2 (pow_ne_zero 2 hL54)
        ((hL222 _ le_rfl hL115).trans_eq (by rw [mul_assoc, sq])))
  have hR := w020440 W (w020440 W (w020440 W
    (w020440 W (w020440 W (w020440 W
      (w020440 W T1 hL214) hL182) hL247) T5) hL281) hL230) hL263
  have hL245: W (b^2*jjImpl D δ U b^2) = W M' := by
    rw [w759487, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, hL162]
    rwa [Valuation.map_neg, hL162]
  have hL212: nonnegativeMaxNonnegative D δ u = (u 0+u 1)*jjImpl D δ U b / (u 1*u 3) := by
    unfold nonnegativeMaxNonnegative; rw [← hU, ← hb]
  have e1: nonnegativeMaxNonnegative D δ u^2*(u 1*u 3)*u 1 = b^2*jjImpl D δ U b^2*u 3 := by
    rw [hL212, hb]; field_simp; try ring
  have hL224: M' * u 3 = η^2*(u 0+u 1)*(u 0+u 2) * -u 0 := by
    rw [hL76]; linear_combination (η^2*(u 0+u 1)*u 0)*hsum
  have key: W (nonnegativeMaxNonnegative D δ u^2*(u 1*u 3)) = W (η^2*(u 0+u 1))*W (u 0+u 2) := by
    apply w468118 (c := W (u 1)) (by simpa using hu1)
    rw [← map_mul W (nonnegativeMaxNonnegative D δ u^2*(u 1*u 3)) (u 1), e1,
      map_mul W (b^2*jjImpl D δ U b^2) (u 3), hL245, ← map_mul W M' (u 3), hL224,
      map_mul W (η^2*(u 0+u 1)*(u 0+u 2)) (-u 0),
      map_mul W (η^2*(u 0+u 1)) (u 0+u 2), Valuation.map_neg, e0]
  rw [← map_pow, ← map_mul W (nonnegativeMaxNonnegative D δ u^2) (u 1*u 3), key]
  exact mul_le_mul_right (min_le_left _ _) _
theorem w875696 (hL: Loc) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (q: S.Dir → F → F) (hF: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (η: F)
    (hS: DepTauCardDepData D S.finsuppStrictBound u η) (hL25: v721114 D S q u η) (d: S.Dir) (hN: CondSuccCondition D (S.w d) u) :
    S.w d (η^2*(u 0+u 1))*min (S.w d (u 0+u 2)) (S.w d (u 0+u 3)) ≤
      S.w d (nonnegativeMaxNonnegative D (S.δ d) u)^2*S.w d (u 1*u 3) := by
  have hdn: ∀ a b, S.w d a ≤ S.w d b → S.finsuppStrictBound a ≤ S.finsuppStrictBound b := fun a b h => w102820 S d h
  have hL21: ∀ a b, S.finsuppStrictBound a < S.finsuppStrictBound b → S.w d a < S.w d b := fun a b h => w899637 S d h
  obtain ⟨hL1, e0, e2⟩ := w096152 D u hu S.finsuppStrictBound (S.w d) hdn η hS hN.2.1 hN.2.2
  have hL4: (2: F) ≠ 0 := by
    have: (algebraMap K F) 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hH := hL25 hL1 1 d
  simp only [Equiv.Perm.coe_one, Function.comp_id] at hH
  exact w580326 D u hu S.finsuppStrictBound (S.w d) (S.δ d) (q d) η hL21 hdn (by simpa using S.small)
    hL4 hS hL1 e0 e2 hN hH (S.ap d) (hF d).bound
    (hL.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) (w280035 S d) (S.ap d) (hF d))
theorem w972825 {G: Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (e x1 w862646 m M a1 a2 a3 b c A J P: G) (hmM: m+M = x1+w862646) (hM1: x1 ≤ M) (hM3: w862646 ≤ M)
    (hL94: M = x1 ∨ M = w862646) (hbc: b+c = a2+a3) (hL114: c ≤ A) (hA: A = a1 ∨ A = a2 ∨ A = a3)
    (hj: 2 • e+a1+b ≤ 2 • J+(x1+w862646))
    (hL6: x1+x1+7 • (e+a1) - 2 • M ≤ P) (h23: w862646+w862646+7 • (e+a1) - 2 • M ≤ P)
    (hL8: x1+w862646+7 • (e+a2) - 2 • M ≤ P) (hL9: x1+w862646+7 • (e+a3) - 2 • M ≤ P) :
    98 • e+28 • (a1+a2+a3)+14 • A ≤
      6 • (m - M+P)+8 • (x1+x1+w862646+w862646+7 • J+3 • M) := by
  have hP: x1+w862646+7 • (e+A) - 2 • M ≤ P := by
    rcases hA with rfl | rfl | rfl
    · rcases hL94 with rfl | rfl
      · refine le_trans ?_ hL6
        gcongr
      · refine le_trans ?_ h23
        gcongr
    · exact hL8
    · exact hL9
  rw [← sub_nonneg]
  have key: 6 • (m - M+P)+8 • (x1+x1+w862646+w862646+7 • J+3 • M) -
      (98 • e+28 • (a1+a2+a3)+14 • A) =
      6 • (P - (x1+w862646+7 • (e+A) - 2 • M))+28 • (2 • J+(x1+w862646) - (2 • e+a1+b)) +
        28 • (A - c)+6 • (m+M - (x1+w862646)) - 28 • (a2+a3 - (b+c)) := by
    abel
  rw [key, hmM, hbc, sub_self, sub_self, smul_zero, smul_zero, add_zero, sub_zero]
  exact add_nonneg (add_nonneg (nsmul_nonneg (sub_nonneg.2 hP) _)
    (nsmul_nonneg (sub_nonneg.2 hj) _)) (nsmul_nonneg (sub_nonneg.2 hL114) _)
theorem w060073 {e: Γ} (he: e ≠ 0) :
    ∃ E: ℝ ×ₗ ℤ, e = ((Multiplicative.ofAdd E: Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  obtain ⟨E, h⟩ := WithZero.ne_zero_iff_exists.mp he
  exact ⟨Multiplicative.toAdd E, h.symm⟩
theorem w389190 (e x1 w862646 a1 a2 a3 J P: Γ) (he: e ≠ 0) (h1: x1 ≠ 0) (h3: w862646 ≠ 0)
    (hL131: a1 ≠ 0) (hL122: a2 ≠ 0) (hL276: a3 ≠ 0)
    (hj: e^2*a1*min a2 a3 ≤ J^2*(x1*w862646))
    (hL6: x1*x1*(e*a1)^7 / max x1 w862646^2 ≤ P)
    (h23: w862646*w862646*(e*a1)^7 / max x1 w862646^2 ≤ P)
    (hL8: x1*w862646*(e*a2)^7 / max x1 w862646^2 ≤ P)
    (hL9: x1*w862646*(e*a3)^7 / max x1 w862646^2 ≤ P) :
    e^98*(a1*a2*a3)^28*max a1 (max a2 a3)^14 ≤
      (min x1 w862646 / max x1 w862646*P)^6*(x1*x1*w862646*w862646*J^7*max x1 w862646^3)^8 := by
  have hL35: min a2 a3 ≠ 0 := by rcases min_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hc0: max a2 a3 ≠ 0 := by rcases max_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hm0: min x1 w862646 ≠ 0 := by rcases min_choice x1 w862646 with h | h <;> rw [h] <;> assumption
  have hL151: max x1 w862646 ≠ 0 := by rcases max_choice x1 w862646 with h | h <;> rw [h] <;> assumption
  have hL5: max a1 (max a2 a3) ≠ 0 := by
    rcases max_choice a1 (max a2 a3) with h | h <;> rw [h] <;> assumption
  have hL7: J ≠ 0 := by
    rintro rfl
    have: e^2*a1*min a2 a3 = 0 := le_antisymm (by simpa using hj) zero_le
    simp [he, hL131, hL35] at this
  have hP: P ≠ 0 := by
    rintro rfl
    have: x1*w862646*(e*a2)^7 / max x1 w862646^2 = 0 := le_antisymm hL8 zero_le
    simp [he, h1, h3, hL122, hL151] at this
  have hmM := min_mul_max x1 w862646
  have hM1: x1 ≤ max x1 w862646 := le_max_left _ _
  have hM3: w862646 ≤ max x1 w862646 := le_max_right _ _
  have hL94 := max_choice x1 w862646
  have hbc := min_mul_max a2 a3
  have hL114: max a2 a3 ≤ max a1 (max a2 a3) := le_max_right _ _
  have hA: max a1 (max a2 a3) = a1 ∨ max a1 (max a2 a3) = a2 ∨ max a1 (max a2 a3) = a3 := by
    rcases max_choice a1 (max a2 a3) with h | h
    · exact Or.inl h
    · rw [h]
      rcases max_choice a2 a3 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  generalize max a1 (max a2 a3) = A at *
  generalize max a2 a3 = c at *
  generalize min a2 a3 = b at *
  generalize max x1 w862646 = M at *
  generalize min x1 w862646 = m at *
  obtain ⟨E, rfl⟩ := w060073 he
  obtain ⟨hL277, rfl⟩ := w060073 h1
  obtain ⟨hL231, rfl⟩ := w060073 h3
  obtain ⟨A1, rfl⟩ := w060073 hL131
  obtain ⟨A2, rfl⟩ := w060073 hL122
  obtain ⟨hL280, rfl⟩ := w060073 hL276
  obtain ⟨J', rfl⟩ := w060073 hL7
  obtain ⟨P', rfl⟩ := w060073 hP
  obtain ⟨m', rfl⟩ := w060073 hm0
  obtain ⟨M', rfl⟩ := w060073 hL151
  obtain ⟨b', rfl⟩ := w060073 hL35
  obtain ⟨c', rfl⟩ := w060073 hc0
  obtain ⟨A', rfl⟩ := w060073 hL5
  simp only [← WithZero.coe_mul, ← WithZero.coe_pow, ← WithZero.coe_div, ← ofAdd_add,
    ← ofAdd_nsmul, ← ofAdd_sub, WithZero.coe_le_coe, Multiplicative.ofAdd_le, WithZero.coe_inj,
    EmbeddingLike.apply_eq_iff_eq] at *
  exact w972825 E hL277 hL231 m' M' A1 A2 hL280 b' c' A' J' P' hmM hM1 hM3 hL94 hbc hL114 hA hj
    hL6 h23 hL8 hL9
theorem w492975 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (η: F) (hS: DepTauCardDepData D S.finsuppStrictBound u η)
    (d: S.Dir) (hN: CondSuccCondition D (S.w d) u)
    (hj: S.w d (η^2*(u 0+u 1))*min (S.w d (u 0+u 2)) (S.w d (u 0+u 3)) ≤
      S.w d (nonnegativeMaxNonnegative D (S.δ d) u)^2*S.w d (u 1*u 3)) :
    V (S.w d) u η ≤ maxNonnegative_2 D (S.w d) (S.δ d) u := by
  obtain ⟨hnn, w213027, w302605⟩ := hN
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23: u 2+u 3 = -(u 0+u 1) := by linear_combination hsum
  have hw0: S.w d (u 0) = S.w d (u 1) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 0+u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have hL158: S.w d (u 2+u 3) = S.w d (u 0+u 1) := by rw [h23, Valuation.map_neg]
  have w503105: S.w d (u 2) = S.w d (u 3) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 2+u 3) (y := -u 3)
      (by rw [Valuation.map_neg, hL158]; exact w302605)
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have hlt: ∀ k, S.w d (u 0+u 1) < S.w d (u k) := by
    intro k
    fin_cases k
    · simpa [hw0] using w213027
    · simpa using w213027
    · simpa [w503105] using w302605
    · simpa using w302605
  have hL1: ∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := by
    intro k
    refine le_antisymm (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ k)) ?_
    by_contra hc
    replace hc := lt_of_not_ge hc
    rw [← hS.1 1 (by decide)] at hc
    exact lt_asymm (hlt k) (w899637 S d hc)
  have hom: ∀ k l, k ≠ l → S.w d (subringIdentity D (u k / u l)) = S.w d η*S.w d (u k+u l) := by
    intro k l hL2
    have h := w899637 S d (hS.2.1 k l hL2 (hL1 k) (hL1 l))
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
  have hpp: ∀ k l, k ≠ l → pp D (S.w d) u k l =
      S.w d (u k)*S.w d (u l)*(S.w d η*S.w d (u k+u l))^7 / maxCoordinateValuation (S.w d) u^2 := by
    intro k l hL2
    simp only [pp, map_mul, map_pow, hom k l hL2]
  have hep: ∀ k l, pp D (S.w d) u k l ≤ maxWronskianRatio D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  have hnA: maxCoordinateValuation (S.w d) u = max (S.w d (u 1)) (S.w d (u 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, w503105]
    · exact max_le (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3))
  have hL110: smallerPairValuationRatio (S.w d) u = min (S.w d (u 1)) (S.w d (u 3)) / maxCoordinateValuation (S.w d) u := by
    simp only [smallerPairValuationRatio, hw0, w503105, max_self]
  refine le_max_of_le_right (le_max_of_le_left ?_)
  simp only [Arithmetic.LevelSeven.maxNonnegative, show CondSuccCondition D (S.w d) u from ⟨hnn, w213027, w302605⟩, ↓reduceIte]
  by_cases he: S.w d η = 0
  · simp [V, he]
  have hx: ∀ k, S.w d (u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (hu.ne k)
  have ha: ∀ k, k ≠ 0 → S.w d (u 0+u k) ≠ 0 := fun k hk =>
    (Valuation.ne_zero_iff _).mpr (hu.off 0 k hk.symm)
  simp only [map_mul, map_pow] at hj
  have hL6 := hep 0 1
  rw [hpp 0 1 (by decide), hw0, hnA] at hL6
  have hL70 := hep 2 3
  rw [hpp 2 3 (by decide), w503105, hL158, hnA] at hL70
  have hL8 := hep 0 2
  rw [hpp 0 2 (by decide), hw0, w503105, hnA] at hL8
  have hL9 := hep 0 3
  rw [hpp 0 3 (by decide), hw0, hnA] at hL9
  rw [hL110, hnA, Fin.prod_univ_four]
  simp only [V, map_mul, map_pow]
  rw [hw0, w503105]
  exact w389190 _ _ _ _ _ _ _ _ he (hx 1) (hx 3) (ha 1 (by decide)) (ha 2 (by decide))
    (ha 3 (by decide)) hj hL6 hL70 hL8 hL9
theorem w458108 (i: Fin 3): swap (1: Fin 4) i.succ 0 = 0 :=
  swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm
theorem w624472 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm k))
    simpa using this
theorem w592946 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) (k l: Fin 4) :
    pp D w (u ∘ σ) k l = pp D w u (σ k) (σ l) := by
  unfold Arithmetic.LevelSeven.pp
  rw [w624472]
  rfl
theorem w505191 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [w592946]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this
theorem w794678 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (η: F)
    (i: Fin 3): V w (toFunInvFun i u) η = V w u η := by
  fin_cases i
  · show V w (u ∘ swap 1 1) η = _
    rw [swap_self]
    rfl
  · show V w (u ∘ swap 1 2) η = _
    have e0: swap (1: Fin 4) 2 0 = 0 := by decide
    have e1: swap (1: Fin 4) 2 1 = 2 := by decide
    have e2: swap (1: Fin 4) 2 2 = 1 := by decide
    have w694113: swap (1: Fin 4) 2 3 = 3 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, w694113]
    rw [mul_comm (w (u 0+u 2)) (w (u 0+u 1)), max_left_comm]
  · show V w (u ∘ swap 1 3) η = _
    have e0: swap (1: Fin 4) 3 0 = 0 := by decide
    have e1: swap (1: Fin 4) 3 1 = 3 := by decide
    have e2: swap (1: Fin 4) 3 2 = 2 := by decide
    have w694113: swap (1: Fin 4) 3 3 = 1 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, w694113]
    have hp: w (u 0+u 3)*w (u 0+u 2)*w (u 0+u 1) =
        w (u 0+u 1)*w (u 0+u 2)*w (u 0+u 3) := by
      rw [mul_comm (w (u 0+u 3)) (w (u 0+u 2)), mul_right_comm,
        mul_comm (w (u 0+u 2)) (w (u 0+u 1))]
    have hm: max (w (u 0+u 3)) (max (w (u 0+u 2)) (w (u 0+u 1))) =
        max (w (u 0+u 1)) (max (w (u 0+u 2)) (w (u 0+u 3))) := by
      rw [max_comm (w (u 0+u 2)) (w (u 0+u 1)), max_left_comm,
        max_comm (w (u 0+u 3)) (w (u 0+u 2))]
    rw [hp, hm]
theorem w507746 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (S: DualNumberInProof 2 K F D) (q: S.Dir → F → F) (u: Fin 4 → F) (η: F) (i: Fin 3)
    (hu: SubMatrixRelEqCases D u) (hS: DepTauCardDepData D S.finsuppStrictBound u η) (hL25: v721114 D S q u η) :
    SubMatrixRelEqCases D (toFunInvFun i u) ∧ DepTauCardDepData D S.finsuppStrictBound (toFunInvFun i u) η ∧ v721114 D S q (toFunInvFun i u) η ∧
      ∀ w: Valuation F Γ, maxWronskianRatio D w (toFunInvFun i u) = maxWronskianRatio D w u ∧ V w (toFunInvFun i u) η = V w u η := by
  obtain ⟨τ, hτ⟩ : ∃ τ: Perm (Fin 4), τ = swap 1 i.succ := ⟨_, rfl⟩
  have ht: toFunInvFun i u = u ∘ τ := by rw [hτ]; rfl
  have h0: τ 0 = 0 := by rw [hτ]; exact w458108 i
  have hL37: ∀ k, τ (τ k) = k := fun k => by rw [hτ]; exact swap_apply_self _ _ _
  have hL0: ∀ k, k ≠ 0 → τ k ≠ 0 := fun k hk e => hk (by rw [← hL37 k, e, h0])
  refine ⟨?_, ?_, ?_, fun w => ⟨?_, w794678 w u η i⟩⟩ <;> rw [ht]
  · refine ⟨(Equiv.sum_comp τ u).trans hu.eq, fun k => hu.ne _,
      fun k l hL2 => hu.off _ _ (τ.injective.ne hL2), ?_⟩
    obtain ⟨k, l, h⟩ := hu.atTopAlgebraMap
    exact ⟨τ k, τ l, by simp only [Function.comp_apply, hL37]; exact h⟩
  · obtain ⟨h1, h2, h3⟩ := hS
    refine ⟨fun k hk => ?_, fun k l hL2 hk hl => ?_, fun k l hL2 h => ?_⟩
    · rw [w624472]
      show S.finsuppStrictBound (u (τ 0)+u (τ k)) = _
      rw [h0]
      exact h1 _ (hL0 k hk)
    · rw [w624472] at hk hl
      exact h2 _ _ (τ.injective.ne hL2) hk hl
    · rw [w624472] at h
      rw [w592946, w505191]
      exact h3 _ _ (τ.injective.ne hL2) h
  · intro hL1 σ d
    have hL194: ∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := fun k => by
      have := hL1 (τ k)
      rwa [w624472, Function.comp_apply, hL37] at this
    have := hL25 hL194 (τ*σ) d
    rw [Perm.coe_mul] at this
    show S.finsuppStrictBound (prodMemF D (S.δ d) (q d) (u ∘ (τ ∘ σ))) < S.finsuppStrictBound (η*u (τ 0))^2
    rw [h0]
    exact this
  · exact w505191 D w u τ
theorem w639815 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (η: F)
    (hsum: ∑ i, u i = 0) (hη: η ≠ 0) (hoff: ∀ i j, i ≠ j → u i+u j ≠ 0)
    (h: ∀ m: Fin 4, m ≠ 0 → w (w334975 u η m) = V w u η) :
    ∀ i j k l, i ≠ j → k ≠ l → w (u i+u j) = w (u k+u l) := by
  have hC: w η^98*(w (u 0+u 1)*w (u 0+u 2)*w (u 0+u 3))^28 ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ((map_ne_zero w).mpr hη)) (pow_ne_zero _ ?_)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> refine (map_ne_zero w).mpr (hoff _ _ ?_) <;>
      decide
  have hM: ∀ m: Fin 4, m ≠ 0 →
      w (u 0+u m) = max (w (u 0+u 1)) (max (w (u 0+u 2)) (w (u 0+u 3))) := by
    intro m hm
    have e := h m hm
    simp only [w334975, V, map_mul, map_pow] at e
    have e2 := mul_left_cancel₀ hC e
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp e2
  have h1 := hM 1 (by decide)
  have h2 := hM 2 (by decide)
  have h3 := hM 3 (by decide)
  have hs: u 0+u 1+u 2+u 3 = 0 := by
    simpa [Fin.sum_univ_four] using hsum
  have hL19: u 1+u 2 = -(u 0+u 3) := by linear_combination hs
  have hL13: u 1+u 3 = -(u 0+u 2) := by linear_combination hs
  have hL12: u 2+u 3 = -(u 0+u 1) := by linear_combination hs
  have hL32: ∀ i j: Fin 4, i ≠ j →
      w (u i+u j) = max (w (u 0+u 1)) (max (w (u 0+u 2)) (w (u 0+u 3))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at * <;>
      first
      | exact h1 | exact h2 | exact h3
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3)
      | (rw [hL19, Valuation.map_neg]; exact h3)
      | (rw [hL13, Valuation.map_neg]; exact h2)
      | (rw [hL12, Valuation.map_neg]; exact h1)
      | (rw [add_comm, hL19, Valuation.map_neg]; exact h3)
      | (rw [add_comm, hL13, Valuation.map_neg]; exact h2)
      | (rw [add_comm, hL12, Valuation.map_neg]; exact h1)
  intro i j k l hij hL2
  rw [hL32 i j hij, hL32 k l hL2]
theorem w736516 {F: Type} [Field F] (w: Valuation F Γ) (a b c e: F)
    (hs: a+b+c+e = 0) (h1: w (a+b) = w (a+c)) (h2: w (c+e) = w (a+c))
    (hb: w b < w c) (he: w e < w a): False := by
  have hac: w (a+c) = w (b+e) := by
    rw [← Valuation.map_neg w (a+c)]
    congr 1
    linear_combination -hs
  have hbe := w.map_add b e
  rcases le_or_gt (w c) (w a) with hca | hca
  · have hab: w (a+b) = w a := w.map_add_eq_of_lt_left (hb.trans_le hca)
    have h3 := hbe.trans_lt (max_lt (hb.trans_le hca) he)
    rw [← hac, ← h1, hab] at h3
    exact lt_irrefl _ h3
  · have hce: w (c+e) = w c := w.map_add_eq_of_lt_left (he.trans hca)
    have h3 := hbe.trans_lt (max_lt hb (he.trans hca))
    rw [← hac, ← h2, hce] at h3
    exact lt_irrefl _ h3
theorem w477042 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (u: Fin 4 → F) (S: DualNumberInProof 2 K F D) (d: S.Dir) (x z: Fin 4)
    (hx: S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u) (hz: S.finsuppStrictBound (u z) ≠ maxCoordinateValuation S.finsuppStrictBound u) :
    S.w d (u z) < S.w d (u x) := by
  have hle: S.finsuppStrictBound (u z) ≤ maxCoordinateValuation S.finsuppStrictBound u :=
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ z)
  exact w899637 S d ((lt_of_le_of_ne hle hz).trans_eq hx.symm)
theorem w240370 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) :
    0 < maxCoordinateValuation w u^2 := by
  have h0: 0 < w (u 0) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hu.ne 0))
  have hle: w (u 0) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact pow_pos (h0.trans_le hle) 2
theorem w582516 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (x: Fin 4) :
    pp D w u x x = 0 := by
  simp [pp, subringIdentity, div_self (hu.ne x)]
theorem w640575 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (w: Valuation F Γ) (x y: Fin 4) :
    pp D w u x y = pp D w u y x := by
  unfold pp
  congr 1
  have hom: subringIdentity D (u y / u x) = -subringIdentity D (u x / u y) := by
    rw [← inv_div, subringIdentity, subringIdentity, Derivation.leibniz_inv, smul_eq_mul]
    by_cases ha: u x / u y = 0
    · simp [ha]
    · field_simp
  rw [hom, show u y*u x*(-subringIdentity D (u x / u y))^7 = -(u x*u y*subringIdentity D (u x / u y)^7) by
    ring, Valuation.map_neg]
theorem w841508 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (w: Valuation F Γ) (σ: Perm (Fin 4))
    (a b: Fin 4): pp D w (u ∘ σ) a b = pp D w u (σ a) (σ b) := by
  have hN: maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
    unfold maxCoordinateValuation
    apply le_antisymm <;> apply Finset.sup_le <;> intro i _
    · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
    · simpa using Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
  simp only [pp, hN, Function.comp]
theorem w150378 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (u: Fin 4 → F) (S: DualNumberInProof 2 K F D) (η: F)
    (hS: DepTauCardDepData D S.finsuppStrictBound u η) (d: S.Dir)
    (h: ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i+u j) = S.w d (u k+u l)) (x y: Fin 4)
    (hxy: x ≠ y) (hx: S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u) (hy: S.finsuppStrictBound (u y) = maxCoordinateValuation S.finsuppStrictBound u) :
    pp D (S.w d) u x y =
      S.w d (u x*u y)*(S.w d η*S.w d (u 0+u 1))^7 / maxCoordinateValuation (S.w d) u^2 := by
  have h2 := w899637 S d (hS.2.1 x y hxy hx hy)
  have h3: S.w d (subringIdentity D (u x / u y)) = S.w d (η*(u x+u y)) :=
    Valuation.map_eq_of_sub_lt _ h2
  unfold pp
  simp only [map_mul, map_pow, h3]
  rw [h x y 0 1 hxy (by decide)]
theorem w216982 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (η: F)
    (hS: DepTauCardDepData D S.finsuppStrictBound u η) (d: S.Dir)
    (h: ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i+u j) = S.w d (u k+u l))
    (x x' y y' : Fin 4) (h1: x ≠ x') (h2: x ≠ y) (h3: x ≠ y') (h4: x' ≠ y)
    (h5: x' ≠ y') (hL16: y ≠ y') (hs: u x+u x' + u y+u y' = 0)
    (hx: S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u) (hy: S.finsuppStrictBound (u y) = maxCoordinateValuation S.finsuppStrictBound u) :
    pp D (S.w d) u x y ≤ pp D (S.w d) u x x' ∨ pp D (S.w d) u x y ≤ pp D (S.w d) u y y' := by
  by_contra hc
  push Not at hc
  obtain ⟨hc1, hL55⟩ := hc
  have key: ∀ a b c: Fin 4, a ≠ b → a ≠ c → S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound (u c) = maxCoordinateValuation S.finsuppStrictBound u → pp D (S.w d) u a b < pp D (S.w d) u a c →
      S.w d (u b) < S.w d (u c) := by
    intro a b c hab hac ha hc hlt
    by_cases hb: S.finsuppStrictBound (u b) = maxCoordinateValuation S.finsuppStrictBound u
    · rw [w150378 u S η hS d h a b hab ha hb,
        w150378 u S η hS d h a c hac ha hc] at hlt
      have hm: S.w d (u a*u b) < S.w d (u a*u c) := lt_of_not_ge fun hle =>
        hlt.not_ge (by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_left hle _) _)
      rw [map_mul, map_mul] at hm
      exact lt_of_not_ge fun hle => hm.not_ge (mul_le_mul_right hle _)
    · exact w477042 u S d c b hc hb
  have hb := key x x' y h1 h2 hx hy hc1
  have he := key y y' x hL16 h2.symm hy hx (by rw [w640575 D u _ y x]; exact hL55)
  exact w736516 (S.w d) (u x) (u x') (u y) (u y') hs (h x x' x y h1 h2)
    (h y y' x y hL16 h2) hb he
theorem w607782 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (η: F)
    (hS: DepTauCardDepData D S.finsuppStrictBound u η) (d: S.Dir)
    (h: ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i+u j) = S.w d (u k+u l))
    (k l m n: Fin 4) (hL2: k ≠ l) (hL15: k ≠ m) (hL22: k ≠ n) (hlm: l ≠ m) (hln: l ≠ n)
    (hmn: m ≠ n) (hs: u k+u l+u m+u n = 0) (x y: Fin 4) (hxy: x ≠ y)
    (hx: S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u) (hy: S.finsuppStrictBound (u y) = maxCoordinateValuation S.finsuppStrictBound u) :
    pp D (S.w d) u x y ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
  have fin: ∀ a b, (k = a ∧ l = b ∨ l = a ∧ k = b ∨ m = a ∧ n = b ∨ n = a ∧ m = b) →
      pp D (S.w d) u a b ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact le_max_left _ _
    · exact (w640575 D u _ _ _).le.trans (le_max_left _ _)
    · exact le_max_right _ _
    · exact (w640575 D u _ _ _).le.trans (le_max_right _ _)
  have cover: ∀ z: Fin 4, k = z ∨ l = z ∨ m = z ∨ n = z := by omega
  have cr := fun a a' b b' (h1: a ≠ a') (h2: a ≠ b) (h3: a ≠ b') (h4: a' ≠ b)
      (h5: a' ≠ b') (hL16: b ≠ b') (hs' : u a+u a' + u b+u b' = 0)
      (ha: S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u) (hb: S.finsuppStrictBound (u b) = maxCoordinateValuation S.finsuppStrictBound u)
      (hp: k = a ∧ l = a' ∨ l = a ∧ k = a' ∨ m = a ∧ n = a' ∨ n = a ∧ m = a')
      (hq: k = b ∧ l = b' ∨ l = b ∧ k = b' ∨ m = b ∧ n = b' ∨ n = b ∧ m = b') =>
    (w216982 u hu S η hS d h a a' b b' h1 h2 h3 h4 h5 hL16 hs' ha hb).elim
      (fun H => H.trans (fin a a' hp)) (fun H => H.trans (fin b b' hq))
  rcases cover x with rfl | rfl | rfl | rfl <;> rcases cover y with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | (refine fin _ _ ?_; simp; done)
    | exact cr k l m n hL2 hL15 hL22 hlm hln hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr k l n m hL2 hL22 hL15 hln hlm hmn.symm (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k m n hL2.symm hlm hln hL15 hL22 hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k n m hL2.symm hln hlm hL22 hL15 hmn.symm (by linear_combination hs) hx hy
        (by simp) (by simp)
    | exact cr m n k l hmn hL15.symm hlm.symm hL22.symm hln.symm hL2 (by linear_combination hs)
        hx hy (by simp) (by simp)
    | exact cr m n l k hmn hlm.symm hL15.symm hln.symm hL22.symm hL2.symm
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m k l hmn.symm hL22.symm hln.symm hL15.symm hlm.symm hL2
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m l k hmn.symm hln.symm hL22.symm hlm.symm hL15.symm hL2.symm
        (by linear_combination hs) hx hy (by simp) (by simp)
theorem w793264 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (η: F)
    (hS: DepTauCardDepData D S.finsuppStrictBound u η) (d: S.Dir) (x y: Fin 4) (hxy: x ≠ y)
    (hn: ¬ (S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u y) = maxCoordinateValuation S.finsuppStrictBound u)) :
    ∃ x' y', x' ≠ y' ∧ S.finsuppStrictBound (u x') = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u y') = maxCoordinateValuation S.finsuppStrictBound u ∧
      pp D (S.w d) u x y < pp D (S.w d) u x' y' := by
  have hL74: ∀ z, S.finsuppStrictBound (u z) ≠ maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u z) < maxCoordinateValuation S.finsuppStrictBound u := fun z hz =>
    lt_of_le_of_ne (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ z)) hz
  have h3 := hS.2.2 x y hxy (by
    rcases not_and_or.mp hn with h | h
    · exact Or.inl (hL74 x h)
    · exact Or.inr (hL74 y h))
  obtain ⟨⟨x', y'⟩, -, he⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.finsuppStrictBound u c.1 c.2)
  have hL152: maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u x' y' := he
  have hlt: pp D S.finsuppStrictBound u x y < pp D S.finsuppStrictBound u x' y' := hL152 ▸ h3
  have hL59: x' ≠ y' := by
    rintro rfl
    rw [w582516 D u hu] at hlt
    exact not_lt_zero hlt
  have hf: S.finsuppStrictBound (u x') = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u y') = maxCoordinateValuation S.finsuppStrictBound u := by
    by_contra hn'
    have h4 := hS.2.2 x' y' hL59 (by
      rcases not_and_or.mp hn' with h | h
      · exact Or.inl (hL74 x' h)
      · exact Or.inr (hL74 y' h))
    exact lt_irrefl _ (h4.trans_eq hL152)
  refine ⟨x', y', hL59, hf.1, hf.2, ?_⟩
  unfold pp at hlt ⊢
  rw [div_lt_div_iff_of_pos_right (w240370 u hu _)] at hlt ⊢
  exact w899637 S d hlt
theorem w432565 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (η: F) (hS: DepTauCardDepData D S.finsuppStrictBound u η)
    (d: S.Dir) (h: ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i+u j) = S.w d (u k+u l)) :
    ¬ NonnegativeMaxNonnegativeCondition D (S.w d) u := by
  intro hz
  obtain ⟨i, hi⟩ := hz
  refine hi.not_ge ?_
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨k, l, m, n, hL2, hL15, hL22, hlm, hln, hmn, hs, hT⟩ : ∃ k l m n: Fin 4, k ≠ l ∧
      k ≠ m ∧ k ≠ n ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ u k+u l+u m+u n = 0 ∧
      pairedWronskianRatio D (S.w d) (toFunInvFun i u) = max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    fin_cases i
    · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        hsum, by simp [pairedWronskianRatio, toFunInvFun, w841508]⟩
    · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [pairedWronskianRatio, toFunInvFun, w841508, Equiv.swap_apply_def]⟩
    · exact ⟨0, 3, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [pairedWronskianRatio, toFunInvFun, w841508, Equiv.swap_apply_def]⟩
  rw [hT]
  have hL1 := w607782 u hu S η hS d h k l m n hL2 hL15 hL22 hlm hln hmn hs
  unfold maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨x, y⟩ := c
  by_cases hxy: x = y
  · subst hxy
    rw [w582516 D u hu]
    exact zero_le
  by_cases hf: S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u y) = maxCoordinateValuation S.finsuppStrictBound u
  · exact hL1 x y hxy hf.1 hf.2
  · obtain ⟨x', y', hL59, hx', hy', hlt⟩ := w793264 u hu S η hS d x y hxy hf
    exact hlt.le.trans (hL1 x' y' hL59 hx' hy')
end w187349
open w187349 in
theorem w187349: w068199 := by
  intro hL K F _ _ _ _ _ D u w871936 S q0 q hB hF0 hF hL10 hL3 hO
  have hL4: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL7 := w961014 hL D u w871936 S.finsuppStrictBound S.δ0 q0 hL4 S.subgroupEquivIdentity hF0 S.hPrimrecSuccEqZero hL10 hL3 hO
  obtain ⟨η, hS⟩ : ∃ η, DepTauCardDepData D S.finsuppStrictBound u η := by
    by_cases hL1: ∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u
    · exact w670260 hL D u w871936 S.finsuppStrictBound S.δ0 q0 hL4 S.subgroupEquivIdentity hF0 S.hPrimrecSuccEqZero hL10 hL3 hO hL7 hL1
    · exact w071515 hL D u w871936 S.finsuppStrictBound S.δ0 q0 hL4 S.subgroupEquivIdentity hF0 S.hPrimrecSuccEqZero hL10 hL3 hO hL7 hL1
  have hL25 := w190315 hL D u w871936 S q0 q hB hF0 hF hL10 hL3 η hS hL7
  have hL83: ∀ m: Fin 4, m ≠ 0 → S.finsuppStrictBound (w334975 u η m) = dEqAdd D S.finsuppStrictBound S.δ0 u :=
    fun m hm => w717493 D u w871936 S.finsuppStrictBound S.δ0 η hS hL3 hL7 m hm
  have hL202: dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := (hL.2.1 K F D u w871936 S.finsuppStrictBound S.δ0 q0 hL4 S.subgroupEquivIdentity hF0).1
  have hg0: ∀ m: Fin 4, m ≠ 0 → w334975 u η m ≠ 0 := fun m hm h =>
    hL202 (by rw [← hL83 m hm, h, map_zero])
  have hη: η ≠ 0 := fun h => hg0 1 (by decide) (by simp [w334975, h])
  have hR: ∀ d, dEqAdd D (S.w d) (S.δ d) u ≠ 0 := fun d =>
    (hL.2.1 K F D u w871936 (S.w d) (S.δ d) (q d) (w280035 S d) (S.ap d) (hF d)).1
  have hC: ∀ d, logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) :=
    hL.2.2.1 K F D u w871936 S q0 q hB hF0 hF
  have hgV: ∀ m: Fin 4, m ≠ 0 → ∀ w: Valuation F Γ, w (w334975 u η m) ≤ V w u η := by
    intro m hm w
    have hmax: w (u 0+u m) ≤ max (w (u 0+u 1)) (max (w (u 0+u 2)) (w (u 0+u 3))) := by
      fin_cases m
      · exact absurd rfl hm
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    simp only [w334975, V, map_mul, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hmax 14)
  have hV: ∀ d, V (S.w d) u η ≤ dEqAdd D (S.w d) (S.δ d) u := by
    intro d
    by_cases hz: NonnegativeMaxNonnegativeCondition D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨hL68, hS', w480449, hep⟩ := w507746 D S q u η i w871936 hS hL25
      have hL297 := (hep (S.w d)).1
      have hsym := hL.2.1 K F D u w871936 (S.w d) (S.δ d) (q d) (w280035 S d) (S.ap d) (hF d)
      have hL253 :=
        hL.2.1 K F D (toFunInvFun i u) hL68 (S.w d) (S.δ d) (q d) (w280035 S d) (S.ap d) (hF d)
      have hn: pairedWronskianRatio D (S.w d) (toFunInvFun i u) < maxWronskianRatio D (S.w d) (toFunInvFun i u) := by rw [hL297]; exact hi
      have hL31: dEqAdd D (S.w d) (S.δ d) u = maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u) := by
        rw [← hsym.2.1 (Equiv.swap 1 i.succ)]
        exact hL253.2.2 hn
      rw [hL31, ← (hep (S.w d)).2]
      by_cases hN: CondSuccCondition D (S.w d) (toFunInvFun i u)
      · exact w492975 (toFunInvFun i u) hL68 S η hS' d hN
          (w875696 hL D (toFunInvFun i u) hL68 S q hF η hS' w480449 d hN)
      · exact w764533 (toFunInvFun i u) hL68 S η hS' d hn hN
    · refine (w151508 u w871936 S η hS d).trans ?_
      unfold dEqAdd
      rw [dif_neg hz]
      exact pow_le_pow_left' (le_max_left _ _) 14
  have hle: ∀ m: Fin 4, m ≠ 0 → ∀ d, S.w d (w334975 u η m) ≤ dEqAdd D (S.w d) (S.δ d) u :=
    fun m hm d => (hgV m hm _).trans (hV d)
  have hL157: ∀ m: Fin 4, m ≠ 0 → ∀ d, v739766 u S d ≤ primrecSucc (S.w d (w334975 u η m)) :=
    fun m hm d => w161788 u S d _ (hg0 m hm) (hR d) (by rw [S.size, hL83 m hm, hC])
      (hle m hm d)
  refine ⟨w033940 u S (w334975 u η 1) (hL157 1 (by decide)), fun hL170 => ?_⟩
  have hL188: ∀ m: Fin 4, m ≠ 0 → ∀ d, primrecSucc (S.w d (w334975 u η m)) = 0 := by
    intro m hm
    refine w802239 S _ fun d => ?_
    have := hL157 m hm d
    rwa [hL170 d] at this
  have heqR: ∀ m: Fin 4, m ≠ 0 → ∀ d, S.w d (w334975 u η m) = dEqAdd D (S.w d) (S.δ d) u := by
    intro m hm d
    refine le_antisymm (hle m hm d) ?_
    rw [v171196 (hR d) (by simpa using hg0 m hm)]
    refine Or.inr ⟨by rw [S.size, hL83 m hm, hC], ?_⟩
    rw [hL188 m hm d]
    exact (hL170 d).ge
  have hL130: ∀ d i j k l, i ≠ j → k ≠ l → S.w d (u i+u j) = S.w d (u k+u l) := fun d =>
    w639815 (S.w d) u η w871936.eq hη w871936.off fun m hm =>
      le_antisymm (hgV m hm _) ((hV d).trans (heqR m hm d).ge)
  exact ⟨fun d => w432565 u w871936 S η hS d (hL130 d), fun _ => hL130⟩
end Arithmetic.LevelSeven
end
end
