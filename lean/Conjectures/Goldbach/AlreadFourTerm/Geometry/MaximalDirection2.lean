import Conjectures.Goldbach.AlreadFourTerm.Geometry.MaximalDirection1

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
theorem w501645 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (hL3: (2: F) ≠ 0)
    (hi: pairedWronskianRatio D w (toFunInvFun 1 u) < maxWronskianRatio D w u) (hnn: ¬ CondSuccCondition D w (toFunInvFun 1 u)) (h0: w (u 0) < maxCoordinateValuation w u)
    (h2: w (u 2) = maxCoordinateValuation w u) (h3: w (u 3) = maxCoordinateValuation w u)
    (hK: w (u 1*jjImpl D δ (u 1 / u 3) (u 0 / u 3)+u 2*jjImpl D δ (u 2 / u 3) (u 0 / u 3)) ≤
      w (u 3*subringIdentity D (u 0 / u 3))) :
    isUnitIffEval w u (u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2) ≤
      maxNonnegative_2 D w δ (toFunInvFun 1 u) := by
  have hL0 := hu.ne
  have n1 := hL0 1
  have w570428 := hL0 2
  have hL7 := hL0 3
  have hN: maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 hL7
  have hle: ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hL7)), h3]
    exact w046069 w u k
  have hX: ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hL0 k) hL7
  have hep := w200857 D w u
  have hb := w506670 D u hu w h2 h3 h0 hi
  have w573381: toFunInvFun 1 u = u ∘ Equiv.swap 1 2 := rfl
  have hL31: maxCoordinateValuation w (toFunInvFun 1 u) = maxCoordinateValuation w u := by rw [w573381, w641135]
  have hL69: maxWronskianRatio D w (toFunInvFun 1 u) = maxWronskianRatio D w u := by rw [w573381, w847387]
  have hL33: toFunInvFun 1 u 0 = u 0 := rfl
  have hv1: toFunInvFun 1 u 1 = u 2 := rfl
  have hL170: toFunInvFun 1 u 2 = u 1 := rfl
  have hL65: toFunInvFun 1 u 3 = u 3 := rfl
  have hsum: w (toFunInvFun 1 u 0+toFunInvFun 1 u 1) = maxCoordinateValuation w u := by
    rw [hL33, hv1, Valuation.map_add_eq_of_lt_right w (h2 ▸ h0), h2]
  have hscv: smallerPairValuationRatio w (toFunInvFun 1 u) = 1 := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [hL31, hL33, hv1, hL170, hL65, h3, h2, hb, max_eq_right h0.le, max_self, min_self,
      div_self hN]
  have hL13: w (toFunInvFun 1 u 0+toFunInvFun 1 u 1) / maxCoordinateValuation w (toFunInvFun 1 u) = smallerPairValuationRatio w (toFunInvFun 1 u) := by
    rw [hscv, hsum, hL31, div_self hN]
  have hL55: smallerPairValuationRatio w (toFunInvFun 1 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs: maxNonnegative D w δ (toFunInvFun 1 u) = w (u 0 / u 3*(u 1 / u 3)*(u 2 / u 3) *
      jjImpl D δ (u 3 / u 2) (u 0 / u 2)^7) := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_neg hnn, if_neg (by rw [hL33, hL31]; exact ne_of_lt h0)]
    have hL110: existsFrameFlat (toFunInvFun 1 u) = u ∘ ((Equiv.swap (2: Fin 4) 3).trans
        ((Equiv.swap (1: Fin 4) 3).trans (Equiv.swap (0: Fin 4) 1))) := by
      funext k
      fin_cases k <;> rfl
    rw [hL110, w104180 D w δ u hL0 h3]
    rfl
  set M := max (max (maxWronskianRatio D w (toFunInvFun 1 u)*pairedWronskianRatio D w (toFunInvFun 1 u))
    ((w (toFunInvFun 1 u 0+toFunInvFun 1 u 1) / maxCoordinateValuation w (toFunInvFun 1 u))^7*maxWronskianRatio D w (toFunInvFun 1 u)^2 /
      smallerPairValuationRatio w (toFunInvFun 1 u)^5)) (maxNonnegative D w δ (toFunInvFun 1 u)^2) with w357003
  have hM: (1*maxWronskianRatio D w u)^2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [hL13, w250228 hL55, hscv, hL69]
  have hL113: ∀ i j k l, pp D w u i j*pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨hL88, w909425, w022163, w438494⟩ := w639733 D w u hL0 h2 h3 1 M (hle 0) (hle 1) hM
  have gj := w315806 w u hL0 (jjImpl D δ (u 3 / u 2) (u 0 / u 2)) (maxNonnegative D w δ (toFunInvFun 1 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have hinv := w333320 D w δ hap hL3 (hX 2) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ hL7] at hinv
  have hJ2: w (jjImpl D δ (u 2 / u 3) (u 0 / u 3)) ≤ max (w (jjImpl D δ (u 3 / u 2) (u 0 / u 2)))
      (max (w (subringIdentity D (u 0 / u 2))) (w (subringIdentity D (u 2 / u 3)))) := by
    rw [← add_sub_cancel_left (jjImpl D δ (u 3 / u 2) (u 0 / u 2)) (jjImpl D δ (u 2 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have hL314 := w875486 w _ _ _ _ _ _ M hJ2 gj w022163 w438494
  have hJ1: w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (jjImpl D δ (u 2 / u 3) (u 0 / u 3)))
      (w (subringIdentity D (u 0 / u 3))) := by
    have e: jjImpl D δ (u 1 / u 3) (u 0 / u 3) =
        (u 1*jjImpl D δ (u 1 / u 3) (u 0 / u 3)+u 2*jjImpl D δ (u 2 / u 3) (u 0 / u 3)) / u 1 -
          u 2 / u 1*jjImpl D δ (u 2 / u 3) (u 0 / u 3) := by
      field_simp
      ring
    have h1: w ((u 1*jjImpl D δ (u 1 / u 3) (u 0 / u 3)+u 2*jjImpl D δ (u 2 / u 3) (u 0 / u 3)) /
        u 1) ≤ w (subringIdentity D (u 0 / u 3)) := by
      rw [map_div₀]
      refine (div_le_div_of_nonneg_right hK zero_le).trans (le_of_eq ?_)
      rw [map_mul, h3, hb, mul_div_cancel_left₀ _ hN]
    have h2' : w (u 2 / u 1*jjImpl D δ (u 2 / u 3) (u 0 / u 3)) =
        w (jjImpl D δ (u 2 / u 3) (u 0 / u 3)) := by
      rw [map_mul, map_div₀, h2, hb, div_self hN, one_mul]
    rw [e, max_comm]
    exact (Valuation.map_sub w _ _).trans (max_le_max h1 h2'.le)
  have hL171 := w172738 w _ _ _ _ _ M hJ1 hL314 hL88
  have hL108 := w875486 w _ _ _ _ _ _ M (w990190 D w δ hap hL3 u hL0)
    hL171 w909425 hL88
  exact (w127325 D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (hL113 _ _ _ _) (hL113 _ _ _ _)
    hL108).trans (w519954 D w δ (toFunInvFun 1 u) M le_rfl)
theorem w225058: w851393 → v652425 → Val fun D u w δ q => ∀ i, pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u →
    (∀ j, ¬ CondSuccCondition D w (toFunInvFun j u)) → w (u 0) < maxCoordinateValuation w u → w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u →
    isUnitIffEval w u (u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2) ≤ maxNonnegative_2 D w δ (toFunInvFun i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 h2' hL4
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hL3: (2: F) ≠ 0 := two_ne_zero
  have hL418: i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hL418 with rfl | rfl | rfl
  · have e: toFunInvFun 0 u = u := w944059 u
    rw [e] at hi ⊢
    exact w712989 D u hu w δ q hap hfr hL3 hi (e ▸ hnn 0) h0 h2' hL4
  · have hK := (hA.2.2.1 K F D (u ∘ Equiv.swap 0 2) (w274894 D u hu _) w δ q h2 hap hfr
      (by rw [w641135]; exact hL4)).1
    exact w501645 D u hu w δ q hap hfr hL3 hi (hnn 1) h0 h2' hL4 hK
  · exact w475493 D u hu w δ q hap hfr hL3 (hnn 2) h0 h2' hL4
theorem w887692 {F: Type} [Field F] (w: Valuation F Γ) {x y: F}
    (h: w (x+y) < w y): w x = w y := by
  by_contra hL0
  rcases lt_or_gt_of_ne hL0 with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact lt_irrefl _ h
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_asymm h h'
theorem w057676 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {a b: F} (ha: a ≠ 0) (hb: b ≠ 0) :
    subringIdentity D (a*b) = subringIdentity D a+subringIdentity D b := by
  simp only [subringIdentity, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring
theorem w820356 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {a b c: F} (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) :
    subringIdentity D (a / b) = subringIdentity D (a / c)+subringIdentity D (c / b) := by
  rw [← w057676 D (div_ne_zero ha hc) (div_ne_zero hc hb)]
  congr 1
  field_simp
theorem w738121 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {a b: F} (ha: a ≠ 0) (hb: b ≠ 0) :
    subringIdentity D (b / a) = -subringIdentity D (a / b) := by
  have h := w820356 D ha ha hb
  rw [div_self ha] at h
  have h1: subringIdentity D (1: F) = 0 := by simp [subringIdentity]
  rw [h1] at h
  linear_combination -h
theorem w871483 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (i j: Fin 4): pp D w u i j = pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  rw [w738121 D (hu i) (hu j)]
  congr 1
  rw [show u j*u i*(-subringIdentity D (u i / u j))^7 = -(u i*u j*subringIdentity D (u i / u j)^7) by ring,
    Valuation.map_neg]
theorem w496599 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (i j k: Fin 4): w (subringIdentity D (u i / u j))^7 ≤
      max (w (subringIdentity D (u i / u k))^7) (w (subringIdentity D (u k / u j))^7) := by
  rw [w820356 D (hu i) (hu j) (hu k)]
  have h := pow_le_pow_left' (Valuation.map_add w (subringIdentity D (u i / u k)) (subringIdentity D (u k / u j))) 7
  refine le_trans h ?_
  rcases le_total (w (subringIdentity D (u i / u k))) (w (subringIdentity D (u k / u j))) with h' | h'
  · rw [max_eq_right h']
    exact le_max_right _ _
  · rw [max_eq_left h']
    exact le_max_left _ _
theorem w906220 {f: Fin 4 → Fin 4 → Γ} {M: Γ} (hs: ∀ i j, f i j = f j i)
    (ht: ∀ i j k, f i j ≤ max (f i k) (f k j)) (hL15: f 0 1 < M) (h23: f 2 3 < M)
    (hp: (f 0 2 < M ∧ f 1 3 < M) ∨ (f 0 3 < M ∧ f 1 2 < M)): ∀ i j, f i j < M := by
  have hL149: ∀ i j, f i j < M → f j i < M := fun i j h => by rw [hs]; exact h
  have tr: ∀ i j k, f i k < M → f k j < M → f i j < M := fun i j k h h' =>
    lt_of_le_of_lt (ht i j k) (max_lt h h')
  have hL46 := hL149 0 1 hL15
  have hL168: f 0 2 < M ∧ f 1 3 < M ∧ f 0 3 < M ∧ f 1 2 < M := by
    rcases hp with ⟨hL51, h13⟩ | ⟨hL26, h12⟩
    · exact ⟨hL51, h13, tr 0 3 1 hL15 h13, tr 1 2 0 hL46 hL51⟩
    · exact ⟨tr 0 2 1 hL15 h12, tr 1 3 0 hL46 hL26, hL26, h12⟩
  obtain ⟨hL51, h13, hL26, h12⟩ := hL168
  have hd: ∀ i k, f i k < M → f i i < M := fun i k h => tr i i k h (hL149 i k h)
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | assumption
    | exact hL149 _ _ (by assumption)
    | exact hd _ 1 (by assumption)
    | exact hd _ 0 (by assumption)
    | exact hd _ 0 (hL149 _ _ (by assumption))
theorem w434599: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 = 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide
theorem w926969: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 ≠ 1 →
    (σ 1 = 2 ∧ ((σ 2 = 1 ∧ σ 3 = 3) ∨ (σ 2 = 3 ∧ σ 3 = 1))) ∨
      (σ 1 = 3 ∧ ((σ 2 = 1 ∧ σ 3 = 2) ∨ (σ 2 = 2 ∧ σ 3 = 1))) := by
  decide
theorem w673732: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 0 → ∃ j: Fin 3,
    σ*Equiv.swap 1 j.succ = 1 ∨ σ*Equiv.swap 1 j.succ = Equiv.swap 2 3 := by
  decide
theorem w325546: Val fun D u w _ _ => CondSuccCondition D w u → ∀ σ: Equiv.Perm (Fin 4), σ 0 = 0 →
    (CondSuccCondition D w (u ∘ σ) → σ = 1 ∨ σ = Equiv.swap 2 3) ∧ ∃ j, CondSuccCondition D w (toFunInvFun j (u ∘ σ)) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN σ w732630
  have hL0 := hu.ne
  have hsum: u 2+u 3 = -(u 0+u 1) := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  have hw01: w (u 0) = w (u 1) := w887692 w hN.2.1
  have hL78: w (u 2) = w (u 3) := by
    apply w887692 w
    rw [hsum, Valuation.map_neg]
    exact hN.2.2
  have s0: Equiv.swap (2: Fin 4) 3 0 = 0 := by decide
  have s1: Equiv.swap (2: Fin 4) 3 1 = 1 := by decide
  have s2: Equiv.swap (2: Fin 4) 3 2 = 3 := by decide
  have hL63: Equiv.swap (2: Fin 4) 3 3 = 2 := by decide
  have hL324: CondSuccCondition D w (u ∘ Equiv.swap 2 3) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [w847387]
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [w210832, w210832, s0, s1, s2, hL63, w871483 D w u hL0 3 2]
      exact hN.1
    · simp only [Function.comp_apply, s0, s1]
      exact hN.2.1
    · simp only [Function.comp_apply, s0, s1, hL63]
      rw [hL78]
      exact hN.2.2
  refine ⟨fun w124770 => ?_, ?_⟩
  · by_cases h1: σ 1 = 1
    · exact w434599 σ w732630 h1
    · exfalso
      have hc := w926969 σ w732630 h1
      have hs1: w (u 0) = w (u (σ 1)) := by
        have h := w124770.2.1
        simp only [Function.comp_apply, w732630] at h
        exact w887692 w h
      have hL233: w (u 0) = w (u 2) := by
        rcases hc with ⟨h', -⟩ | ⟨h', -⟩
        · rwa [h'] at hs1
        · rw [hs1, h', hL78]
      have hL200: ∀ i, w (u i) = w (u 0) := by
        intro i
        fin_cases i
        · rfl
        · exact hw01.symm
        · exact hL233.symm
        · exact hL78.symm.trans hL233.symm
      have hA: maxCoordinateValuation w u = w (u 0) := by
        refine le_antisymm ?_ (w046069 w u 0)
        unfold maxCoordinateValuation
        exact Finset.sup_le fun i _ => (hL200 i).le
      have hL189: maxCoordinateValuation w u ≠ 0 := by
        rw [hA]
        exact (Valuation.ne_zero_iff w).mpr (hL0 0)
      have hpp: ∀ i j, pp D w u i j = w (subringIdentity D (u i / u j))^7 := by
        intro i j
        unfold Arithmetic.LevelSeven.pp
        rw [map_mul, map_mul, map_pow, hL200 i, hL200 j, ← hA, ← pow_two]
        exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hL189)
      have hL185: ∀ i j, w (subringIdentity D (u i / u j))^7 = w (subringIdentity D (u j / u i))^7 := by
        intro i j
        rw [← hpp, ← hpp, w871483 D w u hL0]
      have hN1 := hN.1
      unfold Arithmetic.LevelSeven.pairedWronskianRatio at hN1
      rw [max_lt_iff, hpp, hpp] at hN1
      have hσ1 := w124770.1
      rw [w847387] at hσ1
      unfold Arithmetic.LevelSeven.pairedWronskianRatio at hσ1
      rw [w210832, w210832, w732630, max_lt_iff] at hσ1
      have hp: (w (subringIdentity D (u 0 / u 2))^7 < maxWronskianRatio D w u ∧ w (subringIdentity D (u 1 / u 3))^7 < maxWronskianRatio D w u) ∨
          (w (subringIdentity D (u 0 / u 3))^7 < maxWronskianRatio D w u ∧ w (subringIdentity D (u 1 / u 2))^7 < maxWronskianRatio D w u) := by
        rcases hc with ⟨e1, ⟨e2, w694113⟩ | ⟨e2, w694113⟩⟩ | ⟨e1, ⟨e2, w694113⟩ | ⟨e2, w694113⟩⟩ <;>
          rw [e1, e2, w694113, hpp, hpp] at hσ1
        · exact Or.inl hσ1
        · exact Or.inl ⟨hσ1.1, by rw [hL185]; exact hσ1.2⟩
        · exact Or.inr hσ1
        · exact Or.inr ⟨hσ1.1, by rw [hL185]; exact hσ1.2⟩
      have key := w906220 (f := fun i j => w (subringIdentity D (u i / u j))^7) (M := maxWronskianRatio D w u)
        hL185 (fun i j k => w496599 D w u hL0 i j k) hN1.1 hN1.2 hp
      obtain ⟨c, -, hc'⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hep: maxWronskianRatio D w u = pp D w u c.1 c.2 := by
        unfold Arithmetic.LevelSeven.maxWronskianRatio
        exact hc'
      have hk: w (subringIdentity D (u c.1 / u c.2))^7 < maxWronskianRatio D w u := key c.1 c.2
      rw [← hpp, ← hep] at hk
      exact lt_irrefl _ hk
  · obtain ⟨j, hj⟩ := w673732 σ w732630
    refine ⟨j, ?_⟩
    have e: toFunInvFun j (u ∘ σ) = u ∘ ⇑(σ*Equiv.swap 1 j.succ) := by
      unfold toFunInvFun
      rw [Equiv.Perm.coe_mul]
      rfl
    rw [e]
    rcases hj with h | h
    · rw [h, Equiv.Perm.coe_one]
      exact hN
    · rw [h]
      exact hL324
theorem w686202 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (Δ m: F)
    (h: w Δ ≤ w 2*w m): isUnitIffEval w u (Δ / u 0) ≤ w 2^49*isUnitIffEval w u (m / u 0) := by
  unfold isUnitIffEval
  have e1: (∏ i, u i)^2*(Δ / u 0)^7 / u 0 = (∏ i, u i)^2 / u 0^8*Δ^7 := by ring
  have e2: (∏ i, u i)^2*(m / u 0)^7 / u 0 = (∏ i, u i)^2 / u 0^8*m^7 := by ring
  rw [e1, e2, map_mul, map_mul, map_pow, map_pow]
  have h7: w Δ^7 ≤ (w 2*w m)^7 := pow_le_pow_left' h 7
  calc (w ((∏ i, u i)^2 / u 0^8)*w Δ^7)^7
      ≤ (w ((∏ i, u i)^2 / u 0^8)*(w 2*w m)^7)^7 :=
        pow_le_pow_left' (mul_le_mul_right h7 _) 7
    _ = w 2^49*(w ((∏ i, u i)^2 / u 0^8)*w m^7)^7 := by
        simp only [mul_pow, ← pow_mul]
        exact mul_left_comm _ _ _
namespace w196488
theorem w092186 {F: Type} [Field F] (w: Valuation F Γ) (x y c: F) (hc: c ≠ 0)
    (h: w (x*c) ≤ w (y*c)): w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h
theorem w760861 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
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
    refine w092186 w _ _ 2 h2 ?_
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
  · refine w092186 w _ _ (2*(g*g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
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
    · refine w092186 w _ _ 2 h2 ?_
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
theorem w191694 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) (b V X: F) (M: Γ) (hL12: b ≠ 0) (hV: V ≠ 0) (hX: 1+b = -X)
    (hb: w b < 1) (hM1: w (b*jjImpl D δ V b) ≤ M) (hM2: w (b*subringIdentity D V) ≤ M)
    (hM3: w (subringIdentity D X) ≤ M) :
    w (b*subringIdentity D (-V)) ≤ M ∧ w (b*subringIdentity D b) ≤ M ∧ w (b*subringIdentity D (1+b)) ≤ M ∧
    w (b*jjImpl D δ (-V) b) ≤ M ∧ w (b*jjImpl D δ b (-V)) ≤ M ∧
    w (b*jjImpl D δ (1+b) (-V)) ≤ M ∧ w (b*jjImpl D δ (-V) (1+b)) ≤ M ∧
    w (b*jjImpl D δ (1+b) b) ≤ M ∧ w (b*jjImpl D δ b (1+b)) ≤ M := by
  obtain ⟨hanti, w547274, hL18, hneg, hshift⟩ := w760861 D w δ hap h2
  have h1b: w (1+b) = 1 := w.map_one_add_of_lt hb
  have hL74: w b ≤ 1 := hb.le
  have hL385: 1+b ≠ 0 := by
    intro h
    rw [h, map_zero] at h1b
    exact zero_ne_one h1b
  have hL432: X ≠ 0 := by
    intro h
    rw [h, neg_zero] at hX
    exact hL385 hX
  have hL307: w X = 1 := by
    rw [show X = -(1+b) by rw [hX, neg_neg], w.map_neg, h1b]
  have hL364: ∀ g: F, subringIdentity D (-g) = subringIdentity D g := by
    intro g
    unfold subringIdentity
    rw [map_neg, neg_div_neg_eq]
  have hL197: D b = -D X := by
    rw [show b = -X - 1 by linear_combination hX, map_sub, map_neg,
      Derivation.map_one_eq_zero, sub_zero]
  have hL247: b*subringIdentity D b = D b := by
    unfold subringIdentity
    field_simp
  have hDX: D X = X*subringIdentity D X := by
    unfold subringIdentity
    field_simp
  have e2: w (b*subringIdentity D b) ≤ M := by
    rw [hL247, hL197, w.map_neg, hDX, map_mul, hL307, one_mul]
    exact hM3
  have e1: w (b*subringIdentity D (-V)) ≤ M := by
    rw [hL364]
    exact hM2
  have hL415: subringIdentity D (1+b) = D b / (1+b) := by
    unfold subringIdentity
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
  have w694113: w (b*subringIdentity D (1+b)) ≤ M := by
    calc w (b*subringIdentity D (1+b)) = w b*w (b*subringIdentity D b) := by
          rw [hL415, hL247, map_mul, map_div₀, h1b, div_one]
      _ ≤ w (b*subringIdentity D b) := mul_le_of_le_one_left' hL74
      _ ≤ M := e2
  have hdiff: w (jjImpl D δ (-V) b - jjImpl D δ V b) ≤ w (subringIdentity D b) := by
    have hA := hL18 (-1) V b (neg_ne_zero.mpr one_ne_zero) hV hL12
    have hB := hneg b hL12
    rw [show jjImpl D δ (-V) b - jjImpl D δ V b =
      (jjImpl D δ ((-1)*V) b - jjImpl D δ (-1) b - jjImpl D δ V b)+jjImpl D δ (-1) b by
        rw [neg_one_mul]; ring]
    exact w.map_add_le hA hB
  have hL17: w (b*jjImpl D δ (-V) b) ≤ M := by
    rw [show b*jjImpl D δ (-V) b = b*(jjImpl D δ (-V) b - jjImpl D δ V b)+b*jjImpl D δ V b by ring]
    refine w.map_add_le ?_ hM1
    calc w (b*(jjImpl D δ (-V) b - jjImpl D δ V b)) ≤ w b*w (subringIdentity D b) := by
          rw [map_mul]; exact mul_le_mul_right hdiff _
      _ = w (b*subringIdentity D b) := (map_mul w b _).symm
      _ ≤ M := e2
  have hL24: w (b*jjImpl D δ b (-V)) ≤ M := by
    rw [hanti (-V) b, mul_neg, w.map_neg]
    exact hL17
  have key: ∀ h: F, h ≠ 0 → w (b*subringIdentity D h) ≤ M → w (b*jjImpl D δ b h) ≤ M →
      w (b*jjImpl D δ (1+b) h) ≤ M := by
    intro h hh hom hL186
    have hS := hshift b h hL12 hh hL74
    have hw: w (b*jjImpl D δ (1+b) h) = w (b*((1+b)*jjImpl D δ (1+b) h)) := by
      simp only [map_mul, h1b, one_mul]
    rw [hw, show b*((1+b)*jjImpl D δ (1+b) h) =
      b*((1+b)*jjImpl D δ (1+b) h - b*jjImpl D δ b h)+b*(b*jjImpl D δ b h) by ring]
    refine w.map_add_le ?_ ?_
    · calc w (b*((1+b)*jjImpl D δ (1+b) h - b*jjImpl D δ b h)) ≤ w b*w (subringIdentity D h) := by
            rw [map_mul]; exact mul_le_mul_right hS _
        _ = w (b*subringIdentity D h) := (map_mul w b _).symm
        _ ≤ M := hom
    · rw [map_mul]
      exact (mul_le_of_le_one_left' hL74).trans hL186
  have hL29 := key (-V) (neg_ne_zero.mpr hV) e1 hL24
  have hL39 := key b hL12 e2 (by rw [w547274, mul_zero, map_zero]; exact zero_le)
  have hL38: w (b*jjImpl D δ (-V) (1+b)) ≤ M := by
    rw [hanti (1+b) (-V), mul_neg, w.map_neg]
    exact hL29
  have hL162: w (b*jjImpl D δ b (1+b)) ≤ M := by
    rw [hanti (1+b) b, mul_neg, w.map_neg]
    exact hL39
  exact ⟨e1, e2, w694113, hL17, hL24, hL29, hL38, hL39, hL162⟩
theorem w079370: Val fun D u w δ _ => CondSuccCondition D w u →
    w ((u 0+u 1) / u 3) < 1 ∧ w (1+((u 0+u 1) / u 3)) = 1 ∧
    w (((u 0+u 1) / u 3)*subringIdentity D (-u 1 / u 3)) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*subringIdentity D ((u 0+u 1) / u 3)) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*subringIdentity D (1+((u 0+u 1) / u 3))) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3)) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*jjImpl D δ ((u 0+u 1) / u 3) (-u 1 / u 3)) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*jjImpl D δ (1+((u 0+u 1) / u 3)) (-u 1 / u 3)) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*jjImpl D δ (-u 1 / u 3) (1+((u 0+u 1) / u 3))) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*jjImpl D δ (1+((u 0+u 1) / u 3)) ((u 0+u 1) / u 3)) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*jjImpl D δ ((u 0+u 1) / u 3) (1+((u 0+u 1) / u 3))) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hL349: (2: F) ≠ 0 := by
    have: (2: F) = algebraMap K F 2 := by rw [map_ofNat]
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3: u 3 ≠ 0 := hu.ne 3
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hL12: (u 0+u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) hu3
  have hV: u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) hu3
  have hX: 1+(u 0+u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hsum
  have hb: w ((u 0+u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (w.pos_iff.mpr hu3)).mpr hN.2.2
  have h1b: w (1+(u 0+u 1) / u 3) = 1 := w.map_one_add_of_lt hb
  obtain ⟨e1, e2, w694113, hL17, hL24, hL29, hL38, hL39, hL162⟩ := w191694 D w δ hap hL349
    ((u 0+u 1) / u 3) (u 1 / u 3) (u 2 / u 3)
    (max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)))
      (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))))) hL12 hV hX hb (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  simp only [neg_div] at *
  exact ⟨hb, h1b, e1, e2, w694113, hL17, hL24, hL29, hL38, hL39, hL162⟩
theorem w482522 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x / y) = -subringIdentity D (y / x) := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring
theorem w519183 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g*h) = subringIdentity D g+subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring
theorem w433041: Val fun D u w δ _ => CondSuccCondition D w u →
    w (((u 0+u 1) / u 3)*subringIdentity D (u 3 / u 2)) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*subringIdentity D (((u 0+u 1) / u 3)*(u 3 / u 2))) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*jjImpl D δ (u 3 / u 2) (-u 1 / u 3)) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*jjImpl D δ (u 3 / u 2) ((u 0+u 1) / u 3)) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*jjImpl D δ ((u 0+u 1) / u 3) (u 3 / u 2)) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*jjImpl D δ (-u 1 / u 3) (((u 0+u 1) / u 3)*(u 3 / u 2))) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0+u 1) / u 3)*jjImpl D δ (u 3 / u 2) (((u 0+u 1) / u 3)*(u 3 / u 2))) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, w440828, hU, w917417, -, -, w047855, w777678, -, w357702, -⟩ :=
    w079370 K F D u hu w δ q h2 hap hfr hN
  have hL344: (2: F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  obtain ⟨hanti, w547274, hL18, hneg, -⟩ := w760861 D w δ hap hL344
  have hs: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hL100: (u 0+u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have hUne: -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hL84: u 3 / u 2 ≠ 0 := div_ne_zero (hu.ne 3) (hu.ne 2)
  have hL235: 1+(u 0+u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at w440828
    exact zero_ne_one w440828
  have hL95: (1+(u 0+u 1) / u 3)*(u 3 / u 2) = -1 := by
    have e: 1+(u 0+u 1) / u 3 = -u 2 / u 3 := by
      field_simp [hu.ne 3]
      linear_combination hs
    rw [e]
    field_simp [hu.ne 3, hu.ne 2]
  have hL159: subringIdentity D (u 3 / u 2) = -subringIdentity D (u 2 / u 3) :=
    w482522 D _ _ (hu.ne 3) (hu.ne 2)
  set b := (u 0+u 1) / u 3 with w860044
  set U := -u 1 / u 3 with w119769
  set W := u 3 / u 2 with w591657
  set M := max (w (b*jjImpl D δ (u 1 / u 3) b))
    (max (w (b*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) with hM
  have hC: w (subringIdentity D (u 2 / u 3)) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmul: ∀ x y: F, w x ≤ w y → w (b*x) ≤ w (b*y) := fun x y h => by
    rw [map_mul, map_mul]
    gcongr
  have hL328: w (b*jjImpl D δ (-1) U) ≤ M := (hmul _ _ (hneg U hUne)).trans hU
  have hL355: w (b*jjImpl D δ (-1) b) ≤ M := (hmul _ _ (hneg b hL100)).trans w917417
  have g1: w (b*subringIdentity D W) ≤ M := by
    rw [hL159, mul_neg, Valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_left' hb1.le).trans hC
  have g2: w (b*subringIdentity D (b*W)) ≤ M := by
    rw [w519183 D b W hL100 hL84, mul_add]
    exact Valuation.map_add_le _ w917417 g1
  have w731638: w (b*jjImpl D δ W U) ≤ M := by
    have e: b*jjImpl D δ W U = b*jjImpl D δ (-1) U - b*jjImpl D δ (1+b) U -
        b*(jjImpl D δ ((1+b)*W) U - jjImpl D δ (1+b) U - jjImpl D δ W U) := by
      rw [hL95]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hL328 w777678)
      ((hmul _ _ (hL18 _ _ _ hL235 hL84 hUne)).trans hU)
  have hL281: w (b*jjImpl D δ W b) ≤ M := by
    have e: b*jjImpl D δ W b = b*jjImpl D δ (-1) b - b*jjImpl D δ (1+b) b -
        b*(jjImpl D δ ((1+b)*W) b - jjImpl D δ (1+b) b - jjImpl D δ W b) := by
      rw [hL95]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hL355 w357702)
      ((hmul _ _ (hL18 _ _ _ hL235 hL84 hL100)).trans w917417)
  have hL215: w (b*jjImpl D δ b W) ≤ M := by
    rw [hanti W b, mul_neg, Valuation.map_neg]
    exact hL281
  have w393090: w (b*jjImpl D δ U (b*W)) ≤ M := by
    have e: b*jjImpl D δ U (b*W) = -(b*jjImpl D δ b U+b*jjImpl D δ W U +
        b*(jjImpl D δ (b*W) U - jjImpl D δ b U - jjImpl D δ W U)) := by
      rw [hanti (b*W) U]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ w047855 w731638)
      ((hmul _ _ (hL18 _ _ _ hL100 hL84 hUne)).trans hU)
  have w002667: w (b*jjImpl D δ W (b*W)) ≤ M := by
    have e: b*jjImpl D δ W (b*W) = -(b*jjImpl D δ b W +
        b*(jjImpl D δ (b*W) W - jjImpl D δ b W - jjImpl D δ W W)) := by
      rw [hanti (b*W) W, w547274 W]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ hL215 ((hmul _ _ (hL18 _ _ _ hL100 hL84 hL84)).trans g1)
  exact ⟨g1, g2, w731638, hL281, hL215, w393090, w002667⟩
theorem w664160 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x*y) = subringIdentity D x+subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w409766 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (x y: F): natDegreeIdentity D δ q x y = natDegreeIdentity D δ q y x := by
  unfold natDegreeIdentity jjImpl symbol
  ring
theorem w829491: w775528 fun {_ F} _ _ _ D u => ∀ δ q: F → F,
    gam_3 D δ q u - gam_3 D δ q (u ∘ Equiv.swap 2 3) = -(((u 0+u 1) / u 3)^2*((natDegreeIdentity D δ q ((-u 1 / u 3)*(u 3 / u 2)) (((u 0+u 1) / u 3)*(u 3 / u 2)) - natDegreeIdentity D δ q (-u 1 / u 3) (((u 0+u 1) / u 3)*(u 3 / u 2)) - natDegreeIdentity D δ q (u 3 / u 2) (((u 0+u 1) / u 3)*(u 3 / u 2))) +
      (natDegreeIdentity D δ q (((u 0+u 1) / u 3)*(u 3 / u 2)) (-u 1 / u 3) - natDegreeIdentity D δ q ((u 0+u 1) / u 3) (-u 1 / u 3) - natDegreeIdentity D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (natDegreeIdentity D δ q (((u 0+u 1) / u 3)*(u 3 / u 2)) (u 3 / u 2) - natDegreeIdentity D δ q ((u 0+u 1) / u 3) (u 3 / u 2) - natDegreeIdentity D δ q (u 3 / u 2) (u 3 / u 2)) +
      (natDegreeIdentity D δ q (u 3 / u 2) (u 3 / u 2) - subringIdentity D (u 3 / u 2)^2) -
      (natDegreeIdentity D δ q ((1+((u 0+u 1) / u 3))*(u 3 / u 2)) (-u 1 / u 3) - natDegreeIdentity D δ q (1+((u 0+u 1) / u 3)) (-u 1 / u 3) - natDegreeIdentity D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (natDegreeIdentity D δ q (-1) (-u 1 / u 3) - subringIdentity D (-u 1 / u 3)^2) -
      (natDegreeIdentity D δ q ((1+((u 0+u 1) / u 3))*(u 3 / u 2)) ((u 0+u 1) / u 3) - natDegreeIdentity D δ q (1+((u 0+u 1) / u 3)) ((u 0+u 1) / u 3) - natDegreeIdentity D δ q (u 3 / u 2) ((u 0+u 1) / u 3)) +
      (natDegreeIdentity D δ q (-1) ((u 0+u 1) / u 3) - subringIdentity D ((u 0+u 1) / u 3)^2))) +
      ((((u 0+u 1) / u 3)^2*((1+((u 0+u 1) / u 3))^2*natDegreeIdentity D δ q (-u 1 / u 3) (1+((u 0+u 1) / u 3)) - ((u 0+u 1) / u 3)^2*natDegreeIdentity D δ q (-u 1 / u 3) ((u 0+u 1) / u 3) - ((u 0+u 1) / u 3)*subringIdentity D (-u 1 / u 3)*(subringIdentity D ((u 0+u 1) / u 3) - subringIdentity D (-u 1 / u 3))) +
      ((u 0+u 1) / u 3)^2*((1+((u 0+u 1) / u 3))^2*natDegreeIdentity D δ q ((u 0+u 1) / u 3) (1+((u 0+u 1) / u 3)) - ((u 0+u 1) / u 3)^2*natDegreeIdentity D δ q ((u 0+u 1) / u 3) ((u 0+u 1) / u 3) - ((u 0+u 1) / u 3)*subringIdentity D ((u 0+u 1) / u 3)*(subringIdentity D ((u 0+u 1) / u 3) - subringIdentity D ((u 0+u 1) / u 3))) +
      ((u 0+u 1) / u 3)^4*(natDegreeIdentity D δ q ((u 0+u 1) / u 3) ((u 0+u 1) / u 3) - subringIdentity D ((u 0+u 1) / u 3)^2)) / (1+((u 0+u 1) / u 3))^2) +
      (-2*(((u 0+u 1) / u 3)*(1+2*((u 0+u 1) / u 3)+3*((u 0+u 1) / u 3)^2+((u 0+u 1) / u 3)^3)*subringIdentity D (-u 1 / u 3)*(subringIdentity D (-u 1 / u 3) - subringIdentity D ((u 0+u 1) / u 3)) +
      ((u 0+u 1) / u 3)^2*(1+((u 0+u 1) / u 3))^2*subringIdentity D ((u 0+u 1) / u 3)^2+((u 0+u 1) / u 3)^3*natDegreeIdentity D δ q (-u 1 / u 3) ((u 0+u 1) / u 3)) / (1+((u 0+u 1) / u 3))^2) := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hL15: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hswap: gam_3 D δ q (u ∘ Equiv.swap 2 3) =
      (((u 0+u 1) / u 2)^2*natDegreeIdentity D δ q (-u 1 / u 2) ((u 0+u 1) / u 2) +
        (u 0+u 1) / u 2*subringIdentity D (-u 1 / u 2) *
          (subringIdentity D ((u 0+u 1) / u 2) - subringIdentity D (-u 1 / u 2))) / (1+(u 0+u 1) / u 2)^2 := by
    unfold gam_3
    simp only [Function.comp_apply]
    rw [show Equiv.swap (2: Fin 4) 3 0 = 0 from by decide,
      show Equiv.swap (2: Fin 4) 3 1 = 1 from by decide,
      show Equiv.swap (2: Fin 4) 3 3 = 2 from by decide]
  have hL95: (u 0+u 1) / u 2 = (u 0+u 1) / u 3*(u 3 / u 2) := by
    field_simp
  have hUW: -u 1 / u 2 = -u 1 / u 3*(u 3 / u 2) := by
    field_simp
  have hm1: (1+(u 0+u 1) / u 3)*(u 3 / u 2) = -1 := by
    field_simp
    linear_combination hs
  rw [hswap, hL95, hUW, hm1]
  dsimp only [gam_3]
  set b := (u 0+u 1) / u 3 with w860044
  set U := -u 1 / u 3 with w119769
  set W := u 3 / u 2 with w591657
  have hL12: b ≠ 0 := div_ne_zero hL15 h3
  have hL61: U ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have hL245: W ≠ 0 := div_ne_zero h3 h2
  have hb1: 1+b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm1
    exact one_ne_zero (neg_eq_zero.mp hm1.symm)
  have hD: D ((1+b)*W) = 0 := by
    rw [hm1, map_neg, Derivation.map_one_eq_zero, neg_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
    zero_add] at hD
  have hL300: D W = -(W*D b) / (1+b) := by
    field_simp
    linear_combination hD
  have hL159: subringIdentity D W = -(b*subringIdentity D b) / (1+b) := by
    unfold subringIdentity
    rw [hL300]
    field_simp
  have hW: W = -1 / (1+b) := by
    field_simp
    linear_combination hm1
  rw [w664160 D U W hL61 hL245, w664160 D b W hL12 hL245, hL159,
    w409766 D δ q (b*W) U, w409766 D δ q (b*W) W,
    w409766 D δ q b U, w409766 D δ q W b,
    w409766 D δ q (1+b) U, w409766 D δ q (1+b) b]
  clear_value b U W
  generalize natDegreeIdentity D δ q (U*W) (b*W) = f1
  generalize natDegreeIdentity D δ q U (b*W) = f2
  generalize natDegreeIdentity D δ q W (b*W) = w207706
  generalize natDegreeIdentity D δ q U b = w816711
  generalize natDegreeIdentity D δ q W U = w337210
  generalize natDegreeIdentity D δ q b W = w182488
  generalize natDegreeIdentity D δ q W W = w544219
  generalize natDegreeIdentity D δ q U (1+b) = w075745
  generalize natDegreeIdentity D δ q (-1) U = w769193
  generalize natDegreeIdentity D δ q b (1+b) = w287759
  generalize natDegreeIdentity D δ q (-1) b = w554925
  generalize natDegreeIdentity D δ q b b = w885901
  generalize subringIdentity D U = hL21
  generalize subringIdentity D b = w557745
  subst hW
  field_simp
  ring
theorem w632431 {F: Type} [Field F] (w: Valuation F Γ) (b E: F) (s M: Γ)
    (hE: w E ≤ w 2*s^2) (hs: w b*s ≤ M): w (b^2*E) ≤ w 2*M^2 := by
  rw [map_mul, map_pow]
  calc w b^2*w E ≤ w b^2*(w 2*s^2) := mul_le_mul_right hE _
    _ = w 2*(w b*s)^2 := by rw [mul_pow]; exact mul_left_comm _ _ _
    _ ≤ w 2*M^2 := mul_le_mul_right (pow_le_pow_left' hs 2) _
theorem w906608 (a x y M: Γ) (hx: a*x ≤ M) (hy: a*y ≤ M) :
    a*max x y ≤ M := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx
theorem w338786 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (b g h: F) (M: Γ)
    (h1: w (b*jjImpl D δ g h) ≤ M) (h2: w (b*subringIdentity D g) ≤ M) (h3: w (b*subringIdentity D h) ≤ M) :
    w b*size D w δ g h ≤ M := by
  unfold size
  rw [map_mul] at h1 h2 h3
  exact w906608 _ _ _ _ h1 (w906608 _ _ _ _ h2 h3)
theorem w422409 {F: Type} [Field F] (w: Valuation F Γ)
    (b e1 e2 w694113 hL17 hL24 hL29 hL38 hL39: F) (T: Γ)
    (h1: w (b^2*e1) ≤ T) (h2: w (b^2*e2) ≤ T) (h3: w (b^2*w694113) ≤ T)
    (h4: w (b^2*hL17) ≤ T) (h5: w (b^2*hL24) ≤ T) (hL119: w (b^2*hL29) ≤ T)
    (h7: w (b^2*hL38) ≤ T) (w376869: w (b^2*hL39) ≤ T) :
    w (b^2*(e1+e2+w694113+hL17 - hL24+hL29 - hL38+hL39)) ≤ T := by
  rw [show b^2*(e1+e2+w694113+hL17 - hL24+hL29 - hL38+hL39) = b^2*e1+b^2*e2
      + b^2*w694113+b^2*hL17 - b^2*hL24+b^2*hL29 - b^2*hL38+b^2*hL39 by ring]
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le
    (w.map_add_le (w.map_add_le h1 h2) h3) h4) h5) hL119) h7) w376869
theorem w445404: w851393 → Val fun D u w δ q => CondSuccCondition D w u →
    w (((u 0+u 1) / u 3)^2*((natDegreeIdentity D δ q ((-u 1 / u 3)*(u 3 / u 2)) (((u 0+u 1) / u 3)*(u 3 / u 2)) - natDegreeIdentity D δ q (-u 1 / u 3) (((u 0+u 1) / u 3)*(u 3 / u 2)) - natDegreeIdentity D δ q (u 3 / u 2) (((u 0+u 1) / u 3)*(u 3 / u 2))) +
      (natDegreeIdentity D δ q (((u 0+u 1) / u 3)*(u 3 / u 2)) (-u 1 / u 3) - natDegreeIdentity D δ q ((u 0+u 1) / u 3) (-u 1 / u 3) - natDegreeIdentity D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (natDegreeIdentity D δ q (((u 0+u 1) / u 3)*(u 3 / u 2)) (u 3 / u 2) - natDegreeIdentity D δ q ((u 0+u 1) / u 3) (u 3 / u 2) - natDegreeIdentity D δ q (u 3 / u 2) (u 3 / u 2)) +
      (natDegreeIdentity D δ q (u 3 / u 2) (u 3 / u 2) - subringIdentity D (u 3 / u 2)^2) -
      (natDegreeIdentity D δ q ((1+((u 0+u 1) / u 3))*(u 3 / u 2)) (-u 1 / u 3) - natDegreeIdentity D δ q (1+((u 0+u 1) / u 3)) (-u 1 / u 3) - natDegreeIdentity D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (natDegreeIdentity D δ q (-1) (-u 1 / u 3) - subringIdentity D (-u 1 / u 3)^2) -
      (natDegreeIdentity D δ q ((1+((u 0+u 1) / u 3))*(u 3 / u 2)) ((u 0+u 1) / u 3) - natDegreeIdentity D δ q (1+((u 0+u 1) / u 3)) ((u 0+u 1) / u 3) - natDegreeIdentity D δ q (u 3 / u 2) ((u 0+u 1) / u 3)) +
      (natDegreeIdentity D δ q (-1) ((u 0+u 1) / u 3) - subringIdentity D ((u 0+u 1) / u 3)^2))) ≤
      w 2*(max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))))^2 := by
  intro hAlg K F _ _ _ _ _ D u hL70 w δ q w503105 hap w613992 w752278
  obtain ⟨-, hL85, w789047, w503436, w349498, -, w122810, w853627, -, w127249, -⟩ :=
    w079370 K F D u hL70 w δ q w503105 hap w613992 w752278
  obtain ⟨hL68, w221389, w234689, w726338, w522864, w312752, w858042⟩ :=
    w433041 K F D u hL70 w δ q w503105 hap w613992 w752278
  have hL := hAlg.2.1 K F D u hL70 w δ q w503105 hap w613992
  have h3: u 3 ≠ 0 := hL70.ne 3
  have hb: (u 0+u 1) / u 3 ≠ 0 := div_ne_zero (hL70.off 0 1 (by decide)) h3
  have hb1: 1+(u 0+u 1) / u 3 ≠ 0 := by
    intro h; rw [h, map_zero] at hL85; exact zero_ne_one hL85
  have hU: -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hL70.ne 1)) h3
  have hW: u 3 / u 2 ≠ 0 := div_ne_zero h3 (hL70.ne 2)
  have hL95 := mul_ne_zero hb hW
  set M := max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)))
    (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) with hM
  have hL358: w ((u 0+u 1) / u 3*jjImpl D δ (u 3 / u 2) (u 3 / u 2)) ≤ M := by
    simp [jjImpl, symbol]
  have hS := w338786 D w δ ((u 0+u 1) / u 3)
  have hX := w906608 (w ((u 0+u 1) / u 3))
  have hT := w632431 w ((u 0+u 1) / u 3)
  apply w422409
  · exact hT _ _ _ (hL _ _ _ hU hL95 hW).1
      (hX _ _ _ (hS _ _ _ w312752 w789047 w221389) (hS _ _ _ w858042 hL68 w221389))
  · exact hT _ _ _ (hL _ _ _ hb hU hW).1
      (hX _ _ _ (hS _ _ _ w122810 w503436 w789047) (hS _ _ _ w234689 hL68 w789047))
  · exact hT _ _ _ (hL _ _ _ hb hW hW).1
      (hX _ _ _ (hS _ _ _ w522864 w503436 hL68) (hS _ _ _ hL358 hL68 hL68))
  · exact hT _ _ _ (hL _ _ _ hW hW hW).2.2.1 (by rw [← map_mul]; exact hL68)
  · exact hT _ _ _ (hL _ _ _ hb1 hU hW).1
      (hX _ _ _ (hS _ _ _ w853627 w349498 w789047) (hS _ _ _ w234689 hL68 w789047))
  · exact hT _ _ _ (hL _ _ _ hU hU hU).2.1 (by rw [← map_mul]; exact w789047)
  · exact hT _ _ _ (hL _ _ _ hb1 hb hW).1
      (hX _ _ _ (hS _ _ _ w127249 w349498 w503436) (hS _ _ _ w726338 hL68 w503436))
  · exact hT _ _ _ (hL _ _ _ hb hb hb).2.1 (by rw [← map_mul]; exact w503436)
theorem w629499 {F: Type} [Field F] (w: Valuation F Γ) (b E j o: F) (M: Γ)
    (hE: w E ≤ w 2*max (w j) (w o)*w o) (hj: w (b*j) ≤ M) (ho: w (b*o) ≤ M) :
    w (b^2*E) ≤ w 2*M^2 := by
  have hm: w b*max (w j) (w o) ≤ M := by
    rcases max_choice (w j) (w o) with h | h <;> rw [h, ← map_mul] <;> assumption
  have ho' : w b*w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b^2*E) = w b^2*w E := by rw [map_mul, map_pow]
    _ ≤ w b^2*(w 2*max (w j) (w o)*w o) := mul_le_mul_right hE _
    _ = w 2*((w b*max (w j) (w o))*(w b*w o)) := by simp only [sq]; ac_rfl
    _ ≤ w 2*(M*M) := mul_le_mul_right (mul_le_mul' hm ho') _
    _ = w 2*M^2 := by rw [sq]
theorem w619313 {F: Type} [Field F] (w: Valuation F Γ) (b E o: F) (M: Γ)
    (hb: w b ≤ 1) (hE: w E ≤ w 2*w o^2) (ho: w (b*o) ≤ M) :
    w (b^4*E) ≤ w 2*M^2 := by
  have ho' : w b*w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b^4*E) = w b^4*w E := by rw [map_mul, map_pow]
    _ ≤ w b^4*(w 2*w o^2) := mul_le_mul_right hE _
    _ = w b^2*(w 2*(w b*w o)^2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ 1*(w 2*M^2) :=
        mul_le_mul' (pow_le_one' hb 2) (mul_le_mul_right (pow_le_pow_left' ho' 2) _)
    _ = w 2*M^2 := one_mul _
theorem w353549: w851393 → Val fun D u w δ q => CondSuccCondition D w u →
    w ((((u 0+u 1) / u 3)^2*((1+((u 0+u 1) / u 3))^2*natDegreeIdentity D δ q (-u 1 / u 3) (1+((u 0+u 1) / u 3)) - ((u 0+u 1) / u 3)^2*natDegreeIdentity D δ q (-u 1 / u 3) ((u 0+u 1) / u 3) - ((u 0+u 1) / u 3)*subringIdentity D (-u 1 / u 3)*(subringIdentity D ((u 0+u 1) / u 3) - subringIdentity D (-u 1 / u 3))) +
      ((u 0+u 1) / u 3)^2*((1+((u 0+u 1) / u 3))^2*natDegreeIdentity D δ q ((u 0+u 1) / u 3) (1+((u 0+u 1) / u 3)) - ((u 0+u 1) / u 3)^2*natDegreeIdentity D δ q ((u 0+u 1) / u 3) ((u 0+u 1) / u 3) - ((u 0+u 1) / u 3)*subringIdentity D ((u 0+u 1) / u 3)*(subringIdentity D ((u 0+u 1) / u 3) - subringIdentity D ((u 0+u 1) / u 3))) +
      ((u 0+u 1) / u 3)^4*(natDegreeIdentity D δ q ((u 0+u 1) / u 3) ((u 0+u 1) / u 3) - subringIdentity D ((u 0+u 1) / u 3)^2)) / (1+((u 0+u 1) / u 3))^2) ≤
      w 2*(max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))))^2 := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hL, -, -⟩ := hA
  have hL161 := hL K F D u hu w δ q h2 hap hfr
  obtain ⟨hb1, hb2, hU, w917417, -, -, -, -, w328980, -, hL131⟩ :=
    w079370 K F D u hu w δ q h2 hap hfr hN
  set b := (u 0+u 1) / u 3 with w860044
  set U := -u 1 / u 3 with w119769
  set M := max (w (b*jjImpl D δ (u 1 / u 3) b)) (max (w (b*subringIdentity D (u 1 / u 3)))
    (w (subringIdentity D (u 2 / u 3)))) with w357003
  by_cases hL12: b = 0
  · rw [hL12]; simp
  have hL61: U ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hL74: w b ≤ 1 := le_of_lt hb1
  have hi := (hL161 U b U hL61 hL12 hL61).2.2.2 hL74 hb2
  have hj := (hL161 b b b hL12 hL12 hL12).2.2.2 hL74 hb2
  have hk := (hL161 b b b hL12 hL12 hL12).2.2.1
  have e1 := w629499 w b _ _ _ M hi w328980 hU
  have e2 := w629499 w b _ _ _ M hj hL131 w917417
  have w694113 := w619313 w b _ _ M hL74 hk w917417
  rw [map_div₀, map_pow, hb2, one_pow, div_one]
  exact Valuation.map_add_le w (Valuation.map_add_le w e1 e2) w694113
theorem w670869 {F: Type} [Field F] (w: Valuation F Γ) (x: F) (hx: w x ≤ 1) :
    w (1+2*x+3*x^2+x^3) ≤ 1 := by
  have e: (1+2*x+3*x^2+x^3: F) =
      1+(x+x)+(x^2+x^2+x^2)+x^3 := by ring
  have h2: w (x^2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 2
  have h3: w (x^3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 3
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (le_of_eq w.map_one) ?_) ?_) h3
  · exact w.map_add_le hx hx
  · exact w.map_add_le (w.map_add_le h2 h2) h2
theorem w610343 {F: Type} [Field F] (w: Valuation F Γ) (q: F → F) (g: F)
    (hb: ∀ g, w (q g) ≤ w g^2) (hg: g ≠ 0): w (q g / g^2) ≤ 1 := by
  have hpos: 0 < w g^2 := pow_pos ((Valuation.pos_iff w).mpr hg) 2
  rw [map_div₀, map_pow, div_le_iff₀ hpos, one_mul]
  exact hb g
theorem w637269 {F: Type} [Field F] (w: Valuation F Γ)
    (b hL21 w557745 j w076694 w340002 P A: F) (M: Γ) (hb: w b ≤ 1) (h1b: w (1+b) = 1)
    (hU: w (b*hL21) ≤ M) (hL57: w (b*w557745) ≤ M) (hj: w (b*j) ≤ M)
    (hL305: w w076694 ≤ 1) (hQb: w w340002 ≤ 1) (hP: b*(hL21 - w557745) = -P) (hA: w (P*hL21) = w A) :
    w (-2*(b*(1+2*b+3*b^2+b^3)*hL21*(hL21 - w557745) +
      b^2*(1+b)^2*w557745^2+b^3*(j^2+w076694*w557745^2+w340002*hL21^2+hL21*w557745)) /
      (1+b)^2) ≤ w 2*max (w A) (M^2) := by
  have e: b*(1+2*b+3*b^2+b^3)*hL21*(hL21 - w557745) +
      b^2*(1+b)^2*w557745^2+b^3*(j^2+w076694*w557745^2+w340002*hL21^2+hL21*w557745) =
      -((1+2*b+3*b^2+b^3)*(P*hL21))+((1+b)^2*(b*w557745)^2 +
        (b*(b*j)^2+b*w076694*(b*w557745)^2+b*w340002*(b*hL21)^2 +
          b*(b*hL21)*(b*w557745))) := by
    linear_combination ((1+2*b+3*b^2+b^3)*hL21)*hP
  have hM2: ∀ x y: F, w x ≤ M → w y ≤ M → w (x*y) ≤ M^2 := fun x y hx hy => by
    rw [map_mul, pow_two]; exact mul_le_mul' hx hy
  have hsq: ∀ c: F, w c ≤ M → w (c^2) ≤ M^2 := fun c hc => by
    rw [map_pow]; exact pow_le_pow_left' hc 2
  have hL151: ∀ c: F, w c ≤ M^2 → w (b*c) ≤ M^2 := fun c hc => by
    rw [map_mul]; exact (mul_le_mul' hb hc).trans (by rw [one_mul])
  have hL220: ∀ Q c: F, w Q ≤ 1 → w c ≤ M → w (b*Q*c^2) ≤ M^2 := fun Q c hQ hc => by
    rw [mul_assoc]; refine hL151 _ ?_
    rw [map_mul]; refine (mul_le_mul' hQ (hsq c hc)).trans ?_
    rw [one_mul]
  have hX: w (b*(1+2*b+3*b^2+b^3)*hL21*(hL21 - w557745) +
      b^2*(1+b)^2*w557745^2+b^3*(j^2+w076694*w557745^2+w340002*hL21^2+hL21*w557745)) ≤
      max (w A) (M^2) := by
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [Valuation.map_neg, map_mul, ← hA]
      exact ((mul_le_mul' (w670869 w b hb) le_rfl).trans (by rw [one_mul])).trans
        (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      refine w.map_add_le ?_ ?_
      · rw [map_mul, map_pow, h1b, one_pow, one_mul]
        exact hsq _ hL57
      · refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
        · exact hL151 _ (hsq _ hj)
        · exact hL220 w076694 _ hL305 hL57
        · exact hL220 w340002 _ hQb hU
        · rw [mul_assoc]; exact hL151 _ (hM2 _ _ hU hL57)
  rw [map_div₀, map_pow, h1b, one_pow, div_one, map_mul, Valuation.map_neg]
  exact mul_le_mul' le_rfl hX
theorem w165640: Val fun D u w δ q => CondSuccCondition D w u →
    w (-2*(((u 0+u 1) / u 3)*(1+2*((u 0+u 1) / u 3)+3*((u 0+u 1) / u 3)^2+((u 0+u 1) / u 3)^3)*subringIdentity D (-u 1 / u 3)*(subringIdentity D (-u 1 / u 3) - subringIdentity D ((u 0+u 1) / u 3)) +
      ((u 0+u 1) / u 3)^2*(1+((u 0+u 1) / u 3))^2*subringIdentity D ((u 0+u 1) / u 3)^2+((u 0+u 1) / u 3)^3*natDegreeIdentity D δ q (-u 1 / u 3) ((u 0+u 1) / u 3)) / (1+((u 0+u 1) / u 3))^2) ≤
      w 2*max (w (u 0 / u 3*subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1)))
        ((max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))))^2) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, w440828, w105713, w917417, -, w328980, -⟩ := w079370 K F D u hu w δ q h2 hap hfr hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hL15: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hL61: -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have hL12: (u 0+u 1) / u 3 ≠ 0 := div_ne_zero hL15 h3
  have hP: (u 0+u 1) / u 3*(subringIdentity D (-u 1 / u 3) - subringIdentity D ((u 0+u 1) / u 3)) =
      -(u 0 / u 3*subringIdentity D (u 0 / u 1)) := by
    unfold subringIdentity
    simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
    field_simp
    ring
  have hA: w (u 0 / u 3*subringIdentity D (u 0 / u 1)*subringIdentity D (-u 1 / u 3)) =
      w (u 0 / u 3*subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1)) := by
    have hL371: subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by
      unfold subringIdentity; rw [neg_div, map_neg, neg_div_neg_eq]
    rw [hL371, mul_right_comm]
  unfold natDegreeIdentity
  exact w637269 w _ _ _ _ _ _ _ _ _ hb1.le w440828 w105713 w917417 w328980
    (w610343 w q _ hfr.bound hL61) (w610343 w q _ hfr.bound hL12) hP hA
theorem w365303 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) :
    (u 0+u 1)*subringIdentity D (u 1 / u 3) = -(u 0*subringIdentity D (u 0 / u 1)+u 2*subringIdentity D (u 2 / u 3)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hs: u 0 / u 3+u 1 / u 3+u 2 / u 3 = -1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    field_simp
    linear_combination e
  have hD: D (u 0 / u 3)+D (u 1 / u 3)+D (u 2 / u 3) = 0 := by
    have e := congrArg D hs
    rwa [D.map_add, D.map_add, D.map_neg, D.map_one_eq_zero, neg_zero] at e
  have hl := D.leibniz (u 0 / u 1) (u 1 / u 3)
  rw [show u 0 / u 1*(u 1 / u 3) = u 0 / u 3 by field_simp, smul_eq_mul, smul_eq_mul] at hl
  have he: D (u 0 / u 1) = (D (u 0 / u 3) - u 0 / u 1*D (u 1 / u 3))*(u 3 / u 1) := by
    rw [hl]
    field_simp
    ring
  have key: (u 0+u 1)*subringIdentity D (u 1 / u 3)+(u 0*subringIdentity D (u 0 / u 1)+u 2*subringIdentity D (u 2 / u 3)) =
      u 3*(D (u 0 / u 3)+D (u 1 / u 3)+D (u 2 / u 3)) := by
    unfold Arithmetic.LevelSeven.subringIdentity
    rw [he]
    field_simp
    ring
  rw [hD, mul_zero] at key
  linear_combination key
theorem w816709 {F: Type} [Field F] (w: Valuation F Γ) (a b: F) (hb: w b = 1) :
    w (a*b) = w a := by
  rw [map_mul, hb, mul_one]
theorem w442366 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i j k: Fin 4) (hk: maxCoordinateValuation w u = w (u k)) :
    pp D w u i j = w (u i*u j*subringIdentity D (u i / u j)^7 / u k^2) := by
  unfold Arithmetic.LevelSeven.pp
  rw [hk, map_div₀, map_pow]
theorem w740694: Val fun D u w δ _ => CondSuccCondition D w u →
    isUnitIffEval w u (u 0 / u 3*subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1) / u 0) ≤ maxNonnegative_2 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ hN
  obtain ⟨-, hb1, w924906⟩ := hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hL0: ∀ i, w (u i) ≠ 0 := fun i h => hu.ne i ((Valuation.zero_iff w).1 h)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have hL15: w (u 0) = w (u 1) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 1) (y := u 0+u 1)
      (by rwa [Valuation.map_neg])
    rwa [show -u 1+(u 0+u 1) = u 0 by ring, Valuation.map_neg] at e
  have hL413: u 2+u 3 = -(u 0+u 1) := by linear_combination hs
  have h23: w (u 2) = w (u 3) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 3) (y := u 2+u 3)
      (by rwa [Valuation.map_neg, hL413, Valuation.map_neg])
    rwa [show -u 3+(u 2+u 3) = u 2 by ring, Valuation.map_neg] at e
  have hL243: w (u 1 / u 0) = 1 := by rw [map_div₀, hL15, div_self (hL0 1)]
  have hL157: w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self (hL0 3)]
  have hnA: maxCoordinateValuation w u = max (w (u 1)) (w (u 3)) := by
    apply le_antisymm
    · unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
      refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hL15, h23]
    · exact max_le (w046069 w u 1) (w046069 w u 3)
  have hep: ∀ i j, pp D w u i j ≤ maxWronskianRatio D w u := fun i j => by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hL120: (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7 ≤ maxNonnegative_2 D w δ u := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2: ((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7 ≤
      maxNonnegative_2 D w δ u := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hX: isUnitIffEval w u (u 0 / u 3*subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1) / u 0) =
      w ((u 0*subringIdentity D (u 0 / u 1))^7 *
        (u 1^2*u 2^2*subringIdentity D (u 1 / u 3)^7 / (u 0^6*u 3^5)))^7 := by
    unfold Arithmetic.LevelSeven.isUnitIffEval
    rw [Fin.prod_univ_four]
    congr 2
    field_simp
  rw [hX]
  rcases le_or_gt (w (u 1)) (w (u 3)) with w535100 | hga
  · have hk: maxCoordinateValuation w u = w (u 3) := by rw [hnA, max_eq_right w535100]
    refine le_trans (pow_le_pow_left'      ?_ 7) hL120
    calc w ((u 0*subringIdentity D (u 0 / u 1))^7 *
          (u 1^2*u 2^2*subringIdentity D (u 1 / u 3)^7 / (u 0^6*u 3^5)))
        = w (u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 3^2 *
          (u 0*u 1*subringIdentity D (u 0 / u 1)^7 / u 3^2)*(u 2 / u 3)^2) := by
          congr 1
          field_simp
      _ = pp D w u 1 3*pp D w u 0 1      := by
          rw [w816709 w _ ((u              2 / u 3)^2) (by rw [map_pow, hL157, one_pow]),
            w442366 D w u 1                3 3 hk, w442366 D w u 0 1 3 hk, ← map_mul]
      _ ≤ maxWronskianRatio D w u*pairedWronskianRatio D w u := mul_le_mul' (hep 1 3) (le_max_left _ _)
  · have hk: maxCoordinateValuation w u = w (u 1) := by rw [hnA, max_eq_left hga.le]
    have hL13: smallerPairValuationRatio w u = w (u 3 / u 1) := by
      unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
      rw [hL15, h23, max_self, max_self, min_eq_right hga.le, hk, map_div₀]
    have w759487 := w365303 D u            hu
    rcases le_or_gt (w (u 0*subringIdentity D (u 0 / u 1))) (w (u 2*subringIdentity D (u 2 / u 3))) with hle | hlt
    · refine le_trans (pow_le_pow_left'    ?_ 7) hL120
      have hL400: w (u 3 / u 1) ≤ 1     := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2  (hL0 1))).2 hga.le
      calc w ((u 0*subringIdentity D (u 0 / u 1))^7 *
            (u 1^2*u 2^2*subringIdentity D (u 1 / u 3)^7 / (u 0^6*u 3^5)))
          = w ((u 0*subringIdentity D (u 0 / u 1))^7) *
            w (u 1^2*u 2^2*subringIdentity D (u 1 / u 3)^7 / (u 0^6*u 3^5)) := map_mul _ _ _
        _ ≤ w ((u 2*subringIdentity D (u 2 / u 3))^7) *
            w (u 1^2*u 2^2*subringIdentity D (u 1 / u 3)^7 / (u 0^6*u 3^5)) := by
            refine mul_le_mul' ?_ le_rfl
            rw [map_pow, map_pow]
            exact pow_le_pow_left' hle     7
        _ = w ((u 2*subringIdentity D (u 2 / u 3))^7 *
            (u 1^2*u 2^2*subringIdentity D (u 1 / u 3)^7 / (u 0^6*u 3^5))) :=
            (map_mul _ _ _).symm
        _ = w (u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 1^2 *
            (u 2*u 3*subringIdentity D (u 2 / u 3)^7 / u 1^2) *
            ((u 1 / u 0)^6*(u 2 /      u 3)^8)*(u 3 / u 1)) := by
            congr 1
            field_simp
        _ = w (u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 1^2 *
            (u 2*u 3*subringIdentity D (u 2 / u 3)^7 / u 1^2))*w (u 3 / u 1) := by
            rw [map_mul w (u 1*u 3 *     subringIdentity D (u 1 / u 3)^7 / u 1^2 *
              (u 2*u 3*subringIdentity D (u 2 / u 3)^7 / u 1^2) *
              ((u 1 / u 0)^6*(u 2      / u 3)^8)) (u 3 / u 1)]
            rw [w816709 w _                ((u 1 / u 0)^6*(u 2 / u 3)^8)
              (by rw [map_mul, map_pow,    map_pow, hL243, hL157, one_pow, one_pow, one_mul])]
        _ ≤ w (u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 1^2 *
            (u 2*u 3*subringIdentity D (u 2 / u 3)^7 / u 1^2)) := mul_le_of_le_one_right' hL400
        _ = pp D w u 1 3*pp D w u 2      3 := by
            rw [w442366 D w                u 1 3 1 hk, w442366 D w u 2 3 1 hk, ← map_mul]
        _ ≤ maxWronskianRatio D w u*pairedWronskianRatio D w u := mul_le_mul' (hep 1 3) (le_max_right _ _)
    · have hL403: w ((u 0+u 1)*subringIdentity D (u 1 / u 3)) = w (u 0*subringIdentity D (u 0 / u 1)) := by
        rw [w759487, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w hlt]
      refine le_trans (pow_le_pow_left'    ?_ 7) hz2
      calc w ((u 0*subringIdentity D (u 0 / u 1))^7 *
            (u 1^2*u 2^2*subringIdentity D (u 1 / u 3)^7 / (u 0^6*u 3^5)))
          = w (((u 0+u 1)*subringIdentity D (u 1 / u 3))^7 *
            (u 1^2*u 2^2*subringIdentity D (u 1 / u 3)^7 / (u 0^6*u 3^5))) := by
            rw [map_mul, map_mul, map_pow, map_pow, hL403]
        _ = w (((u 0+u 1) / u 1)^7     * (u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 1^2)^2 /
            (u 3 / u 1)^5*((u 1 /      u 0)^6*(u 2 / u 3)^2)) := by
            congr 1
            field_simp
        _ = (w (u 0+u 1) / maxCoordinateValuation w u)^7*pp D w u 1 3^2 / smallerPairValuationRatio w u^5 := by
            rw [w816709 w _                ((u 1 / u 0)^6*(u 2 / u 3)^2)
              (by rw [map_mul, map_pow,    map_pow, hL243, hL157, one_pow, one_pow, one_mul]),
              w442366 D w u                1 3 1 hk, hL13, hk]
            simp only [map_div₀, map_mul,  map_pow]
        _ ≤ (w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5 := by
            simp only [div_eq_mul_inv]
            exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (hep 1 3) 2)) le_rfl
theorem w909949: Val fun D u w δ _ => CondSuccCondition D w u →
    isUnitIffEval w u (((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))^2 / u 0) ≤
      maxNonnegative_2 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have hL15: w (u 0) = w (u 1) := by
    have e: u 0 = (u 0+u 1) + -u 1 := by ring
    calc w (u 0) = w ((u 0+u 1) + -u 1) := congrArg w e
      _ = w (-u 1) := Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg]; exact hN.2.1)
      _ = w (u 1) := Valuation.map_neg _ _
  have hz: maxNonnegative D w δ u^14 ≤ maxNonnegative_2 D w δ u := by
    unfold maxNonnegative_2
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine le_trans ?_ hz
  simp only [maxNonnegative, hN, ↓reduceIte]
  have hE: (∏ i, u i)^2*(((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))^2 /
      u 0)^7 / u 0 = (∏ i, u i)^2*nonnegativeMaxNonnegative D δ u^14*(u 1^14 / u 0^8) := by
    unfold nonnegativeMaxNonnegative
    field_simp
  have ha: w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr hu0
  have hL119: w (u 1)^14 / w (u 0)^8 = w (u 0)^6 := by
    rw [← hL15, show (14: ℕ) = 6+8 from rfl, pow_add, mul_div_assoc,
      div_self (pow_ne_zero _ ha), mul_one]
  unfold isUnitIffEval
  rw [hE, map_mul, map_mul, map_div₀, map_pow, map_pow, map_pow, map_pow, hL119, map_mul, map_pow]
  have hle: w (u 0)^6 ≤ maxCoordinateValuation w u^6 := pow_le_pow_left' (w046069 w u 0) 6
  calc (w (∏ i, u i)^2*w (nonnegativeMaxNonnegative D δ u)^14*w (u 0)^6)^7
      ≤ (w (∏ i, u i)^2*w (nonnegativeMaxNonnegative D δ u)^14*maxCoordinateValuation w u^6)^7 :=
        pow_le_pow_left' (mul_le_mul_right hle _) 7
    _ = (w (∏ i, u i)*w (nonnegativeMaxNonnegative D δ u)^7*maxCoordinateValuation w u^3)^14 := by
        simp only [mul_pow, ← pow_mul]
theorem w663401 (a c e: Γ) (hL169: e ≤ a) (hL147: e ≤ c) :
    e^7*max a c^6*min a c^5 ≤ a^6*c^12 := by
  rcases le_total a c with h | h
  · rw [max_eq_right h, min_eq_left h]
    have h7: e^7 ≤ a*c^6 := by
      rw [pow_succ']
      exact (mul_le_mul_left hL169 _).trans (mul_le_mul_right (pow_le_pow_left' hL147 6) _)
    calc e^7*c^6*a^5 ≤ a*c^6*c^6*a^5 :=
          mul_le_mul_left (mul_le_mul_left h7 _) _
      _ = a^6*c^12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · rw [max_eq_left h, min_eq_right h]
    calc e^7*a^6*c^5 ≤ c^7*a^6*c^5 :=
          mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hL147 7) _) _
      _ = a^6*c^12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
theorem w426710 (a c e l: Γ) (ha: a ≠ 0) (hc: c ≠ 0) (hL169: e ≤ a)
    (hL147: e ≤ c) :
    (a*a*c*c)^2*((e / c*l)^2 / a)^7 / a ≤
      (e / max a c)^7*(a*c*l^7 / max a c^2)^2 / (min a c / max a c)^5 := by
  rcases eq_or_ne l 0 with hl | hl
  · simp [hl]
  rcases eq_or_ne e 0 with he | he
  · simp [he]
  have hN: max a c ≠ 0 := by rcases max_choice a c with h | h <;> rw [h] <;> assumption
  have hm: min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have e1: (a*a*c*c)^2*((e / c*l)^2 / a)^7 / a =
      e^14*l^14 / (a^4*c^10) := by
    field_simp
  have e2: (e / max a c)^7*(a*c*l^7 / max a c^2)^2 / (min a c / max a c)^5 =
      e^7*a^2*c^2*l^14 / (max a c^6*min a c^5) := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (zero_lt_iff.2 (by simp [ha, hc]))
    (zero_lt_iff.2 (by simp [hN, hm]))]
  calc e^14*l^14*(max a c^6*min a c^5)
      = e^7*l^14*(e^7*max a c^6*min a c^5) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ e^7*l^14*(a^6*c^12) := mul_le_mul_right (w663401 a c e hL169 hL147) _
    _ = e^7*a^2*c^2*l^14*(a^4*c^10) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
theorem w612076: Val fun D u w δ _ => CondSuccCondition D w u →
    isUnitIffEval w u (((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))^2 / u 0) ≤ maxNonnegative_2 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hL15, hL26⟩ := hN
  have hL73: u 2+u 3 = -(u 0+u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hL112: w (u 0) = w (u 1) := by
    have: u 0 = (u 0+u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w hL15]
  have hL178: w (u 2) = w (u 3) := by
    have: u 2 = (u 2+u 3) - u 3 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w (by rw [hL73, Valuation.map_neg]; exact hL26)]
  have hnA: Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u = max (w (u 1)) (w (u 3)) := by
    unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hL112, hL178]
    · exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have hL13: Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio w u = min (w (u 1)) (w (u 3)) / Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [hL112, hL178, max_self, max_self]
  have hep: Arithmetic.LevelSeven.pp D w u 1 3 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  unfold Arithmetic.LevelSeven.pp at hep
  unfold isUnitIffEval Arithmetic.LevelSeven.maxNonnegative_2
  refine le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' ?_ 7))
  have hL339: w (u 1)*w (u 3)*w (subringIdentity D (u 1 / u 3))^7 / max (w (u 1)) (w (u 3))^2 ≤
      Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    rw [← hnA]
    simpa only [map_mul, map_pow] using hep
  rw [hL13, hnA]
  calc _ = (w (u 1)*w (u 1)*w (u 3)*w (u 3))^2 *
        ((w (u 0+u 1) / w (u 3)*w (subringIdentity D (u 1 / u 3)))^2 / w (u 1))^7 / w (u 1) := by
        simp only [Fin.prod_univ_four, map_mul, map_div₀, map_pow, hL112, hL178]
    _ ≤ _ := w426710 _ _ _ _ ((map_ne_zero w).2 (hu.ne 1))
        ((map_ne_zero w).2 (hu.ne 3))
        hL15.le hL26.le
    _ ≤ _ := by
        simp only [div_eq_mul_inv]
        have h2 := pow_le_pow_left' (by simpa only [div_eq_mul_inv] using hL339) 2
        exact mul_le_mul_left (mul_le_mul_right h2 _) _
theorem w536111 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hL46: w (u 1) = w (u 0)) (h23: w (u 2) = w (u 3)) :
    maxCoordinateValuation w u = max (w (u 0)) (w (u 3)) := by
  apply le_antisymm
  · unfold maxCoordinateValuation
    refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [hL46, h23]
  · unfold maxCoordinateValuation
    exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
theorem w690208 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hs: u 0+u 1+u 2+u 3 = 0) (h0: u 0 ≠ 0)
    (h1: u 1 ≠ 0) (h2: u 2 ≠ 0) (h3: u 3 ≠ 0) :
    -u 2*subringIdentity D (u 2 / u 3) = (u 0+u 1)*subringIdentity D (u 1 / u 3)+u 0*subringIdentity D (u 0 / u 1) := by
  have e: u 2 / u 3 = -1 - u 1 / u 3 - u 0 / u 1*(u 1 / u 3) := by
    field_simp
    linear_combination hs
  have hD: D (u 2 / u 3) =
      -D (u 1 / u 3) - (u 0 / u 1*D (u 1 / u 3)+u 1 / u 3*D (u 0 / u 1)) := by
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    ring
  unfold subringIdentity
  rw [hD]
  field_simp
  ring
theorem w148676: Val fun D u w δ _ => CondSuccCondition D w u →
    isUnitIffEval w u (subringIdentity D (u 2 / u 3)^2 / u 0) ≤ maxNonnegative_2 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hb1, w924906⟩ := hN
  have hs: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hL0 := hu.ne
  have hL46: w (u 1) = w (u 0) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rw [add_sub_cancel_right] at this
    exact this.symm
  have h23: w (u 2) = w (u 3) := by
    rw [show u 2 = -(u 0+u 1) - u 3 by linear_combination hs]
    exact Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])
  have hL132: ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hL0 i)
  have hA := w536111 w u hL46 h23
  have hL120: (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7 ≤ maxNonnegative_2 D w δ u := by
    unfold maxNonnegative_2
    exact le_max_of_le_left (le_max_left _ _)
  have hep: ∀ i j, pp D w u i j ≤ maxWronskianRatio D w u := fun i j =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  unfold isUnitIffEval
  rw [Fin.prod_univ_four]
  rcases le_or_gt (w (u 3)) (w (u 0)) with hle | hlt
  · have hA' : maxCoordinateValuation w u = w (u 0) := by rw [hA, max_eq_left hle]
    have e: (u 0*u 1*u 2*u 3) ^      2*(subringIdentity D (u 2 / u 3)^2 / u 0)^7 / u 0 =
        (u 2*u 3*subringIdentity D (u 2 / u 3)^7 / u 0^2)^2*(u 1 / u 0)^2 := by
      field_simp [hL0 0]
    have hp: w (u 2*u 3*subringIdentity D (u 2 / u 3)^7 / u 0^2) = pp D w u 2 3 := by
      unfold pp
      rw [hA', Valuation.map_div, Valuation.map_pow]
    have h1: w (u 1 / u 0) = 1 := by rw    [Valuation.map_div, hL46, div_self (hL132 0)]
    rw [e, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hp, h1, one_pow, mul_one]
    refine le_trans (pow_le_pow_left' ?_    7) hL120
    rw [sq]
    exact mul_le_mul' (hep 2 3) (le_max_right _ _)
  · have hA' : maxCoordinateValuation w u = w (u 3) := by rw [hA, max_eq_right hlt.le]
    by_cases ho: subringIdentity D (u 2 / u 3) = 0
    · rw [ho]
      simp
    have w759487 := w690208 D u hs          (hL0 0) (hL0 1) (hL0 2) (hL0 3)
    have hL396: w (u 2*subringIdentity D (u 2 / u 3)) ≤
        max (w ((u 0+u 1)*subringIdentity D (u 1 / u 3))) (w (u 0*subringIdentity D (u 0 / u 1))) := by
      rw [← Valuation.map_neg, ← neg_mul,   w759487]
      exact Valuation.map_add w _ _
    have hpos: w (u 2*subringIdentity D (u 2 / u 3)) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (mul_ne_zero (hL0 2) ho)
    have hL272: 0 < w (u 2*subringIdentity D (u 2 / u 3)) := lt_of_le_of_ne zero_le (Ne.symm hpos)
    have h32: w (u 3 / u 2) = 1 := by      rw [Valuation.map_div, h23, div_self (hL132 3)]
    have hL139: 0 < w (u 3) := lt_of_le_of_ne zero_le (Ne.symm (hL132 3))
    rcases le_max_iff.1 hL396 with hc | hc
    · have hL: subringIdentity D (u 1 / u 3) ≠ 0 := by
        rintro hL
        rw [hL, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have hL15: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
      have e: (u 0*u 1*u 2*u 3)      ^ 2*(subringIdentity D (u 2 / u 3)^2 / u 0)^7 / u 0 =
          ((u 0+u 1) / u 3)^7*(u      1*u 3*subringIdentity D (u 1 / u 3)^7 / u 3^2)^2 /
            (u 0 / u 3)^5 *
          (u 2*subringIdentity D (u 2 / u 3) / ((u 0+u 1)*subringIdentity D (u 1 / u 3)))^14 *
          ((u 0+u 1) / u 3)^6*((u     0+u 1) / u 0)*(u 3 / u 2)^12 := by
        field_simp [hL0 0, hL0 1, hL0 2, hL0 3]
      have w127315: w (u 2*subringIdentity D (u 2 / u 3) / ((u 0+u 1)*subringIdentity D (u 1 / u 3))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  hL272 hc)).2 hc
      have hL414: w ((u 0+u 1) / u 3) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ hL139).2 w924906.le
      have hL377: w ((u 0+u 1) / u 0) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_le_of_ne  zero_le (Ne.symm (hL132 0)))).2
          ((Valuation.map_add w _ _).trans  (by rw [hL46, max_self]))
      have hY: w (((u 0+u 1) / u 3)      ^ 7*(u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 3^2)^2 /
            (u 0 / u 3)^5) =
          (w (u 0+u 1) / maxCoordinateValuation w u)^7*pp D w u 1 3^2 / (w (u 0) / w (u 3))^5 := by
        unfold pp
        rw [hA']
        simp only [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
      have hL13: smallerPairValuationRatio w u = w (u 0) / w (u 3) := by
        unfold smallerPairValuationRatio
        rw [hL46, h23, max_self, max_self, min_eq_left hlt.le, hA']
      have hL43: ((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7 ≤
          maxNonnegative_2 D w δ u := by
        unfold maxNonnegative_2
        exact le_max_of_le_left (le_max_right _ _)
      refine le_trans (pow_le_pow_left'     ?_ 7) hL43
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, hY, hL13]
      refine le_trans (mul_le_one' (mul_le_one' (mul_le_one' le_rfl (pow_le_one' w127315 14))
        (pow_le_one' hL414 6)) hL377) ?_
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hep 1 3) 2) _) _
    · have hO: subringIdentity D (u 0 / u 1) ≠ 0 := by
        rintro hO
        rw [hO, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have e: (u 0*u 1*u 2*u 3)      ^ 2*(subringIdentity D (u 2 / u 3)^2 / u 0)^7 / u 0 =
          u 2*u 3*subringIdentity D (u 2 / u 3)^7 / u 3^2 *
            (u 0*u 1*subringIdentity D (u 0 / u 1)^7 / u 3^2) *
          (u 2*subringIdentity D (u 2 / u 3) / (u 0*subringIdentity D (u 0 / u 1)))^7 *
          (u 1 / u 3)*(u 3 / u 2)^6     := by
        field_simp [hL0 0, hL0 1, hL0 2, hL0 3]
      have w127315: w (u 2*subringIdentity D (u 2 / u 3) / (u 0*subringIdentity D (u 0 / u 1))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  hL272 hc)).2 hc
      have hL422: w (u 1 / u 3) ≤ 1 := by
        rw [Valuation.map_div, hL46]
        exact (div_le_one₀ hL139).2 hlt.le
      have hL315: w (u 2*u 3*subringIdentity D (u 2 / u 3)^7 / u 3^2) = pp D w u 2 3 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      have hL330: w (u 0*u 1*subringIdentity D (u 0 / u 1)^7 / u 3^2) = pp D w u 0 1 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      refine le_trans (pow_le_pow_left'     ?_ 7) hL120
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, hL315, hL330]
      refine le_trans (mul_le_one' (mul_le_one' le_rfl (pow_le_one' w127315 7)) hL422) ?_
      exact mul_le_mul' (hep 2 3) (le_max_left _ _)
end w196488
theorem w203740: w851393 → Val fun D u w δ q => CondSuccCondition D w u →
    w (gam_3 D δ q u - gam_3 D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2*max
      (w (u 0 / u 3*subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1)))
      (max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)))
        (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))))^2) := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  rw [w196488.w829491 K F D u hu δ q]
  have hE := w196488.w445404 hA K F D u hu w δ q h2 hap hfr hN
  have hF := w196488.w353549 hA K F D u hu w δ q h2 hap hfr hN
  have hG := w196488.w165640 K F D u hu w δ q h2 hap hfr hN
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) hG)
  · rw [Valuation.map_neg]
    exact hE.trans (mul_le_mul_right (le_max_right _ _) _)
  · exact hF.trans (mul_le_mul_right (le_max_right _ _) _)
theorem w196488: w851393 → v652425 → Val fun D u w δ q => CondSuccCondition D w u →
    isUnitIffEval w u (gam_3 D δ q u / u 0 - gam_3 D δ q (u ∘ Equiv.swap 2 3) / u 0) ≤ w 2^49*maxNonnegative_2 D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hΔ := w203740 hA K F D u hu w δ q h2 hap hfr hN
  rw [← sub_div]
  have key: ∀ m: F, w (gam_3 D δ q u - gam_3 D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2*w m →
      isUnitIffEval w u (m / u 0) ≤ maxNonnegative_2 D w δ u →
      isUnitIffEval w u ((gam_3 D δ q u - gam_3 D δ q (u ∘ Equiv.swap 2 3)) / u 0) ≤ w 2^49*maxNonnegative_2 D w δ u :=
    fun m h1 h3 => (w686202 w u _ m h1).trans (mul_le_mul_right h3 _)
  rcases le_total (max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)))
      (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))))^2)
      (w (u 0 / u 3*subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1))) with hx | hx
  · rw [max_eq_left hx] at hΔ
    exact key _ hΔ (w196488.w740694 K F D u hu w δ q h2 hap hfr hN)
  · rw [max_eq_right hx] at hΔ
    rcases max_choice (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)))
        (max (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) with hj | hj
    · rw [hj, ← map_pow] at hΔ
      exact key _ hΔ (w196488.w909949 K F D u hu w δ q h2 hap hfr hN)
    · rw [hj] at hΔ
      rcases max_choice (w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))
        with hc | hc
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (w196488.w612076 K F D u hu w δ q h2 hap hfr hN)
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (w196488.w148676 K F D u hu w δ q h2 hap hfr hN)
theorem w487553 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (map_eq_zero w).1 (le_antisymm h zero_le)
theorem w880423 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1: w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at h
    rwa [sub_self, zero_sub, Valuation.map_neg] at h
  refine ⟨h1, ?_⟩
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, map_one, max_self, mul_one] at h
  rw [show δ (-1) = -(δ 0 - δ 1 - δ (-1)) - δ 1 by rw [w487553 hap]; ring]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1
theorem w438037 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2: F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (show (2: K) ≠ 0 from two_ne_zero)
  rwa [map_ofNat, map_zero] at h
theorem w253114 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w151000 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F): subringIdentity D 1 = 0 := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [Derivation.map_one_eq_zero, zero_div]
theorem w876327 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F) (hg: g ≠ 0): subringIdentity D (1 / g) = -subringIdentity D g := by
  have h := D.leibniz g (1 / g)
  rw [mul_one_div_cancel hg, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [div_div_eq_mul_div, div_one]
  linear_combination (-1: F)*h
theorem w099157 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g h: F): jjImpl D δ h g = -jjImpl D δ g h := by
  unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
  ring
theorem w316853 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g: F): jjImpl D δ g g = 0 := by
  unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
  simp
theorem w674234 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold Arithmetic.LevelSeven.natDegreeIdentity
  rw [w099157 D δ g h]
  ring
theorem w067561 {x y c d: Γ} (hc: c ≠ 0) (hd: d ≠ 0) (hx: x ≤ d*c) :
    x*y / c / d ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.2 hd), div_le_iff₀ (zero_lt_iff.2 hc)]
  calc x*y ≤ d*c*y := mul_le_mul_left hx y
    _ = y*d*c := by rw [mul_comm, ← mul_assoc]
theorem w874506 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hL3: (2: F) ≠ 0) (c h: F)
    (hc: D c = 0) (hwc: w c = 1) (hδ: w (δ c) ≤ w 2) :
    w (jjImpl D δ c h) ≤ w (subringIdentity D h) := by
  have e: jjImpl D δ c h = δ c*subringIdentity D h / c / 2 := by
    unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol Arithmetic.LevelSeven.subringIdentity
    simp only [hc, mul_zero, sub_zero]
    ring
  rw [e, map_div₀, map_div₀, map_mul, hwc]
  exact w067561 one_ne_zero ((Valuation.ne_zero_iff w).2 hL3) (by rwa [mul_one])
theorem w169842 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (hL3: (2: F) ≠ 0) (g g' h: F) (hg: g ≠ 0) (hg' : g' ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h) := by
  have e: jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h =
      (δ (g*g') - g*δ g' - g' * δ g)*subringIdentity D h / (g*g') / 2 := by
    unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol Arithmetic.LevelSeven.subringIdentity
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_div₀, map_mul]
  exact w067561 ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    ((Valuation.ne_zero_iff w).2 hL3) (by rw [map_mul]; exact hap.mul g g')
theorem w325558 {F: Type} [Field F] (w: Valuation F Γ) {x y z: F} {T: Γ}
    (h: w (x - y - z) ≤ T) (hy: w y ≤ T) (hz: w z ≤ T): w x ≤ T := by
  rw [show x = x - y - z+y+z by ring]
  exact Valuation.map_add_le w (Valuation.map_add_le w h hy) hz
theorem w766177 {F: Type} [Field F] (w: Valuation F Γ) {x y z: F} {T: Γ}
    (h: w (x - y - z) ≤ T) (hx: w x ≤ T) (hy: w y ≤ T): w z ≤ T := by
  rw [show z = x - y - (x - y - z) by ring]
  exact Valuation.map_sub_le w (Valuation.map_sub_le w hx hy) h
theorem w928082 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hfr: BoundMaxOfFnData w δ q) (g h: F)
    (hg: g ≠ 0) (hh: h ≠ 0): w (natDegreeIdentity D δ q g h) ≤ size D w δ g h^2 := by
  have hj: w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hg' : w (subringIdentity D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (subringIdentity D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq: ∀ x: F, x ≠ 0 → w (q x / x^2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow,
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx))), one_mul]
    exact hfr.bound x
  unfold Arithmetic.LevelSeven.natDegreeIdentity
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq g hg)) (pow_le_pow_left' hh' 2)
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq h hh)) (pow_le_pow_left' hg' 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hg' hh'
theorem w424959 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) {g h: F} {T: Γ}
    (hj: w (jjImpl D δ g h) ≤ T) (hg: w (subringIdentity D g) ≤ T) (hh: w (subringIdentity D h) ≤ T) :
    size D w δ g h ≤ T :=
  max_le hj (max_le hg hh)
theorem w389429 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (hL: v602443)
    (a b: F) (ha: a ≠ 0) (hb: b ≠ 0) :
    w (natDegreeIdentity D δ q (-a / b) (-1 / b) - natDegreeIdentity D δ q (-a) (-b)) ≤
      w 2*max (w (jjImpl D δ a b)) (max (w (subringIdentity D a)) (w (subringIdentity D b)))^2 := by
  have hL' := hL K F D u hu w δ q h2 hap hfr
  have hL3: (2: F) ≠ 0 := w438037 (K := K)
  have hL204: w (jjImpl D δ a b) ≤ max (w (jjImpl D δ a b)) (max (w (subringIdentity D a)) (w (subringIdentity D b))) :=
    le_max_left _ _
  have hL142: w (subringIdentity D a) ≤ max (w (jjImpl D δ a b)) (max (w (subringIdentity D a)) (w (subringIdentity D b))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hL194: w (subringIdentity D b) ≤ max (w (jjImpl D δ a b)) (max (w (subringIdentity D a)) (w (subringIdentity D b))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  generalize max (w (jjImpl D δ a b)) (max (w (subringIdentity D a)) (w (subringIdentity D b))) = T at hL204 hL142 hL194 ⊢
  have h1: (1: F) ≠ 0 := one_ne_zero
  have hm: (-1: F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hA: -a ≠ 0 := neg_ne_zero.2 ha
  have hB: -b ≠ 0 := neg_ne_zero.2 hb
  have hL5: -1 / b ≠ 0 := div_ne_zero hm hb
  have hL322: -(-1 / b) ≠ 0 := neg_ne_zero.2 hL5
  have hz: ∀ x: F, subringIdentity D x = 0 → w (subringIdentity D x) ≤ T := fun x hx => by
    rw [hx, map_zero]
    exact zero_le
  have hL64: w (subringIdentity D (-a)) ≤ T := by rw [w253114]; exact hL142
  have hL138: w (subringIdentity D (-b)) ≤ T := by rw [w253114]; exact hL194
  have hL41: w (subringIdentity D (-1 / b)) ≤ T := by
    rw [neg_div, w253114, w876327 D b hb, Valuation.map_neg]
    exact hL194
  have hL398: w (subringIdentity D (-(-1 / b))) ≤ T := by rw [w253114]; exact hL41
  have w802905: subringIdentity D 1 = 0 := w151000 D
  have hL76: subringIdentity D (-1) = 0 := by rw [w253114]; exact w802905
  obtain ⟨d1, w918407⟩ := w880423 hap
  have hL234: ∀ x, w (jjImpl D δ 1 x) ≤ w (subringIdentity D x) := fun x =>
    w874506 D w δ hL3 1 x (Derivation.map_one_eq_zero D) (map_one w) d1
  have hL153: ∀ x, w (jjImpl D δ (-1) x) ≤ w (subringIdentity D x) := fun x =>
    w874506 D w δ hL3 (-1) x (by rw [map_neg, Derivation.map_one_eq_zero, neg_zero])
      (by rw [Valuation.map_neg, map_one]) w918407
  have hL397: w (jjImpl D δ (-b) a) ≤ T := by
    have e := w169842 D w δ hap hL3 (-1) b a hm hb ha
    rw [neg_one_mul] at e
    refine w325558 w (le_trans e hL142) (le_trans (hL153 a) hL142) ?_
    rw [w099157, Valuation.map_neg]
    exact hL204
  have hL270: w (jjImpl D δ (-a) (-b)) ≤ T := by
    have e := w169842 D w δ hap hL3 (-1) a (-b) hm ha hB
    rw [neg_one_mul] at e
    refine w325558 w (le_trans e hL138) (le_trans (hL153 (-b)) hL138) ?_
    rw [w099157, Valuation.map_neg]
    exact hL397
  have hL265: w (jjImpl D δ (-b) (-a)) ≤ T := by
    rw [w099157, Valuation.map_neg]
    exact hL270
  have hL271: w (jjImpl D δ (-1 / b) (-a)) ≤ T := by
    have e := w169842 D w δ hap hL3 (-b) (-1 / b) (-a) hB hL5 hA
    rw [show -b*(-1 / b) = 1 by field_simp] at e
    exact w766177 w (le_trans e hL64) (le_trans (hL234 (-a)) hL64) hL265
  have hL360: w (jjImpl D δ (-a) (-1 / b)) ≤ T := by
    rw [w099157, Valuation.map_neg]
    exact hL271
  have hL218: w (jjImpl D δ (-1 / b) (-1 / b)) ≤ T := by
    rw [w316853, map_zero]
    exact zero_le
  have hL357: w (jjImpl D δ (-(-1 / b)) (-1 / b)) ≤ T := by
    have e := w169842 D w δ hap hL3 (-1) (-1 / b) (-1 / b) hm hL5 hL5
    rw [neg_one_mul] at e
    exact w325558 w (le_trans e hL41) (le_trans (hL153 _) hL41) hL218
  have s1 := w424959 D w δ hL360 hL64 hL41
  have s2 := w424959 D w δ hL357 hL398 hL41
  have hL63 := w424959 D w δ (le_trans (hL153 _) hL41) (hz _ hL76) hL41
  have hL117 := w424959 D w δ hL218 hL41 hL41
  have hL351 := w424959 D w δ hL265 hL138 hL64
  have hL312 := w424959 D w δ hL271 hL41 hL64
  have w550863 := w424959 D w δ (le_trans (hL234 _) hL64) (hz _ w802905) hL64
  have hL313 := w424959 D w δ hL270 hL64 hL138
  have hR: ∀ {x y: Γ}, x ≤ T → y ≤ T → w 2*max x y^2 ≤ w 2*T^2 := fun hx hy =>
    mul_le_mul_right (pow_le_pow_left' (max_le hx hy) 2) _
  have hO: w 2*w (subringIdentity D (-1 / b))^2 ≤ w 2*T^2 :=
    mul_le_mul_right (pow_le_pow_left' hL41 2) _
  have e1 := (hL' (-a) (-1 / b) (-(-1 / b)) hA hL5 hL322).1
  rw [show -a * -(-1 / b) = -a / b by ring] at e1
  have e2 := (hL' (-1) (-1 / b) (-1 / b) hm hL5 hL5).1
  rw [show (-1: F)*(-1 / b) = -(-1 / b) by ring] at e2
  have hL219 := (hL' 1 (-1 / b) 1 h1 hL5 h1).2
  have hL24 := (hL' (-b) (-a) (-1 / b) hB hA hL5).1
  rw [show -b*(-1 / b) = 1 by field_simp] at hL24
  have hL29 := (hL' 1 (-a) 1 h1 hA h1).1
  rw [mul_one] at hL29
  have key: natDegreeIdentity D δ q (-a / b) (-1 / b) - natDegreeIdentity D δ q (-a) (-b) =
      (natDegreeIdentity D δ q (-a / b) (-1 / b) - natDegreeIdentity D δ q (-a) (-1 / b) -
        natDegreeIdentity D δ q (-(-1 / b)) (-1 / b)) +
      (natDegreeIdentity D δ q (-(-1 / b)) (-1 / b) - natDegreeIdentity D δ q (-1) (-1 / b) -
        natDegreeIdentity D δ q (-1 / b) (-1 / b)) +
      (natDegreeIdentity D δ q (-1) (-1 / b) - subringIdentity D (-1 / b)^2) +
      (natDegreeIdentity D δ q (-1 / b) (-1 / b) - subringIdentity D (-1 / b)^2)+2*subringIdentity D (-1 / b)^2 -
      (natDegreeIdentity D δ q 1 (-a) - natDegreeIdentity D δ q (-b) (-a) - natDegreeIdentity D δ q (-1 / b) (-a)) -
      (natDegreeIdentity D δ q 1 (-a) - natDegreeIdentity D δ q 1 (-a) - natDegreeIdentity D δ q 1 (-a)) -
      2*natDegreeIdentity D δ q (-a) (-b) := by
    rw [w674234 D δ q (-b) (-a), w674234 D δ q (-1 / b) (-a)]
    ring
  rw [key]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact le_trans e1 (hR s1 s2)
  · exact le_trans e2 (hR hL63 hL117)
  · exact le_trans hL219.1 hO
  · exact le_trans hL219.2.1 hO
  · rw [map_mul, map_pow]
    exact hO
  · exact le_trans hL24 (hR hL351 hL312)
  · exact le_trans hL29 (hR w550863 w550863)
  · rw [map_mul]
    exact mul_le_mul_right (le_trans (w928082 D w δ q hfr _ _ hA hB)
      (pow_le_pow_left' hL313 2)) _
theorem w233129: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = swap 1 2 ∨
    σ = swap 2 3 ∨ σ = swap 1 3 ∨ σ = swap 1 2*swap 2 3 ∨ σ = swap 2 3*swap 1 2 := by
  decide
theorem w397479 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (hL: v602443)
    (σ: Equiv.Perm (Fin 4)) (hσ: σ 0 = 0) :
    w (prodMemF D δ q u - prodMemF D δ q (u ∘ σ)) ≤ w 2*max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))))^2 := by
  have n1 := hu.ne 1
  have w570428 := hu.ne 2
  have hL7 := hu.ne 3
  have ha: u 1 / u 3 ≠ 0 := div_ne_zero n1 hL7
  have hb: u 2 / u 3 ≠ 0 := div_ne_zero w570428 hL7
  have hL285 := w389429 D u hu w δ q h2 hap hfr hL _ _ ha hb
  have G2 := w389429 D u hu w δ q h2 hap hfr hL _ _ hb ha
  rw [w099157, Valuation.map_neg, max_comm (w (subringIdentity D (u 2 / u 3))),
    w674234 D δ q (-(u 2 / u 3))] at G2
  have h0: prodMemF D δ q u = natDegreeIdentity D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by
    show natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) = _
    rw [neg_div, neg_div]
  have hc: prodMemF D δ q (u ∘ σ) = natDegreeIdentity D δ q (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) := rfl
  have A1: natDegreeIdentity D δ q (-u 1 / u 2) (-u 3 / u 2) =
      natDegreeIdentity D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-1 / (u 2 / u 3)) := by
    congr 1 <;> field_simp
  have A2: natDegreeIdentity D δ q (-u 2 / u 1) (-u 3 / u 1) =
      natDegreeIdentity D δ q (-(u 2 / u 3) / (u 1 / u 3)) (-1 / (u 1 / u 3)) := by
    congr 1 <;> field_simp
  rw [hc, h0]
  rcases w233129 σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (1: Equiv.Perm (Fin 4)) 1 = 1 from rfl, show (1: Equiv.Perm (Fin 4)) 2 = 2 from rfl,
      show (1: Equiv.Perm (Fin 4)) 3 = 3 from rfl, ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 1 2: Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2: Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 1 2: Equiv.Perm (Fin 4)) 3 = 3 by decide, w674234 D δ q (-u 2 / u 3),
      ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 2 3: Equiv.Perm (Fin 4)) 1 = 1 by decide,
      show (swap 2 3: Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 2 3: Equiv.Perm (Fin 4)) 3 = 2 by decide, A1, ← neg_sub, Valuation.map_neg]
    exact hL285
  · rw [show (swap 1 3: Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 1 3: Equiv.Perm (Fin 4)) 2 = 2 by decide,
      show (swap 1 3: Equiv.Perm (Fin 4)) 3 = 1 by decide, w674234 D δ q (-u 3 / u 1),
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 1 2*swap 2 3: Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2*swap 2 3: Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 1 2*swap 2 3: Equiv.Perm (Fin 4)) 3 = 1 by decide,
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 2 3*swap 1 2: Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 2 3*swap 1 2: Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 2 3*swap 1 2: Equiv.Perm (Fin 4)) 3 = 2 by decide,
      w674234 D δ q (-u 3 / u 2), A1, ← neg_sub, Valuation.map_neg]
    exact hL285
theorem w044838: ∀ τ: Equiv.Perm (Fin 4), τ 0 = 0 → ∃ j: Fin 3,
    τ 1 = swap 1 j.succ 1 ∧ ((τ 2 = swap 1 j.succ 2 ∧ τ 3 = swap 1 j.succ 3) ∨
      (τ 2 = swap 1 j.succ 3 ∧ τ 3 = swap 1 j.succ 2)) := by
  decide
theorem w521198 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (i j: Fin 4): pp D w u i j = pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  rw [show u j / u i = 1 / (u i / u j) by rw [one_div_div],
    w876327 D _ (div_ne_zero (hu i) (hu j)), Odd.neg_pow (show Odd 7 from ⟨3, rfl⟩),
    mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]
theorem w551008 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (τ: Equiv.Perm (Fin 4)) (hτ: τ 0 = 0): ∃ j, pairedWronskianRatio D w (u ∘ τ) = pairedWronskianRatio D w (toFunInvFun j u) := by
  obtain ⟨j, h1, h23⟩ := w044838 τ hτ
  refine ⟨j, ?_⟩
  have h0: (swap 1 j.succ: Equiv.Perm (Fin 4)) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm
  show pairedWronskianRatio D w (u ∘ τ) = pairedWronskianRatio D w (u ∘ (swap 1 j.succ: Equiv.Perm (Fin 4)))
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  rw [w210832, w210832, w210832, w210832, hτ, h0, h1]
  rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, h3]
  · rw [h2, h3, w521198 D w u hu (swap 1 j.succ 3)]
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
theorem w127919 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (hz: ¬ NonnegativeMaxNonnegativeCondition D w u) (σ: Equiv.Perm (Fin 4)) (hσ: σ 0 = 0): ¬ CondSuccCondition D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, hi⟩ := w852126 D w (u ∘ σ) hN
  apply hz
  have hτ: (σ*swap 1 i.succ) 0 = 0 := by
    rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
  obtain ⟨j, hj⟩ := w551008 D w u hu _ hτ
  refine ⟨j, ?_⟩
  rw [← hj, ← w847387 D w u σ]
  exact hi
theorem w028305 {x y z v t M N: Γ} (hp: x*y*t^7 ≤ M*N^2) (hz: z ≤ N)
    (w573381: v ≤ N): t^7*(x*y*(z*v)) ≤ M*N^4 := by
  calc t^7*(x*y*(z*v)) = x*y*t^7*(z*v) := by ac_rfl
    _ ≤ M*N^2*(N*N) := mul_le_mul' hp (mul_le_mul' hz w573381)
    _ = M*N^4 := by rw [mul_assoc, ← sq, ← pow_add]
theorem w411073 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F)
    (hN: maxCoordinateValuation w u ≠ 0) :
    max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))) (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))))
      ^ 7*w (∏ i, u i) ≤ max (maxWronskianRatio D w u)
        (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))*maxCoordinateValuation w u^4 := by
  have hL10: 0 < maxCoordinateValuation w u := zero_lt_iff.2 hN
  generalize hM: max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) = M
  have hjk: matrixIdentityEqToP D w δ u ≤ M := by
    rw [← hM]
    refine le_trans ?_ (le_max_right _ _)
    simpa using Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  have hpp: ∀ i j, pp D w u i j ≤ M := fun i j => by
    rw [← hM]
    exact le_trans (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  have hP: w (∏ i, u i) = w (u 0)*w (u 1)*w (u 2)*w (u 3) := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul]
  have hL404: w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))^7*w (∏ i, u i) ≤ M*maxCoordinateValuation w u^4 := by
    unfold Arithmetic.LevelSeven.matrixIdentityEqToP at hjk
    rw [div_le_iff₀ (pow_pos hL10 4), map_mul, map_pow, mul_comm] at hjk
    exact hjk
  have hL391: w (subringIdentity D (u 1 / u 3))^7*w (∏ i, u i) ≤ M*maxCoordinateValuation w u^4 := by
    have h := hpp 1 3
    unfold Arithmetic.LevelSeven.pp at h
    rw [div_le_iff₀ (pow_pos hL10 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0)*w (u 1)*w (u 2)*w (u 3) =
      w (u 1)*w (u 3)*(w (u 0)*w (u 2)) by ac_rfl]
    exact w028305 h (w046069 w u 0) (w046069 w u 2)
  have hL375: w (subringIdentity D (u 2 / u 3))^7*w (∏ i, u i) ≤ M*maxCoordinateValuation w u^4 := by
    have h := hpp 2 3
    unfold Arithmetic.LevelSeven.pp at h
    rw [div_le_iff₀ (pow_pos hL10 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0)*w (u 1)*w (u 2)*w (u 3) =
      w (u 2)*w (u 3)*(w (u 0)*w (u 1)) by ac_rfl]
    exact w028305 h (w046069 w u 0) (w046069 w u 1)
  rcases max_choice (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
    (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact hL404
  · rcases max_choice (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact hL391
    · exact hL375
theorem w127842 {P N d T M t: Γ} (hN: N ≠ 0) (hd: d ≤ t*T^2)
    (hk: T^7*P ≤ M*N^4): (P^2*(d / N)^7 / N)^7 ≤ t^49*M^14 := by
  have hL10: 0 < N := zero_lt_iff.2 hN
  calc (P^2*(d / N)^7 / N)^7 ≤ (t^7*M^2)^7 := pow_le_pow_left' ?_ 7
    _ = t^49*M^14 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [div_le_iff₀ hL10, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hL10 7)]
  calc P^2*d^7 ≤ P^2*(t*T^2)^7 := mul_le_mul_right (pow_le_pow_left' hd 7) _
    _ = t^7*(T^7*P)^2 := by
      have e: (T^2)^7 = (T^7)^2 := by rw [← pow_mul, ← pow_mul]
      rw [mul_pow, e, mul_pow, mul_left_comm, mul_comm (P^2)]
    _ ≤ t^7*(M*N^4)^2 := mul_le_mul_right (pow_le_pow_left' hk 2) _
    _ = t^7*M^2*N*N^7 := by
      have e: (N^4)^2 = N*N^7 := by rw [← pow_mul, ← pow_succ']
      rw [mul_pow, e, ← mul_assoc, ← mul_assoc]
theorem w397919: w851393 → v652425 → Val fun D u w δ q => ¬ NonnegativeMaxNonnegativeCondition D w u → w (u 0) = maxCoordinateValuation w u →
    ∀ (σ: Equiv.Perm (Fin 4)) E E', σ 0 = 0 → GamEquivCondition D w δ q u E → GamEquivCondition D w δ q (u ∘ σ) E' →
      isUnitIffEval w u (E - E') ≤ w 2^49*max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hL32
  have hL81: E = prodMemF D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd (w852126 D w u hN) hz
    · exact h
    · exact absurd h0 (ne_of_lt hlt)
  have e0: (u ∘ σ) 0 = u 0 := by simp [hσ]
  have hL408: E' = prodMemF D δ q (u ∘ σ) / u 0 := by
    rcases hL32 with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd hN (w127919 D w u hu.ne hz σ hσ)
    · rw [h, e0]
    · rw [e0, w641135, h0] at hlt
      exact absurd hlt (lt_irrefl _)
  subst hL81 hL408
  rw [← sub_div]
  have hN: maxCoordinateValuation w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  have hd := w397479 D u hu w δ q h2 hap hfr hA.2.1 σ hσ
  have hk := w411073 D w δ u hN
  unfold Arithmetic.LevelSeven.isUnitIffEval
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, h0]
  exact w127842 hN hd hk
theorem w073625: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 0 → ∃ i: Fin 3,
    σ 1 = Equiv.swap (1: Fin 4) i.succ 1 ∧
    ((σ 2 = Equiv.swap (1: Fin 4) i.succ 2 ∧ σ 3 = Equiv.swap (1: Fin 4) i.succ 3) ∨
      (σ 2 = Equiv.swap (1: Fin 4) i.succ 3 ∧ σ 3 = Equiv.swap (1: Fin 4) i.succ 2)) := by
  decide
theorem w160720: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 0 → σ 2 ≠ 1 → σ 3 ≠ 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide
theorem w864735 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D g⁻¹ = - subringIdentity D g := by
  unfold Arithmetic.LevelSeven.subringIdentity
  by_cases hg: g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
theorem w858955 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) :
    Arithmetic.LevelSeven.pp D w u i j = Arithmetic.LevelSeven.pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  have h: u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [h, w864735, mul_comm (u j) (u i)]
  congr 1
  rw [show (-subringIdentity D (u i / u j))^7 = -(subringIdentity D (u i / u j)^7) by ring, mul_neg, Valuation.map_neg]
theorem w074135 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) =
      max (Arithmetic.LevelSeven.pp D w u (σ 0) (σ 1)) (Arithmetic.LevelSeven.pp D w u (σ 2) (σ 3)) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  rw [w210832, w210832]
theorem w365213 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hz: ¬ NonnegativeMaxNonnegativeCondition D w u)
    (σ: Equiv.Perm (Fin 4)) (hσ: σ 0 = 0): ¬ CondSuccCondition D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, h1, h23⟩ := w073625 σ hσ
  apply hz
  refine ⟨i, ?_⟩
  have hl := hN.1
  rw [w847387, w074135] at hl
  have e: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) = Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) := by
    unfold toFunInvFun
    rw [w074135, w074135]
    have s0: Equiv.swap (1: Fin 4) i.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm
    rw [s0, hσ, h1]
    rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
    · rw [h2, h3, w858955 D w u (Equiv.swap (1: Fin 4) i.succ 3)]
  rw [e, w074135]
  exact hl
theorem w883741 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (u: Fin 4 → F)
    (hz: ¬ NonnegativeMaxNonnegativeCondition D w u) (h0: w (u 0) < maxCoordinateValuation w u) (σ: Equiv.Perm (Fin 4)) (hσ: σ 0 = 0)
    (E: F) (hE: GamEquivCondition D w δ q (u ∘ σ) E) :
    w (u (σ 2)) = maxCoordinateValuation w u ∧ w (u (σ 3)) = maxCoordinateValuation w u ∧
      E = (u ∘ σ) 0*prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2^2 +
        subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)*gam D (u ∘ σ) / (u ∘ σ) 2 := by
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h2, h3, rfl⟩⟩
  · exact absurd hN (w365213 D w u hz σ hσ)
  · rw [w641135] at h
    simp only [Function.comp_apply, hσ] at h
    exact absurd h (ne_of_lt h0)
  · rw [w641135] at h2 h3
    exact ⟨h2, h3, rfl⟩
theorem w439417 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (u: Fin 4 → F)
    (hz: ¬ NonnegativeMaxNonnegativeCondition D w u) (h0: w (u 0) < maxCoordinateValuation w u) (E: F) (hE: GamEquivCondition D w δ q u E) :
    w (u 2) = maxCoordinateValuation w u ∧ w (u 3) = maxCoordinateValuation w u ∧
      E = u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2 :=
  w883741 D w δ q u hz h0 1 rfl E hE
theorem w060555
    (ha: w851393 → v652425 → Val fun D u w δ q => ¬ NonnegativeMaxNonnegativeCondition D w u → w (u 0) < maxCoordinateValuation w u →
      w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u →
      isUnitIffEval w u ((u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2) -
        ((u ∘ Equiv.swap 2 3) 0*prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
          (u ∘ Equiv.swap 2 3) 2^2+subringIdentity D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
            gam D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
        w 2^49*max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14)
    (hb: w851393 → v652425 → Val fun D u w δ q => ¬ NonnegativeMaxNonnegativeCondition D w u → w (u 0) < maxCoordinateValuation w u →
      w (u 1) = maxCoordinateValuation w u → w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u →
      ∀ σ: Equiv.Perm (Fin 4), σ 0 = 0 →
      isUnitIffEval w u ((u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2) -
        ((u ∘ σ) 0*prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2^2 +
          subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)*gam D (u ∘ σ) / (u ∘ σ) 2)) ≤
        w 2^49*max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14) :
    w851393 → v652425 → Val fun D u w δ q => ¬ NonnegativeMaxNonnegativeCondition D w u → w (u 0) < maxCoordinateValuation w u →
    ∀ (σ: Equiv.Perm (Fin 4)) E E', σ 0 = 0 → GamEquivCondition D w δ q u E → GamEquivCondition D w δ q (u ∘ σ) E' →
      isUnitIffEval w u (E - E') ≤ w 2^49 *
        max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))^14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hL32
  obtain ⟨h2u, w619063, rfl⟩ := w439417 D w δ q u hz h0 E hE
  obtain ⟨h2s, h3s, rfl⟩ := w883741 D w δ q u hz h0 σ hσ E' hL32
  by_cases h1: w (u 1) = maxCoordinateValuation w u
  · exact hb hA hS K F D u hu w δ q h2 hap hfr hz h0 h1 h2u w619063 σ hσ
  · have w570428: σ 2 ≠ 1 := fun e => h1 (by rw [← e]; exact h2s)
    have hL7: σ 3 ≠ 1 := fun e => h1 (by rw [← e]; exact h3s)
    rcases w160720 σ hσ w570428 hL7 with rfl | rfl
    · have e1: (u ∘ ⇑(1: Equiv.Perm (Fin 4))) = u := rfl
      rw [e1, sub_self, integralIdentityEq]
      exact zero_le
    · exact ha hA hS K F D u hu w δ q h2 hap hfr hz h0 h2u w619063
def w430484 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (v: Fin 4 → F): F :=
  v 0*prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2^2+subringIdentity D (v 1 / v 3)*gam D v / v 2
def w562578 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F): Γ :=
  max (Finset.univ.sup fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
    (max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (jjImpl D δ (u 0 / u 3) (u 2 / u 3))) (w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)))))
namespace w673205
theorem w327001 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (E c k: F) (hc: c ≠ 0) (hk: k ≠ 0)
    (h2: (2: F) ≠ 0) (hE: w E ≤ w 2*w c): w (E*D k / (c*k*2)) ≤ w (subringIdentity D k) := by
  have heq: E*D k / (c*k*2)*(c*2) = E*subringIdentity D k := by
    unfold subringIdentity; field_simp
  have hw := congrArg w heq
  simp only [map_mul] at hw
  have hpos: (0: Γ) < w c*w 2 :=
    zero_lt_iff.2 (mul_ne_zero ((Valuation.ne_zero_iff w).2 hc) ((Valuation.ne_zero_iff w).2 h2))
  refine (mul_le_mul_iff_left₀ hpos).1 ?_
  rw [hw]
  calc w E*w (subringIdentity D k) ≤ w 2*w c*w (subringIdentity D k) := mul_le_mul_left hE _
    _ = w (subringIdentity D k)*(w c*w 2) := by rw [mul_comm (w 2) (w c)]; exact mul_comm _ _
theorem w402501 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g g' k: F) (hg: g ≠ 0)
    (hg' : g' ≠ 0) (hk: k ≠ 0) :
    w (jjImpl D δ (g*g') k - jjImpl D δ g k - jjImpl D δ g' k) ≤ w (subringIdentity D k) ∧
      w (jjImpl D δ (-1) k) ≤ w (subringIdentity D k) ∧ w (jjImpl D δ 1 k) ≤ w (subringIdentity D k) ∧
      jjImpl D δ g k = -jjImpl D δ k g := by
  by_cases h2: (2: F) = 0
  · have hz: ∀ a b, jjImpl D δ a b = 0 := fun a b => by simp [jjImpl, h2]
    simp [hz]
  have hp: w ((2: ℕ): F) = w 2 := by norm_num
  have h0: δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, sub_self, zero_sub, Valuation.map_neg, map_zero, max_self,
      mul_zero, le_zero_iff, Valuation.zero_iff] at h
    exact h
  have h1: w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, hp] at h
    exact h
  have hm1: w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    simp only [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, hp] at h
    have he: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [he]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h) h1
  have hD1: D (-1) = 0 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he: jjImpl D δ (g*g') k - jjImpl D δ g k - jjImpl D δ g' k =
        (δ (g*g') - g*δ g' - g' * δ g)*D k / (g*g' * k*2) := by
      unfold jjImpl symbol
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [he]
    refine w327001 D w _ _ k (mul_ne_zero hg hg') hk h2 ?_
    have h := hap.mul g g'
    rw [hp] at h
    rw [map_mul]
    exact h
  · have he: jjImpl D δ (-1) k = δ (-1)*D k / (-1*k*2) := by
      unfold jjImpl symbol
      rw [hD1, mul_zero, sub_zero]
      field_simp
    rw [he]
    refine w327001 D w _ _ k (by norm_num) hk h2 ?_
    simpa using hm1
  · have he: jjImpl D δ 1 k = δ 1*D k / (1*k*2) := by
      unfold jjImpl symbol
      rw [Derivation.map_one_eq_zero]
      ring
    rw [he]
    refine w327001 D w _ _ k one_ne_zero hk h2 ?_
    simpa using h1
  · unfold jjImpl symbol
    ring
theorem w703393 {a b B: Γ} (ha: a ≤ B) (hb: b ≤ B): a*b ≤ B^2 := by
  rw [sq]; exact mul_le_mul' ha hb
theorem w319695 {a B: Γ} (ha: a ≤ B): a^2 ≤ B^2 := by
  rw [sq]; exact w703393 ha ha
theorem w622612 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hfr: BoundMaxOfFnData w δ q) (x k: F)
    (B: Γ) (hx: x ≠ 0) (hk: k ≠ 0) (hj: w (jjImpl D δ x k) ≤ B) (hL14: w (subringIdentity D x) ≤ B)
    (hL19: w (subringIdentity D k) ≤ B): w (natDegreeIdentity D δ q x k) ≤ B^2 := by
  have hq: ∀ y: F, y ≠ 0 → w (q y / y^2) ≤ 1 := by
    intro y hy
    calc w (q y / y^2) = w (q y)*(w y^2)⁻¹ := by rw [map_div₀, map_pow, div_eq_mul_inv]
      _ ≤ w y^2*(w y^2)⁻¹ := mul_le_mul_left (hfr.bound y) _
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hy))
  unfold Arithmetic.LevelSeven.natDegreeIdentity
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact w319695 hj
  · rw [map_mul, map_pow, ← one_mul (B^2)]
    exact mul_le_mul' (hq x hx) (w319695 hL19)
  · rw [map_mul, map_pow, ← one_mul (B^2)]
    exact mul_le_mul' (hq k hk) (w319695 hL14)
  · rw [map_mul]; exact w703393 hL14 hL19
theorem w557005: v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ (g k: F) (B: Γ), g ≠ 0 →
    k ≠ 0 → w (subringIdentity D g) ≤ B → w (subringIdentity D k) ≤ B → w (jjImpl D δ g k) ≤ B → w (jjImpl D δ g⁻¹ k) ≤ B →
    w (jjImpl D δ 1 k) ≤ B → w (jjImpl D δ (-1) k) ≤ B →
    natDegreeIdentity D δ q g k = natDegreeIdentity D δ q k g ∧ w (natDegreeIdentity D δ q g k) ≤ B^2 ∧
      w (natDegreeIdentity D δ q g⁻¹ k - natDegreeIdentity D δ q g k) ≤ w 2*B^2 ∧
      w (natDegreeIdentity D δ q (-g) k - natDegreeIdentity D δ q g k - subringIdentity D k^2) ≤ w 2*B^2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr g k B hg hk hL11 hL19 w940972 w929165 hj1 w755714
  have hL145 := hL K F D u hu w δ q h2 hap hfr
  have hom1: subringIdentity D (1: F) = 0 := by simp [Arithmetic.LevelSeven.subringIdentity]
  have hL387: subringIdentity D (-1: F) = 0 := by simp [Arithmetic.LevelSeven.subringIdentity]
  have hL287: w (subringIdentity D g⁻¹) ≤ B := by rw [w864735, Valuation.map_neg]; exact hL11
  have hL226: w (0: F) ≤ B := by rw [map_zero]; exact zero_le
  have hL30: ∀ x, w (jjImpl D δ x k) ≤ B → w (subringIdentity D x) ≤ B → size D w δ x k ≤ B := by
    intro x h1 w860464
    unfold Arithmetic.LevelSeven.size
    exact max_le h1 (max_le w860464 hL19)
  have hmax: ∀ a b: Γ, a ≤ B → b ≤ B → w 2*max a b^2 ≤ w 2*B^2 := fun a b ha hb =>
    mul_le_mul_right (w319695 (max_le ha hb)) _
  have hfg := w622612 D w δ q hfr g k B hg hk w940972 hL11 hL19
  refine ⟨?_, hfg, ?_, ?_⟩
  · unfold Arithmetic.LevelSeven.natDegreeIdentity Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
    ring
  · have e1 := (hL145 g k g⁻¹ hg hk (inv_ne_zero hg)).1
    rw [mul_inv_cancel₀ hg] at e1
    have e2 := (hL145 1 k 1 one_ne_zero hk one_ne_zero).1
    rw [mul_one] at e2
    have hs1: size D w δ 1 k ≤ B := hL30 1 hj1 (by rw [hom1]; exact hL226)
    have hf1: w (natDegreeIdentity D δ q 1 k) ≤ w 2*B^2 := by
      have he: natDegreeIdentity D δ q 1 k - natDegreeIdentity D δ q 1 k - natDegreeIdentity D δ q 1 k = -natDegreeIdentity D δ q 1 k := by ring
      rw [he, Valuation.map_neg] at e2
      exact e2.trans (hmax _ _ hs1 hs1)
    have hL407 := e1.trans (hmax _ _ (hL30 g w940972 hL11) (hL30 g⁻¹ w929165 hL287))
    have hf2: w (2*natDegreeIdentity D δ q g k) ≤ w 2*B^2 := by
      rw [map_mul]; exact mul_le_mul_right hfg _
    have he: natDegreeIdentity D δ q g⁻¹ k - natDegreeIdentity D δ q g k = natDegreeIdentity D δ q 1 k - 2*natDegreeIdentity D δ q g k -
        (natDegreeIdentity D δ q 1 k - natDegreeIdentity D δ q g k - natDegreeIdentity D δ q g⁻¹ k) := by ring
    rw [he]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w hf1 hf2) hL407
  · have hm1: (-1: F) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have w694113 := (hL145 (-1) k g hm1 hk hg).1
    rw [neg_one_mul] at w694113
    have hL17 := (hL145 (-1) k g hm1 hk hg).2.1
    have he: natDegreeIdentity D δ q (-g) k - natDegreeIdentity D δ q g k - subringIdentity D k^2 =
        (natDegreeIdentity D δ q (-g) k - natDegreeIdentity D δ q (-1) k - natDegreeIdentity D δ q g k) +
          (natDegreeIdentity D δ q (-1) k - subringIdentity D k^2) := by ring
    rw [he]
    refine Valuation.map_add_le w
      (w694113.trans (hmax _ _ (hL30 (-1) w755714 (by rw [hL387]; exact hL226)) (hL30 g w940972 hL11))) ?_
    exact hL17.trans (mul_le_mul_right (w319695 hL19) _)
theorem w058183 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g*h) = subringIdentity D g+subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w095651 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F) (hg: g ≠ 0): subringIdentity D g⁻¹ = -subringIdentity D g := by
  have h := w058183 D g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h
  have h1: subringIdentity D (1: F) = 0 := by simp [subringIdentity]
  rw [h1] at h
  linear_combination -h
theorem w418843 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w582195 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  rw [div_eq_mul_inv, w058183 D g h⁻¹ hg (inv_ne_zero hh),
    w095651 D h hh]
  ring
theorem w409199 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (B: Γ) (s: Set Fˣ)
    (hs: ∀ a ∈ s, w (subringIdentity D (a: F)) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (subringIdentity D (a: F)) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · simp [subringIdentity]
    · exact hs x hx
  | one => simp [subringIdentity]
  | mul x y _ _ ihx ihy =>
    rw [Units.val_mul, w058183 D _ _ x.ne_zero y.ne_zero]
    exact Valuation.map_add_le w ihx ihy
  | inv x _ ih =>
    rw [Units.val_inv_eq_inv_val, w095651 D _ x.ne_zero, Valuation.map_neg]
    exact ih
theorem w165826 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (B: Γ) (k: F)
    (hk: k ≠ 0) (hL118: w (subringIdentity D k) ≤ B) (s: Set Fˣ) (hs: ∀ a ∈ s, w (jjImpl D δ (a: F) k) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (jjImpl D δ (a: F) k) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · have h := (w402501 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.1
      simpa using h.trans hL118
    · exact hs x hx
  | one =>
    have h := (w402501 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    simpa using h.trans hL118
  | mul x y _ _ ihx ihy =>
    have h := (w402501 D w δ hap _ _ k x.ne_zero y.ne_zero hk).1
    have e: jjImpl D δ ((x: F)*y) k =
        (jjImpl D δ ((x: F)*y) k - jjImpl D δ x k - jjImpl D δ y k)+jjImpl D δ x k+jjImpl D δ y k := by ring
    rw [Units.val_mul, e]
    exact Valuation.map_add_le w (Valuation.map_add_le w (h.trans hL118) ihx) ihy
  | inv x _ ih =>
    have hx: (x: F) ≠ 0 := x.ne_zero
    have h := (w402501 D w δ hap _ _ k hx (inv_ne_zero hx) hk).1
    have h1 := (w402501 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    have e: jjImpl D δ (x: F)⁻¹ k =
        jjImpl D δ 1 k - (jjImpl D δ ((x: F)*(x: F)⁻¹) k - jjImpl D δ x k - jjImpl D δ (x: F)⁻¹ k) -
          jjImpl D δ x k := by
      rw [mul_inv_cancel₀ hx]
      ring
    rw [Units.val_inv_eq_inv_val, e]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (h1.trans hL118) (h.trans hL118)) ih
end w673205
end w902381
end Arithmetic.LevelSeven
end
end
end
