import Conjectures.Goldbach.AlreadFourTerm.Geometry.RegularDifferentials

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
namespace w665436
theorem w055436 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (w: Valuation F Γ) (δ q: F → F) (hL: Loc)
    (hu: SubMatrixRelEqCases D u) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hO: ArithmeticLevelSevenCondition w u) :
    w114185 D w δ u ≤ max (maxWronskianRatio D w u) (w (jjImpl D δ (-u 1 / u 3) (-u 2 / u 3))^7) := by
  have hL6: (2: F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero: (2: K) ≠ 0)
    rwa [map_ofNat] at h
  obtain ⟨⟨-, -, hL142, -⟩, -⟩ := hL
  have hL0: ∀ i, u i ≠ 0 := hu.ne
  have hL5: ∀ i, w (u i) = maxCoordinateValuation w u := by
    intro i
    have hle: w (u i) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    by_contra hne'
    have hlt: w (u i) < w (u j) := lt_of_lt_of_eq (lt_of_le_of_ne hle hne') hj
    have h := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hlt] at h
    exact (lt_irrefl _) (lt_of_lt_of_eq h hj)
  have hL2: maxCoordinateValuation w u ≠ 0 := by
    rw [← hL5 0]
    exact (Valuation.ne_zero_iff w).mpr (hL0 0)
  have hnA: ∀ v: Fin 4 → F, (∀ i, w (v i) = maxCoordinateValuation w u) → maxCoordinateValuation w v = maxCoordinateValuation w u := by
    intro v w573381
    refine le_antisymm (Finset.sup_le fun i _ => (w573381 i).le) ?_
    rw [← w573381 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  have hjk: ∀ v: Fin 4 → F, (∀ i, w (v i) = maxCoordinateValuation w u) →
      matrixIdentityEqToP D w δ v = w (jjImpl D δ (v 1 / v 3) (v 2 / v 3))^7 := by
    intro v w573381
    unfold matrixIdentityEqToP
    rw [hnA v w573381, map_mul, map_pow, map_prod]
    simp only [w573381, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hL2)
  obtain ⟨E, w730890⟩ : ∃ E, E = Finset.univ.sup fun c: Fin 4 × Fin 4 =>
      w (subringIdentity D (u c.1 / u c.2)) := ⟨_, rfl⟩
  have hE: ∀ i j, w (subringIdentity D (u i / u j)) ≤ E := fun i j => by
    rw [w730890]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
      (Finset.mem_univ (i, j))
  have hL280: E^7 ≤ maxWronskianRatio D w u := by
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
    have hc' : E = w (subringIdentity D (u c.1 / u c.2)) := w730890.trans hc
    have hp: pp D w u c.1 c.2 = w (subringIdentity D (u c.1 / u c.2))^7 := by
      unfold pp
      rw [map_mul, map_mul, map_pow, hL5, hL5, ← sq]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hL2)
    rw [hc', ← hp]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  obtain ⟨M, w357003⟩ : ∃ M, M = max E (w (jjImpl D δ (-u 1 / u 3) (-u 2 / u 3))) := ⟨_, rfl⟩
  have hom: ∀ i j, w (subringIdentity D (u i / u j)) ≤ M := fun i j => by
    rw [w357003]
    exact le_max_of_le_left (hE i j)
  have h3: u 3 ≠ 0 := hL0 3
  have hq: ∀ i j, u i / u j ≠ 0 := fun i j => div_ne_zero (hL0 i) (hL0 j)
  have s0: w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ≤ M := by
    have hL1: w (jjImpl D δ (-(u 1 / u 3)) (-(u 2 / u 3))) ≤ M := by
      rw [w357003, ← neg_div, ← neg_div]
      exact le_max_right _ _
    have hA1 := w943737 D w δ hA hL6 (hq 1 3) (neg_ne_zero.mpr (hq 2 3))
    rw [w459566, Valuation.map_sub_swap] at hA1
    have hB := w645546 w (hA1.trans (hom 2 3)) hL1
    have hA2 := w244528 D w δ hA hL6 (hq 1 3) (hq 2 3)
    rw [Valuation.map_sub_swap] at hA2
    exact w645546 w (hA2.trans (hom 1 3)) hB
  have hL46 := (hL142 K F D u hu w δ q h2 hA hF (hL5 3)).1
  have s1: w (jjImpl D δ (u 0 / u 3) (u 2 / u 3)) ≤ M :=
    w822951 w ((hL5 0).trans (hL5 3).symm) ((hL5 1).trans (hL5 3).symm) h3 hL46
      s0 (hom 2 3)
  have hL159: ∀ i, w ((u ∘ Equiv.swap 1 2) i) = maxCoordinateValuation w u := fun i => hL5 _
  have hL113 := (hL142 K F D (u ∘ Equiv.swap 1 2) (w697723 hu _) w δ q h2 hA hF
    (by rw [hnA _ hL159]; exact hL159 3)).1
  have e0: Equiv.swap (1: Fin 4) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have e1: Equiv.swap (1: Fin 4) 2 1 = 2 := Equiv.swap_apply_left _ _
  have e2: Equiv.swap (1: Fin 4) 2 2 = 1 := Equiv.swap_apply_right _ _
  have w694113: Equiv.swap (1: Fin 4) 2 3 = 3 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp only [Function.comp_apply, e0, e1, e2, w694113] at hL113
  have s2: w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ M := by
    have hX: w (jjImpl D δ (u 2 / u 3) (u 1 / u 3)) ≤ M := by
      rw [w940886, Valuation.map_neg]
      exact s0
    have h' := w822951 w ((hL5 0).trans (hL5 3).symm) ((hL5 2).trans (hL5 3).symm)
      h3 hL113 hX (hom 1 3)
    rw [w940886, Valuation.map_neg]
    exact h'
  have hba: (u 1 / u 3) / (u 0 / u 3) = u 1 / u 0 := by field_simp
  have hca: (u 2 / u 3) / (u 0 / u 3) = u 2 / u 0 := by field_simp
  have hL296: w (jjImpl D δ (u 1 / u 0) (u 2 / u 0)) ≤ M := by
    have t1 := w393892 D w δ hA hL6 (hq 1 3) (hq 0 3)
      (div_ne_zero (hq 2 3) (hq 0 3))
    rw [hba, hca] at t1
    have t2 := w544386 D w δ hA hL6 (hq 1 3) (hq 2 3) (hq 0 3)
    rw [hca] at t2
    have w823203 := w544386 D w δ hA hL6 (hq 0 3) (hq 2 3) (hq 0 3)
    rw [hca] at w823203
    have hL273: jjImpl D δ (u 0 / u 3) (u 0 / u 3) = 0 := by simp [jjImpl, symbol]
    rw [hL273, sub_zero] at w823203
    have w747348: w (jjImpl D δ (u 1 / u 3) (u 2 / u 0)) ≤ M :=
      w645546 w (t2.trans (hom 1 3)) (Valuation.map_sub_le w s0 s2)
    have hL101: w (jjImpl D δ (u 0 / u 3) (u 2 / u 0)) ≤ M := w645546 w (w823203.trans (hom 0 3)) s1
    exact w645546 w (t1.trans (hom 2 0)) (Valuation.map_sub_le w w747348 hL101)
  unfold w114185
  refine Finset.sup_le fun k _ => ?_
  rw [hjk (u ∘ Equiv.swap 0 k) fun i => hL5 _]
  have hb: w (jjImpl D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ M := by
    fin_cases k <;> simp [Equiv.swap_apply_def] <;> assumption
  rw [w357003] at hb
  rcases le_max_iff.mp hb with h | h
  · exact le_max_of_le_left ((pow_le_pow_left' h 7).trans hL280)
  · exact le_max_of_le_right (pow_le_pow_left' h 7)
theorem w497507 {F: Type} [Field F] (w: Valuation F Γ) (H X P: F) (e J n: Γ)
    (hP: w P^7 ≤ e^2) (hX: w (H - X^2 - P)^7 < max e (w X^7)^2)
    (hn: n ≤ max e (w X^7)) (hL1: J ≤ max e n) (hH: w H^7 < max e J^2) :
    J ≤ e ∧ w H^7 < e^2 := by
  have hL172: J ≤ e := by
    by_contra hc
    push Not at hc
    have hL174: e < n := by
      rcases lt_max_iff.1 (lt_of_lt_of_le hc hL1) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    have hL206: J ≤ n := by rwa [max_eq_right hL174.le] at hL1
    have hL166: e < w X^7 := by
      rcases lt_max_iff.1 (lt_of_lt_of_le hL174 hn) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    rw [max_eq_right hL166.le] at hX hn
    have hsq: (w X^7)^2 = w (X^2)^7 := by
      simp only [w.map_pow, ← pow_mul]
    have hP2: w P < w (X^2) := by
      apply lt_of_pow_lt_pow_left' 7
      rw [← hsq]
      exact lt_of_le_of_lt hP (pow_lt_pow_left₀ hL166 zero_le two_ne_zero)
    have hR: w (H - X^2 - P) < w (X^2) := by
      apply lt_of_pow_lt_pow_left' 7
      rwa [← hsq]
    have hL28: w (P+(H - X^2 - P)) < w (X^2) := w.map_add_lt hP2 hR
    have hL258: w H = w (X^2) := by
      have hsplit: H = X^2+(P+(H - X^2 - P)) := by ring
      rw [hsplit, w.map_add_eq_of_lt_left hL28]
    have hL251: max e J^2 ≤ w H^7 := by
      rw [max_eq_right hc.le, hL258, ← hsq]
      exact pow_le_pow_left' (hL206.trans hn) 2
    exact absurd hH (not_lt.2 hL251)
  refine ⟨hL172, ?_⟩
  rwa [max_eq_left hL172] at hH
theorem w763033 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) (c: Γ)
    (w573381: ∀ k, w (v k) = c): maxCoordinateValuation w v = c := by
  apply le_antisymm
  · exact Finset.sup_le fun k _ => (w573381 k).le
  · rw [← w573381 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
theorem w972603 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (c: Γ) (w573381: ∀ k, w (v k) = c) (hc: c ≠ 0)
    (i j: Fin 4): pp D w v i j = w (subringIdentity D (v i / v j))^7 := by
  unfold pp
  rw [w763033 w v c w573381, map_mul, map_mul, map_pow, w573381, w573381,
    show c*c*w (subringIdentity D (v i / v j))^7 = w (subringIdentity D (v i / v j))^7*c^2 by
      rw [sq, mul_comm]]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hc)
theorem w192248 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold subringIdentity
  rw [h]
  field_simp
  ring
theorem w177109 {F: Type} [Field F] {w: Valuation F Γ} {u: Fin 4 → F}
    (hO: ArithmeticLevelSevenCondition w u) (k: Fin 4): w (u k) = maxCoordinateValuation w u := by
  obtain ⟨hL151, -, hL46⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hle: w (u k) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h1: w (u hL151) = maxCoordinateValuation w u := hL46.symm
  have h2 := hO hL151 k
  rw [Valuation.map_add_eq_of_lt_left w (h1 ▸ hlt), h1] at h2
  exact lt_irrefl _ h2
theorem w589574 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) (X: F)
    (hX: S.finsuppStrictBound (prodMemF D S.δ0 q0 u - X^2 - subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3))^7 <
      max (maxWronskianRatio D S.finsuppStrictBound u) (S.finsuppStrictBound X^7)^2)
    (hH: S.finsuppStrictBound (prodMemF D S.δ0 q0 u)^7 < maxWronskianRatio D S.finsuppStrictBound u^2) :
    w224903 u S (X / subringIdentity D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, hL15, hO⟩ := hS
  have hN: ∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := w177109 hO
  have hL2: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero S.finsuppStrictBound).2 (hu.ne 0)
  have hpp: ∀ i j, pp D S.finsuppStrictBound u i j = S.finsuppStrictBound (subringIdentity D (u i / u j))^7 :=
    w972603 D S.finsuppStrictBound u _ hN hL2
  have hL37: ∀ (t: Fin 3) i j,
      pp D S.finsuppStrictBound (toFunInvFun t u) i j = S.finsuppStrictBound (subringIdentity D (toFunInvFun t u i / toFunInvFun t u j))^7 :=
    fun t => w972603 D S.finsuppStrictBound (toFunInvFun t u) _ (fun k => hN _) hL2
  have hx: ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hu.ne k) (hu.ne 3)
  have hdiff: ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i / u 3) - subringIdentity D (u j / u 3) := by
    intro i j
    rw [← w192248 D (hx i) (hx j)]
    congr 1
    field_simp [hu.ne i, hu.ne j, hu.ne 3]
  have hL100: subringIdentity D (u 3 / u 3) = 0 := by
    rw [div_self (hu.ne 3)]
    simp [subringIdentity]
  obtain ⟨M, hM⟩ : ∃ M, M = max (max (S.finsuppStrictBound (subringIdentity D (u 0 / u 3))) (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))))
      (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) := ⟨_, rfl⟩
  have haM: ∀ k, S.finsuppStrictBound (subringIdentity D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k <;> simp [hM, hL100]
  have hom: ∀ i j, S.finsuppStrictBound (subringIdentity D (u i / u j)) ≤ M := fun i j => by
    rw [hdiff]
    exact (S.finsuppStrictBound.map_sub _ _).trans (max_le (haM i) (haM j))
  have hL91: maxWronskianRatio D S.finsuppStrictBound u ≤ M^7 := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.sup_le fun c _ => by
      rw [hpp]
      exact pow_le_pow_left₀ zero_le (hom _ _) 7
  have hL282: ∀ k, S.finsuppStrictBound (subringIdentity D (u k / u 3))^7 ≤ maxWronskianRatio D S.finsuppStrictBound u := fun k => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
      (Finset.mem_univ (k, 3))
  have hMk: ∃ k, S.finsuppStrictBound (subringIdentity D (u k / u 3)) = M := by
    rcases le_total (max (S.finsuppStrictBound (subringIdentity D (u 0 / u 3))) (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))))
      (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) with h | h
    · exact ⟨2, by rw [hM, max_eq_right h]⟩
    · rcases le_total (S.finsuppStrictBound (subringIdentity D (u 0 / u 3))) (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) with h' | h'
      · exact ⟨1, by rw [hM, max_eq_left h, max_eq_right h']⟩
      · exact ⟨0, by rw [hM, max_eq_left h, max_eq_left h']⟩
  have hL143: M^7 ≤ maxWronskianRatio D S.finsuppStrictBound u := by
    obtain ⟨k, hk⟩ := hMk
    rw [← hk]
    exact hL282 k
  have hL12: M ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
    intro h0
    have h1 := hom i j
    rw [h0] at h1
    have h2 := (map_eq_zero S.finsuppStrictBound).1 (le_antisymm h1 zero_le)
    exact div_ne_zero hij (div_ne_zero (hu.ne i) (hu.ne j)) h2
  have hL50: 0 < M := zero_lt_iff.2 hL12
  have hsum: u 0 / u 3+u 1 / u 3+u 2 / u 3 = -1 := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    field_simp [hu.ne 3]
    linear_combination h
  have hDs: D (u 0 / u 3)+D (u 1 / u 3)+D (u 2 / u 3) = 0 := by
    rw [← map_add, ← map_add, hsum]
    simp
  have hR: subringIdentity D (u 0 / u 3)+subringIdentity D (u 1 / u 3)+subringIdentity D (u 2 / u 3) =
      subringIdentity D (u 0 / u 3)*(u 0 / u 3+1)+subringIdentity D (u 1 / u 3)*(u 1 / u 3+1) +
        subringIdentity D (u 2 / u 3)*(u 2 / u 3+1) := by
    have e: ∀ k, subringIdentity D (u k / u 3)*(u k / u 3) = D (u k / u 3) :=
      fun k => div_mul_cancel₀ _ (hx k)
    linear_combination -(e 0) - e 1 - e 2 - hDs
  have hη: ∀ k, S.finsuppStrictBound (u k / u 3+1) < 1 := fun k => by
    rw [show u k / u 3+1 = (u k+u 3) / u 3 by field_simp [hu.ne 3], map_div₀, hN 3]
    exact (div_lt_one₀ (zero_lt_iff.2 hL2)).2 (hO k 3)
  have hL84: ∀ k, S.finsuppStrictBound (subringIdentity D (u k / u 3)*(u k / u 3+1)) < M := fun k => by
    rw [map_mul]
    calc _ ≤ M*S.finsuppStrictBound (u k / u 3+1) := by gcongr; exact haM k
      _ < M*1 := mul_lt_mul_of_pos_left (hη     k) hL50
      _ = M := mul_one M
  have hL60: S.finsuppStrictBound (subringIdentity D (u 0 / u 3)+subringIdentity D (u 1 / u 3)+subringIdentity D (u 2 / u 3)) < M := by
    rw [hR]
    exact S.finsuppStrictBound.map_add_lt (S.finsuppStrictBound.map_add_lt (hL84 0) (hL84 1)) (hL84 2)
  have h2: S.finsuppStrictBound 2 < 1 := by
    have h := S.small
    simpa using h
  have hL108: ∀ y, S.finsuppStrictBound y ≤ M → S.finsuppStrictBound (2*y) < M := fun y hy => by
    rw [map_mul]
    calc S.finsuppStrictBound 2*S.finsuppStrictBound y ≤ S.finsuppStrictBound 2*M := by gcongr
      _ < 1*M := mul_lt_mul_of_pos_right h2               hL50
      _ = M := one_mul M
  have hz: ∀ t, maxWronskianRatio D S.finsuppStrictBound u ≤ pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun t u) := fun t => not_lt.1 fun h => hL15 ⟨t, h⟩
  have key: ∀ y z: F, S.finsuppStrictBound y < M → S.finsuppStrictBound z < M →
      ¬ maxWronskianRatio D S.finsuppStrictBound u ≤ max (S.finsuppStrictBound y^7) (S.finsuppStrictBound z^7) := by
    intro y z hy hz' h
    have h7 := h.trans_lt (max_lt (pow_lt_pow_left₀ hy zero_le (by norm_num))
      (pow_lt_pow_left₀ hz' zero_le (by norm_num)))
    exact lt_irrefl _ (hL143.trans_lt h7)
  have n0: pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun 0 u) =
      max (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))^7) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))^7) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [hL37, hL37]
    rfl
  have n1: pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun 1 u) =
      max (S.finsuppStrictBound (subringIdentity D (u 0 / u 2))^7) (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^7) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [hL37, hL37]
    rfl
  have w570428: pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun 2 u) =
      max (S.finsuppStrictBound (subringIdentity D (u 0 / u 3))^7) (S.finsuppStrictBound (subringIdentity D (u 2 / u 1))^7) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [hL37, hL37]
    rfl
  have hc' : S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) = M := by
    by_contra hL0
    have hlt := lt_of_le_of_ne (haM 2) hL0
    refine key (subringIdentity D (u 0 / u 1)) (subringIdentity D (u 2 / u 3)) ?_ hlt (n0 ▸ hz 0)
    rw [show subringIdentity D (u 0 / u 1) = (subringIdentity D (u 0 / u 3)+subringIdentity D (u 1 / u 3)+subringIdentity D (u 2 / u 3)) -
      2*subringIdentity D (u 1 / u 3) - subringIdentity D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt hL60 (hL108 _ (haM 1))) hlt
  have ha' : S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) = M := by
    by_contra hL0
    have hlt := lt_of_le_of_ne (haM 1) hL0
    refine key (subringIdentity D (u 0 / u 2)) (subringIdentity D (u 1 / u 3)) ?_ hlt (n1 ▸ hz 1)
    rw [show subringIdentity D (u 0 / u 2) = (subringIdentity D (u 0 / u 3)+subringIdentity D (u 1 / u 3)+subringIdentity D (u 2 / u 3)) -
      subringIdentity D (u 1 / u 3) - 2*subringIdentity D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt hL60 hlt) (hL108 _ (haM 2))
  have ha0: S.finsuppStrictBound (subringIdentity D (u 0 / u 3)) = M := by
    by_contra hL0
    have hlt := lt_of_le_of_ne (haM 0) hL0
    refine key (subringIdentity D (u 0 / u 3)) (subringIdentity D (u 2 / u 1)) hlt ?_ (w570428 ▸ hz 2)
    rw [show subringIdentity D (u 2 / u 1) = (subringIdentity D (u 0 / u 3)+subringIdentity D (u 1 / u 3)+subringIdentity D (u 2 / u 3)) -
      subringIdentity D (u 0 / u 3) - 2*subringIdentity D (u 1 / u 3) by rw [hdiff]; ring]
    exact S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt hL60 hlt) (hL108 _ (haM 1))
  have hac: S.finsuppStrictBound (subringIdentity D (u 1 / u 3)+subringIdentity D (u 2 / u 3)) = M := by
    rw [show subringIdentity D (u 1 / u 3)+subringIdentity D (u 2 / u 3) = -subringIdentity D (u 0 / u 3) +
      (subringIdentity D (u 0 / u 3)+subringIdentity D (u 1 / u 3)+subringIdentity D (u 2 / u 3)) by ring,
      S.finsuppStrictBound.map_add_eq_of_lt_left, S.finsuppStrictBound.map_neg, ha0]
    rw [S.finsuppStrictBound.map_neg, ha0]
    exact hL60
  have hP: S.finsuppStrictBound (subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3)) = M^2 := by
    rw [map_mul, ha', hc', sq]
  have hL229: S.finsuppStrictBound X^7 ≤ maxWronskianRatio D S.finsuppStrictBound u := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le, show (S.finsuppStrictBound X^7)^2 = (S.finsuppStrictBound X^2)^7 by
      rw [← pow_mul, ← pow_mul]] at hX
    have hE := lt_of_pow_lt_pow_left₀ 7 zero_le hX
    have hL275: S.finsuppStrictBound (prodMemF D S.δ0 q0 u) < S.finsuppStrictBound X^2 := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans ?_)
      rw [show (S.finsuppStrictBound X^2)^7 = (S.finsuppStrictBound X^7)^2 by rw [← pow_mul, ← pow_mul]]
      exact pow_lt_pow_left₀ hgt zero_le two_ne_zero
    have hP' : S.finsuppStrictBound (subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3)) < S.finsuppStrictBound X^2 := by
      rw [hP]
      exact pow_lt_pow_left₀ (lt_of_pow_lt_pow_left₀ 7 zero_le (hL143.trans_lt hgt)) zero_le
        two_ne_zero
    have h3: S.finsuppStrictBound (X^2) < S.finsuppStrictBound X^2 := by
      rw [show X^2 = prodMemF D S.δ0 q0 u - (prodMemF D S.δ0 q0 u - X^2 -
        subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3)) - subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3) by ring]
      exact S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt hL275 hE) hP'
    rw [map_pow] at h3
    exact lt_irrefl _ h3
  have hmax: max (maxWronskianRatio D S.finsuppStrictBound u) (S.finsuppStrictBound X^7) ≤ M^7 := max_le hL91 (hL229.trans hL91)
  have hL140: (M^7)^2 = (M^2)^7 := by rw [← pow_mul, ← pow_mul]
  have hE: S.finsuppStrictBound (prodMemF D S.δ0 q0 u - X^2 - subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3)) < M^2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hX.trans_le ?_)
    rw [← hL140]
    exact pow_le_pow_left₀ zero_le hmax 2
  have hL268: S.finsuppStrictBound (prodMemF D S.δ0 q0 u) < M^2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans_le ?_)
    rw [← hL140]
    exact pow_le_pow_left₀ zero_le hL91 2
  have hY: S.finsuppStrictBound (X^2 - subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3)) < M^2 := by
    rw [show X^2 - subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3) = prodMemF D S.δ0 q0 u -
      (prodMemF D S.δ0 q0 u - X^2 - subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3)) -
      2*(subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3)) by ring]
    refine S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt hL268 hE) ?_
    rw [map_mul, hP]
    exact mul_lt_of_lt_one_left (pow_pos hL50 2) h2
  have hX2: S.finsuppStrictBound X^2 = M^2 := by
    rw [← map_pow, ← hP]
    exact S.finsuppStrictBound.map_eq_of_sub_lt (by rw [hP]; exact hY)
  have hL211: S.finsuppStrictBound X = M :=
    le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.ge)
  have hL224: subringIdentity D (u 1 / u 3) ≠ 0 := fun h => hL12 (by rw [← ha', h, map_zero])
  have hτ: S.finsuppStrictBound (X / subringIdentity D (u 1 / u 3)) = 1 := by
    rw [map_div₀, hL211, ha', div_self hL12]
  refine ⟨hL224, ?_, hτ, ?_⟩
  · rw [show subringIdentity D (u 2 / u 3) - (X / subringIdentity D (u 1 / u 3))^2*subringIdentity D (u 1 / u 3) =
      -(X^2 - subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3)) / subringIdentity D (u 1 / u 3) by
        field_simp
        ring, map_div₀, Valuation.map_neg, ha']
    exact (div_lt_iff₀ hL50).2 (by rw [← sq]; exact hY)
  · have e: (X / subringIdentity D (u 1 / u 3)+1)^2 =
        (subringIdentity D (u 1 / u 3)+subringIdentity D (u 2 / u 3)) / subringIdentity D (u 1 / u 3) +
          ((X^2 - subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3)) / subringIdentity D (u 1 / u 3)^2 +
            2*(X / subringIdentity D (u 1 / u 3))) := by
      field_simp
      ring
    have h1: S.finsuppStrictBound ((subringIdentity D (u 1 / u 3)+subringIdentity D (u 2 / u 3)) / subringIdentity D (u 1 / u 3)) = 1 := by
      rw [map_div₀, hac, ha', div_self hL12]
    have hsq: S.finsuppStrictBound ((X / subringIdentity D (u 1 / u 3)+1)^2) = 1 := by
      rw [e, S.finsuppStrictBound.map_add_eq_of_lt_left, h1]
      rw [h1]
      refine S.finsuppStrictBound.map_add_lt ?_ ?_
      · rw [map_div₀, map_pow, ha']
        exact (div_lt_one₀ (pow_pos hL50 2)).2 hY
      · rw [map_mul, hτ, mul_one]
        exact h2
    rw [map_pow] at hsq
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))
theorem w735278 {a: Γ} (ha: a ≠ 0) :
    ∃ r: ℝ, ∃ n: ℤ, a = ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) ∧
      logLeNatAbs a = r ∧ primrecSucc a = -n := by
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  refine ⟨(ofLex (Multiplicative.toAdd b)).1, (ofLex (Multiplicative.toAdd b)).2, ?_, ?_, ?_⟩
  · rfl
  · simp [logLeNatAbs, ha]
  · simp [primrecSucc, ha]
theorem w437724 (r s: ℝ) (n m: ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) <
      ((Multiplicative.ofAdd (toLex (s, m)): Multiplicative (ℝ ×ₗ ℤ)): Γ) ↔
      r < s ∨ r = s ∧ n < m := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
theorem w857042 :
    (1: Γ) = ((Multiplicative.ofAdd (toLex ((0: ℝ), (0: ℤ))): Multiplicative (ℝ ×ₗ ℤ)): Γ) :=
  rfl
theorem w185595: primrecSucc (1: Γ) = 0 := by
  have h1 := w857042
  rw [h1]; simp [primrecSucc]
theorem w748499 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨r, n, rfl, -, hn⟩ := w735278 ha
  obtain ⟨s, m, rfl, -, hm⟩ := w735278 hb
  rw [hn, hm, ← WithZero.coe_mul, ← ofAdd_add]
  have h: ((Multiplicative.ofAdd (toLex (r, n)+toLex (s, m)) :
      Multiplicative (ℝ ×ₗ ℤ)): Γ) ≠ 0 :=
    WithZero.coe_ne_zero
  simp only [primrecSucc, h, dite_false, WithZero.unzero_coe, toAdd_ofAdd]
  show -(n+m) = -n + -m
  ring
theorem w865551 {a: Γ} (ha: a ≠ 0) (k: ℕ): primrecSucc (a^k) = k*primrecSucc a := by
  induction k with
  | zero => rw [pow_zero, w185595]; simp
  | succ k ih =>
    rw [pow_succ, w748499 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring
theorem w279234 (x: Γ) (hx: logLeNatAbs x = 0): primrecSucc (max 1 x) = min 0 (primrecSucc x) := by
  by_cases h0: x = 0
  · subst h0; rw [max_eq_left zero_le, w185595]; simp [primrecSucc]
  obtain ⟨r, n, rfl, hr, hn⟩ := w735278 h0
  have hr0: r = 0 := by rw [← hr, hx]
  subst hr0
  have h1 := w857042
  rw [hn]
  rcases le_or_gt n 0 with hL36 | hL36
  · have: ((Multiplicative.ofAdd (toLex ((0: ℝ), n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) ≤ 1 := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, hL36⟩
    rw [max_eq_left this, w185595]; omega
  · have: (1: Γ) ≤
        ((Multiplicative.ofAdd (toLex ((0: ℝ), n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, hL36.le⟩
    rw [max_eq_right this, ← hn]; omega
theorem w032321 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (ha0: primrecSucc a = 0) (hL13: primrecSucc b = 0)
    (h: a < b): logLeNatAbs a < logLeNatAbs b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := w735278 ha
  obtain ⟨s, m, rfl, hs, hm⟩ := w735278 hb
  rw [w437724] at h
  rw [hr, hs]
  rcases h with h | ⟨-, h⟩
  · exact h
  · omega
theorem w147957 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h: logLeNatAbs a < logLeNatAbs b): a < b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := w735278 ha
  obtain ⟨s, m, rfl, hs, hm⟩ := w735278 hb
  rw [w437724]; left; rwa [← hr, ← hs]
theorem w189584: logLeNatAbs (1: Γ) = 0 := by
  have h1 := w857042
  rw [h1]; simp [logLeNatAbs]
theorem w961339 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w153158 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {p: ℕ} (S: DualNumberInProof p K F D) (d: S.Dir) {x y: F} (h: S.finsuppStrictBound (x - y) < S.finsuppStrictBound y) :
    S.w d x = S.w d y := by
  by_cases hxy: x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hy: y ≠ 0 := by
    intro hy; rw [hy, map_zero] at h; exact absurd h (not_lt.mpr zero_le)
  have h1 := w032321 ((S.finsuppStrictBound.ne_zero_iff).mpr hxy) ((S.finsuppStrictBound.ne_zero_iff).mpr hy)
    (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _) h
  rw [← S.size d (x - y), ← S.size d y] at h1
  have h2 := w147957 (((S.w d).ne_zero_iff).mpr hxy) (((S.w d).ne_zero_iff).mpr hy) h1
  have: x = y+(x - y) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ h2]
theorem w099905 {F: Type} [Field F] (v: Valuation F Γ) {s x: F} {N α: Γ}
    (hs: v s < N) (hx: v x ≤ α) (hα: α ≠ 0): v (s*x) < N*α := by
  rw [map_mul]
  calc v s*v x ≤ v s*α := mul_le_mul_right hx _
    _ < N*α := (mul_lt_mul_iff_left₀ (zero_lt_iff.mpr hα)).mpr hs
theorem w058443 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ) (d: S.Dir) :
    primrecSucc (maxWronskianRatio D (S.w d) u) = 7*(primrecSucc (S.w d (subringIdentity D (u 1 / u 3)))+2*min 0 (primrecSucc (S.w d τ))) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨hL16, hCA, hτ1, w506309⟩ := hτ
  have hL0 := hu.ne
  have h2: S.finsuppStrictBound (2: F) < 1 := by simpa using S.small
  have hN: ∀ j, S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u := by
    intro j
    apply le_antisymm (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ j))
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (u i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u k) := hk
    by_contra hlt
    rw [not_le, hk] at hlt
    have := hO k j
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hk'] at this
    exact lt_irrefl _ this
  have hU: ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    rw [← Valuation.map_neg (S.w d) (u 3)]
    apply w153158
    rw [Valuation.map_neg, sub_neg_eq_add, hN 3]
    exact hO i 3
  have hL7: maxCoordinateValuation (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hU i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3: S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (hL0 3)
  obtain ⟨E, hE⟩ : ∃ E: Fin 4 → F, E = fun i => subringIdentity D (u i) := ⟨_, rfl⟩
  have hom: ∀ i j, subringIdentity D (u i / u j) = E i - E j := fun i j => by
    rw [hE]; exact w961339 D (hL0 i) (hL0 j)
  have he: ∀ i, u i*E i = D (u i) := fun i => by
    rw [hE]; simp only [subringIdentity]; field_simp [hL0 i]
  rw [hom] at hL16 hCA
  rw [hom] at hCA
  rw [hom]
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hD: D (u 0)+D (u 1)+D (u 2)+D (u 3) = 0 := by
    have := congrArg D hsum; simpa [map_add] using this
  have hrel: u 0*(E 0 - E 3)+u 1*(E 1 - E 3)+u 2*(E 2 - E 3) = 0 := by
    linear_combination he 0+he 1+he 2+he 3+hD - E 3*hsum
  set A := E 1 - E 3 with w948971
  set B := E 0 - E 3 with w332491
  set C := E 2 - E 3 with w517777
  set α := S.finsuppStrictBound A with hα
  have hα0: α ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr hL16
  have hL293: (0: Γ) < α := zero_lt_iff.mpr hα0
  have hL188: S.finsuppStrictBound (u 3) ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr (hL0 3)
  have hQ: S.finsuppStrictBound (τ^2*A) = α := by rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hP: S.finsuppStrictBound ((τ+1)^2*A) = α := by rw [map_mul, map_pow, w506309, one_pow, one_mul]
  have hL137: S.finsuppStrictBound (τ*A) = α := by rw [map_mul, hτ1, one_mul]
  have hC: S.finsuppStrictBound C = α := by
    rw [← hQ]; apply Valuation.map_eq_of_sub_lt; rw [hQ]; exact hCA
  have hB: S.finsuppStrictBound B ≤ α := by
    have e1: u 0*B = -(u 1*A+u 2*C) := by linear_combination hrel
    have e2: S.finsuppStrictBound (u 0*B) ≤ S.finsuppStrictBound (u 3)*α := by
      rw [e1, Valuation.map_neg]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, hN 1, hN 3]
      · rw [map_mul, hN 2, hN 3, hC]
    rw [map_mul, hN 0, ← hN 3] at e2
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hL188)).mp e2
  have hL53: ∀ x: F, S.finsuppStrictBound x ≤ α → S.finsuppStrictBound (2*x) < α := fun x hx => by
    rw [map_mul]
    calc S.finsuppStrictBound 2*S.finsuppStrictBound x ≤ S.finsuppStrictBound 2*α := mul_le_mul_right hx _
      _ < α := mul_lt_of_lt_one_left hL293 h2
  have hL32: ∀ i x, S.finsuppStrictBound x ≤ α → S.finsuppStrictBound ((u i+u 3)*x) < S.finsuppStrictBound (u 3)*α := fun i x hx =>
    w099905 _ (by rw [hN 3]; exact hO i 3) hx hα0
  have hL87: S.finsuppStrictBound (B+A+C) < α := by
    have e1: u 3*(B+A+C) = (u 0+u 3)*B+(u 1+u 3)*A+(u 2+u 3)*C := by
      linear_combination -hrel
    have e2: S.finsuppStrictBound (u 3*(B+A+C)) < S.finsuppStrictBound (u 3)*α := by
      rw [e1]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hL32 0 B hB) (hL32 1 A le_rfl))
        (hL32 2 C hC.le)
    rw [map_mul] at e2
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr hL188)).mp e2
  have w225942: S.w d C = S.w d (τ^2*A) := by
    apply w153158; rw [hQ]; exact hCA
  have w144969: S.w d B = S.w d ((τ+1)^2*A) := by
    rw [← Valuation.map_neg (S.w d) B]
    apply w153158
    rw [hP, show -B - (τ+1)^2*A = -(B+A+C)+(C - τ^2*A) + -(2*(τ*A)) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ hCA) ?_
    · rw [Valuation.map_neg]; exact hL87
    · rw [Valuation.map_neg]; exact hL53 _ hL137.le
  have hL289: S.w d (A - C) = S.w d ((τ+1)^2*A) := by
    apply w153158
    rw [hP, show A - C - (τ+1)^2*A = -(C - τ^2*A) + -(2*(τ*A)) + -(2*(τ^2*A))
      by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [Valuation.map_neg]; exact hCA
    · rw [Valuation.map_neg]; exact hL53 _ hL137.le
    · rw [Valuation.map_neg]; exact hL53 _ hQ.le
  have hL248: S.w d (B - A) = S.w d (τ^2*A) := by
    rw [← Valuation.map_neg (S.w d) (B - A)]
    apply w153158
    rw [hQ, show -(B - A) - τ^2*A = -(B+A+C)+2*A+(C - τ^2*A) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ (hL53 _ le_rfl)) hCA
    rw [Valuation.map_neg]; exact hL87
  have hL232: S.w d (B - C) = S.w d A := by
    rw [← Valuation.map_neg (S.w d) (B - C)]
    apply w153158
    rw [show -(B - C) - A = -(B+A+C)+2*C by ring]
    refine Valuation.map_add_lt _ ?_ (hL53 _ hC.le)
    rw [Valuation.map_neg]; exact hL87
  set M := max 1 (S.w d τ) with hM
  set T := M^2*S.w d A with hT
  have hM1: 1 ≤ M := le_max_left _ _
  have hL148: S.w d A ≤ T := by
    calc S.w d A = 1*S.w d A := (one_mul _).symm
      _ ≤ T := mul_le_mul_left (one_le_pow_of_one_le' hM1 2) _
  have bQ: S.w d (τ^2*A) ≤ T := by
    rw [map_mul, map_pow]
    exact mul_le_mul_left (pow_le_pow_left' (le_max_right _ _) 2) _
  have hL176: S.w d ((τ+1)^2*A) ≤ T := by
    rw [map_mul, map_pow]
    refine mul_le_mul_left (pow_le_pow_left' ?_ 2) _
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_max_right _ _) ?_)
    rw [map_one]; exact le_max_left _ _
  have hL186: S.w d (E 0 - E 1) ≤ T := by
    rw [show E 0 - E 1 = B - A by rw [w332491, w948971]; ring, hL248]; exact bQ
  have hL114: S.w d (E 0 - E 2) ≤ T := by
    rw [show E 0 - E 2 = B - C by rw [w332491, w517777]; ring, hL232]; exact hL148
  have hL124: S.w d (E 0 - E 3) ≤ T := w144969.le.trans hL176
  have hL180: S.w d (E 1 - E 2) ≤ T := by
    rw [show E 1 - E 2 = A - C by rw [w948971, w517777]; ring, hL289]; exact hL176
  have hL128: S.w d (E 1 - E 3) ≤ T := hL148
  have hL153: S.w d (E 2 - E 3) ≤ T := w225942.le.trans bQ
  have hL245: S.w d (E 1 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact hL186
  have hL276: S.w d (E 2 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact hL114
  have hL228: S.w d (E 3 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact hL124
  have hL259: S.w d (E 2 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact hL180
  have hL249: S.w d (E 3 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact hL128
  have hL214: S.w d (E 3 - E 2) ≤ T := by rw [Valuation.map_sub_swap]; exact hL153
  have hV: ∀ i j, S.w d (E i - E j) ≤ T := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (rw [sub_self, map_zero]; exact zero_le)
      | exact hL186 | exact hL114 | exact hL124 | exact hL245 | exact hL180 | exact hL128
      | exact hL276 | exact hL259 | exact hL153 | exact hL228 | exact hL249 | exact hL214
  have hpp: ∀ i j, pp D (S.w d) u i j = S.w d (E i - E j)^7 := by
    intro i j
    show S.w d (u i*u j*subringIdentity D (u i / u j)^7) / maxCoordinateValuation (S.w d) u^2 = _
    rw [map_mul, map_mul, map_pow, hU i, hU j, hL7, hom, pow_two]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hu3 hu3)
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u = T^7 := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by rw [hpp]; exact pow_le_pow_left' (hV c.1 c.2) 7
    · rcases le_total (S.w d τ) 1 with h | h
      · have hL104: T = S.w d (E 1 - E 3) := by
          show M^2*S.w d A = S.w d A
          rw [show M = 1 from max_eq_left h, one_pow, one_mul]
        rw [hL104, ← hpp 1 3]
        exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (1, 3))
      · have hL104: T = S.w d (E 2 - E 3) := by
          show M^2*S.w d A = S.w d C
          rw [show M = S.w d τ from max_eq_right h, w225942, map_mul, map_pow]
        rw [hL104, ← hpp 2 3]
        exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (2, 3))
  have hL12: M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have hL144: S.w d A ≠ 0 := ((S.w d).ne_zero_iff).mpr hL16
  have hL33: T ≠ 0 := mul_ne_zero (pow_ne_zero 2 hL12) hL144
  have hlg: logLeNatAbs (S.w d τ) = 0 := by rw [S.size d τ, hτ1, w189584]
  rw [hep, w865551 hL33 7, hT, w748499 (pow_ne_zero 2 hL12) hL144,
    w865551 hL12 2, hM, w279234 _ hlg]
  push_cast
  ring
theorem w012149 {γ: Γ} (h: γ ≠ 0) :
    ∃ r: ℝ, ∃ n: ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl
theorem w477393 (r: ℝ) (n: ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) = r := by
  simp [logLeNatAbs]
theorem w614610 (r: ℝ) (n: ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) = -n := by
  simp [primrecSucc]
theorem w824328 (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')): Multiplicative (ℝ ×ₗ ℤ)): Γ) =
      ((Multiplicative.ofAdd (toLex (r+r', n+n')): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl
theorem w008545 {γ η: Γ} (hγ: γ ≠ 0) (hη: η ≠ 0): primrecSucc (γ*η) = primrecSucc γ+primrecSucc η := by
  obtain ⟨r, n, rfl⟩ := w012149 hγ
  obtain ⟨r', n', rfl⟩ := w012149 hη
  rw [w824328, w614610, w614610, w614610]
  ring
theorem w650678 {γ η: Γ} (hγ: γ ≠ 0) (hη: η ≠ 0): logLeNatAbs (γ*η) = logLeNatAbs γ+logLeNatAbs η := by
  obtain ⟨r, n, rfl⟩ := w012149 hγ
  obtain ⟨r', n', rfl⟩ := w012149 hη
  rw [w824328, w477393, w477393, w477393]
theorem w866746 {γ η: Γ} (hγ: γ ≠ 0) (hη: η ≠ 0) (h: logLeNatAbs γ = logLeNatAbs η) :
    γ ≤ η ↔ primrecSucc η ≤ primrecSucc γ := by
  obtain ⟨r, n, rfl⟩ := w012149 hγ
  obtain ⟨r', n', rfl⟩ := w012149 hη
  rw [w477393, w477393] at h
  subst h
  rw [w614610, w614610, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩
theorem w793554 {γ η: Γ} (hη: η ≠ 0) (h: logLeNatAbs γ < logLeNatAbs η): γ < η := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact pos_iff_ne_zero.2 hη
  obtain ⟨r, n, rfl⟩ := w012149 hγ
  obtain ⟨r', n', rfl⟩ := w012149 hη
  rw [w477393, w477393] at h
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h
theorem w424915: logLeNatAbs (1: Γ) = 0 ∧ primrecSucc (1: Γ) = 0 := by
  have h: (1: Γ) =
      ((Multiplicative.ofAdd (toLex ((0: ℝ), (0: ℤ))): Multiplicative (ℝ ×ₗ ℤ)): Γ) := rfl
  rw [h, w477393, w614610]
  simp
theorem w725414 {γ η: Γ} (hγ: γ ≠ 0) (h: γ ≤ η): logLeNatAbs γ ≤ logLeNatAbs η := by
  by_contra hlt
  exact absurd h (not_le.mpr (w793554 hγ (lt_of_not_ge hlt)))
theorem w816271 {γ: Γ} (h: γ ≠ 0): logLeNatAbs γ⁻¹ = -logLeNatAbs γ := by
  have e := w650678 h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, w424915.1] at e
  linarith
theorem w533069 {γ: Γ} (h: γ ≠ 0) (n: ℕ): primrecSucc (γ^n) = n*primrecSucc γ := by
  induction n with
  | zero => simp [w424915.2]
  | succ n ih =>
    rw [pow_succ, w008545 (pow_ne_zero _ h) h, ih]
    push_cast
    ring
theorem w037942 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    logLeNatAbs (max a b) = max (logLeNatAbs a) (logLeNatAbs b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (w725414 ha h)]
  · rw [max_eq_left h, max_eq_left (w725414 hb h)]
def w109768 (a b: Γ): Prop := (a = 0 ↔ b = 0) ∧ logLeNatAbs a = logLeNatAbs b
theorem w907496 {a a' b b' : Γ} (ha: w109768 a a')
    (hb: w109768 b b'): w109768 (a*b) (a' * b') := by
  by_cases h0: a = 0
  · have e: a' = 0 := ha.1.1 h0
    simp [w109768, h0, e]
  by_cases h1: b = 0
  · have e: b' = 0 := hb.1.1 h1
    simp [w109768, h1, e]
  have hL11: a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have hL17: b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨by simp [h0, h1, hL11, hL17], ?_⟩
  rw [w650678 h0 h1, w650678 hL11 hL17, ha.2, hb.2]
theorem w686266 {a a' : Γ} (ha: w109768 a a') :
    w109768 a⁻¹ a'⁻¹ := by
  by_cases h0: a = 0
  · have e: a' = 0 := ha.1.1 h0
    simp [w109768, h0, e]
  have hL11: a' ≠ 0 := fun h => h0 (ha.1.2 h)
  refine ⟨by simp [h0, hL11], ?_⟩
  rw [w816271 h0, w816271 hL11, ha.2]
theorem w113816 {a a' b b' : Γ} (ha: w109768 a a')
    (hb: w109768 b b'): w109768 (a / b) (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact w907496 ha (w686266 hb)
theorem w697694 {a a' : Γ} (ha: w109768 a a') (n: ℕ) :
    w109768 (a^n) (a' ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact w907496 ih ha
theorem w083390 {a a' b b' : Γ} (ha: w109768 a a')
    (hb: w109768 b b'): w109768 (max a b) (max a' b') := by
  by_cases h0: a = 0
  · have e: a' = 0 := ha.1.1 h0
    rw [h0, e, max_eq_right zero_le, max_eq_right zero_le]
    exact hb
  by_cases h1: b = 0
  · have e: b' = 0 := hb.1.1 h1
    rw [h1, e, max_eq_left zero_le, max_eq_left zero_le]
    exact ha
  have hL11: a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have hL17: b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨⟨fun h => absurd h ?_, fun h => absurd h ?_⟩, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hL11) (le_max_left _ _))
  · rw [w037942 h0 h1, w037942 hL11 hL17, ha.2, hb.2]
theorem w465509 {ι: Type} [DecidableEq ι] (s: Finset ι) (f g: ι → Γ)
    (h: ∀ i, w109768 (f i) (g i)): w109768 (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact w083390 (h i) ih
theorem w187906 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (g: F): w109768 (S.w d g) (S.finsuppStrictBound g) :=
  ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩
theorem w513350 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (v: Fin 4 → F) :
    w109768 (maxCoordinateValuation (S.w d) v) (maxCoordinateValuation S.finsuppStrictBound v) :=
  w465509 _ _ _ fun i => w187906 S d (v i)
theorem w576587 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (v: Fin 4 → F) :
    w109768 (maxWronskianRatio D (S.w d) v) (maxWronskianRatio D S.finsuppStrictBound v) :=
  w465509 _ _ _ fun _ =>
    w113816 (w187906 S d _)
      (w697694 (w513350 S d v) 2)
theorem w589050 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (δ: F → F) (v: Fin 4 → F) :
    w109768 (matrixIdentityEqToP D (S.w d) δ v)
      (S.finsuppStrictBound ((∏ i, v i)*jjImpl D δ (v 1 / v 3) (v 2 / v 3)^7) / maxCoordinateValuation S.finsuppStrictBound v^4) :=
  w113816 (w187906 S d _)
    (w697694 (w513350 S d v) 4)
theorem w510927 {a a0 b w277002: Γ} (ha: w109768 a a0)
    (hb: w109768 b w277002) (hba: w277002 ≤ a0) (ha0: a0 ≠ 0) :
    primrecSucc (max a b^14) ≤ 14*primrecSucc a := by
  have ha' : a ≠ 0 := fun h => ha0 (ha.1.1 h)
  rcases le_total b a with h | h
  · rw [max_eq_left h, w533069 ha']
    norm_num
  · have hb' : b ≠ 0 := by
      rintro rfl
      exact ha' (le_antisymm h zero_le)
    have hL13: w277002 ≠ 0 := fun h' => hb' (hb.1.2 h')
    have h1: logLeNatAbs b ≤ logLeNatAbs a := by
      rw [hb.2, ha.2]
      exact w725414 hL13 hba
    have h2: logLeNatAbs a ≤ logLeNatAbs b := w725414 ha' h
    have h3 := (w866746 ha' hb' (le_antisymm h2 h1)).1 h
    rw [max_eq_right h, w533069 hb']
    push_cast
    omega
theorem w474494 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ δ' : F → F) (φ: F) (h2: w 2 ≠ 0)
    (hc: ∀ g, w (δ' g - δ g - φ*D g) ≤ w 2*w g) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ' g h) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) := by
  have hL6: (2: F) ≠ 0 := (Valuation.ne_zero_iff w).1 h2
  have hx: w ((δ' g - δ g - φ*D g) / g) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hg))]
    exact hc g
  have hy: w ((δ' h - δ h - φ*D h) / h) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hh))]
    exact hc h
  have he: jjImpl D δ' g h = jjImpl D δ g h+((δ' g - δ g - φ*D g) / g*subringIdentity D h -
      (δ' h - δ h - φ*D h) / h*subringIdentity D g) / 2 := by
    simp only [jjImpl, symbol, subringIdentity]
    field_simp
    ring
  have hb: w (((δ' g - δ g - φ*D g) / g*subringIdentity D h -
      (δ' h - δ h - φ*D h) / h*subringIdentity D g) / 2) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 h2)]
    refine le_trans (Valuation.map_sub _ _ _) ?_
    rw [map_mul, map_mul]
    refine max_le ?_ ?_
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hx _) (mul_le_mul_right (le_max_right _ _) _)
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hy _) (mul_le_mul_right (le_max_left _ _) _)
  rw [he]
  exact le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl hb)
theorem w561451 {a b Q N: Γ} (ha: a ≤ N) (hb: b ≤ N) (hN: N ≠ 0) :
    a*b*Q / N^4 ≤ Q / N^2 := by
  calc a*b*Q / N^4 ≤ N*N*Q / N^4 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (mul_le_mul_left (mul_le_mul' ha hb) Q) _
    _ = Q / N^2 := by
        rw [← sq, show N^4 = N^2*N^2 by rw [← pow_add],
          mul_div_mul_left _ _ (pow_ne_zero 2 hN)]
theorem w101517 {a x y N: Γ} (h: x ≤ y): a*x^7 / N ≤ a*y^7 / N := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) a) _
theorem w438025 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Equiv.Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have e: u i = (u ∘ σ) (σ.symm i) := by simp
    rw [e]
    exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
theorem w377809 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ δ' : F → F) (φ: F) (h2: w 2 ≠ 0)
    (hc: ∀ g, w (δ' g - δ g - φ*D g) ≤ w 2*w g) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0)
    (σ: Equiv.Perm (Fin 4)) (hk: matrixIdentityEqToP D w δ (u ∘ σ) ≤ maxWronskianRatio D w u) :
    w ((∏ i, (u ∘ σ) i)*jjImpl D δ' ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)^7) /
      maxCoordinateValuation w (u ∘ σ)^4 ≤ maxWronskianRatio D w u := by
  set v := u ∘ σ with w573381
  have hL54: ∀ i, v i ≠ 0 := fun i => hL0 (σ i)
  have hle: ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hN: maxCoordinateValuation w v ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hL54 0))) (hle 0))
  have hpp: ∀ i j, pp D w v i j ≤ maxWronskianRatio D w u := fun i j => by
    show w (v i*v j*subringIdentity D (v i / v j)^7) / maxCoordinateValuation w v^2 ≤ _
    rw [w573381, w438025]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ i, σ j))
  have hL47 := w474494 D w δ δ' φ h2 hc (div_ne_zero (hL54 1) (hL54 3))
    (div_ne_zero (hL54 2) (hL54 3))
  have hom: ∀ i, w (∏ i, v i)*w (subringIdentity D (v i / v 3))^7 / maxCoordinateValuation w v^4 ≤ pp D w v i 3 →
      w (∏ i, v i)*w (subringIdentity D (v i / v 3))^7 / maxCoordinateValuation w v^4 ≤ maxWronskianRatio D w u :=
    fun i h => le_trans h (hpp i 3)
  rw [map_mul, map_pow]
  rcases le_max_iff.1 hL47 with h | h
  · refine le_trans (w101517 h) (le_trans (le_of_eq ?_) hk)
    show _ = w ((∏ i, v i)*jjImpl D δ (v 1 / v 3) (v 2 / v 3)^7) / maxCoordinateValuation w v^4
    rw [map_mul, map_pow]
  rcases le_max_iff.1 h with h | h
  · refine le_trans (w101517 h) (hom 1 ?_)
    show _ ≤ w (v 1*v 3*subringIdentity D (v 1 / v 3)^7) / maxCoordinateValuation w v^2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0)*w (v 1)*w (v 2)*w (v 3)*w (subringIdentity D (v 1 / v 3))^7 / maxCoordinateValuation w v^4
        = w (v 0)*w (v 2)*(w (v 1)*w (v 3)*w (subringIdentity D (v 1 / v 3))^7) / maxCoordinateValuation w v^4 := by
          congr 1
          ac_rfl
      _ ≤ _ := w561451 (hle 0) (hle 2) hN
  · refine le_trans (w101517 h) (hom 2 ?_)
    show _ ≤ w (v 2*v 3*subringIdentity D (v 2 / v 3)^7) / maxCoordinateValuation w v^2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0)*w (v 1)*w (v 2)*w (v 3)*w (subringIdentity D (v 2 / v 3))^7 / maxCoordinateValuation w v^4
        = w (v 0)*w (v 1)*(w (v 2)*w (v 3)*w (subringIdentity D (v 2 / v 3))^7) / maxCoordinateValuation w v^4 := by
          congr 1
          ac_rfl
      _ ≤ _ := w561451 (hle 0) (hle 1) hN
theorem w298850 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u): maxWronskianRatio D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
  have hq: u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hN: maxCoordinateValuation w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu.ne 0)))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  have hp: pp D w u i j ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ (div_ne_zero h hq))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hp)
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))))
theorem w476432 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir)
    (hd: ¬ NonnegativeMaxNonnegativeCondition D (S.w d) u) :
    v739766 u S d ≤ 14*primrecSucc (maxWronskianRatio D (S.w d) u) := by
  have hu: SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have hL6: (2: F) ≠ 0 := by
    have e := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at e
  have h2: S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 hL6
  have hc: ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ*D g) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound g := by
    intro g
    simpa using hφ g
  show primrecSucc (dEqAdd D (S.w d) (S.δ d) u) ≤ _
  rw [Arithmetic.LevelSeven.dEqAdd, dif_neg hd]
  refine w510927 (w576587 S d u)
    (w465509 _ _ _ fun k => w589050 S d (S.δ d) (u ∘ Equiv.swap 0 k))
    (Finset.sup_le fun k _ => w377809 D S.finsuppStrictBound S.δ0 (S.δ d) φ h2 hc u hu.ne
      (Equiv.swap 0 k) (le_trans ?_ hL1)) (w298850 D S.finsuppStrictBound u hu)
  exact Finset.le_sup (f := fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)
namespace w752342
theorem w035276 {γ γ' : Γ} (h: γ ≠ 0) (h' : γ' ≠ 0) (hl: logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl
theorem w741978 {γ γ' : Γ} (h: γ ≠ 0) (h' : γ' ≠ 0) (ho: primrecSucc γ = primrecSucc γ')
    (hlt: γ < γ'): logLeNatAbs γ < logLeNatAbs γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe] at ho ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hl | ⟨_, h2⟩
  · exact hl
  · omega
theorem w988021 {γ γ' : Γ} (h: γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ*γ') = logLeNatAbs γ+logLeNatAbs γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    toAdd_mul]
  rfl
theorem w034906 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {x y z: F} (h: S.finsuppStrictBound x < S.finsuppStrictBound y) (hz: z ≠ 0)
    (hL14: logLeNatAbs (S.w d z) = 0) :
    S.w d x < S.w d (y*z) := by
  by_cases hx: x = 0
  · subst hx
    have hy: y ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ h
    rw [map_zero, map_mul]
    exact zero_lt_iff.mpr (mul_ne_zero ((S.w d).ne_zero_iff.mpr hy) ((S.w d).ne_zero_iff.mpr hz))
  · have hy: y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    have hL18: S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
    have hL40: S.w d z ≠ 0 := (S.w d).ne_zero_iff.mpr hz
    apply w035276 ((S.w d).ne_zero_iff.mpr hx)
      (by rw [map_mul]; exact mul_ne_zero hL18 hL40)
    rw [map_mul, w988021 hL18 hL40, hL14, add_zero, S.size, S.size]
    exact w741978 ((S.finsuppStrictBound).ne_zero_iff.mpr hx) ((S.finsuppStrictBound).ne_zero_iff.mpr hy)
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h
theorem w727448 (γ: Γ) (h: γ ≠ 0): γ < 1 ↔ logLeNatAbs γ < 0 ∨ (logLeNatAbs γ = 0 ∧ 0 < primrecSucc γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h1: ((x: Γ) < 1) ↔ x < 1 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  rw [h1]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, neg_pos]
theorem w613022 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} (hO: ArithmeticLevelSevenCondition S.finsuppStrictBound u) (i: Fin 4) :
    S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.finsuppStrictBound (u k))
  have hm' : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u m) := hm
  apply le_antisymm (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ i))
  by_contra hle
  have hlt: S.finsuppStrictBound (u i) < S.finsuppStrictBound (u m) := hm ▸ not_le.mp hle
  have h := hO i m
  rw [S.finsuppStrictBound.map_add_eq_of_lt_right hlt, hm'] at h
  exact lt_irrefl _ h
theorem w718763 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} (hu: SubMatrixRelEqCases D u) (hO: ArithmeticLevelSevenCondition S.finsuppStrictBound u)
    (i j k: Fin 4) :
    (u i+u j) / u k ≠ 0 ∧ logLeNatAbs (S.finsuppStrictBound ((u i+u j) / u k)) < 0 := by
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs: u i+u j ≠ 0 := by
    by_cases hij: i = j
    · subst hij
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero (hu.ne i)
    · exact hu.off i j hij
  have hL0: (u i+u j) / u k ≠ 0 := div_ne_zero hs (hu.ne k)
  refine ⟨hL0, ?_⟩
  have hk: 0 < S.finsuppStrictBound (u k) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hu.ne k))
  have h3: S.finsuppStrictBound ((u i+u j) / u k) < 1 := by
    rw [map_div₀, div_lt_one₀ hk, w613022 hO k]
    exact hO i j
  rcases (w727448 _ ((Valuation.ne_zero_iff _).mpr hL0)).mp h3 with h | h
  · exact h
  · exact absurd h.2 (by rw [S.hPrimrecSuccEqZero]; exact lt_irrefl 0)
theorem w235001 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) (d: S.Dir) (i j: Fin 4) :
    S.w d (u i / u j) = 1 ∧ logLeNatAbs (S.w d ((u i+u j) / u 3)) < 0 := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  refine ⟨?_, ?_⟩
  · obtain ⟨hL0, hlg⟩ := w718763 hu hO i j j
    have h1: S.w d ((u i+u j) / u j) < 1 := by
      refine (w727448 _ ((Valuation.ne_zero_iff _).mpr hL0)).mpr (Or.inl ?_)
      rw [S.size]
      exact hlg
    have he: (u i+u j) / u j = u i / u j+1 := by
      rw [add_div, div_self (hu.ne j)]
    rw [he, ← (S.w d).map_one] at h1
    have h2 := Valuation.map_sub_eq_of_lt_right (S.w d) h1
    rwa [add_sub_cancel_right, (S.w d).map_one] at h2
  · rw [S.size]
    exact (w718763 hu hO i j 3).2
theorem w780563 (x: Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x: Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]
theorem w941504 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, w780563, w780563, w780563,
    toAdd_mul, ofLex_add, Prod.fst_add]
theorem w550090 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul,
      show (1: Γ) = ((1: Multiplicative (ℝ ×ₗ ℤ)): Γ) from rfl, w780563]
    rfl
  | succ n ih =>
    rw [pow_succ, w941504 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring
theorem w131156 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h: a ≤ b) :
    logLeNatAbs a ≤ logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [w780563, w780563]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · exact h.le
  · exact h.1.le
theorem w156260 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w484040 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {x: F} (h1: w x = 1) :
    w (D x) = w (subringIdentity D x) := by
  unfold subringIdentity
  rw [map_div₀, h1, div_one]
theorem w932079 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) {c: Γ} (hc: c ≠ 0)
    (h: ∀ i, w (u i) = c) (i j: Fin 4) :
    pp D w u i j = w (subringIdentity D (u i / u j))^7 := by
  have hn: maxCoordinateValuation w u = c := by
    unfold maxCoordinateValuation
    simp only [h]
    exact Finset.sup_const Finset.univ_nonempty c
  unfold pp
  rw [map_mul, map_mul, map_pow, h, h, hn, sq, mul_comm (c*c)]
  exact mul_div_cancel_right₀ _ (mul_ne_zero hc hc)
theorem w287452 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ) :
    maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^7 ∧ ∀ d, maxWronskianRatio D (S.w d) u ≠ 0 ∧
      logLeNatAbs (maxWronskianRatio D (S.w d) u) = 7*logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
  have hS' := hS
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS'
  have hL0: ∀ i, u i ≠ 0 := hu.ne
  obtain ⟨i0, -, w802658⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (u i))
  have hL200: maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u i0) := by
    unfold maxCoordinateValuation
    exact w802658
  have hw: ∀ i, S.finsuppStrictBound (u i) = S.finsuppStrictBound (u i0) := by
    intro i
    have hlt: S.finsuppStrictBound (u i+u i0) < S.finsuppStrictBound (-u i0) := by
      rw [Valuation.map_neg, ← hL200]
      exact hO i i0
    have e: u i = -u i0+(u i+u i0) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg]
  have h0: S.finsuppStrictBound (u i0) ≠ 0 := (map_ne_zero _).mpr (hL0 i0)
  have hq: ∀ i, S.finsuppStrictBound (u i / u 3) = 1 := fun i => by rw [map_div₀, hw i, hw 3, div_self h0]
  have hL135 := w932079 D S.finsuppStrictBound u h0 hw
  have hom: ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i / u 3) - subringIdentity D (u j / u 3) := by
    intro i j
    rw [← w156260 D (div_ne_zero (hL0 i) (hL0 3)) (div_ne_zero (hL0 j) (hL0 3))]
    congr 1
    exact (div_div_div_cancel_right₀ (hL0 3) _ _).symm
  obtain ⟨ha0, hlt, hτ1, -⟩ := hτ
  have hL39: S.finsuppStrictBound (τ^2*subringIdentity D (u 1 / u 3)) = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hc: S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have e: subringIdentity D (u 2 / u 3) =
        τ^2*subringIdentity D (u 1 / u 3)+(subringIdentity D (u 2 / u 3) - τ^2*subringIdentity D (u 1 / u 3)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [hL39]), hL39]
  have h3: subringIdentity D (u 3 / u 3) = 0 := by
    rw [div_self (hL0 3)]
    unfold subringIdentity
    simp
  have hsum: u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    have hL300 := hL0 3
    field_simp
    linear_combination e
  have hw0: S.finsuppStrictBound (subringIdentity D (u 0 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have hL207: D (-(u 1 / u 3) - u 2 / u 3 - 1) = -D (u 1 / u 3) - D (u 2 / u 3) := by
      rw [map_sub D, map_sub D, map_neg D, Derivation.map_one_eq_zero, sub_zero]
    rw [← w484040 D S.finsuppStrictBound (hq 0), hsum, hL207]
    calc S.finsuppStrictBound (-D (u 1 / u 3) - D (u 2 / u 3))
        ≤ max (S.finsuppStrictBound (-D (u 1 / u 3))) (S.finsuppStrictBound (D (u 2 / u 3))) := Valuation.map_sub _ _ _
      _ = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
        rw [Valuation.map_neg, w484040 D S.finsuppStrictBound (hq 1),
          w484040 D S.finsuppStrictBound (hq 2), hc, max_self]
  have hk: ∀ k, S.finsuppStrictBound (subringIdentity D (u k / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · exact hw0
    · exact le_rfl
    · exact hc.le
    · show S.finsuppStrictBound (subringIdentity D (u 3 / u 3)) ≤ _
      rw [h3, map_zero]
      exact zero_le
  have hb: ∀ i j, S.finsuppStrictBound (subringIdentity D (u i / u j)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    intro i j
    rw [hom]
    exact (Valuation.map_sub _ _ _).trans (max_le (hk i) (hk j))
  have hL35: maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^7 := by
    unfold maxWronskianRatio
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by
        show pp D S.finsuppStrictBound u c.1 c.2 ≤ _
        rw [hL135]
        exact pow_le_pow_left' (hb _ _) 7
    · rw [← hL135 1 3]
      exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
        (Finset.mem_univ (1, 3))
  refine ⟨hL35, fun d => ?_⟩
  have hL165: S.w d (u 3) ≠ 0 := (map_ne_zero _).mpr (hL0 3)
  have w573381: ∀ i, S.w d (u i) = S.w d (u 3) := fun i => by
    have e := (w235001 hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq hL165] at e
    exact e
  have hL182 := w932079 D (S.w d) u hL165 w573381
  have hL138: S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (map_ne_zero _).mpr ha0
  have hle: S.w d (subringIdentity D (u 1 / u 3))^7 ≤ maxWronskianRatio D (S.w d) u := by
    rw [← hL182 1 3]
    unfold maxWronskianRatio
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have hL162: S.w d (subringIdentity D (u 1 / u 3))^7 ≠ 0 := pow_ne_zero 7 hL138
  have hL93: maxWronskianRatio D (S.w d) u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hL162) hle)
  refine ⟨hL93, ?_⟩
  obtain ⟨c, -, w173639⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c: Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  have hL106: maxWronskianRatio D (S.w d) u = S.w d (subringIdentity D (u c.1 / u c.2))^7 := by
    rw [← hL182]
    exact w173639
  have hL82: S.w d (subringIdentity D (u c.1 / u c.2)) ≠ 0 := fun h =>
    hL93 (by rw [hL106, h, zero_pow (by norm_num)])
  have hm0: S.finsuppStrictBound (subringIdentity D (u c.1 / u c.2)) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero (S.w d)).mp hL82)
  have hL190: S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (map_ne_zero _).mpr ha0
  have h1: logLeNatAbs (S.w d (subringIdentity D (u c.1 / u c.2))) ≤ logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
    rw [S.size, S.size]
    exact w131156 hm0 hL190 (hb _ _)
  have h2: logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))^7) ≤ logLeNatAbs (S.w d (subringIdentity D (u c.1 / u c.2))^7) := by
    rw [← hL106]
    exact w131156 hL162 hL93 hle
  rw [w550090 hL138, w550090 hL82] at h2
  rw [hL106, w550090 hL82]
  push_cast at h2 ⊢
  linarith
end w752342
end w665436
end Arithmetic.LevelSeven
end
end

/- P.M21678 · DirectionalValuations.DirCondition -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w665436
namespace w752342
theorem w309283 (a: Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (a: Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [logLeNatAbs]
theorem w608338 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) :
    logLeNatAbs (x*y) = logLeNatAbs x+logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, w309283, w309283, w309283,
    toAdd_mul]
  rfl
theorem w181018 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) :
    logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_div, w309283, w309283, w309283,
    toAdd_div]
  rfl
theorem w533628 (x: Γ) (n: ℕ): logLeNatAbs (x^n) = n*logLeNatAbs x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, w309283]
    rfl
  | succ n ih =>
    by_cases hx: x = 0
    · subst hx
      simp [logLeNatAbs]
    · rw [pow_succ, w608338 (pow_ne_zero n hx) hx, ih]
      push_cast
      ring
theorem w461967 {x y: Γ} (hx: x ≠ 0) (h: x ≤ y): logLeNatAbs x ≤ logLeNatAbs y := by
  have hy: y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 hx) h).ne'
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [w309283, w309283]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := WithZero.coe_le_coe.1 h
  rcases Prod.Lex.le_iff.1 h' with h1 | h1
  · exact h1.le
  · exact h1.1.le
theorem w279221 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) :
    logLeNatAbs (max x y) = max (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (w461967 hx h)]
  · rw [max_eq_left h, max_eq_left (w461967 hy h)]
theorem w376389 {x y x' y' : Γ} (hx: (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy: (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ logLeNatAbs (max x y) = logLeNatAbs (max x' y') := by
  by_cases h0: x = 0
  · rw [h0, hx.1.1 h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  by_cases h1: y = 0
  · rw [h1, hy.1.1 h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have hL11: x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have hL17: y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.2 hL11) (le_max_left _ _)).ne'
  · rw [w279221 h0 h1, w279221 hL11 hL17, hx.2, hy.2]
theorem w686388 {ι: Type} (s: Finset ι) (f g: ι → Γ)
    (h: ∀ i, (f i = 0 ↔ g i = 0) ∧ logLeNatAbs (f i) = logLeNatAbs (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ logLeNatAbs (s.sup f) = logLeNatAbs (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact w376389 (h a) ih
theorem w726584 {x y x' y' : Γ} (hx: (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy: (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (x*y = 0 ↔ x' * y' = 0) ∧ logLeNatAbs (x*y) = logLeNatAbs (x' * y') := by
  by_cases h0: x = 0
  · rw [h0, hx.1.1 h0, zero_mul, zero_mul]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1: y = 0
  · rw [h1, hy.1.1 h1, mul_zero, mul_zero]
    exact ⟨Iff.rfl, rfl⟩
  have hL11: x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have hL17: y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero hL11 hL17), ?_⟩
  rw [w608338 h0 h1, w608338 hL11 hL17, hx.2, hy.2]
theorem w849524 {x y x' y' : Γ} (hx: (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy: (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ logLeNatAbs (x / y) = logLeNatAbs (x' / y') := by
  by_cases h0: x = 0
  · rw [h0, hx.1.1 h0, zero_div, zero_div]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1: y = 0
  · rw [h1, hy.1.1 h1, div_zero, div_zero]
    exact ⟨Iff.rfl, rfl⟩
  have hL11: x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have hL17: y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (div_ne_zero h0 h1) (div_ne_zero hL11 hL17), ?_⟩
  rw [w181018 h0 h1, w181018 hL11 hL17, hx.2, hy.2]
theorem w934893 {x x' : Γ} (hx: (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x') (n: ℕ) :
    (x^n = 0 ↔ x' ^ n = 0) ∧ logLeNatAbs (x^n) = logLeNatAbs (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact w726584 ih hx
theorem w010133 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (u: Fin 4 → F) (d: S.Dir) :
    (maxWronskianRatio D (S.w d) u = 0 ↔ maxWronskianRatio D S.finsuppStrictBound u = 0) ∧ logLeNatAbs (maxWronskianRatio D (S.w d) u) = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound u) := by
  have hw: ∀ g, (S.w d g = 0 ↔ S.finsuppStrictBound g = 0) ∧ logLeNatAbs (S.w d g) = logLeNatAbs (S.finsuppStrictBound g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩
  have hA: (maxCoordinateValuation (S.w d) u = 0 ↔ maxCoordinateValuation S.finsuppStrictBound u = 0) ∧ logLeNatAbs (maxCoordinateValuation (S.w d) u) = logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound u) :=
    w686388 _ _ _ fun i => hw (u i)
  unfold Arithmetic.LevelSeven.maxWronskianRatio Arithmetic.LevelSeven.pp
  exact w686388 _ _ _ fun c =>
    w849524 (hw _) (w934893 hA 2)
theorem w545497 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir) :
    logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = 14*logLeNatAbs (maxWronskianRatio D (S.w d) u) := by
  obtain ⟨hL, hu, hB, hF0, hF, -, hL15, -⟩ := hS
  have h1 := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have h0: dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u^14 := by
    unfold Arithmetic.LevelSeven.dEqAdd
    rw [dite_cond_eq_false (eq_false hL15)]
    show max (maxWronskianRatio D S.finsuppStrictBound u) (w114185 D S.finsuppStrictBound S.δ0 u)^14 = _
    rw [max_eq_left hL1]
  rw [h1, h0, w533628, (w010133 S u d).2]
  push_cast
  ring
theorem w412121 {γ: Γ} (h: logLeNatAbs γ < 0): γ < 1 := by
  by_cases h0: γ = 0
  · rw [h0]; exact zero_lt_one
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
    unfold logLeNatAbs at h
    rw [dif_neg h0, WithZero.unzero_coe] at h
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
    exact Prod.Lex.lt_iff.mpr (Or.inl h)
theorem w461694 {γ: Γ} (h0: γ ≠ 0) (h: γ < 1) (ho: primrecSucc γ = 0): logLeNatAbs γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold logLeNatAbs
  unfold primrecSucc at ho
  rw [dif_neg h0, WithZero.unzero_coe] at ho ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    simp at h2
    omega
theorem w740246 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) (d: S.Dir)
    (hd: pairedWronskianRatio D (S.w d) (toFunInvFun 0 u) < maxWronskianRatio D (S.w d) u) :
    maxWronskianRatio D (S.w d) u^6 *
        S.w d ((u 0+u 1) / u 3*jjImpl D (S.δ d) (u 1 / u 3) ((u 0+u 1) / u 3))^56 ≤
      dEqAdd D (S.w d) (S.δ d) u := by
  have hL0: ∀ i, u i ≠ 0 := hS.2.1.ne
  have hL34: toFunInvFun 0 u = u := by
    funext i
    simp [toFunInvFun]
  rw [hL34] at hd
  have hw0: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have h2: S.w d 2 < 1 := by
    apply w412121
    rw [S.size]
    have hL22: (2: F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (map_ne_zero _).mpr two_ne_zero
    exact w461694 ((map_ne_zero _).mpr hL22) hw0 (S.hPrimrecSuccEqZero 2)
  have hL196 := hS.1.2.1 K F D u hS.2.1 (S.w d) (S.δ d) (q d) h2 (S.ap d) (hS.2.2.2.2.1 d)
  rw [hL196.2.2 hd]
  have hw1: S.w d (u 1) ≠ 0 := (map_ne_zero _).mpr (hL0 1)
  have heq: ∀ i, S.w d (u i) = S.w d (u 1) := fun i => by
    have h := (w235001 hS d i 1).1
    rwa [map_div₀, div_eq_one_iff_eq hw1] at h
  have hnA: Arithmetic.FourTermSeventhPowers.maxCoordinateValuation (S.w d) u = S.w d (u 1) := by
    unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
    simp_rw [heq]
    exact Finset.sup_const Finset.univ_nonempty _
  have hL51: Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio (S.w d) u = 1 := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [heq 0, heq 2, heq 3, max_self, min_self, hnA, div_self hw1]
  have hlt: S.w d ((u 0+u 1) / u 3) < 1 :=
    w412121 (w235001 hS d 0 1).2
  have h3: S.w d (u 0+u 1) < S.w d (u 3) := by
    have e: u 0+u 1 = (u 0+u 1) / u 3*u 3 := (div_mul_cancel₀ _ (hL0 3)).symm
    rw [e, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr ((map_ne_zero _).mpr (hL0 3))) hlt
  have hL111: Arithmetic.LevelSeven.CondSuccCondition D (S.w d) u := ⟨hd, heq 3 ▸ h3, h3⟩
  have hjs: Arithmetic.LevelSeven.maxNonnegative D (S.w d) (S.δ d) u =
      S.w d ((u 0+u 1) / u 3*jjImpl D (S.δ d) (u 1 / u 3) ((u 0+u 1) / u 3))^7 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_pos hL111]
    have e: (∏ i, u i)*Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u^7 =
        ((u 0+u 1) / u 3*jjImpl D (S.δ d) (u 1 / u 3) ((u 0+u 1) / u 3))^7 *
          (u 0 / u 1*(u 2 / u 1)*(u 3 / u 1) / u 1^3) := by
      unfold Arithmetic.LevelSeven.nonnegativeMaxNonnegative
      rw [Fin.prod_univ_four]
      field_simp [hL0 0, hL0 1, hL0 2, hL0 3]
    rw [e, map_mul, map_div₀, map_mul, map_mul, (w235001 hS d 0 1).1,
      (w235001 hS d 2 1).1, (w235001 hS d 3 1).1, map_pow,
      map_pow (S.w d) (u 1) 3, hnA, one_mul, one_mul,
      mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero 3 hw1), mul_one]
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  rw [hL51, hjs, one_mul]
  refine le_trans (le_of_eq ?_) (le_max_of_le_right (le_max_left _ _))
  rw [← pow_mul]
theorem w835186 (x: Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x: Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      primrecSucc (x: Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [logLeNatAbs, primrecSucc]
theorem w838672 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b ∧ primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [w835186, toAdd_mul, ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩
theorem w976364: logLeNatAbs (1: Γ) = 0 ∧ primrecSucc (1: Γ) = 0 := by
  have h := w835186 1
  simpa using h
theorem w480006 {a: Γ} (ha: a ≠ 0) (n: ℕ) :
    logLeNatAbs (a^n) = n*logLeNatAbs a ∧ primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero => simpa using w976364
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := w838672 (pow_ne_zero n ha) ha
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring
theorem w145440 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h1: logLeNatAbs a = logLeNatAbs b)
    (h2: primrecSucc a = primrecSucc b): a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [(w835186 x).1, (w835186 y).1] at h1
  rw [(w835186 x).2, (w835186 y).2, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2
theorem w135411 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ) (d: S.Dir)
    (hd: pairedWronskianRatio D (S.w d) (toFunInvFun 0 u) < maxWronskianRatio D (S.w d) u)
    (hF: primrecSucc (maxWronskianRatio D (S.w d) u) = 7*(primrecSucc (S.w d (subringIdentity D (u 1 / u 3)))+2*min 0 (primrecSucc (S.w d τ)))) :
    0 < primrecSucc (S.w d τ) := by
  by_contra hL231
  have hneg := not_lt.mp hL231
  have hu: SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨hom, hlt, hτ1, hτ2⟩ := hτ
  have hL3: τ ≠ 0 := by
    intro h
    rw [h, map_zero] at hτ1
    exact zero_ne_one hτ1
  have hL146: logLeNatAbs (S.w d τ) = 0 := by rw [S.size, hτ1]; exact w976364.1
  have hL10: S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr hL3
  have hL18: S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have hL14: logLeNatAbs (S.w d (τ^2)) = 0 := by
    rw [map_pow, (w480006 hL10 2).1, hL146, mul_zero]
  have hA := w034906 S d hlt (pow_ne_zero 2 hL3) hL14
  have hc: S.w d (subringIdentity D (u 2 / u 3)) = S.w d (subringIdentity D (u 1 / u 3))*S.w d τ^2 := by
    have e: subringIdentity D (u 2 / u 3) =
        (subringIdentity D (u 2 / u 3) - τ^2*subringIdentity D (u 1 / u 3))+subringIdentity D (u 1 / u 3)*τ^2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ hA, map_mul, map_pow]
  have hc0: S.w d (subringIdentity D (u 1 / u 3))*S.w d τ^2 ≠ 0 := mul_ne_zero hL18 (pow_ne_zero 2 hL10)
  obtain ⟨-, hC⟩ := w287452 hS ⟨hom, hlt, hτ1, hτ2⟩
  obtain ⟨hL71, w299217⟩ := hC d
  have hL210: min 0 (primrecSucc (S.w d τ)) = primrecSucc (S.w d τ) := min_eq_right hneg
  rw [hL210] at hF
  have hE: maxWronskianRatio D (S.w d) u = S.w d (subringIdentity D (u 2 / u 3))^7 := by
    rw [hc]
    apply w145440 hL71 (pow_ne_zero 7 hc0)
    · rw [w299217, (w480006 hc0 7).1, (w838672 hL18 (pow_ne_zero 2 hL10)).1,
        (w480006 hL10 2).1, hL146]
      push_cast
      ring
    · rw [hF, (w480006 hc0 7).2, (w838672 hL18 (pow_ne_zero 2 hL10)).2,
        (w480006 hL10 2).2]
      push_cast
      ring
  have hu3: S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hui: ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    have h1 := (w235001 hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq hu3] at h1
    exact h1
  have hnA: maxCoordinateValuation (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hui i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hpp: pp D (S.w d) u 2 3 = maxWronskianRatio D (S.w d) u := by
    rw [hE, pp, hnA, map_mul, map_mul, map_pow, hui 2, div_eq_iff (pow_ne_zero 2 hu3), sq]
    exact mul_comm _ _
  have hL34: toFunInvFun 0 u = u := by
    funext i
    simp [toFunInvFun]
  rw [hL34] at hd
  have hle: maxWronskianRatio D (S.w d) u ≤ pairedWronskianRatio D (S.w d) u := by
    rw [← hpp]
    exact le_max_right _ _
  exact absurd hd (not_lt.mpr hle)
theorem w515714 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ δ' : F → F) (φ g h: F) (h2: (2: F) ≠ 0) (hg: g ≠ 0) (hh: h ≠ 0)
    (hbg: w (δ' g - δ g - φ*D g) ≤ w 2*w g) (hL239: w (δ' h - δ h - φ*D h) ≤ w 2*w h) :
    w (jjImpl D δ' g h - jjImpl D δ g h) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := by
  have key: jjImpl D δ' g h - jjImpl D δ g h =
      (δ' g - δ g - φ*D g) / (2*g)*subringIdentity D h - (δ' h - δ h - φ*D h) / (2*h)*subringIdentity D g := by
    simp only [jjImpl, symbol, subringIdentity]
    field_simp
    ring
  have hA: w ((δ' g - δ g - φ*D g) / (2*g)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' g - δ g - φ*D g)*w ((2*g)⁻¹) ≤ w (2*g)*w ((2*g)⁻¹) := by
          rw [map_mul w (2: F) g]
          exact mul_le_mul_of_nonneg_right hbg zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hg), map_one]
  have hB: w ((δ' h - δ h - φ*D h) / (2*h)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' h - δ h - φ*D h)*w ((2*h)⁻¹) ≤ w (2*h)*w ((2*h)⁻¹) := by
          rw [map_mul w (2: F) h]
          exact mul_le_mul_of_nonneg_right hL239 zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hh), map_one]
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hA).trans (le_max_right _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hB).trans (le_max_left _ _)
theorem w458987 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g h: F): jjImpl D δ (-g) (-h) = jjImpl D (fun x => -δ (-x)) g h := by
  simp only [jjImpl, symbol, map_neg, neg_mul_neg]
  ring
theorem w051932 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hA: IsHomogeneousSubalgebraCondition 2 w δ) (g: F) :
    w (-δ (-g) - δ g - 0*g) ≤ w 2*w g := by
  have h0: δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have := hA.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  have e: -δ (-g) - δ g - 0*g = 0 - δ g - δ (-g) := by ring
  rw [e]
  simpa using this
theorem w340033 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {τ: F} (hτ: w224903 u S τ) :
    S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
  have e: subringIdentity D (u 2 / u 3) =
      (subringIdentity D (u 2 / u 3) - τ^2*subringIdentity D (u 1 / u 3))+τ^2*subringIdentity D (u 1 / u 3) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le hτ.2.1.le ?_)
  rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
theorem w880203 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hO: ArithmeticLevelSevenCondition w u) (j: Fin 4): w (u j) = maxCoordinateValuation w u := by
  obtain ⟨i0, -, w802658⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have e: maxCoordinateValuation w u = w (u i0) := w802658
  have hlt: w (u j+u i0) < w (u i0) := e ▸ hO j i0
  have: u j = -u i0+(u j+u i0) := by ring
  rw [e, this, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]),
    Valuation.map_neg]
theorem w995160 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) :
    S.finsuppStrictBound (jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ∧
      ∀ d, S.finsuppStrictBound (jjImpl D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := id hS
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2: (2: F) ≠ 0 := two_ne_zero
  have ha: u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have hb: u 2 / u 3 ≠ 0 := div_ne_zero (hu.ne 2) (hu.ne 3)
  have hL69: S.finsuppStrictBound ((2: ℕ): F) = S.finsuppStrictBound 2 := by norm_num
  have hba := w340033 hτ
  have hnA := w880203 S.finsuppStrictBound u hO
  have hjk: S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3))^7 ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^7 := by
    have h1: matrixIdentityEqToP D S.finsuppStrictBound S.δ0 u ≤ w114185 D S.finsuppStrictBound S.δ0 u := by
      unfold w114185
      have := Finset.le_sup (f := fun k: Fin 4 => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ 0)
      simpa using this
    have h3 := h1.trans hL1
    rw [(w287452 hS hτ).1] at h3
    have hn: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
      rw [← hnA 0]
      exact (map_ne_zero _).mpr (hu.ne 0)
    have e: matrixIdentityEqToP D S.finsuppStrictBound S.δ0 u = S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3))^7 := by
      unfold matrixIdentityEqToP
      rw [map_mul, map_prod, Fin.prod_univ_four, hnA 0, hnA 1, hnA 2, hnA 3, map_pow,
        show maxCoordinateValuation S.finsuppStrictBound u*maxCoordinateValuation S.finsuppStrictBound u*maxCoordinateValuation S.finsuppStrictBound u*maxCoordinateValuation S.finsuppStrictBound u = maxCoordinateValuation S.finsuppStrictBound u^4 by
          simp only [pow_succ, pow_zero, one_mul]]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hn)
    rwa [e] at h3
  have hj1: S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) :=
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hjk
  have hmax: max (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) =
      S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := max_eq_left hba
  have hL16: S.finsuppStrictBound (jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    rw [neg_div, neg_div, w458987]
    have hd := w515714 D S.finsuppStrictBound S.δ0 (fun x => -S.δ0 (-x)) 0 (u 1 / u 3) (u 2 / u 3)
      h2 ha hb (by have := w051932 S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity (u 1 / u 3); simpa using this)
      (by have := w051932 S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity (u 2 / u 3); simpa using this)
    rw [hmax] at hd
    have e: jjImpl D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) =
        (jjImpl D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) - jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) +
          jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hd hj1)
  refine ⟨hL16, fun d => ?_⟩
  obtain ⟨φ, hφ⟩ := S.compat d
  have hd := w515714 D S.finsuppStrictBound S.δ0 (S.δ d) φ (-u 1 / u 3) (-u 2 / u 3) h2
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3))
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3))
    (by rw [← hL69]; exact hφ _) (by rw [← hL69]; exact hφ _)
  have hom: ∀ i, subringIdentity D (-u i / u 3) = subringIdentity D (u i / u 3) := by
    intro i
    simp only [subringIdentity, neg_div, map_neg, div_neg, neg_neg]
  rw [hom, hom, hmax] at hd
  have e: jjImpl D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) =
      (jjImpl D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) - jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) +
        jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hd hL16)
theorem w644609 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hA: S.finsuppStrictBound (prodMemF D S.δ0 q0 u)^7 < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^14)
    (hj: S.finsuppStrictBound (jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (d: S.Dir) :
    S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := by
  obtain ⟨hL, hu, hB, hF0, hL9, -⟩ := hS
  have hU := hL.1.2.2.2
  have h3: u 3 ≠ 0 := hu.ne 3
  have hg: -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have hg' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) h3
  have key := hU K F D u hu S q0 q hB hF0 hL9 d _ _ hg hg'
  have hom: ∀ x: F, subringIdentity D (-x) = subringIdentity D x := by
    intro x
    simp only [subringIdentity, map_neg, neg_div_neg_eq]
  set A := S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) with w948971
  have hL16: A ≠ 0 := (map_ne_zero _).mpr hτ.1
  have hL285: 0 < A^2 := pow_pos (zero_lt_iff.mpr hL16) 2
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL112: S.finsuppStrictBound (τ^2*subringIdentity D (u 1 / u 3)) = A := by
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hc: S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) = A := by
    rw [← hL112]
    exact Valuation.map_eq_of_sub_lt _ (by rw [hL112]; exact hτ.2.1)
  have hsize: size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ A := by
    unfold size
    refine max_le hj (max_le ?_ ?_)
    · rw [neg_div, hom]
    · rw [neg_div, hom, hc]
  have hdiff: S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u) < A^2 := by
    refine lt_of_le_of_lt key ?_
    calc S.finsuppStrictBound 2*size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3)^2 ≤ S.finsuppStrictBound 2*A^2 :=
          by gcongr
      _ < A^2 := mul_lt_of_lt_one_left hL285 h2
  have hA2: S.finsuppStrictBound (prodMemF D S.δ0 q0 u) < A^2 := by
    by_contra hL242
    have hcon := not_lt.mp hL242
    have h7: A^14 ≤ S.finsuppStrictBound (prodMemF D S.δ0 q0 u)^7 := by
      calc A^14 = (A^2)^7 := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_left' hcon 7
    exact absurd hA (not_lt.mpr h7)
  have hsplit: prodMemF D (S.δ d) (q d) u =
      (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u)+prodMemF D S.δ0 q0 u := by ring
  rw [hsplit]
  exact Valuation.map_add_lt _ hdiff hA2
theorem w984817 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ < 0): γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key: toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0: ℝ), (0: ℤ)) := by
    rw [Prod.Lex.lt_iff]
    left
    exact hl
  exact key
theorem w462259 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0) (ho: 0 < primrecSucc γ): γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key: toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0: ℝ), (0: ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0: ℤ); omega⟩
  exact key
theorem w204805 (x y: Γ) (h: x^2 = y^2): x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))
theorem w819551 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ) (d: S.Dir)
    (hL10: 0 < primrecSucc (S.w d τ)) (hH: S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2)
    (hj: S.finsuppStrictBound (jjImpl D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) :
    S.w d ((u 0+u 1) / u 3*jjImpl D (S.δ d) (-u 1 / u 3) ((u 0+u 1) / u 3)) =
      S.w d (τ*subringIdentity D (u 1 / u 3)) := by
  have hu := hS.2.1
  have hL72 := hS.1.1.2.1
  have hL9 := hS.2.2.2.2.1 d
  have hCF: CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h3: u 3 ≠ 0 := hu.ne 3
  have hL78: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have hL55: (u 0+u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp
    linear_combination hL78
  have hL86: 1+(u 0+u 1) / u 3 = -u 2 / u 3 := by
    rw [hL55, neg_div]
    ring
  have hom: ∀ x: F, subringIdentity D (-x) = subringIdentity D x := by
    intro x
    simp only [subringIdentity, map_neg, neg_div_neg_eq]
  have hL3: τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hL14: logLeNatAbs (S.w d (τ^2)) = 0 := by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [logLeNatAbs]
    rfl
  have hL226: D ((u 0+u 1) / u 3) = -(u 2 / u 3)*subringIdentity D (u 2 / u 3) := by
    have h2' : u 2 ≠ 0 := hu.ne 2
    rw [hL55, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, subringIdentity]
    field_simp
  set v := S.w d with w573381
  set δ := S.δ d with hδ
  set Q := q d with hQ
  set g := -u 1 / u 3 with w799495
  set h := (u 0+u 1) / u 3 with w730680
  set a := subringIdentity D (u 1 / u 3) with w692773
  set c := subringIdentity D (u 2 / u 3) with w839225
  have hga: subringIdentity D g = a := by rw [w799495, neg_div, hom]
  have hg0: g ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have hL4: h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have ha0: a ≠ 0 := hτ.1
  have hL203: v a ≠ 0 := (map_ne_zero _).mpr ha0
  have hL23: S.finsuppStrictBound a ≠ 0 := (map_ne_zero _).mpr ha0
  have hL139: v τ ≠ 0 := (map_ne_zero _).mpr hL3
  have tr: ∀ x: F, S.finsuppStrictBound x < S.finsuppStrictBound (a^2) → v x < v (a^2*τ^2) :=
    fun x hx => w034906 S d hx (pow_ne_zero 2 hL3) hL14
  have hL88: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have w254570: v 2 < 1 := by
    have := w034906 S d (x := 2) (y := 1) (z := 1) (by rw [map_one]; exact hL88)
      one_ne_zero (by rw [map_one]; simp [logLeNatAbs]; rfl)
    rwa [mul_one, map_one] at this
  have hL177 := (w235001 hS d 0 1).2
  have hL62: v (u 2 / u 3) = 1 := (w235001 hS d 2 3).1
  have hL263: v h < 1 := w984817 _ ((map_ne_zero _).mpr hL4) hL177
  have hL90: S.finsuppStrictBound h < 1 := w984817 _ ((map_ne_zero _).mpr hL4)
    (by rw [← S.size d]; exact hL177)
  have hL129: v (1+h) = 1 := by rw [hL86, neg_div, Valuation.map_neg, hL62]
  have hL56: v τ < 1 :=
    w462259 _ hL139 (by rw [w573381, S.size, hτ.2.2.1]; simp [logLeNatAbs]; rfl) hL10
  have hlt := w034906 S d hτ.2.1 (pow_ne_zero 2 hL3) hL14
  have hc: v c = v (a*τ^2) := by
    apply Valuation.map_eq_of_sub_lt
    rw [show c - a*τ^2 = c - τ^2*a by ring]
    exact hlt
  have hL103: D h = -(u 2 / u 3)*c := hL226
  have hL99: v (D h) = v (a*τ^2) := by
    rw [hL103, map_mul, Valuation.map_neg, hL62, one_mul, hc]
  have L := (hL72 K F D u hu v δ Q w254570 (S.ap d) hL9 g h g hg0 hL4 hg0).2.2.2 hL263.le hL129
  rw [hga] at L
  set E := (1+h)^2*natDegreeIdentity D δ Q g (1+h) - h^2*natDegreeIdentity D δ Q g h - h*a*(subringIdentity D h - a)
    with w730890
  have hL227: natDegreeIdentity D δ Q g (1+h) = prodMemF D δ Q u := by
    rw [hL86]
    rfl
  have key: (h*jjImpl D δ g h)^2 = -(a*D h)+((1+h)^2*prodMemF D δ Q u + -E+h*a^2 +
      -(Q g / g^2*D h^2) + -(Q h*a^2) + -(a*h*D h)) := by
    rw [w730890, hL227]
    have hL76: subringIdentity D h = D h / h := rfl
    simp only [natDegreeIdentity, hga, hL76]
    field_simp
    ring
  set T := v (a^2*τ^2) with hT
  have hM: v (-(a*D h)) = T := by
    rw [Valuation.map_neg, map_mul, hL99, hT, map_mul, map_mul, map_pow, map_pow, pow_two (v a),
      mul_assoc]
  have hL102: 0 < S.finsuppStrictBound (a^2) := by
    rw [map_pow]
    exact pow_pos (zero_lt_iff.mpr hL23) 2
  have w747348: v ((1+h)^2*prodMemF D δ Q u) < T := by
    rw [map_mul, map_pow, hL129, one_pow, one_mul]
    exact tr _ (by rw [map_pow]; exact hH)
  have hL101: v (-E) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt L ?_
    rcases max_choice (v (jjImpl D δ g (1+h))) (v a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two]
      have hj' : S.finsuppStrictBound (jjImpl D δ g (1+h)) ≤ S.finsuppStrictBound a := by rw [hL86]; exact hj
      calc S.finsuppStrictBound 2*S.finsuppStrictBound (jjImpl D δ g (1+h))*S.finsuppStrictBound a ≤ S.finsuppStrictBound 2*S.finsuppStrictBound a*S.finsuppStrictBound a := by gcongr
        _ = S.finsuppStrictBound 2*(S.finsuppStrictBound a*S.finsuppStrictBound a) := mul_assoc _ _ _
        _ < S.finsuppStrictBound a*S.finsuppStrictBound a :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero hL23 hL23)) hL88
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two, mul_assoc]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero hL23 hL23)) hL88
  have hL233: v (h*a^2) < T := by
    apply tr
    rw [map_mul]
    exact mul_lt_of_lt_one_left hL102 hL90
  have hL270: v (-(Q g / g^2*D h^2)) < T := by
    rw [Valuation.map_neg, map_mul, map_div₀, map_pow, map_pow, hL99]
    have hq: v (Q g) / v g^2 ≤ 1 := by
      have hg2: 0 < v g^2 := pow_pos (zero_lt_iff.mpr ((map_ne_zero _).mpr hg0)) 2
      rw [div_le_one₀ hg2]
      exact hL9.bound g
    have hL32: v (a*τ^2)^2 < T := by
      rw [hT, map_mul, map_mul, map_pow, map_pow, mul_pow, ← pow_mul]
      have hpos: 0 < v a^2*v τ^2 :=
        zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 hL203) (pow_ne_zero 2 hL139))
      have hL31: v τ^2 < 1 := pow_lt_one₀ zero_le hL56 two_ne_zero
      calc v a^2*v τ^(2*2) = v τ^2*(v a^2*v τ^2) := by
            rw [pow_mul, pow_two (v τ^2)]; ac_rfl
        _ < v a^2*v τ^2 := mul_lt_of_lt_one_left hpos hL31
    calc v (Q g) / v g^2*v (a*τ^2)^2 ≤ 1*v (a*τ^2)^2 := by gcongr
      _ = v (a*τ^2)^2 := one_mul _
      _ < T := hL32
  have hL272: S.finsuppStrictBound (h^2*a^2) < S.finsuppStrictBound (a^2) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left hL102 (by rw [map_pow]; exact pow_lt_one₀ zero_le hL90 two_ne_zero)
  have hL252: v (-(Q h*a^2)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ hL272)
    rw [map_mul, map_mul, map_pow]
    gcongr
    rw [map_pow]
    exact hL9.bound h
  have hL225: v (-(a*h*D h)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ (by rw [map_mul]; exact mul_lt_of_lt_one_left hL102 hL90))
    rw [map_mul, map_mul, hL99, map_mul, map_mul, map_pow, map_pow]
    have hL31: v τ^2 ≤ 1 := (pow_lt_one₀ zero_le hL56 two_ne_zero).le
    calc v a*v h*(v a*v τ^2) ≤ v a*v h*(v a*1) := by gcongr
      _ = v h*v a^2 := by rw [mul_one, pow_two]; ac_rfl
  have hB: v ((1+h)^2*prodMemF D δ Q u + -E+h*a^2 + -(Q g / g^2*D h^2) +
      -(Q h*a^2) + -(a*h*D h)) < T :=
    v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt w747348 hL101) hL233) hL270) hL252) hL225
  have hsq: v (h*jjImpl D δ g h)^2 = v (τ*a)^2 := by
    rw [← map_pow, key, Valuation.map_add_eq_of_lt_left _ (by rw [hM]; exact hB), hM, hT,
      ← map_pow]
    congr 1
    ring
  exact w204805 _ _ hsq
theorem w995341 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0) (ho: 0 < primrecSucc γ): γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key: toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0: ℝ), (0: ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0: ℤ); omega⟩
  exact key
theorem w338946 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ) (d: S.Dir)
    (hL10: 0 < primrecSucc (S.w d τ))
    (hI: S.w d ((u 0+u 1) / u 3*jjImpl D (S.δ d) (-u 1 / u 3) ((u 0+u 1) / u 3)) =
      S.w d (τ*subringIdentity D (u 1 / u 3))) :
    S.w d ((u 0+u 1) / u 3*jjImpl D (S.δ d) (u 1 / u 3) ((u 0+u 1) / u 3)) =
      S.w d (τ*subringIdentity D (u 1 / u 3)) := by
  have hu := hS.2.1
  have hA: IsHomogeneousSubalgebraCondition 2 (S.w d) (S.δ d) := S.ap d
  have hCF: CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h2: (2: F) ≠ 0 := two_ne_zero
  have hL62: S.w d (u 2 / u 3) = 1 := (w235001 hS d 2 3).1
  have hL78: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have hL55: (u 0+u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp [hu.ne 3]
    linear_combination hL78
  rw [neg_div] at hI
  set v := S.w d with w573381
  set δ := S.δ d with hδ
  set g := u 1 / u 3 with hg
  set h := (u 0+u 1) / u 3 with hh
  have hg0: g ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have hL4: h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have hL98: δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have hsum: v (δ g+δ (-g)) ≤ v 2*v g := by
    have := hA.add g (-g)
    rw [add_neg_cancel, hL98, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    calc v (δ g+δ (-g)) = v (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := this
  have w759487: h*jjImpl D δ g h - h*jjImpl D δ (-g) h = (δ g+δ (-g))*D h / (2*g) := by
    simp only [jjImpl, symbol, map_neg]
    field_simp
    ring
  have hL103: v (D h) = v (subringIdentity D (u 2 / u 3)) := by
    rw [hL55, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Valuation.map_neg, subringIdentity,
      map_div₀ v, hL62, div_one]
  have hdiff: v (h*jjImpl D δ g h - h*jjImpl D δ (-g) h) ≤ v (subringIdentity D (u 2 / u 3)) := by
    rw [w759487, ← hL103, map_div₀, map_mul, map_mul]
    have hL0: v 2*v g ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr h2)
      ((map_ne_zero _).mpr hg0)
    rw [div_le_iff₀ (zero_lt_iff.mpr hL0), mul_comm (v (D h))]
    exact mul_le_mul_of_nonneg_right hsum zero_le
  have hL3: τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hlt := w034906 S d hτ.2.1 (pow_ne_zero 2 hL3) (by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [logLeNatAbs]
    rfl)
  have hc: v (subringIdentity D (u 2 / u 3)) = v (subringIdentity D g*τ^2) := by
    apply Valuation.map_eq_of_sub_lt
    calc v (subringIdentity D (u 2 / u 3) - subringIdentity D g*τ^2) = v (subringIdentity D (u 2 / u 3) - τ^2*subringIdentity D g) := by
          rw [mul_comm (subringIdentity D g)]
      _ < _ := hlt
  have hL56: v τ < 1 := w995341 _ ((map_ne_zero _).mpr hL3)
    (by rw [w573381, S.size, hτ.2.2.1]; simp [logLeNatAbs]; rfl) hL10
  have ha0: v (subringIdentity D g) ≠ 0 := (map_ne_zero _).mpr hτ.1
  have hL217: v τ ≠ 0 := (map_ne_zero _).mpr hL3
  have hL28: v (subringIdentity D g*τ^2) < v (τ*subringIdentity D g) := by
    rw [map_mul, map_mul, map_pow, pow_two]
    calc v (subringIdentity D g)*(v τ*v τ) = v τ*(v τ*v (subringIdentity D g)) := by
          rw [mul_comm, mul_assoc]
      _ < 1*(v τ*v (subringIdentity D g)) :=
          mul_lt_mul_of_pos_right hL56 (zero_lt_iff.mpr (mul_ne_zero hL217 ha0))
      _ = v τ*v (subringIdentity D g) := one_mul _
  rw [← hI]
  apply Valuation.map_eq_of_sub_lt
  rw [hI]
  exact lt_of_le_of_lt (hdiff.trans hc.le) hL28
theorem w964024 (x: Γ) (hx: x ≠ 0) :
    ∃ (r: ℝ) (n: ℤ),
      x = ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  exact ⟨(ofLex (Multiplicative.toAdd y)).1, (ofLex (Multiplicative.toAdd y)).2, rfl⟩
theorem w554795 (r: ℝ) (n: ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) = r := by
  simp [logLeNatAbs]
theorem w807267 (r: ℝ) (n: ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) = -n := by
  simp [primrecSucc]
theorem w364397 (a b: ℝ) (m k: ℤ) :
    ((Multiplicative.ofAdd (toLex (a, m)): Multiplicative (ℝ ×ₗ ℤ)): Γ) *
        ((Multiplicative.ofAdd (toLex (b, k)): Multiplicative (ℝ ×ₗ ℤ)): Γ) =
      ((Multiplicative.ofAdd (toLex (a+b, m+k)): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  rfl
theorem w068947 (x y: Γ) (hx: x ≠ 0) (hy: y ≠ 0) :
    logLeNatAbs (x*y) = logLeNatAbs x+logLeNatAbs y ∧ primrecSucc (x*y) = primrecSucc x+primrecSucc y := by
  obtain ⟨a, m, rfl⟩ := w964024 x hx
  obtain ⟨b, k, rfl⟩ := w964024 y hy
  rw [w364397]
  constructor
  · simp only [w554795]
  · simp only [w807267]
    ring
theorem w382243 (x: Γ) (hx: x ≠ 0) (n: ℕ) :
    logLeNatAbs (x^n) = n*logLeNatAbs x ∧ primrecSucc (x^n) = n*primrecSucc x := by
  induction n with
  | zero =>
    have h1: (1: Γ) = ((Multiplicative.ofAdd (toLex ((0: ℝ), (0: ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)): Γ) := rfl
    simp only [pow_zero, h1, w554795, w807267]
    simp
  | succ n ih =>
    rw [pow_succ, (w068947 _ _ (pow_ne_zero _ hx) hx).1,
      (w068947 _ _ (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring
theorem w542539 (x y: Γ) (hx: x ≠ 0) (h: x ≤ y) (hl: logLeNatAbs x = logLeNatAbs y) :
    y ≠ 0 ∧ primrecSucc y ≤ primrecSucc x := by
  have hy: y ≠ 0 := ne_of_gt ((zero_lt_iff.mpr hx).trans_le h)
  refine ⟨hy, ?_⟩
  obtain ⟨a, m, rfl⟩ := w964024 x hx
  obtain ⟨b, k, rfl⟩ := w964024 y hy
  simp only [w554795] at hl
  simp only [w807267]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | h
  · exact absurd hl (ne_of_lt h)
  · simp only at h
    omega
theorem w519267 (e t α R: Γ) (he: e ≠ 0) (ht: t ≠ 0) (hα: α ≠ 0)
    (hX: e^6*(t*α)^56 ≤ R) (hR: logLeNatAbs R = 14*logLeNatAbs e) (hL219: logLeNatAbs e = 7*logLeNatAbs α)
    (hL92: logLeNatAbs t = 0) (hL19: primrecSucc e = 7*primrecSucc α) :
    primrecSucc R ≤ 14*primrecSucc e+56*primrecSucc t := by
  have hL39: t*α ≠ 0 := mul_ne_zero ht hα
  have h1 := w068947 t α ht hα
  have h2 := w382243 e he 6
  have h3 := w382243 (t*α) hL39 56
  have h4 := w068947 (e^6) ((t*α)^56) (pow_ne_zero _ he) (pow_ne_zero _ hL39)
  have hY: e^6*(t*α)^56 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hL39)
  have hl: logLeNatAbs (e^6*(t*α)^56) = logLeNatAbs R := by
    rw [h4.1, h2.1, h3.1, h1.1, hR, hL219, hL92]
    push_cast
    ring
  have h5 := (w542539 _ _ hY hX hl).2
  rw [h4.2, h2.2, h3.2, h1.2] at h5
  push_cast at h5
  omega
end w752342
theorem w299892 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir)
    (hd: pairedWronskianRatio D (S.w d) (toFunInvFun 0 u) < maxWronskianRatio D (S.w d) u) :
    v739766 u S d ≤ 14*primrecSucc (maxWronskianRatio D (S.w d) u)+56*w882494 S τ d := by
  open w752342 in
  obtain ⟨hL107, hL66⟩ := w287452 hS hτ
  have hL16 := w617096 hS
  rw [max_eq_left hL1, hL107, ← pow_mul] at hL16
  obtain ⟨hj0, hL201⟩ := w752342.w995160 hS hτ hL1
  have hH := w752342.w644609 hS hτ hL16 hj0 d
  have hL9 := w058443 hS hτ d
  have hL10 := w752342.w135411 hS hτ d hd hL9
  have hI := w752342.w819551 hS hτ d hL10 hH (hL201 d)
  have hJ2 := w752342.w338946 hS hτ d hL10 hI
  have hE := w752342.w740246 hS d hd
  rw [hJ2, map_mul] at hE
  have hD := w752342.w545497 hS hL1 d
  obtain ⟨hL0, hlg⟩ := hL66 d
  have hL3: τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hL8: S.w d τ ≠ 0 := (map_ne_zero _).mpr hL3
  have hα: S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (map_ne_zero _).mpr hτ.1
  have hL92: logLeNatAbs (S.w d τ) = 0 := by
    rw [S.size, hτ.2.2.1]
    simp [logLeNatAbs]
    rfl
  have hL19: primrecSucc (maxWronskianRatio D (S.w d) u) = 7*primrecSucc (S.w d (subringIdentity D (u 1 / u 3))) := by
    rw [hL9, min_eq_left hL10.le]
    ring
  have hk := w752342.w519267 _ _ _ _ hL0 hL8 hα hE hD hlg hL92 hL19
  have hL299: primrecSucc (S.w d τ) ≤ w882494 S τ d := le_max_of_le_left (le_max_right _ _)
  show primrecSucc (dEqAdd D (S.w d) (S.δ d) u) ≤ _
  omega
theorem w589848 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) :
    x ≤ y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y ≤ primrecSucc x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, dif_neg hx, dif_neg hy, WithZero.unzero_coe, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff, neg_le_neg_iff]
theorem w574241 {x y: Γ} (hy: y ≠ 0) (h: logLeNatAbs x < logLeNatAbs y): x < y := by
  by_cases hx: x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  refine not_le.mp fun hle => ?_
  rcases (w589848 hy hx).mp hle with h' | ⟨h', _⟩ <;> linarith
theorem w885938 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) (hle: x ≤ y) (h: logLeNatAbs x = logLeNatAbs y) :
    primrecSucc y ≤ primrecSucc x := by
  rcases (w589848 hx hy).mp hle with h' | ⟨_, h'⟩
  · linarith
  · exact h'
theorem w817129 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) :
    logLeNatAbs (x*y) = logLeNatAbs x+logLeNatAbs y ∧ primrecSucc (x*y) = primrecSucc x+primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  have hxy: ((a: Γ)*(b: Γ)) ≠ 0 := mul_ne_zero hx hy
  rw [← WithZero.coe_mul] at hxy ⊢
  simp only [logLeNatAbs, primrecSucc, dif_neg hx, dif_neg hy, dif_neg hxy, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2+(ofLex (Multiplicative.toAdd b)).2) = _
    ring
theorem w604711: logLeNatAbs (1: Γ) = 0 ∧ primrecSucc (1: Γ) = 0 := by
  have h: (1: Γ) ≠ 0 := one_ne_zero
  simp only [logLeNatAbs, primrecSucc, dif_neg h]
  constructor <;> rfl
theorem w445395 {x: Γ} (hx: x ≠ 0) (n: ℕ) :
    logLeNatAbs (x^n) = n*logLeNatAbs x ∧ primrecSucc (x^n) = n*primrecSucc x := by
  induction n with
  | zero => simpa using w604711
  | succ n ih =>
    rw [pow_succ, (w817129 (pow_ne_zero n hx) hx).1,
      (w817129 (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast; constructor <;> ring
theorem w300090 {x: Γ} (hx: x ≠ 0): logLeNatAbs x⁻¹ = -logLeNatAbs x ∧ primrecSucc x⁻¹ = -primrecSucc x := by
  have h := w817129 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, w604711.1, w604711.2] at h
  constructor <;> linarith [h.1, h.2]
theorem w376490 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {g h: F} (hgh: S.finsuppStrictBound g < S.finsuppStrictBound h): S.w d g < S.w d h := by
  have hh: h ≠ 0 := by rintro rfl; simp at hgh
  have hL64: S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg: g = 0
  · subst hg; simpa [zero_lt_iff] using hL64
  apply w574241 hL64
  rw [S.size, S.size]
  have hg0: S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0: S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((w589848 h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]⟩
theorem w977660 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {g h: F} (hgh: S.finsuppStrictBound (g - h) < S.finsuppStrictBound h): S.w d g = S.w d h := by
  have := w376490 S d hgh
  have e: g = h+(g - h) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ this]
theorem w133312 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) :
    (∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) ∧ (∀ d i, S.w d (u i) = maxCoordinateValuation (S.w d) u) ∧
      ∀ d i j, S.w d (u i+u j) < S.w d (u j) := by
  have hO: ArithmeticLevelSevenCondition S.finsuppStrictBound u := hS.2.2.2.2.2.2.2
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.finsuppStrictBound (u i))
  have hnA: maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u k) := hk
  have h0: ∀ i, S.finsuppStrictBound (u i) = S.finsuppStrictBound (u k) := by
    intro i
    have h1: S.finsuppStrictBound (u i+u k) < S.finsuppStrictBound (u k) := by rw [← hnA]; exact hO i k
    have e: u i = (u i+u k) - u k := by ring
    rw [e, Valuation.map_sub_eq_of_lt_right _ h1]
  have hd: ∀ d i, S.w d (u i) = S.w d (u k) := by
    intro d i
    have h1: S.finsuppStrictBound (u i - -u k) < S.finsuppStrictBound (-u k) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hnA]; exact hO i k
    rw [w977660 S d h1, Valuation.map_neg]
  have hnd: ∀ d, maxCoordinateValuation (S.w d) u = S.w d (u k) := by
    intro d
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hd d i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ k)
  refine ⟨fun i => (h0 i).trans hnA.symm, fun d i => (hd d i).trans (hnd d).symm, ?_⟩
  intro d i j
  apply w376490 S d
  rw [h0 j, ← hnA]
  exact hO i j
theorem w128923 {ι: Type} [Fintype ι] (f: ι → Γ) (σ: Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
    (Finset.sup_le fun i _ => ?_)
  have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
  simpa using this
theorem w626191 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u): SubMatrixRelEqCases D (toFunInvFun 1 u) := by
  have e: ∀ i, toFunInvFun 1 u i = u (Equiv.swap 1 2 i) := fun i => rfl
  refine ⟨?_, fun i => by rw [e]; exact hu.ne _, fun i j hij => by
    rw [e, e]; exact hu.off _ _ ((Equiv.swap 1 2).injective.ne hij), ?_⟩
  · rw [show (∑ i, toFunInvFun 1 u i) = ∑ i, u (Equiv.swap 1 2 i) from rfl,
      Equiv.sum_comp (Equiv.swap 1 2) u]
    exact hu.eq
  · obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    refine ⟨Equiv.swap 1 2 i, Equiv.swap 1 2 j, ?_⟩
    rw [e, e, Equiv.swap_apply_self, Equiv.swap_apply_self]
    exact h
theorem w979036 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (w: Valuation F Γ) :
    maxCoordinateValuation w (toFunInvFun 1 u) = maxCoordinateValuation w u ∧ maxWronskianRatio D w (toFunInvFun 1 u) = maxWronskianRatio D w u := by
  have hA: maxCoordinateValuation w (toFunInvFun 1 u) = maxCoordinateValuation w u :=
    w128923 (fun i => w (u i)) (Equiv.swap 1 2)
  refine ⟨hA, ?_⟩
  show Finset.univ.sup (fun c: Fin 4 × Fin 4 => pp D w (toFunInvFun 1 u) c.1 c.2) =
    Finset.univ.sup (fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
  rw [← w128923 (fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Equiv.prodCongr (Equiv.swap 1 2) (Equiv.swap 1 2))]
  congr 1
  funext c
  show pp D w (toFunInvFun 1 u) c.1 c.2 = pp D w u (Equiv.swap 1 2 c.1) (Equiv.swap 1 2 c.2)
  unfold pp
  rw [hA]
  rfl
theorem w933542 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  have e: D g = g / h*D h+h*D (g / h) := by
    have := D.leibniz (g / h) h
    rw [div_mul_cancel₀ g hh] at this
    simpa [smul_eq_mul] using this
  have e' : D (g / h) = (D g - g / h*D h) / h := by
    rw [eq_div_iff hh]
    linear_combination (-1: F)*e
  simp only [subringIdentity]
  rw [e']
  field_simp
theorem w373749 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (w: Valuation F Γ) (hu: SubMatrixRelEqCases D u) (hU: ∀ i, w (u i) = maxCoordinateValuation w u) :
    maxWronskianRatio D w u = max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))^7 ∧
      w (subringIdentity D (u 1 / u 3))^7 ≤ pairedWronskianRatio D w (toFunInvFun 1 u) := by
  have hL0 := hu.ne
  have hL36: maxCoordinateValuation w u ≠ 0 := by rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (hL0 0)
  have hpp: ∀ i j, pp D w u i j = w (subringIdentity D (u i / u j))^7 := by
    intro i j
    simp only [pp, Valuation.map_mul, Valuation.map_pow, hU]
    rw [div_eq_iff (pow_ne_zero 2 hL36), sq]
    ac_rfl
  have hx: ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i / u 3) - subringIdentity D (u j / u 3) := by
    intro i j
    rw [w933542 D (hL0 i) (hL0 j), w933542 D (hL0 i) (hL0 3),
      w933542 D (hL0 j) (hL0 3)]
    ring
  have hx3: subringIdentity D (u 3 / u 3) = 0 := by simp [subringIdentity, div_self (hL0 3)]
  have hq: ∀ k, w (u k / u 3) = 1 := by
    intro k
    rw [Valuation.map_div, hU, hU, div_self hL36]
  have hL95: ∀ k, u k / u 3*subringIdentity D (u k / u 3) = D (u k / u 3) := by
    intro k
    have: u k / u 3 ≠ 0 := div_ne_zero (hL0 k) (hL0 3)
    simp only [subringIdentity]
    exact mul_div_cancel₀ _ this
  have hsum: u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have h4 := hu.eq
    rw [Fin.sum_univ_four] at h4
    field_simp [hL0 3]
    linear_combination h4
  have hD0: u 0 / u 3*subringIdentity D (u 0 / u 3) =
      -(u 1 / u 3*subringIdentity D (u 1 / u 3)) - u 2 / u 3*subringIdentity D (u 2 / u 3) := by
    rw [hL95, hL95, hL95, hsum]
    simp [Derivation.map_one_eq_zero]
  set M := max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))) with hM
  have hL12: w (subringIdentity D (u 0 / u 3)) ≤ M := by
    have: w (subringIdentity D (u 0 / u 3)) = w (u 0 / u 3*subringIdentity D (u 0 / u 3)) := by
      rw [Valuation.map_mul, hq, one_mul]
    rw [this, hD0]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [Valuation.map_neg, Valuation.map_mul, hq, one_mul]; exact le_max_left _ _
    · rw [Valuation.map_mul, hq, one_mul]; exact le_max_right _ _
  have hMk: ∀ k, w (subringIdentity D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k
    · exact hL12
    · exact le_max_left _ _
    · exact le_max_right _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [hx3, Valuation.map_zero]; exact zero_le
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine Finset.sup_le fun c _ => ?_
    rw [hpp, hx]
    exact pow_le_pow_left₀ zero_le
      (le_trans (Valuation.map_sub _ _ _) (max_le (hMk _) (hMk _))) 7
  · have h13 := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((1, 3): Fin 4 × Fin 4))
    have h23 := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((2, 3): Fin 4 × Fin 4))
    rw [hpp] at h13 h23
    rcases le_total (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))) with h | h
    · rw [hM, max_eq_right h]; exact h23
    · rw [hM, max_eq_left h]; exact h13
  · have hL278: maxCoordinateValuation w (toFunInvFun 1 u) = maxCoordinateValuation w u := (w979036 D u w).1
    have e2: toFunInvFun 1 u 2 = u 1 := by
      show u (Equiv.swap 1 (Fin.succ 1) 2) = u 1
      congr 1
    have w694113: toFunInvFun 1 u 3 = u 3 := by
      show u (Equiv.swap 1 (Fin.succ 1) 3) = u 3
      congr 1
    have hL260: pp D w (toFunInvFun 1 u) 2 3 = pp D w u 1 3 := by
      simp only [pp, e2, w694113, hL278]
    rw [← hpp, ← hL260]
    exact le_max_right _ _
end w665436
end Arithmetic.LevelSeven
end
end
end
