import Conjectures.Goldbach.AlreadFourTerm.Geometry.PermutedOrders1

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
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w117286
theorem w628485 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (x s: F)
    (hx: w x ≤ maxCoordinateValuation w u) (hs: maxCoordinateValuation w u ≤ w s) (hs0: s ≠ 0): w (x / s) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).mpr hs0)]
  exact hx.trans hs
theorem w873212 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (i i' j j' : Fin 4)
    (hsum: u i+u i' + u j+u j' = 0) (hs: maxCoordinateValuation w u ≤ w (u i+u i')) :
    pp D w u i j ≤ max (pp D w u i i') (pp D w u j j') := by
  have hn := w361867 w u hu 0
  have hab: u i+u i' ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hs; exact (not_le.mpr hn) hs
  have hcd: u j+u j' = -(u i+u i') := by linear_combination hsum
  have hL93: u j+u j' ≠ 0 := by rw [hcd]; exact neg_ne_zero.mpr hab
  have hs' : maxCoordinateValuation w u ≤ w (u j+u j') := by rwa [hcd, Valuation.map_neg]
  have hX: w (u i*u j*(subringIdentity D (u i / u i')*(u i' / (u i+u i')))^7) ≤
      w (u i*u i' * subringIdentity D (u i / u i')^7) := by
    have e: u i*u j*(subringIdentity D (u i / u i')*(u i' / (u i+u i')))^7 =
        u i*u i' * subringIdentity D (u i / u i')^7*(u j / (u i+u i')*(u i' / (u i+u i'))^6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (w628485 w u _ _ (w591030 w u j) hs hab)
      (pow_le_one' (w628485 w u _ _ (w591030 w u i') hs hab) 6)
  have hY: w (u i*u j*(subringIdentity D (u j / u j')*(u j' / (u j+u j')))^7) ≤
      w (u j*u j' * subringIdentity D (u j / u j')^7) := by
    have e: u i*u j*(subringIdentity D (u j / u j')*(u j' / (u j+u j')))^7 =
        u j*u j' * subringIdentity D (u j / u j')^7*(u i / (u j+u j')*(u j' / (u j+u j'))^6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (w628485 w u _ _ (w591030 w u i) hs' hL93)
      (pow_le_one' (w628485 w u _ _ (w591030 w u j') hs' hL93) 6)
  have key: ∀ X Y: F, w (u i*u j*(X - Y)^7) ≤
      max (w (u i*u j*X^7)) (w (u i*u j*Y^7)) := by
    intro X Y
    simp only [Valuation.map_mul, Valuation.map_pow]
    rcases le_total (w X) (w Y) with h | h
    · exact le_max_of_le_right (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le h le_rfl)) 7))
    · exact le_max_of_le_left (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le le_rfl h)) 7))
  have mono: Monotone fun x: Γ => x / maxCoordinateValuation w u^2 := fun a b h => by
    simp only [div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  unfold pp
  rw [w874490 D (hu i) (hu i') (hu j) (hu j') hab hsum, ← mono.map_max]
  exact mono ((key _ _).trans (max_le_max hX hY))
theorem w054432 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (hs: maxCoordinateValuation w u ≤ w (u 0+u 1)) :
    maxWronskianRatio D w u ≤ pairedWronskianRatio D w u := by
  have hL0 := hu.ne
  have heq: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23: maxCoordinateValuation w u ≤ w (u 2+u 3) := by
    rwa [show u 2+u 3 = -(u 0+u 1) by linear_combination heq, Valuation.map_neg]
  have hL19: maxCoordinateValuation w u ≤ w (u 1+u 0) := by rwa [add_comm]
  have h32: maxCoordinateValuation w u ≤ w (u 3+u 2) := by rwa [add_comm]
  have hL22: pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
  have hL43: pp D w u 1 0 ≤ pairedWronskianRatio D w u := (w626788 D w u hL0 1 0).trans_le hL22
  have hL26: pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
  have hL47: pp D w u 3 2 ≤ pairedWronskianRatio D w u := (w626788 D w u hL0 3 2).trans_le hL26
  unfold maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (unfold pp; rw [div_self (hL0 _)]; simp [subringIdentity])
    | exact hL22 | exact hL43 | exact hL26 | exact hL47
    | exact (w873212 D w u hL0 0 1 2 3 (by linear_combination heq) hs).trans
        (max_le hL22 hL26)
    | exact (w873212 D w u hL0 0 1 3 2 (by linear_combination heq) hs).trans
        (max_le hL22 hL47)
    | exact (w873212 D w u hL0 1 0 2 3 (by linear_combination heq) hL19).trans
        (max_le hL43 hL26)
    | exact (w873212 D w u hL0 1 0 3 2 (by linear_combination heq) hL19).trans
        (max_le hL43 hL47)
    | exact (w873212 D w u hL0 2 3 0 1 (by linear_combination heq) h23).trans
        (max_le hL26 hL22)
    | exact (w873212 D w u hL0 2 3 1 0 (by linear_combination heq) h23).trans
        (max_le hL26 hL43)
    | exact (w873212 D w u hL0 3 2 0 1 (by linear_combination heq) h32).trans
        (max_le hL47 hL22)
    | exact (w873212 D w u hL0 3 2 1 0 (by linear_combination heq) h32).trans
        (max_le hL47 hL43)
theorem w986651 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) :
    w (subringIdentity D (u i / u j)) ≤ Finset.univ.sup fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)) :=
  Finset.le_sup (f := fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2))) (Finset.mem_univ (i, j))
theorem w177427 {F: Type} [Field F] (w: Valuation F Γ) (t e: F) (N E: Γ)
    (ht: w t ≤ N) (he: w e ≤ E): w (t*e) ≤ E*N := by
  rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' he ht
theorem w688382 {F: Type} [Field F] (a0 a1 a2 a3 hL13 L1 L2 hL3 M0 w064955 M2 hL4: F)
    (h: a0+a1+a2+a3 = 0) (h3: a3 ≠ 0) :
    ((hL3 - L1)*(M0 - w064955) - (hL13 - L1)*(hL4 - w064955)) / 2+a2 / a3*(((L2 - L1)*(M0 - w064955) - (hL13 -
        L1)*(M2 - w064955)) / 2) =
      (a1*((L1 - hL3)*(M0 - hL4) - (hL13 - hL3)*(w064955 - hL4)) / 2+a2*((L2 - hL3)*(M0 - hL4) -
          (hL13 - hL3)*(M2 - hL4)) / 2 -
        a0*((hL13 - hL3)*(w064955 - hL4) - (L1 - hL3)*(M0 - hL4)) / 2 - a2*((L2 - hL3)*(w064955 - hL4) -
            (L1 - hL3)*(M2 - hL4)) / 2) / a3 := by
  obtain rfl: a0 = -(a1+a2+a3) := by linear_combination h
  field_simp
  ring
theorem w529375 {F: Type} [Field F] (u: Fin 4 → F) :
    existsFrameFlat u = u ∘ (Equiv.swap (0: Fin 4) 2*Equiv.swap (1: Fin 4) 3 :
      Equiv.Perm (Fin 4)) := by
  funext i
  fin_cases i <;> simp [existsFrameFlat, Equiv.swap_apply_of_ne_of_ne]
theorem w668326 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat u) = maxCoordinateValuation w u := by
  rw [w529375, w568055]
theorem w534671 {F: Type} [Field F] (u: Fin 4 → F) :
    ∏ m, existsFrameFlat u m = ∏ m, u m := by
  simp [existsFrameFlat, Fin.prod_univ_four]; ring
theorem w706632 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (hn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: ¬ CondSuccCondition D w u) :
    maxNonnegative_2 D w δ u = max (max ((maxWronskianRatio D w u*pairedWronskianRatio D w u)^7)
      (((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7))
      (max (maxNonnegative D w δ u) (max (smallerPairValuationRatio w u*maxWronskianRatio D w u) (pairedWronskianRatio D w u))^14) := by
  unfold maxNonnegative_2
  exact w973448 _ _ _ _ _ hn.le
    (w519674 D w u hu.ne (w676916 D w u hu hn hN))
theorem w325633 {F: Type} [Field F] (w: Valuation F Γ) (x y L1 L2 hL3 w064955 M2 hL4: F)
    (E: Γ) (hx: w (x - ((L1 - hL3)*(M2 - hL4) - (L2 - hL3)*(w064955 - hL4)) / 2) ≤ E)
    (hy: w (y - ((L1 - L2)*(hL4 - M2) - (hL3 - L2)*(w064955 - M2)) / 2) ≤ E) :
    w (x+1*y) ≤ E := by
  rw [show x+1*y = (x - ((L1 - hL3)*(M2 - hL4) - (L2 - hL3)*(w064955 - hL4)) / 2) +
    (y - ((L1 - L2)*(hL4 - M2) - (hL3 - L2)*(w064955 - M2)) / 2) by ring]
  exact Valuation.map_add_le w hx hy
theorem w812429 {F: Type} [Field F] (w: Valuation F Γ)
    (x y p1 p2 r1 r2 a0 a1 a2 a3 hL13 L1 L2 hL3 M0 w064955 M2 hL4: F) (E: Γ)
    (h: a0+a1+a2+a3 = 0) (h3: a3 ≠ 0) (hζ: w (a2 / a3) = 1)
    (ha0: w a0 ≤ w a3) (hL137: w a1 ≤ w a3) (hL97: w a2 ≤ w a3)
    (hx: w (x - ((hL3 - L1)*(M0 - w064955) - (hL13 - L1)*(hL4 - w064955)) / 2) ≤ E)
    (hy: w (y - ((L2 - L1)*(M0 - w064955) - (hL13 - L1)*(M2 - w064955)) / 2) ≤ E)
    (hp1: w (p1 - ((L1 - hL3)*(M0 - hL4) - (hL13 - hL3)*(w064955 - hL4)) / 2) ≤ E)
    (hp2: w (p2 - ((L2 - hL3)*(M0 - hL4) - (hL13 - hL3)*(M2 - hL4)) / 2) ≤ E)
    (hr1: w (r1 - ((hL13 - hL3)*(w064955 - hL4) - (L1 - hL3)*(M0 - hL4)) / 2) ≤ E)
    (hL39: w (r2 - ((L2 - hL3)*(w064955 - hL4) - (L1 - hL3)*(M2 - hL4)) / 2) ≤ E)
    (hL153: w (a1*p1+a2*p2) ≤ E*w a3) (hL122: w (a0*r1+a2*r2) ≤ E*w a3) :
    w (x+a2 / a3*y) ≤ E := by
  have w759487 := w688382 a0 a1 a2 a3 hL13 L1 L2 hL3 M0 w064955 M2 hL4 h h3
  rw [show x+a2 / a3*y = (x - ((hL3 - L1)*(M0 - w064955) - (hL13 - L1)*(hL4 - w064955)) / 2) +
      a2 / a3*(y - ((L2 - L1)*(M0 - w064955) - (hL13 - L1)*(M2 - w064955)) / 2) +
      ((a1*p1+a2*p2) - a1*(p1 - ((L1 - hL3)*(M0 - hL4) - (hL13 - hL3)*(w064955 - hL4)) / 2) -
        a2*(p2 - ((L2 - hL3)*(M0 - hL4) - (hL13 - hL3)*(M2 - hL4)) / 2) - (a0*r1+a2*r2) +
        a0*(r1 - ((hL13 - hL3)*(w064955 - hL4) - (L1 - hL3)*(M0 - hL4)) / 2) +
        a2*(r2 - ((L2 - hL3)*(w064955 - hL4) - (L1 - hL3)*(M2 - hL4)) / 2)) / a3 by
      linear_combination w759487]
  have hpos: 0 < w a3 := (Valuation.pos_iff w).mpr h3
  refine Valuation.map_add_le w (Valuation.map_add_le w hx ?_) ?_
  · rw [Valuation.map_mul, hζ, one_mul]; exact hy
  · rw [map_div₀, div_le_iff₀ hpos]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (Valuation.map_sub_le w hL153 ?_) ?_) hL122) ?_) ?_
    · exact w177427 w _ _ _ _ hL137 hp1
    · exact w177427 w _ _ _ _ hL97 hp2
    · exact w177427 w _ _ _ _ ha0 hr1
    · exact w177427 w _ _ _ _ hL97 hL39
theorem w186818 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (v: Fin 4 → F) (hA: w851393) (w573381: SubMatrixRelEqCases D v)
    (hw: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (hn: pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN: ¬ CondSuccCondition D w v): maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v := by
  have hL0 := w573381.ne
  have heq: v 0+v 1+v 2+v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have e0: (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1: (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2: (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have w694113: (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hv' : SubMatrixRelEqCases D (v ∘ Equiv.swap 2 3) := (w710050 D w v (Equiv.swap 2 3)).2.2 w573381
  have hnA: maxCoordinateValuation w (v ∘ Equiv.swap 2 3) = maxCoordinateValuation w v := w568055 w v _
  have hep: maxWronskianRatio D w (v ∘ Equiv.swap 2 3) = maxWronskianRatio D w v := (w710050 D w v (Equiv.swap 2 3)).1
  have hL23: pp D w (v ∘ Equiv.swap 2 3) 0 1 = pp D w v 0 1 := by unfold pp; rw [e0, e1, hnA]
  have hL21: pp D w (v ∘ Equiv.swap 2 3) 2 3 = pp D w v 2 3 := by
    rw [← w626788 D w v hL0 3 2]; unfold pp; rw [e2, w694113, hnA]
  have hnn: pairedWronskianRatio D w (v ∘ Equiv.swap 2 3) = pairedWronskianRatio D w v := by unfold pairedWronskianRatio; rw [hL23, hL21]
  have hL1: smallerPairValuationRatio w (v ∘ Equiv.swap 2 3) = smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio; rw [e0, e1, e2, w694113, hnA, max_comm (w (v 3))]
  have hL31: ∏ m, (v ∘ Equiv.swap 2 3) m = ∏ m, v m := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four, e0, e1, e2, w694113]; ring
  have h23: v 2+v 3 = -(v 0+v 1) := by linear_combination heq
  have hN' : ¬ CondSuccCondition D w (v ∘ Equiv.swap 2 3) := by
    intro h
    apply hN
    unfold CondSuccCondition at h ⊢
    rw [hnn, hep, e0, e1, w694113] at h
    refine ⟨h.1, h.2.1, ?_⟩
    have: w (v 2+v 3) < w (v 2) := by rw [h23, Valuation.map_neg]; exact h.2.2
    rw [w185208 w (v 2) (v 3) this]; exact h.2.2
  have hn' : pairedWronskianRatio D w (v ∘ Equiv.swap 2 3) < maxWronskianRatio D w (v ∘ Equiv.swap 2 3) := by
    rw [hnn, hep]; exact hn
  rw [w706632 D w δ _ hv' hn' hN', w706632 D w δ v w573381 hn hN,
    hep, hnn, hL1, hnA, e0, e1]
  suffices hjs: max (maxNonnegative D w δ (v ∘ Equiv.swap 2 3)) (max (smallerPairValuationRatio w v*maxWronskianRatio D w v) (pairedWronskianRatio D w v)) =
      max (maxNonnegative D w δ v) (max (smallerPairValuationRatio w v*maxWronskianRatio D w v) (pairedWronskianRatio D w v)) by rw [hjs]
  have hL118 := w502425 D w v hL0
  unfold maxNonnegative
  rw [if_neg hN', if_neg hN, e0, hnA]
  by_cases h0: w (v 0) = maxCoordinateValuation w v
  · rw [if_pos h0, if_pos h0]
    unfold matrixIdentityEqToP
    rw [hL31, hnA, e1, e2, w694113]
    refine (w579910 w _ _ _ _ _ _ 1 (by simp) ?_ hL118).symm
    have h1 := w613631 D w δ hap (hL0 1) (hL0 2) (hL0 3)
    have h2 := w613631 D w δ hap (hL0 1) (hL0 3) (hL0 2)
    exact w325633 w _ _ _ _ _ _ _ _ _
      (h1.trans (max_le (w986651 D w v 1 3) (w986651 D w v 2 3)))
      (h2.trans (max_le (w986651 D w v 1 2) (w986651 D w v 3 2)))
  · rw [if_neg h0, if_neg h0]
    have hL103: w (v 0) < maxCoordinateValuation w v := lt_of_le_of_ne (w591030 w v 0) h0
    have hlt: w (v 0+v 1) < maxCoordinateValuation w v := by
      by_contra hc
      exact (not_le.mpr hn) (w054432 D w v w573381 (not_lt.mp hc))
    have hL130: w (v 1) < maxCoordinateValuation w v := by
      refine lt_of_le_of_ne (w591030 w v 1) fun h1 => ?_
      rw [w.map_add_eq_of_lt_right (h1 ▸ hL103)] at hlt
      exact lt_irrefl _ (h1 ▸ hlt)
    have hL61: w (v 2+v 3) < maxCoordinateValuation w v := by rw [h23, Valuation.map_neg]; exact hlt
    have hL9: w (v 2) = maxCoordinateValuation w v ∧ w (v 3) = maxCoordinateValuation w v := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4))
        Finset.univ_nonempty (fun i => w (v i))
      change maxCoordinateValuation w v = w (v i) at hi
      fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue] at hi
      · exact absurd hi.symm (ne_of_lt hL103)
      · exact absurd hi.symm (ne_of_lt hL130)
      · refine ⟨hi.symm, ?_⟩
        by_contra h3
        have hL181: w (v 3) < w (v 2) := hi ▸ lt_of_le_of_ne (w591030 w v 3) h3
        rw [w.map_add_eq_of_lt_left hL181, ← hi] at hL61
        exact lt_irrefl _ hL61
      · refine ⟨?_, hi.symm⟩
        by_contra h2
        have h2' : w (v 2) < w (v 3) := hi ▸ lt_of_le_of_ne (w591030 w v 2) h2
        rw [w.map_add_eq_of_lt_right h2', ← hi] at hL61
        exact lt_irrefl _ hL61
    have hL185: 0 < w (v 3) := (Valuation.pos_iff w).mpr (hL0 3)
    have hL182: matrixIdentityEqToP D w δ (existsFrameFlat v) =
        w ((∏ m, v m)*jjImpl D δ (v 3 / v 1) (v 0 / v 1)^7) / maxCoordinateValuation w v^4 := by
      unfold matrixIdentityEqToP; rw [w534671, w668326]; rfl
    have ea' : matrixIdentityEqToP D w δ (existsFrameFlat (v ∘ Equiv.swap 2 3)) =
        w ((∏ m, v m)*jjImpl D δ (v 2 / v 1) (v 0 / v 1)^7) / maxCoordinateValuation w v^4 := by
      unfold matrixIdentityEqToP; rw [w534671, w668326, hL31, hnA]; rfl
    rw [hL182, ea']
    have hζ: w (v 2 / v 3) = 1 := by
      rw [map_div₀, hL9.1, hL9.2, div_self (w361867 w v hL0 0).ne']
    refine (w579910 w _ _ _ _ _ _ (v 2 / v 3) hζ ?_ hL118).symm
    have w456038: w (v 1*jjImpl D δ (v 1 / v 3) (v 0 / v 3)+v 2*jjImpl D δ (v 2 / v 3) (v 0 / v 3)) ≤
        w (v 3*subringIdentity D (v 0 / v 3)) := by
      have := hA.2.2.1 K F D (v ∘ Equiv.swap 0 2) ((w710050 D w v _).2.2 w573381) w δ q hw hap hfr
        (by rw [w568055]; simpa [Equiv.swap_apply_of_ne_of_ne] using hL9.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have w475049: w (v 0*jjImpl D δ (v 0 / v 3) (v 1 / v 3)+v 2*jjImpl D δ (v 2 / v 3) (v 1 / v 3)) ≤
        w (v 3*subringIdentity D (v 1 / v 3)) := by
      have := hA.2.2.1 K F D
        (v ∘ (Equiv.swap (0: Fin 4) 1*Equiv.swap (0: Fin 4) 2: Equiv.Perm (Fin 4)))
        ((w710050 D w v _).2.2 w573381) w δ q hw hap hfr
        (by rw [w568055]; simpa [Equiv.swap_apply_of_ne_of_ne] using hL9.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have hx := w613631 D w δ hap (hL0 3) (hL0 0) (hL0 1)
    have hy := w613631 D w δ hap (hL0 2) (hL0 0) (hL0 1)
    have w747348 := w613631 D w δ hap (hL0 1) (hL0 0) (hL0 3)
    have hL155 := w613631 D w δ hap (hL0 2) (hL0 0) (hL0 3)
    have c1 := w613631 D w δ hap (hL0 0) (hL0 1) (hL0 3)
    have c2 := w613631 D w δ hap (hL0 2) (hL0 1) (hL0 3)
    have hL77: ∀ i, w (v i) ≤ w (v 3) := fun i => hL9.2 ▸ w591030 w v i
    have lo := w986651 D w v
    exact w812429 w _ _ _ _ _ _ (v 0) (v 1) (v 2) (v 3) _ _ _ _ _ _ _ _ _ heq (hL0 3) hζ
      (hL77 0) (hL77 1) (hL77 2) (hx.trans (max_le (lo 3 1) (lo 0 1)))
      (hy.trans (max_le (lo 2 1) (lo 0 1))) (w747348.trans (max_le (lo 1 3) (lo 0 3)))
      (hL155.trans (max_le (lo 2 3) (lo 0 3))) (c1.trans (max_le (lo 0 3) (lo 1 3)))
      (c2.trans (max_le (lo 2 3) (lo 1 3)))
      (w456038.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 0 3) le_rfl))
      (w475049.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 1 3) le_rfl))
theorem w279269 (maxWronskianRatio normedFieldEqNorm hL7 τ j: Γ) (hL0: normedFieldEqNorm ≤ maxWronskianRatio) (hs1: hL7 ≤ 1) (hτ: τ ≤ hL7)
    (hs0: hL7 ≠ 0) (hj: j ≤ max normedFieldEqNorm ((τ / hL7)^7*(hL7*maxWronskianRatio))) :
    max ((hL7*maxWronskianRatio)^6*j^8) (j^14) ≤ max ((maxWronskianRatio*normedFieldEqNorm)^7) ((τ^7*maxWronskianRatio^2 / hL7^5)^7) := by
  have h0: 0 < hL7 := zero_lt_iff.2 hs0
  obtain ⟨ρ, rfl⟩ : ∃ ρ, τ = ρ*hL7 := ⟨τ / hL7, (div_mul_cancel₀ τ hs0).symm⟩
  have hL158: ρ ≤ 1 := by
    have: ρ*hL7 ≤ 1*hL7 := by rwa [one_mul]
    exact (mul_le_mul_iff_of_pos_right h0).1 this
  have hq: ρ*hL7 / hL7 = ρ := by field_simp
  have hT: ((ρ*hL7)^7*maxWronskianRatio^2 / hL7^5)^7 = (ρ^7)^7*(hL7*maxWronskianRatio)^14 := by field_simp
  rw [hq] at hj
  rw [hT]
  have hL81: hL7*maxWronskianRatio ≤ maxWronskianRatio := by simpa using mul_le_mul_left hs1 maxWronskianRatio
  rcases le_max_iff.1 hj with h | h
  · apply le_max_of_le_left
    apply max_le
    · calc (hL7*maxWronskianRatio)^6*j^8 ≤ maxWronskianRatio^6*(normedFieldEqNorm^7*normedFieldEqNorm) := by
            rw [← pow_succ]; exact mul_le_mul' (pow_le_pow_left' hL81 6) (pow_le_pow_left' h 8)
        _ ≤ maxWronskianRatio^6*(normedFieldEqNorm^7*maxWronskianRatio) := mul_le_mul_right (mul_le_mul_right hL0 _) _
        _ = (maxWronskianRatio*normedFieldEqNorm)^7 := by field_simp
    · calc j^14 ≤ normedFieldEqNorm^7*normedFieldEqNorm^7 := by rw [← pow_add]; exact pow_le_pow_left' h 14
        _ ≤ maxWronskianRatio^7*normedFieldEqNorm^7 := mul_le_mul_left (pow_le_pow_left' hL0 7) _
        _ = (maxWronskianRatio*normedFieldEqNorm)^7 := (mul_pow _ _ _).symm
  · apply le_max_of_le_right
    have hr: ρ^7 ≤ 1 := pow_le_one' hL158 7
    apply max_le
    · calc (hL7*maxWronskianRatio)^6*j^8 ≤ (hL7*maxWronskianRatio)^6*(ρ^7*(hL7*maxWronskianRatio))^8 :=
            mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (ρ^7)^7*(ρ^7*(hL7*maxWronskianRatio)^14) := by field_simp
        _ ≤ (ρ^7)^7*(1*(hL7*maxWronskianRatio)^14) := mul_le_mul_right (mul_le_mul_left hr _) _
        _ = (ρ^7)^7*(hL7*maxWronskianRatio)^14 := by rw [one_mul]
    · calc j^14 ≤ (ρ^7*(hL7*maxWronskianRatio))^14 := pow_le_pow_left' h 14
        _ = (ρ^7)^7*((ρ^7)^7*(hL7*maxWronskianRatio)^14) := by field_simp
        _ ≤ 1*((ρ^7)^7*(hL7*maxWronskianRatio)^14) := mul_le_mul_left (pow_le_one' hr 7) _
        _ = (ρ^7)^7*(hL7*maxWronskianRatio)^14 := one_mul _
theorem w718535 (a c t n w362612 w481471 w685762 w783556 W maxWronskianRatio normedFieldEqNorm: Γ) (ha: a ≠ 0) (hc: c ≠ 0)
    (hn: n = max a c) (hL23: a*a*w362612^7 / n^2 ≤ normedFieldEqNorm)
    (hL21: c*c*w481471^7 / n^2 ≤ normedFieldEqNorm) (hL64: a*c*w685762^7 / n^2 ≤ maxWronskianRatio)
    (hL24: a*c*w783556^7 / n^2 ≤ maxWronskianRatio) (hr1: a*w362612 ≤ max (c*w481471) (t*w783556))
    (hL39: c*w481471 ≤ max (a*w362612) (t*w783556))
    (hW: a*c^2*W ≤
      max (max (c*a*w362612) (c^2*w481471)) (max (t*c*w783556) (t*c*w685762))) :
    a*a*c*c*W^7*n^3 ≤
      max normedFieldEqNorm ((t / n / (min a c / n))^7*(min a c / n*maxWronskianRatio)) := by
  have ha0: 0 < a := zero_lt_iff.2 ha
  have hc0: 0 < c := zero_lt_iff.2 hc
  have hL27: n ≠ 0 := (lt_of_lt_of_le ha0 (hn ▸ le_max_left a c)).ne'
  have hm0: min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have hm: a*c = n*min a c := by
    rcases le_total a c with h | h
    · rw [hn, max_eq_right h, min_eq_left h, mul_comm]
    · rw [hn, max_eq_left h, min_eq_right h]
  have hL59: ∀ O, a*c*O^7 / n^2 ≤ maxWronskianRatio → a*c^2*W ≤ t*c*O →
      a*a*c*c*W^7*n^3 ≤ (t / n / (min a c / n))^7*(min a c / n*maxWronskianRatio) := by
    intro O hO h
    have h1: a*c*W ≤ t*O := by
      have: a*c*W*c ≤ t*O*c := by
        calc a*c*W*c = a*c^2*W := by rw [sq]; ac_rfl
          _ ≤ t*c*O := h
          _ = t*O*c := mul_right_comm _ _ _
      exact (mul_le_mul_iff_of_pos_right hc0).1 this
    calc a*a*c*c*W^7*n^3 = (a*c*W)^7*n^3 / (a^5*c^5) := by
          field_simp
      _ ≤ (t*O)^7*n^3 / (a^5*c^5) := by gcongr; exact zero_le
      _ = t^7*(a*c*O^7 / n^2)*n^5 / (a*c)^6 := by field_simp
      _ ≤ t^7*maxWronskianRatio*n^5 / (a*c)^6 := by gcongr; exact zero_le
      _ = (t / n / (min a c / n))^7*(min a c / n*maxWronskianRatio) := by rw [hm]; field_simp
  have w549969: n = c → c*W ≤ w362612 → a*a*c*c*W^7*n^3 ≤ normedFieldEqNorm := by
    intro hnc h
    calc a*a*c*c*W^7*n^3 = a*a*(c*W)^7 / n^2 := by rw [hnc]; field_simp
      _ ≤ a*a*w362612^7 / n^2 := by gcongr; exact zero_le
      _ ≤ normedFieldEqNorm := hL23
  have hL98: n = a → a*W ≤ w481471 → a*a*c*c*W^7*n^3 ≤ normedFieldEqNorm := by
    intro hna h
    calc a*a*c*c*W^7*n^3 = c*c*(a*W)^7 / n^2 := by rw [hna]; field_simp
      _ ≤ c*c*w481471^7 / n^2 := by gcongr; exact zero_le
      _ ≤ normedFieldEqNorm := hL21
  have w929975: a*c^2*W ≤ c*a*w362612 → c*W ≤ w362612 := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero ha hc))).1
      (by calc c*W*(a*c) = a*c^2*W := by rw [sq]; ac_rfl
            _ ≤ c*a*w362612 := h
            _ = w362612*(a*c) := by ac_rfl)
  have hL90: a*c^2*W ≤ c^2*w481471 → a*W ≤ w481471 := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hc))).1
      (by calc a*W*c^2 = a*c^2*W := by ac_rfl
            _ ≤ c^2*w481471 := h
            _ = w481471*c^2 := mul_comm _ _)
  rcases le_max_iff.1 hW with h | h
  · rcases le_max_iff.1 h with h | h
    · rcases le_total a c with hac | hca
      · exact le_max_of_le_left (w549969 (by rw [hn, max_eq_right hac]) (w929975 h))
      · have hna: n = a := by rw [hn, max_eq_left hca]
        rcases le_max_iff.1 hr1 with r | r
        · refine le_max_of_le_left (hL98 hna (hL90 ?_))
          calc a*c^2*W ≤ c*a*w362612 := h
            _ = c*(a*w362612) := mul_assoc _ _ _
            _ ≤ c*(c*w481471) := mul_le_mul_right r _
            _ = c^2*w481471 := by rw [sq, mul_assoc]
        · refine le_max_of_le_right (hL59 w783556 hL24 ?_)
          calc a*c^2*W ≤ c*a*w362612 := h
            _ = c*(a*w362612) := mul_assoc _ _ _
            _ ≤ c*(t*w783556) := mul_le_mul_right r _
            _ = t*c*w783556 := by ac_rfl
    · rcases le_total c a with hca | hac
      · exact le_max_of_le_left (hL98 (by rw [hn, max_eq_left hca]) (hL90 h))
      · have hnc: n = c := by rw [hn, max_eq_right hac]
        rcases le_max_iff.1 hL39 with r | r
        · refine le_max_of_le_left (w549969 hnc (w929975 ?_))
          calc a*c^2*W ≤ c^2*w481471 := h
            _ = c*(c*w481471) := by rw [sq, mul_assoc]
            _ ≤ c*(a*w362612) := mul_le_mul_right r _
            _ = c*a*w362612 := (mul_assoc _ _ _).symm
        · refine le_max_of_le_right (hL59 w783556 hL24 ?_)
          calc a*c^2*W ≤ c^2*w481471 := h
            _ = c*(c*w481471) := by rw [sq, mul_assoc]
            _ ≤ c*(t*w783556) := mul_le_mul_right r _
            _ = t*c*w783556 := by ac_rfl
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_right (hL59 w783556 hL24 h)
    · exact le_max_of_le_right (hL59 w685762 hL64 h)
theorem w405714 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x y: F) (hx: x ≠ 0) (hy: y ≠ 0): x*D y - y*D x = -(x*y*subringIdentity D (x / y)) := by
  unfold subringIdentity; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; ring
theorem w536064 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x y: F) (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (y / x) = -subringIdentity D (x / y) := by
  unfold subringIdentity; rw [Derivation.leibniz_div, Derivation.leibniz_div]; simp only [smul_eq_mul]
  field_simp; ring
theorem w992141 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hs: u 0+u 1+u 2+u 3 = 0) (hL0: ∀ i, u i ≠ 0) :
    u 0*subringIdentity D (u 0 / u 1)+u 2*subringIdentity D (u 2 / u 3)+(u 0+u 1)*subringIdentity D (u 1 / u 3) = 0 := by
  have hD: D (u 0)+D (u 1)+D (u 2)+D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have h0 := hL0 0
  have h1 := hL0 1
  have h2 := hL0 2
  have h3 := hL0 3
  have key: u 0*subringIdentity D (u 0 / u 1)+u 2*subringIdentity D (u 2 / u 3)+(u 0+u 1)*subringIdentity D (u 1 / u 3) =
      (D (u 0)+D (u 1)+D (u 2)+D (u 3)) - D (u 3) / u 3*(u 0+u 1+u 2+u 3) := by
    unfold subringIdentity; simp only [Derivation.leibniz_div, smul_eq_mul]; field_simp; ring
  rw [key, hD, hs]; simp
theorem w887658 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (X S Z Z' : F) (hX: X ≠ 0) (hS: S ≠ 0) (hL78: Z ≠ 0) (hZ' : Z' ≠ 0)
    (h2: (2: F) ≠ 0) (hsum: Z' = -S - Z) :
    2*X^2*(S*jjImpl D δ (X / Z') (S / Z') / (X*Z')*Z' ^ 2 +
      S*jjImpl D δ (X / Z) (S / Z) / (X*Z)*Z^2) =
    (δ Z' + δ S+δ Z)*(S*D X - X*D S)
      - (δ X - X / Z*δ Z - Z*δ (X / Z))*(Z*D S - S*D Z)
      + (δ S - S / Z*δ Z - Z*δ (S / Z))*(Z*D X - X*D Z)
      - (δ X - X / Z' * δ Z' - Z' * δ (X / Z'))*(Z' * D S - S*D Z')
      + (δ S - S / Z' * δ Z' - Z' * δ (S / Z'))*(Z' * D X - X*D Z') := by
  subst hsum
  unfold jjImpl symbol
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring
theorem w874216 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (y z: F): w (δ (-(y+z))+δ y+δ z) ≤ w 2*max (w y) (w z) := by
  have h0: δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -h'
  have h1 := hap.add (-(y+z)) (y+z)
  have h2 := hap.add y z
  rw [neg_add_cancel, h0, Valuation.map_neg, max_self] at h1
  simp only [Nat.cast_ofNat] at h1 h2
  have e: δ (-(y+z))+δ y+δ z =
      -(0 - δ (-(y+z)) - δ (y+z)) - (δ (y+z) - δ y - δ z) := by ring
  rw [e]
  refine Valuation.map_sub_le w ?_ h2
  rw [Valuation.map_neg]
  exact h1.trans (mul_le_mul_right (Valuation.map_add w y z) _)
theorem w333671 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (X Z: F) (hL78: Z ≠ 0) :
    w (δ X - X / Z*δ Z - Z*δ (X / Z)) ≤ w 2*w X := by
  have h := hap.mul (X / Z) Z
  rw [div_mul_cancel₀ X hL78, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).2 hL78)] at h
  simpa using h
theorem w081811 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Equiv.Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w079644 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (v: Fin 4 → F) (hA: w851393) (w573381: SubMatrixRelEqCases D v)
    (hw: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (hn: pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN: CondSuccCondition D w v): maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v := by
  have hs: v 0+v 1+v 2+v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  obtain ⟨hn', hL2, w214862⟩ := hN
  have hL0 := w573381.ne
  have hS0: v 0+v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have e0: (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_def]
  have e1: (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_def]
  have e2: (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have w694113: (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hw01: w (v 0) = w (v 1) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [this] at hL2
    exact (not_lt.2 (le_max_right _ _)) hL2
  have hL139: v 2+v 3 = -(v 0+v 1) := by linear_combination hs
  have hL9: w (v 2) = w (v 3) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [hL139, Valuation.map_neg] at this
    rw [this] at w214862
    exact (not_lt.2 (le_max_right _ _)) w214862
  have ha: w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hL0 1)
  have hc: w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hL0 3)
  have hnA: maxCoordinateValuation w v = max (w (v 1)) (w (v 3)) := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [hw01, hL9]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have hL27: maxCoordinateValuation w v ≠ 0 := by
    rw [hnA]; exact (lt_of_lt_of_le (zero_lt_iff.2 ha) (le_max_left _ _)).ne'
  have hL17: maxCoordinateValuation w (v ∘ Equiv.swap 2 3) = maxCoordinateValuation w v := w081811 w v _
  have hL38: maxWronskianRatio D w (v ∘ Equiv.swap 2 3) = maxWronskianRatio D w v := (w710050 D w v _).1
  have hpp: ∀ (u: Fin 4 → F) (i j: Fin 4),
      pp D w u i j = w (u i)*w (u j)*w (subringIdentity D (u i / u j))^7 / maxCoordinateValuation w u^2 := by
    intro u i j; unfold pp; rw [map_mul, map_mul, map_pow]
  have hL168: w (subringIdentity D (v 3 / v 2)) = w (subringIdentity D (v 2 / v 3)) := by
    rw [w536064 D (v 2) (v 3) (hL0 2) (hL0 3), Valuation.map_neg]
  have hnn' : pairedWronskianRatio D w (v ∘ Equiv.swap 2 3) = pairedWronskianRatio D w v := by
    unfold pairedWronskianRatio; simp only [hpp]; rw [hL17, e0, e1, e2, w694113, hL168, mul_comm (w (v 3))]
  have hL28: smallerPairValuationRatio w (v ∘ Equiv.swap 2 3) = smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio; rw [hL17, e0, e1, e2, w694113, max_comm (w (v 3))]
  have hL1: smallerPairValuationRatio w v = min (w (v 1)) (w (v 3)) / maxCoordinateValuation w v := by
    unfold smallerPairValuationRatio; rw [hw01, hL9, max_self, max_self]
  have hN' : CondSuccCondition D w (v ∘ Equiv.swap 2 3) := by
    refine ⟨by rw [hnn', hL38]; exact hn', ?_, ?_⟩
    · rw [e0, e1]; exact hL2
    · rw [e0, e1, w694113, hL9]; exact w214862
  have hjs: maxNonnegative D w δ v = w (v 1)*w (v 1)*w (v 3)*w (v 3)*w (nonnegativeMaxNonnegative D δ v)^7 *
      maxCoordinateValuation w v^3 := by
    unfold maxNonnegative; rw [if_pos ⟨hn', hL2, w214862⟩, Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [hw01, hL9]
  have hL58: maxNonnegative D w δ (v ∘ Equiv.swap 2 3) = w (v 1)*w (v 1)*w (v 3)*w (v 3) *
      w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3))^7*maxCoordinateValuation w v^3 := by
    unfold maxNonnegative; rw [if_pos hN', Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [e0, e1, e2, w694113, hw01, hL9, hL17]
  have hJ' : nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3) =
      (v 0+v 1)*jjImpl D δ (v 1 / v 2) ((v 0+v 1) / v 2) / (v 1*v 2) := by
    unfold nonnegativeMaxNonnegative; rw [e0, e1, w694113]
  have hL14: nonnegativeMaxNonnegative D δ v = (v 0+v 1)*jjImpl D δ (v 1 / v 3) ((v 0+v 1) / v 3) / (v 1*v 3) := rfl
  have h2: (2: F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero: (2: K) ≠ 0)
    rwa [map_ofNat, map_zero] at h
  have w503105: w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have w759487 := w887658 D δ (v 1) (v 0+v 1) (v 3) (v 2) (hL0 1) hS0 (hL0 3) (hL0 2) h2
    (by linear_combination hs)
  rw [← hJ', ← hL14] at w759487
  have hL183: (v 0+v 1)*D (v 1) - v 1*D (v 0+v 1) = -(v 0*v 1*subringIdentity D (v 0 / v 1)) := by
    rw [← w405714 D _ _ (hL0 0) (hL0 1), map_add]; ring
  have hL91: v 0+v 1 = -(v 2+v 3) := by linear_combination hs
  have hL146: v 3*D (v 0+v 1) - (v 0+v 1)*D (v 3) = -(v 2*v 3*subringIdentity D (v 2 / v 3)) := by
    rw [← w405714 D _ _ (hL0 2) (hL0 3), hL91]; simp only [map_neg, map_add]; ring
  have hL74: v 3*D (v 1) - v 1*D (v 3) = v 1*v 3*subringIdentity D (v 1 / v 3) := by
    linear_combination -(w405714 D _ _ (hL0 1) (hL0 3))
  have hL151: v 2*D (v 0+v 1) - (v 0+v 1)*D (v 2) = v 2*v 3*subringIdentity D (v 2 / v 3) := by
    have h := w405714 D _ _ (hL0 2) (hL0 3)
    rw [hL91]; simp only [map_neg, map_add]; linear_combination -h
  have hL89: v 2*D (v 1) - v 1*D (v 2) = v 1*v 2*subringIdentity D (v 1 / v 2) := by
    linear_combination -(w405714 D _ _ (hL0 1) (hL0 2))
  rw [hL183, hL146, hL74, hL151, hL89] at w759487
  have hk := w874216 w δ hap (v 0+v 1) (v 3)
  rw [show -(v 0+v 1+v 3) = v 2 by linear_combination -hs, max_eq_right w214862.le] at hk
  have hm1 := w333671 w δ hap (v 1) (v 3) (hL0 3)
  have hL136 := w333671 w δ hap (v 0+v 1) (v 3) (hL0 3)
  have hL135 := w333671 w δ hap (v 1) (v 2) (hL0 2)
  have hL166 := w333671 w δ hap (v 0+v 1) (v 2) (hL0 2)
  set w744042 := nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3)*v 2^2+nonnegativeMaxNonnegative D δ v*v 3^2 with w962639
  have hG: w (2*v 1^2*w744042) ≤ w 2*(w (v 1)*max (max (w (v 3)*w (v 1) *
      w (subringIdentity D (v 0 / v 1))) (w (v 3)^2*w (subringIdentity D (v 2 / v 3))))
      (max (w (v 0+v 1)*w (v 3)*w (subringIdentity D (v 1 / v 3)))
        (w (v 0+v 1)*w (v 3)*w (subringIdentity D (v 1 / v 2))))) := by
    rw [w759487]
    refine Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, hw01]
      calc _ ≤ (w 2*w (v 3))*(w (v 1)*w (v 1)*w (subringIdentity D (v 0 / v 1))) :=
            mul_le_mul_left hk _
        _ = w 2*(w (v 1)*(w (v 3)*w (v 1)*w (subringIdentity D (v 0 / v 1)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_left _ _)) _) _
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, hL9]
      calc _ ≤ (w 2*w (v 1))*(w (v 3)*w (v 3)*w (subringIdentity D (v 2 / v 3))) :=
            mul_le_mul_left hm1 _
        _ = w 2*(w (v 1)*(w (v 3)^2*w (subringIdentity D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ (w 2*w (v 0+v 1))*(w (v 1)*w (v 3)*w (subringIdentity D (v 1 / v 3))) :=
            mul_le_mul_left hL136 _
        _ = w 2*(w (v 1)*(w (v 0+v 1)*w (v 3)*w (subringIdentity D (v 1 / v 3)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_left _ _)) _) _
    · rw [map_mul, map_mul, map_mul, hL9]
      calc _ ≤ (w 2*w (v 1))*(w (v 3)*w (v 3)*w (subringIdentity D (v 2 / v 3))) :=
            mul_le_mul_left hL135 _
        _ = w 2*(w (v 1)*(w (v 3)^2*w (subringIdentity D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul, hL9]
      calc _ ≤ (w 2*w (v 0+v 1))*(w (v 1)*w (v 3)*w (subringIdentity D (v 1 / v 2))) :=
            mul_le_mul_left hL166 _
        _ = w 2*(w (v 1)*(w (v 0+v 1)*w (v 3)*w (subringIdentity D (v 1 / v 2)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_right _ _)) _) _
  set R := max (max (w (v 3)*w (v 1)*w (subringIdentity D (v 0 / v 1)))
      (w (v 3)^2*w (subringIdentity D (v 2 / v 3))))
      (max (w (v 0+v 1)*w (v 3)*w (subringIdentity D (v 1 / v 3)))
        (w (v 0+v 1)*w (v 3)*w (subringIdentity D (v 1 / v 2)))) with hR
  have hSig: w (v 1)*w w744042 ≤ R := by
    have e: w (2*v 1^2*w744042) = w (v 1)*w w744042*(w 2*w (v 1)) := by
      rw [map_mul, map_mul, map_pow, sq]; ac_rfl
    have hG' : w (v 1)*w w744042*(w 2*w (v 1)) ≤ R*(w 2*w (v 1)) := by
      rw [← e]; exact hG.trans (le_of_eq (by ac_rfl))
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero w503105 ha))).1 hG'
  by_cases hL57: R < w (v 1)*(w (nonnegativeMaxNonnegative D δ v)*w (v 3)^2)
  · have hlt: w w744042 < w (nonnegativeMaxNonnegative D δ v*v 3^2) := by
      rw [map_mul, map_pow]
      by_contra hc'
      rw [not_lt] at hc'
      exact absurd (lt_of_le_of_lt ((mul_le_mul_right hc' _).trans hSig) hL57) (lt_irrefl _)
    have heq := Valuation.map_eq_of_sub_lt w (x := -(nonnegativeMaxNonnegative D δ v*v 3^2))
      (y := nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3)*v 2^2)
      (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hlt)
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, hL9] at heq
    have hL120: w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3)) = w (nonnegativeMaxNonnegative D δ v) :=
      mul_right_cancel₀ (pow_ne_zero 2 hc) heq
    unfold maxNonnegative_2
    rw [hL58, hjs, hL120, hL38, hnn', hL28, hL17, e0, e1]
  · rw [not_lt] at hL57
    have hW: w (v 1)*w (v 3)^2*w (nonnegativeMaxNonnegative D δ v) ≤ R := by
      calc _ = w (v 1)*(w (nonnegativeMaxNonnegative D δ v)*w (v 3)^2) := by ac_rfl
        _ ≤ R := hL57
    have hW' : w (v 1)*w (v 3)^2*w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3)) ≤ R := by
      have h := Valuation.map_sub w w744042 (nonnegativeMaxNonnegative D δ v*v 3^2)
      have e: w744042 - nonnegativeMaxNonnegative D δ v*v 3^2 = nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3)*v 2^2 := by
        rw [w962639]; ring
      rw [e] at h
      simp only [map_mul, map_pow] at h
      rw [hL9] at h
      rcases le_max_iff.1 h with h | h
      · calc _ = w (v 1)*(w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3))*w (v 3)^2) := by ac_rfl
          _ ≤ w (v 1)*w w744042 := mul_le_mul_right h _
          _ ≤ R := hSig
      · calc _ = w (v 1)*(w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3))*w (v 3)^2) := by ac_rfl
          _ ≤ w (v 1)*(w (nonnegativeMaxNonnegative D δ v)*w (v 3)^2) := mul_le_mul_right h _
          _ ≤ R := hL57
    have hL23: w (v 1)*w (v 1)*w (subringIdentity D (v 0 / v 1))^7 / maxCoordinateValuation w v^2 ≤ pairedWronskianRatio D w v := by
      unfold pairedWronskianRatio; rw [hpp, hpp, hw01]; exact le_max_left _ _
    have hL21: w (v 3)*w (v 3)*w (subringIdentity D (v 2 / v 3))^7 / maxCoordinateValuation w v^2 ≤ pairedWronskianRatio D w v := by
      unfold pairedWronskianRatio; rw [hpp, hpp, hw01, hL9]; exact le_max_right _ _
    have hL64: w (v 1)*w (v 3)*w (subringIdentity D (v 1 / v 2))^7 / maxCoordinateValuation w v^2 ≤ maxWronskianRatio D w v :=
      calc _ = pp D w v 1 2 := by rw [hpp, hL9]
        _ ≤ maxWronskianRatio D w v := Finset.le_sup (f := fun p: Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1: Fin 4), (2: Fin 4)))
    have hL24: w (v 1)*w (v 3)*w (subringIdentity D (v 1 / v 3))^7 / maxCoordinateValuation w v^2 ≤ maxWronskianRatio D w v :=
      calc _ = pp D w v 1 3 := by rw [hpp]
        _ ≤ maxWronskianRatio D w v := Finset.le_sup (f := fun p: Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1: Fin 4), (3: Fin 4)))
    have hrel := w992141 D v hs hL0
    have hr1: w (v 1)*w (subringIdentity D (v 0 / v 1)) ≤
        max (w (v 3)*w (subringIdentity D (v 2 / v 3))) (w (v 0+v 1)*w (subringIdentity D (v 1 / v 3))) := by
      have h: w (v 0*subringIdentity D (v 0 / v 1)) ≤ max (w (v 2*subringIdentity D (v 2 / v 3)))
          (w ((v 0+v 1)*subringIdentity D (v 1 / v 3))) := by
        rw [show v 0*subringIdentity D (v 0 / v 1) = -(v 2*subringIdentity D (v 2 / v 3) +
          (v 0+v 1)*subringIdentity D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, hL9] at h; exact h
    have hL39: w (v 3)*w (subringIdentity D (v 2 / v 3)) ≤
        max (w (v 1)*w (subringIdentity D (v 0 / v 1))) (w (v 0+v 1)*w (subringIdentity D (v 1 / v 3))) := by
      have h: w (v 2*subringIdentity D (v 2 / v 3)) ≤ max (w (v 0*subringIdentity D (v 0 / v 1)))
          (w ((v 0+v 1)*subringIdentity D (v 1 / v 3))) := by
        rw [show v 2*subringIdentity D (v 2 / v 3) = -(v 0*subringIdentity D (v 0 / v 1) +
          (v 0+v 1)*subringIdentity D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, hL9] at h; exact h
    have hb := w718535 (w (v 1)) (w (v 3)) (w (v 0+v 1)) (maxCoordinateValuation w v) _ _ _ _ _
      (maxWronskianRatio D w v) (pairedWronskianRatio D w v) ha hc hnA hL23 hL21 hL64 hL24 hr1 hL39 hW
    have hb' := w718535 (w (v 1)) (w (v 3)) (w (v 0+v 1)) (maxCoordinateValuation w v) _ _ _ _ _
      (maxWronskianRatio D w v) (pairedWronskianRatio D w v) ha hc hnA hL23 hL21 hL64 hL24 hr1 hL39 hW'
    have hs1: smallerPairValuationRatio w v ≤ 1 := by
      rw [hL1, div_le_iff₀ (zero_lt_iff.2 hL27), one_mul, hnA]; exact min_le_max
    have hτ: w (v 0+v 1) / maxCoordinateValuation w v ≤ smallerPairValuationRatio w v := by
      rw [hL1, div_le_div_iff₀ (zero_lt_iff.2 hL27) (zero_lt_iff.2 hL27)]
      exact mul_le_mul_left (le_min hL2.le w214862.le) _
    have hs0: smallerPairValuationRatio w v ≠ 0 := by
      rw [hL1]; refine div_ne_zero ?_ hL27
      rcases min_choice (w (v 1)) (w (v 3)) with h | h <;> rw [h] <;> assumption
    have hab := w279269 (maxWronskianRatio D w v) (pairedWronskianRatio D w v) (smallerPairValuationRatio w v) (w (v 0+v 1) / maxCoordinateValuation w v)
      (maxNonnegative D w δ v) hn'.le hs1 hτ hs0 (by rw [hjs, hL1]; exact hb)
    have hab' := w279269 (maxWronskianRatio D w v) (pairedWronskianRatio D w v) (smallerPairValuationRatio w v) (w (v 0+v 1) / maxCoordinateValuation w v)
      (maxNonnegative D w δ (v ∘ Equiv.swap 2 3)) hn'.le hs1 hτ hs0 (by rw [hL58, hL1]; exact hb')
    unfold maxNonnegative_2
    rw [hL38, hnn', hL28, hL17, e0, e1, max_eq_left hab, max_eq_left hab']
theorem w555850 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x y: F) (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = D x / x - D y / y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w026211 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    w (x*y*subringIdentity D (x / y)^7) = w (y*x*subringIdentity D (y / x)^7) := by
  rw [w555850 D x y hx hy, w555850 D y x hy hx]
  have h: (D y / y - D x / x)^7 = -((D x / x - D y / y)^7) := by ring
  rw [h, mul_neg, Valuation.map_neg, mul_comm y x]
theorem w454169 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (a b c d: F) (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) (hd: d ≠ 0)
    (hs: a+b+c+d = 0) (W: Γ) (hW: W ≠ 0) (hL143: w a ≤ W) (hL184: w b ≤ W)
    (hL160: w c ≤ W) (hL126: w d ≤ W) (hab: W ≤ w (a+b)) :
    w (a*c*subringIdentity D (a / c)^7) ≤ w (a*b*subringIdentity D (a / b)^7) ∨
      w (a*c*subringIdentity D (a / c)^7) ≤ w (c*d*subringIdentity D (c / d)^7) := by
  have w759487: (a+b)*subringIdentity D (a / c) = b*subringIdentity D (a / b)+d*subringIdentity D (c / d) := by
    rw [w555850 D a c ha hc, w555850 D a b ha hb, w555850 D c d hc hd]
    have h0: D a+D b+D c+D d = 0 := by rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    have hA: a*(D a / a) = D a := mul_div_cancel₀ _ ha
    have hB: b*(D b / b) = D b := mul_div_cancel₀ _ hb
    have hC: c*(D c / c) = D c := mul_div_cancel₀ _ hc
    have hD: d*(D d / d) = D d := mul_div_cancel₀ _ hd
    linear_combination hA+hB+hC+hD+h0 - (D c / c)*hs
  have w573381: w (a+b)*w (subringIdentity D (a / c)) ≤
      max (w b*w (subringIdentity D (a / b))) (w d*w (subringIdentity D (c / d))) := by
    rw [← map_mul, w759487, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have hL117: W^7 ≠ 0 := pow_ne_zero _ hW
  have cancel: ∀ x y: Γ, x*W^7 ≤ y*W^7 → x ≤ y := fun x y h => by
    calc x = x*W^7*(W^7)⁻¹ := (mul_inv_cancel_right₀ hL117 x).symm
      _ ≤ y*W^7*(W^7)⁻¹ := mul_le_mul_left h _
      _ = y := mul_inv_cancel_right₀ hL117 y
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp (le_trans (mul_le_mul_left hab _) w573381) with h1 | h1
  · left
    apply cancel
    calc w a*w c*w (subringIdentity D (a / c))^7*W^7
        = w a*w c*(W*w (subringIdentity D (a / c)))^7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a*w c*(w b*w (subringIdentity D (a / b)))^7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w a*w b*w (subringIdentity D (a / b))^7*(w c*w b^6) := by
          rw [mul_pow, pow_succ (w b) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a*w b*w (subringIdentity D (a / b))^7*W^7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W^6) W]
          exact mul_le_mul' hL160 (pow_le_pow_left' hL184 6)
  · right
    apply cancel
    calc w a*w c*w (subringIdentity D (a / c))^7*W^7
        = w a*w c*(W*w (subringIdentity D (a / c)))^7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a*w c*(w d*w (subringIdentity D (c / d)))^7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w c*w d*w (subringIdentity D (c / d))^7*(w a*w d^6) := by
          rw [mul_pow, pow_succ (w d) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w c*w d*w (subringIdentity D (c / d))^7*W^7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W^6) W]
          exact mul_le_mul' hL143 (pow_le_pow_left' hL126 6)
theorem w228669 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) (hn: pairedWronskianRatio D w v < maxWronskianRatio D w v) :
    w (v 0+v 1) < maxCoordinateValuation w v := by
  by_contra hL69
  rw [not_lt] at hL69
  have h4: v 0+v 1+v 2+v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have hi: ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hW: maxCoordinateValuation w v ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w573381.ne 0))) (hi 0)).ne'
  have hsq: 0 < maxCoordinateValuation w v^2 := zero_lt_iff.mpr (pow_ne_zero _ hW)
  have hL113: maxCoordinateValuation w v ≤ w (v 1+v 0) := by rwa [add_comm]
  have hL101: maxCoordinateValuation w v ≤ w (v 2+v 3) := by
    rwa [show v 2+v 3 = -(v 0+v 1) by linear_combination h4, Valuation.map_neg]
  have hL109: maxCoordinateValuation w v ≤ w (v 3+v 2) := by rwa [add_comm]
  have hsym: ∀ i j, pp D w v i j = pp D w v j i := fun i j => by
    unfold pp
    rw [w026211 D w (v i) (v j) (w573381.ne i) (w573381.ne j)]
  have hL2: pp D w v 0 1 ≤ pairedWronskianRatio D w v := le_max_left _ _
  have h23: pp D w v 2 3 ≤ pairedWronskianRatio D w v := le_max_right _ _
  have hL19: pp D w v 1 0 ≤ pairedWronskianRatio D w v := by rw [hsym]; exact hL2
  have h32: pp D w v 3 2 ≤ pairedWronskianRatio D w v := by rw [hsym]; exact h23
  have hL32: ∀ a b c d: Fin 4, v a+v b+v c+v d = 0 → maxCoordinateValuation w v ≤ w (v a+v b) →
      pp D w v a b ≤ pairedWronskianRatio D w v → pp D w v c d ≤ pairedWronskianRatio D w v → pp D w v a c ≤ pairedWronskianRatio D w v := by
    intro a b c d hs hab hb hd
    rcases w454169 D w (v a) (v b) (v c) (v d) (w573381.ne a) (w573381.ne b) (w573381.ne c) (w573381.ne d)
      hs (maxCoordinateValuation w v) hW (hi a) (hi b) (hi c) (hi d) hab with h | h
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hb
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hd
  have hdiag: ∀ i, pp D w v i i ≤ pairedWronskianRatio D w v := fun i => by
    simp [pp, subringIdentity, div_self (w573381.ne i)]
  have hL54: ∀ c ∈ (Finset.univ: Finset (Fin 4 × Fin 4)), pp D w v c.1 c.2 ≤ pairedWronskianRatio D w v := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · exact hL2
    · exact hL32 0 1 2 3 (by linear_combination h4) hL69 hL2 h23
    · exact hL32 0 1 3 2 (by linear_combination h4) hL69 hL2 h32
    · exact hL19
    · exact hdiag 1
    · exact hL32 1 0 2 3 (by linear_combination h4) hL113 hL19 h23
    · exact hL32 1 0 3 2 (by linear_combination h4) hL113 hL19 h32
    · exact hL32 2 3 0 1 (by linear_combination h4) hL101 h23 hL2
    · exact hL32 2 3 1 0 (by linear_combination h4) hL101 h23 hL19
    · exact hdiag 2
    · exact h23
    · exact hL32 3 2 0 1 (by linear_combination h4) hL109 h32 hL2
    · exact hL32 3 2 1 0 (by linear_combination h4) hL109 h32 hL19
    · exact h32
    · exact hdiag 3
  exact absurd (Finset.sup_le hL54) (not_le.mpr hn)
theorem w039666 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (v: Fin 4 → F) (hA: w851393) (w573381: SubMatrixRelEqCases D v)
    (hw: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (hn: pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN: ¬ CondSuccCondition D w v): maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v := by
  have h4: v 0+v 1+v 2+v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have hi: ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hL37 := w228669 D w v w573381 hn
  have hL55: existsFrameFlat v 0 = v 2 := rfl
  have hL63: existsFrameFlat v 1 = v 3 := rfl
  have hL92: existsFrameFlat v 2 = v 0 := rfl
  have hL83: existsFrameFlat v 3 = v 1 := rfl
  have hL171: existsFrameFlat (existsFrameFlat v) = v := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨σ, w063764⟩ : ∃ σ: Equiv.Perm (Fin 4), existsFrameFlat v = v ∘ σ := by
    refine ⟨Equiv.swap 0 2*Equiv.swap 1 3, ?_⟩
    funext i
    fin_cases i <;> simp [existsFrameFlat, Equiv.swap_apply_def]
  have hnA: maxCoordinateValuation w (existsFrameFlat v) = maxCoordinateValuation w v := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        fin_cases i
        · exact hi 2
        · exact hi 3
        · exact hi 0
        · exact hi 1
    · exact Finset.sup_le fun i _ => by
        have h: ∀ j, w (existsFrameFlat v j) ≤ maxCoordinateValuation w (existsFrameFlat v) := fun j =>
          Finset.le_sup (f := fun j => w (existsFrameFlat v j)) (Finset.mem_univ j)
        fin_cases i
        · exact h 2
        · exact h 3
        · exact h 0
        · exact h 1
  have hpp: ∀ i j, pp D w (existsFrameFlat v) i j = pp D w v (σ i) (σ j) := fun i j => by
    unfold pp
    rw [hnA, w063764]
    rfl
  have hep: maxWronskianRatio D w (existsFrameFlat v) = maxWronskianRatio D w v := by
    unfold maxWronskianRatio
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [hpp]
      exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (existsFrameFlat v) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [hpp] using h
  have hnn: pairedWronskianRatio D w (existsFrameFlat v) = pairedWronskianRatio D w v := by
    simp only [pairedWronskianRatio, pp, hnA, hL55, hL63, hL92, hL83]
    exact max_comm _ _
  have hL1: smallerPairValuationRatio w (existsFrameFlat v) = smallerPairValuationRatio w v := by
    simp only [smallerPairValuationRatio, hnA, hL55, hL63, hL92, hL83]
    rw [min_comm]
  have hs: w (existsFrameFlat v 0+existsFrameFlat v 1) = w (v 0+v 1) := by
    rw [hL55, hL63, show v 2+v 3 = -(v 0+v 1) by linear_combination h4, Valuation.map_neg]
  have hL48: ¬ CondSuccCondition D w (existsFrameFlat v) := by
    rintro ⟨-, h1, h2⟩
    rw [hs, hL63] at h1
    rw [hs, hL83] at h2
    exact hN ⟨hn, h2, h1⟩
  have hL152: w (v 1) ≤ w (v 0+v 1) ∨ w (v 3) ≤ w (v 0+v 1) := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (v i))
  have hm' : maxCoordinateValuation w v = w (v m) := hm
  have hjs: maxNonnegative D w δ (existsFrameFlat v) = maxNonnegative D w δ v := by
    unfold maxNonnegative
    simp only [hN, hL48, hL55, hnA, ↓reduceIte]
    rcases hL152 with h | h
    · have h0: w (v 0) < maxCoordinateValuation w v := by
        refine lt_of_le_of_lt ?_ hL37
        have e := w.map_sub (v 0+v 1) (v 1)
        rw [add_sub_cancel_right] at e
        exact le_trans e (max_le le_rfl h)
      have h2: w (v 2) = maxCoordinateValuation w v := by
        by_contra hL0
        have hL94: w (v 2) < maxCoordinateValuation w v := lt_of_le_of_ne (hi 2) hL0
        fin_cases m
        · exact absurd hm' (ne_of_gt h0)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h hL37))
        · exact absurd hm' (ne_of_gt hL94)
        · have h23: w (v 2+v 3) = w (v 3) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le hL94 (le_of_eq hm'))
          rw [show v 2+v 3 = -(v 0+v 1) by linear_combination h4, Valuation.map_neg] at h23
          exact absurd (h23.trans hm'.symm) (ne_of_lt hL37)
      simp only [h2, ne_of_lt h0, ↓reduceIte]
    · have h2: w (v 2) < maxCoordinateValuation w v := by
        refine lt_of_le_of_lt ?_ hL37
        rw [show v 2 = -(v 0+v 1) - v 3 by linear_combination h4]
        refine le_trans (w.map_sub _ _) (max_le ?_ h)
        rw [Valuation.map_neg]
      have h0: w (v 0) = maxCoordinateValuation w v := by
        by_contra hL0
        have hL102: w (v 0) < maxCoordinateValuation w v := lt_of_le_of_ne (hi 0) hL0
        fin_cases m
        · exact absurd hm' (ne_of_gt hL102)
        · have hL2: w (v 0+v 1) = w (v 1) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le hL102 (le_of_eq hm'))
          exact absurd (hL2.trans hm'.symm) (ne_of_lt hL37)
        · exact absurd hm' (ne_of_gt h2)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h hL37))
      simp only [ne_of_lt h2, h0, hL171, ↓reduceIte]
  simp only [maxNonnegative_2, hep, hnn, hnA, hL1, hs, hjs]
theorem w480918 (nn maxWronskianRatio b sc x: Γ) (h1: nn < maxWronskianRatio) (h2: b < sc) (h3: sc ≤ 1)
    (hx: x ≤ max nn (b^7*maxWronskianRatio / sc^6)) :
    max ((sc*maxWronskianRatio)^6*x^8) (x^14) ≤
      max ((maxWronskianRatio*nn)^7) ((b^7*maxWronskianRatio^2 / sc^5)^7) := by
  have hL1: sc ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h2)
  have hbs: b / sc ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hL1), one_mul]; exact h2.le
  rcases le_max_iff.mp hx with hx | hx
  · have hL0: nn ≤ maxWronskianRatio := h1.le
    refine max_le (le_max_of_le_left ?_) (le_max_of_le_left ?_)
    · calc (sc*maxWronskianRatio)^6*x^8 ≤ (1*maxWronskianRatio)^6*nn^8 := by gcongr
        _ = maxWronskianRatio^6*nn^7*nn := by rw [one_mul, mul_assoc, ←     pow_succ]
        _ ≤ maxWronskianRatio^6*nn^7*maxWronskianRatio := by gcongr
        _ = (maxWronskianRatio*nn)^7 := by
          rw [mul_pow, pow_succ maxWronskianRatio 6]; simp only [mul_assoc, mul_comm]
    · calc x^14 ≤ nn^14 := by gcongr
        _ = nn^7*nn^7 := by rw [← pow_add]
        _ ≤ maxWronskianRatio^7*nn^7 := by gcongr
        _ = (maxWronskianRatio*nn)^7 := by rw [mul_pow]
  · refine max_le (le_max_of_le_right ?_) (le_max_of_le_right ?_)
    · calc (sc*maxWronskianRatio)^6*x^8 ≤ (sc*maxWronskianRatio)^6*(b^7*maxWronskianRatio / sc^6)^8 := by gcongr
        _ = (b^7*maxWronskianRatio^2 / sc^5)^7*(b / sc)^7 := by field_simp
        _ ≤ (b^7*maxWronskianRatio^2 / sc^5)^7*1 := by gcongr; exact pow_le_one' hbs 7
        _ = _ := mul_one _
    · calc x^14 ≤ (b^7*maxWronskianRatio / sc^6)^14 := by gcongr
        _ = (b^7*maxWronskianRatio^2 / sc^5)^7*(b / sc)^49 := by field_simp
        _ ≤ (b^7*maxWronskianRatio^2 / sc^5)^7*1 := by gcongr; exact pow_le_one' hbs 49
        _ = _ := mul_one _
theorem w257327 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    symbol D δ g h = δ g / g*subringIdentity D h - δ h / h*subringIdentity D g := by
  unfold symbol subringIdentity
  field_simp
theorem w103237 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w883997 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x: F): subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w184395 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    w (δ (g*h) / (g*h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh: g*h ≠ 0 := mul_ne_zero hg hh
  have key: δ (g*h) / (g*h) - δ g / g - δ h / h =
      (δ (g*h) - g*δ h - h*δ g) / (g*h) := by
    field_simp
    ring
  have hw0: w (g*h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h
theorem w517751 {F: Type} [Field F] (w: Valuation F Γ) (e: F) (he: w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])
theorem w898102 {F: Type} [Field F] [CharZero F] (w: Valuation F Γ) (δ q: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q): w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1: w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
    have e: δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have hL154: δ 0 = 0 := by
    have := hap.mul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have hL129: q 0 = 0 := by
    have := hfr.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  refine ⟨h1, ?_⟩
  have ha := hfr.add 1 (-1)
  rw [add_neg_cancel, hL154, hL129] at ha
  set Y := (0 - δ 1 - δ (-1)) / 2 with hY
  have hL124: w (q 1) ≤ 1 := by simpa using hfr.bound 1
  have hqm: w (q (-1)) ≤ 1 := by simpa using hfr.bound (-1)
  have w503105: w (2: F) ≤ 1 := by
    have := w.map_add 1 1
    rw [map_one, max_self, one_add_one_eq_two] at this
    exact this
  have hr: w (0 - q 1 - q (-1) - 1 * -1 - Y^2) ≤ 1 := by
    refine ha.trans ?_
    simp only [map_one, Valuation.map_neg, max_self, one_pow, mul_one]
    exact w503105
  have hL176: w (Y^2) ≤ 1 := by
    have e: Y^2 = (0 - q 1 - q (-1) - 1 * -1) - (0 - q 1 - q (-1) - 1 * -1 - Y^2) := by ring
    rw [e]
    refine Valuation.map_sub_le w ?_ hr
    refine Valuation.map_sub_le w ?_ (by simp)
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (by simp) hL124) hqm
  have hL157: w Y ≤ 1 := by
    by_contra hc
    push Not at hc
    have := one_lt_pow' hc (two_ne_zero)
    rw [← map_pow] at this
    exact absurd hL176 (not_le.mpr this)
  have hs: w (δ 1+δ (-1)) ≤ w 2 := by
    have e: δ 1+δ (-1) = -(2*Y) := by rw [hY]; field_simp; ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_right' hL157
  have e: δ (-1) = (δ 1+δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w hs h1
theorem w854809 {K F: Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (h1: w (δ 1) ≤ w 2) (hm1: w (δ (-1)) ≤ w 2)
    (v: Fin 4 → F) (hL0: ∀ i, v i ≠ 0) (hb: v 0+v 1 ≠ 0) (hs: v 2+v 3 = -(v 0+v 1)) :
    w ((nonnegativeMaxNonnegative D δ v - nonnegativeMaxNonnegative D δ (existsFrameFlat v))*(v 1*v 3)) ≤
      max (w ((v 0+v 1)*subringIdentity D ((v 0+v 1) / v 3))) (w ((v 0+v 1)*subringIdentity D (v 1 / v 3))) := by
  have h0 := hL0 0
  have hL25 := hL0 1
  have h3 := hL0 3
  have hX: v 1 / v 3 ≠ 0 := div_ne_zero hL25 h3
  have hh: (v 0+v 1) / v 3 ≠ 0 := div_ne_zero hb h3
  have hg1: v 3 / v 1 ≠ 0 := div_ne_zero h3 hL25
  have hL138: -((v 0+v 1) / v 3) ≠ 0 := neg_ne_zero.mpr hh
  have hg2: -(v 0+v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hL25
  have e1 := w184395 w δ hap _ _ hX hg1
  have e2 := w184395 w δ hap _ _ hL138 hg1
  have w694113 := w184395 w δ hap (-1) _ (by norm_num) hh
  have hL67: v 1 / v 3*(v 3 / v 1) = 1 := by field_simp
  have hL68: -((v 0+v 1) / v 3)*(v 3 / v 1) = -(v 0+v 1) / v 1 := by field_simp
  have hL76: -1*((v 0+v 1) / v 3) = -((v 0+v 1) / v 3) := by ring
  rw [hL67] at e1
  rw [hL68] at e2
  rw [hL76] at w694113
  obtain ⟨hL42, w400209, e1⟩ : ∃ x, x = δ 1 / 1 - δ (v 1 / v 3) / (v 1 / v 3) -
      δ (v 3 / v 1) / (v 3 / v 1) ∧ w x ≤ w 2 := ⟨_, rfl, e1⟩
  obtain ⟨E2, hL44, e2⟩ : ∃ x, x = δ (-(v 0+v 1) / v 1) / (-(v 0+v 1) / v 1) -
      δ (-((v 0+v 1) / v 3)) / (-((v 0+v 1) / v 3)) - δ (v 3 / v 1) / (v 3 / v 1) ∧
      w x ≤ w 2 := ⟨_, rfl, e2⟩
  obtain ⟨w209888, w303042, w694113⟩ : ∃ x, x = δ (-((v 0+v 1) / v 3)) / (-((v 0+v 1) / v 3)) -
      δ (-1) / (-1) - δ ((v 0+v 1) / v 3) / ((v 0+v 1) / v 3) ∧ w x ≤ w 2 := ⟨_, rfl, w694113⟩
  have ja: nonnegativeMaxNonnegative D δ (existsFrameFlat v) =
      (v 2+v 3)*jjImpl D δ (v 3 / v 1) ((v 2+v 3) / v 1) / (v 3*v 1) := rfl
  have key: (nonnegativeMaxNonnegative D δ v - nonnegativeMaxNonnegative D δ (existsFrameFlat v))*(v 1*v 3) =
      (v 0+v 1)*subringIdentity D ((v 0+v 1) / v 3)*((δ 1 / 1 - hL42) / 2) +
      (v 0+v 1)*subringIdentity D (v 1 / v 3)*((E2+w209888+δ (-1) / (-1)) / 2) := by
    rw [ja, hs]
    unfold nonnegativeMaxNonnegative jjImpl
    rw [w257327 D δ _ _ hX hh, w257327 D δ _ _ hg1 hg2, w400209, hL44, w303042,
      w103237 D (v 1) (v 3) hL25 h3, w103237 D (v 0+v 1) (v 3) hb h3,
      w103237 D (v 3) (v 1) h3 hL25,
      w103237 D (-(v 0+v 1)) (v 1) (neg_ne_zero.mpr hb) hL25, w883997]
    field_simp
    ring
  have ha: w ((δ 1 / 1 - hL42) / 2) ≤ 1 := by
    rw [div_one]
    exact w517751 w _ (Valuation.map_sub_le w h1 e1)
  have hb' : w ((E2+w209888+δ (-1) / (-1)) / 2) ≤ 1 := by
    refine w517751 w _ ?_
    rw [div_neg, div_one, ← sub_eq_add_neg]
    exact Valuation.map_sub_le w (le_trans (Valuation.map_add w _ _) (max_le e2 w694113)) hm1
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' ha).trans (le_max_left _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' hb').trans (le_max_right _ _)
theorem w880099 (m1 w894543 A sc j hL29 w916073 nn maxWronskianRatio b: Γ) (hm1: m1 ≠ 0) (hL36: w894543 ≠ 0)
    (hA: A = max m1 w894543) (hL1: sc = min m1 w894543 / A)
    (hj: j*(m1*w894543) ≤ max hL29 w916073) (hL82: hL29^7 ≤ nn*(sc^5*A^7))
    (hL79: w916073^7 ≤ b^7*maxWronskianRatio / sc^6*(sc^5*A^7)) :
    (m1*w894543)^2*j^7*A^3 ≤ max nn (b^7*maxWronskianRatio / sc^6) := by
  have hL18: A ≠ 0 := by rw [hA]; rcases le_total m1 w894543 with h | h <;> simp [h, hm1, hL36]
  have hL125: min m1 w894543 ≠ 0 := by rcases le_total m1 w894543 with h | h <;> simp [h, hm1, hL36]
  have hL41: sc ≠ 0 := by rw [hL1]; exact div_ne_zero hL125 hL18
  have hm: m1*w894543 = sc*A^2 := by
    rw [hL1, ← min_mul_max m1 w894543, ← hA]; field_simp
  have hc: sc^5*A^7 ≠ 0 := mul_ne_zero (pow_ne_zero _ hL41) (pow_ne_zero _ hL18)
  have e: (m1*w894543)^2*j^7*A^3 = (j*(m1*w894543))^7 / (sc^5*A^7) := by
    rw [hm]; field_simp
  rw [e, div_le_iff₀ (zero_lt_iff.mpr hc)]
  rcases le_max_iff.mp hj with h | h
  · calc (j*(m1*w894543))^7 ≤ hL29^7 := by gcongr
      _ ≤ nn*(sc^5*A^7) := hL82
      _ ≤ _ := by gcongr; exact le_max_left _          _
  · calc (j*(m1*w894543))^7 ≤ w916073^7 := by gcongr
      _ ≤ b^7*maxWronskianRatio / sc^6*(sc^5*A ^     7) := hL79
      _ ≤ _ := by gcongr; exact le_max_right           _ _
theorem w324029 (m A o nn: Γ) (hL18: A ≠ 0) (hp: m*m*o^7 / A^2 ≤ nn) :
    (m*o)^7 ≤ nn*((m / A)^5*A^7) := by
  calc (m*o)^7 = m*m*o^7 / A^2*((m / A)^5*A^7) := by field_simp
    _ ≤ _ := by gcongr
theorem w949212 (m1 w894543 A sc o be maxWronskianRatio: Γ) (hL18: A ≠ 0) (hL41: sc ≠ 0)
    (hm: m1*w894543 = sc*A^2) (hp: m1*w894543*o^7 / A^2 ≤ maxWronskianRatio) :
    (be*o)^7 ≤ (be / A)^7*maxWronskianRatio / sc^6*(sc^5*A^7) := by
  calc (be*o)^7 = (be / A)^7*(m1*w894543*o^7 / A^2) / sc^6*(sc^5*A^7) := by
        rw [hm]; field_simp
    _ ≤ _ := by gcongr; exact zero_le
theorem w108864 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Fin 4 → F) (hL0: ∀ i, v i ≠ 0) (hb: v 0+v 1 ≠ 0)
    (hsum: v 0+v 1+v 2+v 3 = 0) :
    (v 0+v 1)*subringIdentity D ((v 0+v 1) / v 3) = -(v 2*subringIdentity D (v 2 / v 3)) ∧
    (v 0+v 1)*subringIdentity D ((v 0+v 1) / v 3) =
      v 0*subringIdentity D (v 0 / v 1)+(v 0+v 1)*subringIdentity D (v 1 / v 3) := by
  have hD: D (v 0)+D (v 1)+D (v 2)+D (v 3) = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have h0 := hL0 0
  have h1 := hL0 1
  have h2 := hL0 2
  have h3 := hL0 3
  rw [w103237 D (v 0+v 1) (v 3) hb h3, w103237 D (v 2) (v 3) h2 h3,
    w103237 D (v 0) (v 1) h0 h1, w103237 D (v 1) (v 3) h1 h3]
  unfold subringIdentity
  rw [map_add]
  constructor
  · field_simp
    linear_combination v 3*hD - D (v 3)*hsum
  · field_simp
    ring
theorem w097376 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (v: Fin 4 → F) (hA: w851393) (w573381: SubMatrixRelEqCases D v)
    (hw: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (hn: pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN: CondSuccCondition D w v): maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v := by
  have hCF: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ1, hL84⟩ := w898102 w δ q hap hfr
  obtain ⟨heq, hL0, hoff, -⟩ := w573381
  have hN' := hN
  obtain ⟨hnn, hb1, hL20⟩ := hN
  have hsum: v 0+v 1+v 2+v 3 = 0 := by simpa [Fin.sum_univ_four] using heq
  have hs: v 2+v 3 = -(v 0+v 1) := by linear_combination hsum
  have hbe: v 0+v 1 ≠ 0 := hoff 0 1 (by decide)
  have hw0: w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rwa [add_sub_cancel_right] at this
  have w503105: w (v 2) = w (v 3) := by
    have h' : w (-(v 0+v 1)) < w (v 3) := by rwa [Valuation.map_neg]
    have := Valuation.map_sub_eq_of_lt_right w h'
    rwa [← hs, add_sub_cancel_right] at this
  have hm1: w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hL0 1)
  have hL36: w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hL0 3)
  have hnA: maxCoordinateValuation w v = max (w (v 1)) (w (v 3)) := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, w503105]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have hL51: maxCoordinateValuation w (existsFrameFlat v) = maxCoordinateValuation w v := by
    rw [hnA]
    unfold maxCoordinateValuation
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [existsFrameFlat, hw0, w503105]
    · exact max_le (Finset.le_sup (f := fun i => w (existsFrameFlat v i)) (Finset.mem_univ 3))
        (Finset.le_sup (f := fun i => w (existsFrameFlat v i)) (Finset.mem_univ 1))
  have hL18: maxCoordinateValuation w v ≠ 0 := by
    rw [hnA]; rcases le_total (w (v 1)) (w (v 3)) with h | h <;> simp [h, hm1, hL36]
  have hσ: existsFrameFlat v = v ∘ ⇑(Equiv.swap (0: Fin 4) 2*Equiv.swap (1: Fin 4) 3) := by
    funext i
    fin_cases i <;> simp [existsFrameFlat, Equiv.swap_apply_def]
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D w (existsFrameFlat v) = Arithmetic.LevelSeven.maxWronskianRatio D w v := by
    rw [hσ]; exact (w710050 D w v _).1
  have hL95: Arithmetic.LevelSeven.pairedWronskianRatio D w (existsFrameFlat v) = Arithmetic.LevelSeven.pairedWronskianRatio D w v := by
    have e: Arithmetic.LevelSeven.pairedWronskianRatio D w (existsFrameFlat v) = max (pp D w v 2 3) (pp D w v 0 1) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio pp
      rw [hL51]
      rfl
    rw [e, max_comm]
    rfl
  have hL1: smallerPairValuationRatio w v = min (w (v 1)) (w (v 3)) / maxCoordinateValuation w v := by
    unfold smallerPairValuationRatio
    rw [hw0, w503105, max_self, max_self]
  have hL140: smallerPairValuationRatio w (existsFrameFlat v) = smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio
    rw [hL51]
    show min (max (w (v 2)) (w (v 3))) (max (w (v 0)) (w (v 1))) / maxCoordinateValuation w v = _
    rw [min_comm]
  have hL147: w (existsFrameFlat v 0+existsFrameFlat v 1) = w (v 0+v 1) := by
    show w (v 2+v 3) = _
    rw [hs, Valuation.map_neg]
  have hL48: CondSuccCondition D w (existsFrameFlat v) := by
    refine ⟨by rw [hL95, hep]; exact hnn, ?_, ?_⟩
    · show w (v 2+v 3) < w (v 3)
      rw [hs, Valuation.map_neg]; exact hL20
    · show w (v 2+v 3) < w (v 1)
      rw [hs, Valuation.map_neg]; exact hb1
  have hL31: ∏ i, existsFrameFlat v i = ∏ i, v i := by
    simp only [Fin.prod_univ_four]
    show v 2*v 3*v 0*v 1 = _
    ring
  have hL145: Arithmetic.LevelSeven.maxNonnegative D w δ v = w ((∏ i, v i)*nonnegativeMaxNonnegative D δ v^7)*maxCoordinateValuation w v^3 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_pos hN']
  have hL161: Arithmetic.LevelSeven.maxNonnegative D w δ (existsFrameFlat v) =
      w ((∏ i, v i)*nonnegativeMaxNonnegative D δ (existsFrameFlat v)^7)*maxCoordinateValuation w v^3 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_pos hL48, hL31, hL51]
  have hwP: w (∏ i, v i) = (w (v 1)*w (v 3))^2 := by
    simp only [Fin.prod_univ_four, map_mul]
    rw [hw0, w503105, mul_pow, sq, sq]
    simp only [mul_comm, mul_left_comm]
  have hL24: pp D w v 1 3 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w v :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ ((1, 3): Fin 4 × Fin 4))
  have hL21: pp D w v 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := le_max_right _ _
  have hL23: pp D w v 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := le_max_left _ _
  have hL148: pp D w v 1 3 = w (v 1)*w (v 3)*w (subringIdentity D (v 1 / v 3))^7 / maxCoordinateValuation w v^2 := by
    simp only [pp, map_mul, map_pow]
  have hL142: pp D w v 2 3 = w (v 3)*w (v 3)*w (subringIdentity D (v 2 / v 3))^7 / maxCoordinateValuation w v^2 := by
    simp only [pp, map_mul, map_pow, w503105]
  have hL164: pp D w v 0 1 = w (v 1)*w (v 1)*w (subringIdentity D (v 0 / v 1))^7 / maxCoordinateValuation w v^2 := by
    simp only [pp, map_mul, map_pow, hw0]
  rw [hL148] at hL24
  rw [hL142] at hL21
  rw [hL164] at hL23
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  rw [hL161, hL145, hep, hL95, hL140, hL147, hL51]
  by_cases hL14: w (nonnegativeMaxNonnegative D δ (existsFrameFlat v)) = w (nonnegativeMaxNonnegative D δ v)
  · rw [map_mul, map_mul, map_pow, map_pow, hL14]
  set J := nonnegativeMaxNonnegative D δ v with w094489
  set J' := nonnegativeMaxNonnegative D δ (existsFrameFlat v) with w436032
  have hL114: w J ≤ w (J - J') ∧ w J' ≤ w (J - J') := by
    rcases lt_or_gt_of_ne hL14 with h | h
    · rw [Valuation.map_sub_eq_of_lt_left w h]; exact ⟨le_rfl, h.le⟩
    · rw [Valuation.map_sub_eq_of_lt_right w h]; exact ⟨h.le, le_rfl⟩
  have hd := w854809 D w δ hap hδ1 hL84 v hL0 hbe hs
  rw [← w094489, ← w436032, map_mul, map_mul] at hd
  obtain ⟨hL159, w944724⟩ := w108864 D v hL0 hbe hsum
  set A := maxCoordinateValuation w v with w948971
  set m1 := w (v 1) with w774925
  set w894543 := w (v 3) with w201607
  set hL15 := smallerPairValuationRatio w v with w561344
  set b := w (v 0+v 1) / A with w860044
  set w898693 := Arithmetic.LevelSeven.maxWronskianRatio D w v with w212367
  set w870324 := Arithmetic.LevelSeven.pairedWronskianRatio D w v with w501169
  have hL41: hL15 ≠ 0 := by
    rw [hL1]
    refine div_ne_zero ?_ hL18
    rcases le_total m1 w894543 with h | h <;> simp [h, hm1, hL36]
  have hm: m1*w894543 = hL15*A^2 := by
    rw [hL1, hnA, ← min_mul_max m1 w894543]; field_simp
  have hL156: b < hL15 := by
    rw [hL1]
    exact div_lt_div_of_pos_right (lt_min hb1 hL20) (zero_lt_iff.mpr hL18)
  have hL87: hL15 ≤ 1 := by
    rw [hL1, div_le_iff₀ (zero_lt_iff.mpr hL18), one_mul, hnA]
    exact min_le_max
  have hL79: w ((v 0+v 1)*subringIdentity D (v 1 / v 3))^7 ≤
      b^7*w898693 / hL15^6*(hL15^5*A^7) := by
    rw [map_mul]
    exact w949212 m1 w894543 A hL15 _ _ w898693 hL18 hL41 hm hL24
  obtain ⟨hL29, hL82, w450578⟩ : ∃ hL29: Γ, hL29^7 ≤ w870324*(hL15^5*A^7) ∧
      w ((v 0+v 1)*subringIdentity D ((v 0+v 1) / v 3)) ≤ max hL29 (w ((v 0+v 1)*subringIdentity D (v 1 / v 3))) := by
    rcases le_total w894543 m1 with h | h
    · refine ⟨w (v 2*subringIdentity D (v 2 / v 3)), ?_, ?_⟩
      · have hL28: hL15 = w894543 / A := by rw [hL1, hnA, min_eq_right h]
        rw [map_mul, w503105, hL28]
        exact w324029 w894543 A _ w870324           hL18 hL21
      · rw [hL159, Valuation.map_neg]; exact le_max_left _ _
    · refine ⟨w (v 0*subringIdentity D (v 0 / v 1)), ?_, ?_⟩
      · have hL28: hL15 = m1 / A := by rw [hL1, hnA, min_eq_left h]
        rw [map_mul, hw0, hL28]
        exact w324029 m1 A _ w870324           hL18 hL23
      · rw [w944724]; exact Valuation.map_add w _ _
  have hL107: ∀ j: Γ, j ≤ w (J - J') →
      (m1*w894543)^2*j^7*A^3 ≤ max w870324 (b^7*w898693 / hL15^6) := by
    intro j hj
    refine w880099 m1 w894543 A hL15 j hL29 _ w870324 w898693 b hm1 hL36 hnA hL1 ?_ hL82 hL79
    calc j*(m1*w894543) ≤ w (J - J')*(m1*w894543) := by gcongr
      _ ≤ max (w ((v 0+v 1)*subringIdentity D ((v 0+v 1) / v 3)))
          (w ((v 0+v 1)*subringIdentity D (v 1 / v 3))) := by exact  hd
      _ ≤ _ := max_le w450578 (le_max_right _ _)
  have habs := fun x hx => w480918 w870324 w898693 b hL15 x hnn hL156 hL87 hx
  rw [map_mul, map_mul, map_pow, map_pow, hwP]
  rw [max_eq_left (habs _ (hL107 _ hL114.2)), max_eq_left (habs _ (hL107 _ hL114.1))]
end w117286
theorem w532855: w466008 := by
  unfold w466008 v652425 Val w775528
  intro hA K F _ _ _ _ _ D u hu w δ q hw hap hfr
  have hB: ∀ v: Fin 4 → F, SubMatrixRelEqCases D v → ∀ i j: Fin 3, pairedWronskianRatio D w (toFunInvFun i v) < maxWronskianRatio D w v →
      pairedWronskianRatio D w (toFunInvFun j v) < maxWronskianRatio D w v → i = j := fun v w573381 => w117286.w428455 D w v w573381
  have hC: ∀ (v: Fin 4 → F) (τ: Equiv.Perm (Fin 4)), maxWronskianRatio D w (v ∘ τ) = maxWronskianRatio D w v ∧
      (NonnegativeMaxNonnegativeCondition D w (v ∘ τ) ↔ NonnegativeMaxNonnegativeCondition D w v) ∧ (SubMatrixRelEqCases D v → SubMatrixRelEqCases D (v ∘ τ)) :=
    fun v τ => w117286.w710050 D w v τ
  have hgen: ∀ v: Fin 4 → F, SubMatrixRelEqCases D v → pairedWronskianRatio D w v < maxWronskianRatio D w v →
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v ∧ maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v ∧
      maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v := by
    intro v w573381 hn
    by_cases hN: CondSuccCondition D w v
    · exact ⟨w117286.w765012 D w δ q v hA w573381 hw hap hfr hn hN,
        w117286.w079644 D w δ q v hA w573381 hw hap hfr hn hN,
        w117286.w097376 D w δ q v hA w573381 hw hap hfr hn hN⟩
    · exact ⟨w117286.w581244 D w δ q v hA w573381 hw hap hfr hn hN,
        w117286.w186818 D w δ q v hA w573381 hw hap hfr hn hN,
        w117286.w039666 D w δ q v hA w573381 hw hap hfr hn hN⟩
  have hA' := w117286.w024176 D w δ u hu (hB u hu)
  refine ⟨hA'.1, fun σ => ?_, hA'.2⟩
  by_cases hz: NonnegativeMaxNonnegativeCondition D w u
  · exact w117286.w169273 D w δ u hB hgen hC hu σ hz ((hC u σ).2.1.mpr hz)
  · exact w117286.w081236 D w δ u (w117286.w468269 D w δ hw hap) hu σ (hC u σ).1 hz
      (fun h => hz ((hC u σ).2.1.mp h))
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
theorem w161561 (γ: Γ) :
    γ = 0 ∨ ∃ (r: ℝ) (n: ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    conv_lhs => rw [← WithZero.coe_unzero h]
    rfl
theorem w482420 (r: ℝ) (n: ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) = r := by
  unfold logLeNatAbs
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl
theorem w866515 (r: ℝ) (n: ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) = -n := by
  unfold primrecSucc
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl
theorem w651725: ∃ φ: Γ →*₀ Γ, Monotone φ ∧ (∀ γ, primrecSucc γ = 0 → φ γ = γ) ∧
    ∀ a b: Γ, logLeNatAbs a = logLeNatAbs b → (a = 0 ↔ b = 0) → φ a = φ b := by
  let f: Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0: ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_+_)
        congr 1 }
  have hf: Monotone f := by
    intro x y hxy
    have hxy' := Multiplicative.toAdd_le.mpr hxy
    rw [← Multiplicative.toAdd_le]
    show (toLex ((ofLex (Multiplicative.toAdd x)).1, (0: ℤ)): ℝ ×ₗ ℤ) ≤
      toLex ((ofLex (Multiplicative.toAdd y)).1, (0: ℤ))
    rw [Prod.Lex.toLex_le_toLex']
    exact ⟨Prod.Lex.monotone_fst (Multiplicative.toAdd x) (Multiplicative.toAdd y) hxy',
      fun _ => le_rfl⟩
  have hL28: ∀ (r: ℝ) (n: ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)): Γ) = ((Multiplicative.ofAdd (toLex (r, (0: ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)): Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_⟩
  · rcases w161561 γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [w866515] at hγ
      have hn: n = 0 := by omega
      rw [hL28, hn]
  · rcases w161561 a with ha | ⟨r, n, rfl⟩
    · have hb: b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases w161561 b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [w482420, w482420] at hab
        rw [hL28, hL28, hab]
theorem w925295 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (S: DualNumberInProof 2 K F D) (d: S.Dir) :
    S.w d 2 < 1 ∧ S.finsuppStrictBound 2 < 1 ∧
      ∀ v: Fin 4 → F, pairedWronskianRatio D S.finsuppStrictBound v < maxWronskianRatio D S.finsuppStrictBound v → pairedWronskianRatio D (S.w d) v < maxWronskianRatio D (S.w d) v := by
  obtain ⟨φ, w584886, w701573, w520599⟩ := w651725
  have hw: ∀ g, φ (S.w d g) = S.finsuppStrictBound g := by
    intro g
    rw [w520599 (S.w d g) (S.finsuppStrictBound g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact w701573 _ (S.hPrimrecSuccEqZero g)
  have h2: S.w d 2 = S.finsuppStrictBound 2 := by
    have hc := S.const d 2
    rw [map_ofNat] at hc
    rw [← w701573 _ hc, hw]
  have hs: S.finsuppStrictBound 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  refine ⟨h2 ▸ hs, hs, fun v w573381 => ?_⟩
  have hL10: (⊥ : Γ) = 0 := rfl
  have hbot: φ ⊥ = ⊥ := by rw [hL10, map_zero]
  have hsup: ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => w584886.map_sup x y
  have hnA: φ (maxCoordinateValuation (S.w d) v) = maxCoordinateValuation S.finsuppStrictBound v := by
    unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (v i)
  have hpp: ∀ i j, φ (pp D (S.w d) v i j) = pp D S.finsuppStrictBound v i j := by
    intro i j
    unfold Arithmetic.LevelSeven.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep: φ (maxWronskianRatio D (S.w d) v) = maxWronskianRatio D S.finsuppStrictBound v := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn: φ (pairedWronskianRatio D (S.w d) v) = pairedWronskianRatio D S.finsuppStrictBound v := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [hsup, hpp, hpp]
  by_contra h
  have hle := w584886 (not_lt.mp h)
  rw [hep, hnn] at hle
  exact absurd w573381 (not_lt.mpr hle)
theorem w425184 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ δ' : F → F) (φ g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    jjImpl D δ' g h - jjImpl D δ g h =
      ((δ' g - δ g - φ*D g) / g*subringIdentity D h - (δ' h - δ h - φ*D h) / h*subringIdentity D g) / 2 := by
  unfold jjImpl symbol subringIdentity
  rw [← sub_div]
  congr 1
  field_simp
  ring
theorem w601583 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (g h: F) :
    S.finsuppStrictBound (jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h) ≤ max (S.finsuppStrictBound (subringIdentity D g)) (S.finsuppStrictBound (subringIdentity D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  by_cases hg: g = 0
  · simp [hg, jjImpl, symbol]
  by_cases hh: h = 0
  · simp [hh, jjImpl, symbol]
  by_cases h2: (2: F) = 0
  · rw [w425184 K F D S.δ0 (S.δ d) φ g h hg hh, h2, div_zero, map_zero]
    exact zero_le
  have w503105: 0 < S.finsuppStrictBound 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
  have he: ∀ x: F, x ≠ 0 → S.finsuppStrictBound ((S.δ d x - S.δ0 x - φ*D x) / x) ≤ S.finsuppStrictBound 2 := by
    intro x hx
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact hφ x
  rw [w425184 K F D S.δ0 (S.δ d) φ g h hg hh, map_div₀, div_le_iff₀ w503105]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he g hg) (le_max_right _ _)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he h hh) (le_max_left _ _)
theorem w993191: ∃ ρ: Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y: Γ, ρ x = ρ y → logLeNatAbs x = logLeNatAbs y) ∧
    (∀ x y: Γ, (x = 0 ↔ y = 0) → logLeNatAbs x = logLeNatAbs y → ρ x = ρ y) := by
  let f: Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf: Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg: ∀ a: Multiplicative (ℝ ×ₗ ℤ), logLeNatAbs (a: Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold logLeNatAbs
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]
theorem w912370 {F: Type} [Field F] {K: Type} [Field K] [Algebra K F]
    (D: Derivation K F F) (ρ: Γ →*₀ WithZero (Multiplicative ℝ)) (hm: Monotone ρ)
    (w w' : Valuation F Γ) (hw: ∀ g, ρ (w g) = ρ (w' g)) (v: Fin 4 → F) (X: F) :
    ρ (maxWronskianRatio D w v) = ρ (maxWronskianRatio D w' v) ∧
      ρ (w ((∏ i, v i)*X^7) / maxCoordinateValuation w v^4) = ρ (w' ((∏ i, v i)*X^7) / maxCoordinateValuation w' v^4) := by
  have hsup: ∀ {ι: Type} (s: Finset ι) (f: ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn: ρ (maxCoordinateValuation w v) = ρ (maxCoordinateValuation w' v) := by
    unfold maxCoordinateValuation; rw [hsup, hsup]; congr 1; funext i; exact hw _
  refine ⟨?_, ?_⟩
  · unfold maxWronskianRatio; rw [hsup, hsup]; congr 1; funext c
    simp only [Function.comp, pp, map_div₀, map_pow, hn, hw]
  · rw [map_div₀, map_div₀, map_pow, map_pow, hn, hw]
theorem w178957 {F: Type} [Field F] {K: Type} [Field K] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (X: F)
    (h: w X ≤ max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 2 / v 3)))) :
    w ((∏ i, v i)*X^7) / maxCoordinateValuation w v^4 ≤ maxWronskianRatio D w v := by
  have hn: ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hpe: ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  by_cases hN: maxCoordinateValuation w v = 0
  · rw [hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have hN2: (0: Γ) < maxCoordinateValuation w v^2 := pow_pos (zero_lt_iff.2 hN) 2
  have hq: ∀ a b, w (v a)*w (v b) / maxCoordinateValuation w v^2 ≤ 1 := fun a b =>
    (div_le_one₀ hN2).2 (by rw [sq]; exact mul_le_mul' (hn a) (hn b))
  have h4: maxCoordinateValuation w v^4 = maxCoordinateValuation w v^2*maxCoordinateValuation w v^2 := by rw [← pow_add]
  rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  rcases le_total (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 2 / v 3))) with h1 | h1
  · rw [max_eq_right h1] at h
    calc w (v 0)*w (v 1)*w (v 2)*w (v 3)*w X^7 / maxCoordinateValuation w v^4
        ≤ w (v 0)*w (v 1)*w (v 2)*w (v 3)*w (subringIdentity D (v 2 / v 3))^7 / maxCoordinateValuation w v^4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 2 3*(w (v 0)*w (v 1) / maxCoordinateValuation w v^2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 2 3*1 := mul_le_mul_right (hq 0 1) _
      _ ≤ maxWronskianRatio D w v := by rw [mul_one]; exact hpe 2 3
  · rw [max_eq_left h1] at h
    calc w (v 0)*w (v 1)*w (v 2)*w (v 3)*w X^7 / maxCoordinateValuation w v^4
        ≤ w (v 0)*w (v 1)*w (v 2)*w (v 3)*w (subringIdentity D (v 1 / v 3))^7 / maxCoordinateValuation w v^4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 1 3*(w (v 0)*w (v 2) / maxCoordinateValuation w v^2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 1 3*1 := mul_le_mul_right (hq 0 2) _
      _ ≤ maxWronskianRatio D w v := by rw [mul_one]; exact hpe 1 3
theorem w675388 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (v: Fin 4 → F) :
    logLeNatAbs (max (maxWronskianRatio D (S.w d) v) (matrixIdentityEqToP D (S.w d) (S.δ d) v)) = logLeNatAbs (max (maxWronskianRatio D S.finsuppStrictBound v) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 v)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := w993191
  apply hlg
  have hw: ∀ g, ρ (S.w d g) = ρ (S.finsuppStrictBound g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have hw0: ∀ g, ρ (S.finsuppStrictBound g) = ρ (S.finsuppStrictBound g) := fun _ => rfl
  set w214124 := jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3) with w966046
  set hL39 := jjImpl D (S.δ d) (v 1 / v 3) (v 2 / v 3) with w660390
  have hL84: matrixIdentityEqToP D (S.w d) (S.δ d) v = S.w d ((∏ i, v i)*hL39^7) / maxCoordinateValuation (S.w d) v^4 := rfl
  have hj0: matrixIdentityEqToP D S.finsuppStrictBound S.δ0 v = S.finsuppStrictBound ((∏ i, v i)*w214124^7) / maxCoordinateValuation S.finsuppStrictBound v^4 := rfl
  obtain ⟨he, w537968⟩ := w912370 D ρ hm (S.w d) S.finsuppStrictBound hw v hL39
  rw [hm.map_max, hm.map_max, he, hL84, w537968, hj0]
  have hB: S.finsuppStrictBound (hL39 - w214124) ≤ max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 2 / v 3))) :=
    w601583 K F D S d (v 1 / v 3) (v 2 / v 3)
  by_cases hc: max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 2 / v 3))) < S.finsuppStrictBound w214124
  · have hx: S.finsuppStrictBound hL39 = S.finsuppStrictBound w214124 := by
      have := Valuation.map_add_eq_of_lt_left S.finsuppStrictBound (lt_of_le_of_lt hB hc)
      rwa [add_sub_cancel] at this
    rw [map_mul, map_mul, map_pow, map_pow, hx]
  · push Not at hc
    have hd: S.finsuppStrictBound hL39 ≤ max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 2 / v 3))) := by
      have := Valuation.map_add S.finsuppStrictBound w214124 (hL39 - w214124)
      rw [add_sub_cancel] at this
      exact this.trans (max_le hc hB)
    rw [max_eq_left (hm (w178957 D S.finsuppStrictBound v hL39 hd)),
      max_eq_left (hm (w178957 D S.finsuppStrictBound v w214124 hc))]
theorem w433440 (γ: Γ) (n: ℕ) (hn: n ≠ 0): logLeNatAbs (γ^n) = n*logLeNatAbs γ := by
  by_cases h: γ = 0
  · subst h; simp [logLeNatAbs, zero_pow hn]
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [← WithZero.coe_pow]
    simp [logLeNatAbs, toAdd_pow]
theorem w426572 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    logLeNatAbs (max a b) = max (logLeNatAbs a) (logLeNatAbs b) := by
  have key: ∀ x y: Γ, x ≠ 0 → y ≠ 0 → x ≤ y → logLeNatAbs x ≤ logLeNatAbs y := by
    intro x y hx hy hxy
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    simp only [logLeNatAbs, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (key a b ha hb h)]
  · rw [max_eq_left h, max_eq_left (key b a hb ha h)]
theorem w401706 (f: Fin 4 → Γ) (hf: ∀ k, f k ≠ 0) :
    logLeNatAbs (Finset.univ.sup f) = max (logLeNatAbs (f 0)) (max (logLeNatAbs (f 1)) (max (logLeNatAbs (f 2)) (logLeNatAbs (f 3)))) := by
  have hs: Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k <;> simp
    · simp only [max_le_iff]
      exact ⟨Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _),
        Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _)⟩
  have hL0: ∀ a b: Γ, a ≠ 0 → max a b ≠ 0 := fun a b ha h =>
    ha (le_antisymm (h ▸ le_max_left a b) zero_le')
  rw [hs, w426572 (hf 0) (hL0 _ _ (hf 1)), w426572 (hf 1) (hL0 _ _ (hf 2)),
    w426572 (hf 2) (hf 3)]
theorem w797030 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w950750 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)): maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  have hp: ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [w797030]; rfl
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this
theorem w562189 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u): maxWronskianRatio D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
  have hij: u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hom: subringIdentity D (u i / u j) ≠ 0 := div_ne_zero h hij
  have hnA: maxCoordinateValuation w u ≠ 0 := by
    intro h0
    have: w (u 0) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_antisymm this zero_le')
  have hpp: pp D w u i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hnA)
    exact (Valuation.ne_zero_iff w).mpr
      (mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ hom))
  intro h0
  have: pp D w u i j ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  rw [h0] at this
  exact hpp (le_antisymm this zero_le')
theorem w878093 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) :
    max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k =>
        max (maxWronskianRatio D w (u ∘ Equiv.swap 0 k)) (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) := by
  simp only [w950750]
  rw [show (fun k: Fin 4 => max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))) =
      (fun _: Fin 4 => maxWronskianRatio D w u) ⊔ (fun k: Fin 4 => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) from rfl,
    Finset.sup_sup, Finset.sup_const Finset.univ_nonempty]
theorem w987720 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (q0: F → F) (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL3: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d: S.Dir)
    (hL43: ¬ NonnegativeMaxNonnegativeCondition D (S.w d) u) :
    logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
  have hL40: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u := by
    rintro ⟨i, hi⟩
    apply hL43
    refine ⟨i, ?_⟩
    have h1: pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) < maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) := by
      rw [show toFunInvFun i u = u ∘ Equiv.swap 1 i.succ from rfl, w950750]; exact hi
    have h2 := (w925295 K F D S d).2.2 _ h1
    rwa [show toFunInvFun i u = u ∘ Equiv.swap 1 i.succ from rfl, w950750] at h2
  have hL0: ∀ (w: Valuation F Γ) (δ: F → F) (k: Fin 4),
      max (maxWronskianRatio D w (u ∘ Equiv.swap 0 k)) (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ≠ 0 := by
    intro w δ k h
    rw [w950750] at h
    exact w562189 D w u hu (le_antisymm (h ▸ le_max_left _ _) zero_le')
  unfold dEqAdd
  rw [dif_neg hL43, dif_neg hL40, w433440 _ _ (by norm_num),
    w433440 _ _ (by norm_num), w878093, w878093,
    w401706 _ (hL0 _ _), w401706 _ (hL0 _ _)]
  simp only [w675388 K F D S d]
def w105334 (γ: Γ): ℝ := if γ = 0 then 0 else Real.exp (logLeNatAbs γ)
theorem w395066 (x: Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x: Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]
theorem w172864 (x: Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (x: Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [primrecSucc]
theorem w534222 (x: Multiplicative (ℝ ×ₗ ℤ)) :
    w105334 (x: Γ) = Real.exp (ofLex (Multiplicative.toAdd x)).1 := by
  simp [w105334, w395066]
theorem w768302: w105334 0 = 0 := by simp [w105334]
theorem w298136 (γ: Γ): 0 ≤ w105334 γ := by
  unfold w105334; split_ifs <;> positivity
theorem w263218 {γ: Γ} (h: γ ≠ 0): 0 < w105334 γ := by
  simp [w105334, h, Real.exp_pos]
theorem w450202 (a b: Γ) :
    w105334 (a*b) = w105334 a*w105334 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [w105334]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [w105334]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [w534222, toAdd_mul, ofLex_add, Prod.fst_add, Real.exp_add]
theorem w916430: w105334 1 = 1 := by
  rw [← WithZero.coe_one, w534222]
  simp
theorem w238033 (a: Γ): w105334 a⁻¹ = (w105334 a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [w105334]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  simp only [w534222, toAdd_inv, ofLex_neg, Prod.fst_neg, Real.exp_neg]
theorem w494765 (a b: Γ) :
    w105334 (a / b) = w105334 a / w105334 b := by
  rw [div_eq_mul_inv, w450202, w238033, div_eq_mul_inv]
theorem w876200 (a: Γ) (n: ℕ): w105334 (a^n) = w105334 a^n := by
  induction n with
  | zero => simp [w916430]
  | succ n ih => rw [pow_succ, w450202, ih, pow_succ]
theorem w522026: Monotone w105334 := by
  intro a b h
  rcases eq_or_ne a 0 with rfl | ha
  · rw [w768302]; exact w298136 b
  have hb: b ≠ 0 := by
    rintro rfl; exact ha (le_antisymm h zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [w534222, w534222]
  exact Real.exp_le_exp.2 (Prod.Lex.monotone_fst _ _ (WithZero.coe_le_coe.1 h))
theorem w797228 (a b: Γ) :
    w105334 (max a b) = max (w105334 a) (w105334 b) :=
  w522026.map_max
theorem w173704 (a b: Γ) :
    w105334 (min a b) = min (w105334 a) (w105334 b) :=
  w522026.map_min
theorem w346982 {a b: Γ} (h: a < b) (ho: primrecSucc a = primrecSucc b) :
    w105334 a < w105334 b := by
  have hb: b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [w768302]; exact w263218 hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [w172864, w172864, neg_inj] at ho
  rw [w534222, w534222]
  have hxy: Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.1 h
  rcases Prod.Lex.lt_iff.1 hxy with h1 | ⟨-, h2⟩
  · exact Real.exp_lt_exp.2 h1
  · exact absurd ho (ne_of_lt h2)
theorem w998675 (a: Γ): logLeNatAbs a = Real.log (w105334 a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [logLeNatAbs, w105334]
  · simp [w105334, ha]
theorem w464496 {ι: Type} [Fintype ι] [Nonempty ι] (f g: ι → Γ)
    (h: ∀ i, w105334 (f i) = w105334 (g i)) :
    w105334 (Finset.univ.sup f) = w105334 (Finset.univ.sup g) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
  apply le_antisymm
  · rw [hi, h i]
    exact w522026 (Finset.le_sup (f := g) (Finset.mem_univ i))
  · rw [hj, ← h j]
    exact w522026 (Finset.le_sup (f := f) (Finset.mem_univ j))
theorem w648520 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (g: F) :
    w105334 (S.w d g) = w105334 (S.finsuppStrictBound g) := by
  by_cases hg: g = 0
  · simp [hg]
  · have h1: S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have h2: S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    simp only [w105334, if_neg h1, if_neg h2, S.size d g]
theorem w590492 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) {g h: F} (hgh: S.finsuppStrictBound g < S.finsuppStrictBound h) :
    w105334 (S.finsuppStrictBound g) < w105334 (S.finsuppStrictBound h) :=
  w346982 hgh ((S.hPrimrecSuccEqZero g).trans (S.hPrimrecSuccEqZero h).symm)
theorem w276659 {F: Type} [Field F] (w w' : Valuation F Γ)
    (hw: ∀ g, w105334 (w g) = w105334 (w' g))
    (u: Fin 4 → F): w105334 (maxCoordinateValuation w u) = w105334 (maxCoordinateValuation w' u) :=
  w464496 _ _ fun i => hw (u i)
theorem w525743 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w w' : Valuation F Γ) (hw: ∀ g, w105334 (w g) = w105334 (w' g))
    (u: Fin 4 → F) (i j: Fin 4) :
    w105334 (pp D w u i j) = w105334 (pp D w' u i j) := by
  unfold pp
  rw [w494765, w494765, w876200, w876200, hw,
    w276659 w w' hw]
theorem w599115 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w w' : Valuation F Γ) (hw: ∀ g, w105334 (w g) = w105334 (w' g))
    (u: Fin 4 → F): w105334 (maxWronskianRatio D w u) = w105334 (maxWronskianRatio D w' u) :=
  w464496 _ _ fun c => w525743 D w w' hw u c.1 c.2
theorem w862966 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w w' : Valuation F Γ) (hw: ∀ g, w105334 (w g) = w105334 (w' g))
    (u: Fin 4 → F): w105334 (pairedWronskianRatio D w u) = w105334 (pairedWronskianRatio D w' u) := by
  unfold pairedWronskianRatio
  rw [w797228, w797228, w525743 D w w' hw, w525743 D w w' hw]
theorem w104441 {F: Type} [Field F] (w w' : Valuation F Γ)
    (hw: ∀ g, w105334 (w g) = w105334 (w' g))
    (u: Fin 4 → F): w105334 (smallerPairValuationRatio w u) = w105334 (smallerPairValuationRatio w' u) := by
  unfold smallerPairValuationRatio
  simp only [w494765, w173704, w797228, hw, w276659 w w' hw]
theorem w082003 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (h: CondSuccCondition D w u) :
    w105334 (maxNonnegative_2 D w δ u) =
      max (max ((w105334 (maxWronskianRatio D w u)*w105334 (pairedWronskianRatio D w u))^7)
        (((w105334 (w (u 0+u 1)) / w105334 (maxCoordinateValuation w u))^7 *
          w105334 (maxWronskianRatio D w u)^2 / w105334 (smallerPairValuationRatio w u)^5)^7))
      (max ((w105334 (smallerPairValuationRatio w u)*w105334 (maxWronskianRatio D w u))^6 *
          (w105334 (w (∏ i, u i))*w105334 (w (nonnegativeMaxNonnegative D δ u))^7 *
            w105334 (maxCoordinateValuation w u)^3)^8)
        ((w105334 (w (∏ i, u i))*w105334 (w (nonnegativeMaxNonnegative D δ u))^7 *
            w105334 (maxCoordinateValuation w u)^3)^14)) := by
  simp only [maxNonnegative_2, maxNonnegative, if_pos h, map_mul, map_pow, w797228, w450202,
    w876200, w494765]
theorem w578337 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (h0: u 0 ≠ 0) (h1: u 1 ≠ 0) (h3: u 3 ≠ 0)
    (hb: u 0+u 1 ≠ 0) :
    (u 0+u 1)*subringIdentity D ((u 0+u 1) / u 3) =
      u 0*subringIdentity D (u 0 / u 1)+(u 0+u 1)*subringIdentity D (u 1 / u 3) := by
  simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul, map_add]
  field_simp
  ring
theorem w867953 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (h2: u 2 ≠ 0) (h3: u 3 ≠ 0)
    (hb: u 0+u 1 ≠ 0) (hs: u 0+u 1+u 2+u 3 = 0) :
    (u 0+u 1)*subringIdentity D ((u 0+u 1) / u 3) = -(u 2*subringIdentity D (u 2 / u 3)) := by
  have e: u 0+u 1 = -u 2 - u 3 := by linear_combination hs
  rw [e] at hb ⊢
  simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring
theorem w570043 (E n s t Y: ℝ) (hn: 0 ≤ n) (hL96: n ≤ E) (hs: 0 ≤ s) (hs1: s ≤ 1)
    (ht: 0 ≤ t) (hL41: t ≤ 1) (hY: 0 ≤ Y) (hL178: Y ≤ max (t^7*s*E) n) :
    max ((s*E)^6*Y^8) (Y^14) ≤ max ((E*n)^7) ((t^7*s^2*E^2)^7) := by
  have hE: 0 ≤ E := hn.trans hL96
  rcases le_max_iff.1 hL178 with h | h
  · have hL248: t^56 ≤ t^49 := pow_le_pow_of_le_one ht hL41 (by norm_num)
    have hL250: t^98 ≤ t^49 := pow_le_pow_of_le_one ht hL41 (by norm_num)
    refine le_max_of_le_right (max_le ?_ ?_)
    · calc (s*E)^6*Y^8 ≤ (s*E)^6*(t^7*s*E)^8 := by gcongr
        _ = t^56*(s^14*E^14) := by ring
        _ ≤ t^49*(s^14*E^14) := by gcongr
        _ = (t^7*s^2*E^2)^7 := by ring
    · calc Y^14 ≤ (t^7*s*E)^14 := by gcongr
        _ = t^98*(s^14*E^14) := by ring
        _ ≤ t^49*(s^14*E^14) := by gcongr
        _ = (t^7*s^2*E^2)^7 := by ring
  · refine le_max_of_le_left (max_le ?_ ?_)
    · calc (s*E)^6*Y^8 ≤ (1*E)^6*n^8 := by gcongr
        _ = E^6*n*n^7 := by ring
        _ ≤ E^6*E*n^7 := by gcongr
        _ = (E*n)^7 := by ring
    · calc Y^14 ≤ n^14 := by gcongr
        _ = n^7*n^7 := by ring
        _ ≤ E^7*n^7 := by gcongr
        _ = (E*n)^7 := by ring
theorem w598121 (a1 a3 m N B E n w783556 w699708 δ: ℝ) (hm: 0 < m) (hN: 0 < N) (hB: 0 < B)
    (hmN: a1*a3 = m*N) (hL108: 0 ≤ w783556) (hL139: 0 ≤ δ)
    (hδ: δ ≤ B / (a1*a3)*max w783556 w699708) (h13: m*N*w783556^7 ≤ E*N^2)
    (hq: (B*w699708)^7 ≤ max ((B*w783556)^7) (m^5*N^2*n)) :
    (a1*a3)^2*δ^7*N^3 ≤ max ((B / m)^7*(m / N)*E) n := by
  rw [hmN] at hδ ⊢
  have hX: 0 ≤ max w783556 w699708 := le_max_of_le_left hL108
  have k: 0 < m^5*N^2 := by positivity
  have hL214: (m*N)^2*δ^7*N^3 ≤ (B*max w783556 w699708)^7 / (m^5*N^2) := by
    calc (m*N)^2*δ^7*N^3 ≤ (m*N)^2*(B / (m*N)*max w783556 w699708)^7*N^3 := by
          gcongr
      _ = (B*max w783556 w699708)^7 / (m^5*N^2) := by field_simp
  have hL71: (B*w783556)^7 ≤ B^7*(E*N / m) := by
    rw [mul_pow]
    gcongr
    rw [le_div_iff₀ hm]
    exact le_of_mul_le_mul_right (by linarith) hN
  have hBX: (B*max w783556 w699708)^7 ≤ max (B^7*(E*N / m)) (m^5*N^2*n) := by
    rcases le_total w783556 w699708 with h | h
    · rw [max_eq_right h]; exact hq.trans (max_le_max hL71 le_rfl)
    · rw [max_eq_left h]; exact le_max_of_le_left hL71
  calc _ ≤ (B*max w783556 w699708)^7 / (m^5*N^2) := hL214
    _ ≤ max (B^7*(E*N / m)) (m^5*N^2*n) / (m^5*N^2) := by gcongr
    _ = max (B^7*(E*N / m) / (m^5*N^2)) (m^5*N^2*n / (m^5*N^2)) :=
        (max_div_div_right k.le _ _).symm
    _ = max ((B / m)^7*(m / N)*E) n := by
        congr 1
        · field_simp
        · field_simp
theorem w980229 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    maxCoordinateValuation w u = max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)
theorem w866464 (A B C hL53 hL61: ℝ)
    (h: hL53 = hL61 ∨ (max (C*hL53^8) (hL53^14) ≤ max A B ∧ max (C*hL61^8) (hL61^14) ≤ max A B)) :
    max (max A B) (max (C*hL61^8) (hL61^14)) = max (max A B) (max (C*hL53^8) (hL53^14)) := by
  rcases h with rfl | ⟨h0, hd⟩
  · rfl
  · rw [max_eq_left h0, max_eq_left hd]
theorem w988626 (a0 a1 a2 a3 B E n s N P w362612 w783556 w481471 w699708 J δ w575353 w293067: ℝ)
    (ha0: a0 = a1) (hL177: a2 = a3) (h1: 0 < a1) (h3: 0 < a3) (hB: 0 < B)
    (hN: N = max a1 a3) (hs: s = min a1 a3 / max a1 a3) (hP: P = (a1*a3)^2)
    (h13: a1*a3*w783556^7 / N^2 ≤ E) (hL18: a0*a1*w362612^7 / N^2 ≤ n)
    (h23: a2*a3*w481471^7 / N^2 ≤ n) (hn: 0 ≤ n) (hL96: n ≤ E)
    (hB1: B ≤ a1) (hL231: B ≤ a3) (hL108: 0 ≤ w783556) (hL255: 0 ≤ w699708)
    (hL42: B*w699708 ≤ max (a0*w362612) (B*w783556)) (hL55: B*w699708 = a2*w481471)
    (hL6: J ≤ max w783556 w699708) (hδ: δ = B*J / (a1*a3))
    (hr0: w575353 ≤ δ) (hrd: w293067 ≤ δ) (hL127: 0 ≤ w575353) (hL240: 0 ≤ w293067) :
    max ((s*E)^6*(P*w575353^7*N^3)^8) ((P*w575353^7*N^3)^14) ≤
        max ((E*n)^7) (((B / N)^7*E^2 / s^5)^7) ∧
      max ((s*E)^6*(P*w293067^7*N^3)^8) ((P*w293067^7*N^3)^14) ≤
        max ((E*n)^7) (((B / N)^7*E^2 / s^5)^7) := by
  rw [ha0] at hL18 hL42
  rw [hL177] at h23 hL55
  set m := min a1 a3 with w206037
  have hm: 0 < m := lt_min h1 h3
  have hL12: 0 < N := by rw [hN]; exact lt_max_of_lt_left h1
  have hmN: a1*a3 = m*N := by
    rw [hN, w206037]
    rcases le_total a1 a3 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [← hN] at hs
  have hL139: 0 ≤ δ := hL127.trans hr0
  have hL207: δ ≤ B / (a1*a3)*max w783556 w699708 := by
    rw [hδ]
    calc B*J / (a1*a3) ≤ B*max w783556 w699708 / (a1*a3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL6 hB.le) (by positivity)
      _ = B / (a1*a3)*max w783556 w699708 := by ring
  have hN2: 0 < N^2 := by positivity
  rw [div_le_iff₀ hN2] at h13 hL18 h23
  have hL71: m*N*w783556^7 ≤ E*N^2 := by rw [← hmN]; exact h13
  have hq: (B*w699708)^7 ≤ max ((B*w783556)^7) (m^5*N^2*n) := by
    rcases le_total a1 a3 with h | h
    · have hm1: m = a1 := min_eq_left h
      rcases le_max_iff.1 hL42 with h' | h'
      · apply le_max_of_le_right
        calc (B*w699708)^7 ≤ (a1*w362612)^7 := by gcongr
          _ = a1^5*(a1*a1*w362612^7) := by ring
          _ ≤ a1^5*(n*N^2) := by gcongr
          _ = m^5*N^2*n := by rw [hm1]; ring
      · exact le_max_of_le_left (by gcongr)
    · have hL171: m = a3 := min_eq_right h
      apply le_max_of_le_right
      rw [hL55]
      calc (a3*w481471)^7 = a3^5*(a3*a3*w481471^7) := by ring
        _ ≤ a3^5*(n*N^2) := by gcongr
        _ = m^5*N^2*n := by rw [hL171]; ring
  have hL244 := w598121 a1 a3 m N B E n w783556 w699708 δ hm hL12 hB hmN hL108 hL139 hL207
    hL71 hq
  have hs0: 0 ≤ s := by rw [hs]; positivity
  have hs1: s ≤ 1 := by rw [hs, div_le_one hL12, hN]; exact min_le_max
  have hL41: B / m ≤ 1 := by rw [div_le_one hm]; exact le_min hB1 hL231
  have hT: (B / N)^7*E^2 / s^5 = (B / m)^7*s^2*E^2 := by
    rw [hs]; field_simp
  rw [hT]
  have key: ∀ r, 0 ≤ r → r ≤ δ →
      max ((s*E)^6*(P*r^7*N^3)^8) ((P*r^7*N^3)^14) ≤
      max ((E*n)^7) (((B / m)^7*s^2*E^2)^7) := by
    intro r hr w197401
    apply w570043 E n s (B / m) _ hn hL96 hs0 hs1 (by positivity) hL41 (by rw [hP]; positivity)
    calc P*r^7*N^3 ≤ (a1*a3)^2*δ^7*N^3 := by rw [hP]; gcongr
      _ ≤ _ := hL244
      _ = max ((B / m)^7*s*E) n := by rw [hs]
  exact ⟨key w575353 hL127 hr0, key w293067 hL240 hrd⟩
theorem w774005 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (q0: F → F) (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL3: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d: S.Dir)
    (hL1: pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (hL8: pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u) (hL7: CondSuccCondition D S.finsuppStrictBound u) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) u) = logLeNatAbs (maxNonnegative_2 D S.finsuppStrictBound S.δ0 u) := by
  classical
  have hw: ∀ g, w105334 (S.w d g) = w105334 (S.finsuppStrictBound g) := w648520 S d
  have hL0 := hu.ne
  have hbe: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨-, hb1, hL38⟩ := hL7
  have hL2: CondSuccCondition D (S.w d) u := by
    refine ⟨hL8, ?_, ?_⟩
    · by_contra hc
      have h1 := w522026 (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (w590492 S hb1) (not_lt.2 h1)
    · by_contra hc
      have h1 := w522026 (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (w590492 S hL38) (not_lt.2 h1)
  have hL26: S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) := by
    have h: u 0 = (u 0+u 1) + -(u 1) := by ring
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have hL23: S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) := by
    have h: u 2 = -(u 0+u 1) + -(u 3) := by linear_combination hsum
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  rw [w998675, w998675]
  congr 1
  rw [w082003 D _ _ _ hL2, w082003 D _ _ _ ⟨hL1, hb1, hL38⟩,
    w599115 D _ _ hw, w862966 D _ _ hw, w104441 _ _ hw, w276659 _ _ hw]
  simp only [hw]
  apply w866464
  set hL11 := nonnegativeMaxNonnegative D (S.δ d) u with hL84
  set hL4 := nonnegativeMaxNonnegative D S.δ0 u with hj0
  by_cases hlt: S.finsuppStrictBound (hL11 - hL4) < S.finsuppStrictBound hL4
  · left
    have h: S.finsuppStrictBound hL11 = S.finsuppStrictBound hL4 := by
      have e: hL11 = hL4+(hL11 - hL4) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ hlt]
    rw [h]
  right
  rw [not_lt] at hlt
  have hL245: S.finsuppStrictBound hL11 ≤ S.finsuppStrictBound (hL11 - hL4) := by
    have e: hL11 = hL4+(hL11 - hL4) := by ring
    calc S.finsuppStrictBound hL11 = S.finsuppStrictBound (hL4+(hL11 - hL4)) := by rw [← e]
      _ ≤ max (S.finsuppStrictBound hL4) (S.finsuppStrictBound (hL11 - hL4)) := Valuation.map_add _ _ _
      _ = S.finsuppStrictBound (hL11 - hL4) := max_eq_right hlt
  have hr0 := w522026 hlt
  have hrd := w522026 hL245
  have hL145 := w522026 (w601583 K F D S d (u 1 / u 3) ((u 0+u 1) / u 3))
  rw [w797228] at hL145
  have hdiff: hL11 - hL4 = (u 0+u 1)*(jjImpl D (S.δ d) (u 1 / u 3) ((u 0+u 1) / u 3) -
      jjImpl D S.δ0 (u 1 / u 3) ((u 0+u 1) / u 3)) / (u 1*u 3) := by
    rw [hL84, hj0]; unfold nonnegativeMaxNonnegative; ring
  have hL238: w105334 (S.finsuppStrictBound (hL11 - hL4)) = w105334 (S.finsuppStrictBound (u 0+u 1)) *
      w105334 (S.finsuppStrictBound (jjImpl D (S.δ d) (u 1 / u 3) ((u 0+u 1) / u 3) -
        jjImpl D S.δ0 (u 1 / u 3) ((u 0+u 1) / u 3))) /
      (w105334 (S.finsuppStrictBound (u 1))*w105334 (S.finsuppStrictBound (u 3))) := by
    rw [hdiff, map_div₀, map_mul, map_mul, w494765, w450202, w450202]
  have hL42 := w522026 (Valuation.map_add S.finsuppStrictBound (u 0*subringIdentity D (u 0 / u 1))
    ((u 0+u 1)*subringIdentity D (u 1 / u 3)))
  rw [← w578337 D u (hL0 0) (hL0 1) (hL0 3) hbe] at hL42
  simp only [map_mul, w797228, w450202] at hL42
  have hL55 := congrArg (fun z => w105334 (S.finsuppStrictBound z))
    (w867953 D u (hL0 2) (hL0 3) hbe hsum)
  simp only [map_mul, Valuation.map_neg, w450202] at hL55
  have hpp: ∀ i j, w105334 (pp D S.finsuppStrictBound u i j) = w105334 (S.finsuppStrictBound (u i)) *
      w105334 (S.finsuppStrictBound (u j))*w105334 (S.finsuppStrictBound (subringIdentity D (u i / u j)))^7 /
        w105334 (maxCoordinateValuation S.finsuppStrictBound u)^2 := by
    intro i j
    unfold pp
    simp only [map_mul, map_pow, w494765, w450202, w876200]
  have h13: w105334 (pp D S.finsuppStrictBound u 1 3) ≤ w105334 (maxWronskianRatio D S.finsuppStrictBound u) :=
    w522026 (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
      (Finset.mem_univ ((1: Fin 4), (3: Fin 4))))
  have hL18: w105334 (pp D S.finsuppStrictBound u 0 1) ≤ w105334 (pairedWronskianRatio D S.finsuppStrictBound u) :=
    w522026 (le_max_left _ _)
  have h23: w105334 (pp D S.finsuppStrictBound u 2 3) ≤ w105334 (pairedWronskianRatio D S.finsuppStrictBound u) :=
    w522026 (le_max_right _ _)
  rw [hpp] at h13 hL18 h23
  have hL58: w105334 (maxCoordinateValuation S.finsuppStrictBound u) =
      max (w105334 (S.finsuppStrictBound (u 1))) (w105334 (S.finsuppStrictBound (u 3))) := by
    rw [w980229, w797228, w797228, w797228, hL26, hL23,
      max_self, max_self]
  have hL5: w105334 (smallerPairValuationRatio S.finsuppStrictBound u) = min (w105334 (S.finsuppStrictBound (u 1)))
      (w105334 (S.finsuppStrictBound (u 3))) /
        max (w105334 (S.finsuppStrictBound (u 1))) (w105334 (S.finsuppStrictBound (u 3))) := by
    unfold smallerPairValuationRatio
    rw [w494765, w173704, w797228, w797228, hL26, hL23,
      max_self, max_self, hL58]
  have hL198: w105334 (S.finsuppStrictBound (∏ i, u i)) =
      (w105334 (S.finsuppStrictBound (u 1))*w105334 (S.finsuppStrictBound (u 3)))^2 := by
    rw [Fin.prod_univ_four]
    simp only [map_mul, w450202]
    rw [hL26, hL23]
    ring
  have hpos: ∀ g, g ≠ 0 → 0 < w105334 (S.finsuppStrictBound g) :=
    fun g hg => w263218 ((Valuation.ne_zero_iff _).2 hg)
  exact w988626 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hL26]) (by rw [hL23])
    (hpos _ (hL0 1)) (hpos _ (hL0 3)) (hpos _ hbe) hL58 hL5 hL198 h13 hL18 h23
    (w298136 _) (w522026 hL1.le) (w522026 hb1.le)
    (w522026 hL38.le) (w298136 _) (w298136 _) hL42 hL55 hL145 hL238
    hr0 hrd (w298136 _) (w298136 _)
theorem w775577 (γ: Γ) :
    γ = 0 ∨ ∃ (r: ℝ) (n: ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    exact (WithZero.coe_unzero h).symm
theorem w430730 (r: ℝ) (n: ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) = r := by
  unfold logLeNatAbs
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl
theorem w988002 (r: ℝ) (n: ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) = -n := by
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl
theorem w002286: ∃ φ: Γ →*₀ Γ, Monotone φ ∧ (∀ γ, primrecSucc γ = 0 → φ γ = γ) ∧
    (∀ a b: Γ, logLeNatAbs a = logLeNatAbs b → (a = 0 ↔ b = 0) → φ a = φ b) ∧ ∀ γ, logLeNatAbs (φ γ) = logLeNatAbs γ := by
  let f: Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0: ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_+_)
        congr 1 }
  have hf: Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (toLex (_, (0: ℤ))) ≤ Multiplicative.ofAdd (toLex (_, (0: ℤ)))
    rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex']
    have h1: (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1 :=
      Prod.Lex.monotone_fst_ofLex (Multiplicative.toAdd_le.mpr hxy)
    exact ⟨h1, fun _ => le_rfl⟩
  have hL28: ∀ (r: ℝ) (n: ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)): Γ) = ((Multiplicative.ofAdd (toLex (r, (0: ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)): Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_,
    fun γ => ?_⟩
  · rcases w775577 γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [w988002] at hγ
      have hn: n = 0 := by omega
      rw [hL28, hn]
  · rcases w775577 a with ha | ⟨r, n, rfl⟩
    · have hb: b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases w775577 b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [w430730, w430730] at hab
        rw [hL28, hL28, hab]
  · rcases w775577 γ with h | ⟨r, n, rfl⟩
    · rw [h, map_zero]
    · rw [hL28, w430730, w430730]
theorem w296642 {a b: Γ} (h: a ≤ b) (c: Γ): a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' h le_rfl
theorem w593677 (e n b s j: Γ) (hn: n ≤ e) (hs: s ≤ 1) (hs0: s ≠ 0) (hb: s ≤ b)
    (hj: j ≤ max (s*e) n) :
    max (max ((e*n)^7) ((b^7*e^2 / s^5)^7)) (max ((s*e)^6*j^8) (j^14)) =
      max ((e*n)^7) ((b^7*e^2 / s^5)^7) := by
  have h5: s^5 ≠ 0 := pow_ne_zero 5 hs0
  have ht: (s*e)^14 ≤ (b^7*e^2 / s^5)^7 := by
    have h2: (s*e)^2 = s^7*e^2 / s^5 := by
      rw [eq_div_iff h5]
      rw [mul_pow, mul_right_comm, ← pow_add]
    have h3: (s*e)^2 ≤ b^7*e^2 / s^5 := by
      rw [h2]
      exact w296642 (mul_le_mul' (pow_le_pow_left' hb 7) le_rfl) _
    calc (s*e)^14 = ((s*e)^2)^7 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left' h3 7
  have hr: n^14 ≤ (e*n)^7 := by
    calc n^14 = n^7*n^7 := by rw [← pow_add]
      _ ≤ e^7*n^7 := mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
      _ = (e*n)^7 := by rw [mul_pow]
  apply max_eq_left
  rcases le_total (s*e) n with hL25 | hL25
  · rw [max_eq_right hL25] at hj
    have hL110: (s*e)^6*n^8 ≤ (e*n)^7 := by
      calc (s*e)^6*n^8 = s^6*(e^6*n*n^7) := by
            rw [mul_pow, show (8: ℕ) = 1+7 from rfl, pow_add, pow_one]
            simp only [mul_assoc]
        _ ≤ 1*(e^6*e*n^7) :=
            mul_le_mul' ((pow_le_pow_left' hs 6).trans (one_pow 6).le)
              (mul_le_mul' (mul_le_mul' le_rfl hn) le_rfl)
        _ = (e*n)^7 := by rw [one_mul, ← pow_succ, mul_pow]
    refine max_le ?_ ?_
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' hj 8)).trans hL110)
    · exact le_max_of_le_left ((pow_le_pow_left' hj 14).trans hr)
  · rw [max_eq_left hL25] at hj
    refine max_le ?_ ?_
    · refine le_max_of_le_right (le_trans ?_ ht)
      calc (s*e)^6*j^8 ≤ (s*e)^6*(s*e)^8 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hj 8)
        _ = (s*e)^14 := by rw [← pow_add]
    · exact le_max_of_le_right ((pow_le_pow_left' hj 14).trans ht)
theorem w181512 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (h0: w (u 0) = maxCoordinateValuation w u)
    (hN: ¬ (w (u 0+u 1) < w (u 1) ∧ w (u 0+u 1) < w (u 3))) :
    smallerPairValuationRatio w u = max (w (u 2)) (w (u 3)) / maxCoordinateValuation w u ∧ smallerPairValuationRatio w u ≤ 1 ∧ smallerPairValuationRatio w u ≠ 0 ∧
      smallerPairValuationRatio w u ≤ w (u 0+u 1) / maxCoordinateValuation w u := by
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hL7: maxCoordinateValuation w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hM: max (w (u 2)) (w (u 3)) ≤ maxCoordinateValuation w u := max_le (hle 2) (hle 3)
  have hL79: w (u 1) ≤ w (u 0) := by rw [h0]; exact hle 1
  have hL17: smallerPairValuationRatio w u = max (w (u 2)) (w (u 3)) / maxCoordinateValuation w u := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [max_eq_left hL79, h0, min_eq_right hM]
  have h2: u 2 = -(u 0+u 1) - u 3 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hbe: max (w (u 2)) (w (u 3)) ≤ w (u 0+u 1) := by
    by_cases h3: w (u 3) ≤ w (u 0+u 1)
    · refine max_le ?_ h3
      rw [h2]
      refine (Valuation.map_sub w _ _).trans (max_le ?_ h3)
      rw [Valuation.map_neg]
    · have h1: w (u 1) ≤ w (u 0+u 1) := by
        by_contra h1
        exact hN ⟨lt_of_not_ge h1, lt_of_not_ge h3⟩
      have hL80: w (u 0) ≤ w (u 0+u 1) := by
        have := Valuation.map_sub w (u 0+u 1) (u 1)
        rw [add_sub_cancel_right] at this
        exact this.trans (max_le le_rfl h1)
      rw [h0] at hL80
      exact hM.trans hL80
  have hL104: max (w (u 2)) (w (u 3)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hu.ne 2)))
      (le_max_left _ _)).ne'
  refine ⟨hL17, ?_, ?_, ?_⟩
  · rw [hL17]
    exact (w296642 hM _).trans (div_self hL7).le
  · rw [hL17]
    exact div_ne_zero hL104 hL7
  · rw [hL17]
    exact w296642 hbe _
end WronskianDirection
end Arithmetic.LevelSeven
end
end
end
