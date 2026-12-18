import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalSeventhPowers2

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
namespace w573090
theorem w912970 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (S: DualNumberInProof 2 K F D) (q: F → F) (d: S.Dir)
    (hE: ValuationPlaceCondition S q (univImageUniv D (S.δ d) q u) d) (i: Fin 3)
    (hN: CondSuccCondition D (S.w d) (toFunInvFun i u))
    (hL4: S.w d (toFunInvFun i u 0) = S.w d (toFunInvFun i u 1))
    (h23: S.w d (toFunInvFun i u 2) = S.w d (toFunInvFun i u 3))
    (hj: Arithmetic.LevelSeven.maxNonnegative D (S.w d) (S.δ d) (toFunInvFun i u) ≠ 0) :
    0 ≤ primrecSucc (Arithmetic.LevelSeven.maxNonnegative D (S.w d) (S.δ d) (toFunInvFun i u)) := by
  obtain ⟨v, w940719, ⟨t, ht⟩, hD, hL212, hL40⟩ := hE
  have hu := hL0.ne
  set π := Equiv.swap (1: Fin 4) i.succ with hπ
  have hc: toFunInvFun i u = u ∘ π := rfl
  set c := toFunInvFun i u with w839225
  set w := S.w d with w381514
  set δ := S.δ d with w930953
  have hL16: ∀ k, c k = u (π k) := fun k => by rw [hc]; rfl
  have hc0: ∀ k, c k ≠ 0 := fun k => by rw [hL16]; exact hu _
  have hmem: ∀ g ∈ rangeEqTop D δ u, g ∈ univImageUniv D δ q u := fun g hg =>
    w439672 (by norm_num) (List.mem_append_left _ hg)
  have hL29: ∀ k, primrecSucc (w (c k)) = primrecSucc (v (c k)) := fun k =>
    (hL40 _ (hmem _ (by rw [hL16]; exact w009693 D δ u _))).1
  have hL37: c 0+c 1 ≠ 0 := by
    rw [hL16, hL16]; exact hL0.off _ _ (π.injective.ne (by decide))
  have hL268: primrecSucc (w (c 0+c 1)) = primrecSucc (v (c 0+c 1)) :=
    (hL40 _ (hmem _ (by rw [hL16, hL16]; exact w844951 D δ u _ _))).1
  have hjs: Arithmetic.LevelSeven.maxNonnegative D w δ c = w ((∏ k, c k)*nonnegativeMaxNonnegative D δ c^7)*maxCoordinateValuation w c^3 := by
    unfold Arithmetic.LevelSeven.maxNonnegative; rw [if_pos hN]
  rw [hjs] at hj ⊢
  have hL13: maxCoordinateValuation w c ≠ 0 := right_ne_zero_of_mul hj |> fun h => by
    intro h'; exact h (by rw [h']; simp)
  have hL51: w ((∏ k, c k)*nonnegativeMaxNonnegative D δ c^7) ≠ 0 := left_ne_zero_of_mul hj
  have hL106: nonnegativeMaxNonnegative D δ c ≠ 0 := fun h => hL51 (by simp [h])
  have hL136: nonnegativeMaxNonnegative D δ c = (c 0+c 1)*jjImpl D δ (c 1 / c 3) ((c 0+c 1) / c 3) / (c 1*c 3) := rfl
  have hL19: jjImpl D δ (c 1 / c 3) ((c 0+c 1) / c 3) ≠ 0 := fun h => hL106 (by rw [hL136, h]; simp)
  have hL226: primrecSucc (w (nonnegativeMaxNonnegative D δ c)) = primrecSucc (v (nonnegativeMaxNonnegative D δ c)) :=
    (hL40 _ (hmem _ (w117371 D δ u i))).1
  obtain ⟨hL5, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => v (u k))
  have hL144: maxCoordinateValuation v u = v (u hL5) := hj0
  have hM: ∀ k, primrecSucc (v (u hL5)) ≤ primrecSucc (v (u k)) := fun k =>
    (w958727 w940719 (hu k) (hu hL5)).1 (by
      rw [← hL144]; exact Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ k))
  have hA: ∀ k, primrecSucc (v (c k)) - primrecSucc (v (u hL5)) = 0 ∨ 7 ≤ primrecSucc (v (c k)) - primrecSucc (v (u hL5)) := by
    intro k
    have := hL3 v w940719 ⟨t, ht⟩ (π k)
    simp only [Arithmetic.LevelSeven.valuationIdentity, hL144] at this
    rw [hL16]; exact this
  have hL11: ∃ k, primrecSucc (v (c k)) = primrecSucc (v (u hL5)) :=
    ⟨π hL5, by rw [hL16, hπ, Equiv.swap_apply_self]⟩
  have hL23: ∀ k, primrecSucc (v (u hL5)) ≤ primrecSucc (v (c k)) := fun k => by rw [hL16]; exact hM _
  have hL151: primrecSucc (v (c 0)) = primrecSucc (v (c 1)) := by rw [← hL29, ← hL29, hL4]
  have hL115: primrecSucc (v (c 2)) = primrecSucc (v (c 3)) := by rw [← hL29, ← hL29, h23]
  have hL119: ∀ a b: Fin 4, primrecSucc (v (c a)) = primrecSucc (v (c b)) → v (c a) = v (c b) := fun a b h =>
    w089301 ((Valuation.ne_zero_iff v).2 (hc0 a)) ((Valuation.ne_zero_iff v).2 (hc0 b))
      (by rw [w940719.1, w940719.1]) h
  have hL210: c 0+c 1 = -(c 2+c 3) := by
    have h := hL0.eq
    rw [← Equiv.sum_comp π] at h
    simp only [Fin.sum_univ_four] at h
    rw [hL16, hL16, hL16, hL16]; linear_combination h
  have hs1: primrecSucc (v (c 0)) ≤ primrecSucc (v (c 0+c 1)) := by
    refine (w958727 w940719 hL37 (hc0 0)).1 ?_
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (hL119 0 1 hL151).ge)
  have hL264: primrecSucc (v (c 2)) ≤ primrecSucc (v (c 0+c 1)) := by
    refine (w958727 w940719 hL37 (hc0 2)).1 ?_
    rw [hL210, Valuation.map_neg]
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (hL119 2 3 hL115).ge)
  have h13: c 1 / c 3 ≠ 0 := div_ne_zero (hc0 1) (hc0 3)
  have hL257: (c 0+c 1) / c 3 ≠ 0 := div_ne_zero hL37 (hc0 3)
  obtain ⟨hX1, w759730⟩ := w102059 D δ w940719 ht hD (fun g => (hL212 g).1) h13 hL257 hL19
  rw [w159499 v (hc0 1) (hc0 3), w159499 v hL37 (hc0 3)]
    at w759730
  have hL219: primrecSucc (v (nonnegativeMaxNonnegative D δ c)) = primrecSucc (v (c 0+c 1)) +
      primrecSucc (v (jjImpl D δ (c 1 / c 3) ((c 0+c 1) / c 3))) - primrecSucc (v (c 1)) - primrecSucc (v (c 3)) := by
    rw [hL136, w159499 v (mul_ne_zero hL37 hL19) (mul_ne_zero (hc0 1) (hc0 3)),
      w604374 v hL37 hL19, w604374 v (hc0 1) (hc0 3)]
    ring
  obtain ⟨hL9, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (u k))
  have hL232: maxCoordinateValuation w c = w (u hL9) := by rw [hc, w768261.w388916]; exact hj1
  have hL165: primrecSucc (maxCoordinateValuation w c) = primrecSucc (v (u hL9)) := by
    rw [hL232]; exact (hL40 _ (hmem _ (w009693 D δ u hL9))).1
  have hP0: ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).2 (hc0 k)
  have hL239: ∏ k, c k = c 0*c 1*c 2*c 3 := Fin.prod_univ_four _
  have hL197: primrecSucc (w (∏ k, c k)) = primrecSucc (v (c 0))+primrecSucc (v (c 1))+primrecSucc (v (c 2))+primrecSucc (v (c 3)) := by
    rw [hL239,
      w604374 w (mul_ne_zero (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2)) (hc0 3),
      w604374 w (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2),
      w604374 w (hc0 0) (hc0 1), hL29, hL29, hL29, hL29]
  have hL158: (∏ k, c k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc0 k
  rw [w295601 hL51 (pow_ne_zero _ hL13), w858947 hL13,
    w604374 w hL158 (pow_ne_zero _ hL106), Valuation.map_pow,
    w858947 ((Valuation.ne_zero_iff w).2 hL106), hL197, hL226, hL219, hL165]
  have hL266 := hM hL9
  obtain ⟨hL203, hL28⟩ := hL11
  have e0 := hL23 0; have e1 := hL23 1; have e2 := hL23 2; have w694113 := hL23 3
  have a0 := hA 0; have a2 := hA 2
  have hk: primrecSucc (v (c 0)) = primrecSucc (v (u hL5)) ∨ primrecSucc (v (c 2)) = primrecSucc (v (u hL5)) := by
    fin_cases hL203
    · exact .inl hL28
    · exact .inl (hL151.trans hL28)
    · exact .inr hL28
    · exact .inr (hL115.trans hL28)
  push_cast
  rcases hk with hk | hk
  · rcases a2 with a2 | a2
    · by_cases hs: primrecSucc (v (c 0+c 1)) = primrecSucc (v (u hL5))
      · have := w759730 (by omega) (by omega); omega
      · omega
    · omega
  · rcases a0 with a0 | a0
    · by_cases hs: primrecSucc (v (c 0+c 1)) = primrecSucc (v (u hL5))
      · have := w759730 (by omega) (by omega); omega
      · omega
    · omega
theorem w906942 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (y: C.V) (d: (C.S y).Dir)
    (hE: ValuationPlaceCondition (C.S y) (C.q y d) (univImageUniv D ((C.S y).δ d) (C.q y d) u) d)
    (hph: (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1)))
    (hn: CondSuccCondition D ((C.S y).w d) (u ∘ σ)) :
    primrecSucc (smallerPairValuationRatio ((C.S y).w d) (u ∘ σ)) = 0 := by
  obtain ⟨i, n, hπ⟩ := w581287 σ
  set π := Equiv.swap (1: Fin 4) i.succ with w340954
  have hc: toFunInvFun i u = u ∘ π := rfl
  have hu := hL0.ne
  have h2: (C.S y).w d 2 < 1 := by
    have h := w101069 (C.S y) d (g := (2: F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hL161: Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ π) :=
    { eq := (Equiv.sum_comp π u).trans hL0.eq
      ne := fun _ => hL0.ne _
      off := fun _ _ h => hL0.off _ _ (π.injective.ne h)
      atTopAlgebraMap := have ⟨i, j, h⟩ := hL0.atTopAlgebraMap; ⟨π.symm i, π.symm j, by simpa using h⟩ }
  obtain ⟨hL30, w729358, -⟩ := hG.1.2.1 K F D u hL0 _ _ _ h2 hap hfr
  have hL98 := w518486 hG K F D u hL0 B C hT hL2 y d
  have hL208: SubmoduleCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ π) := by
    intro σ' E hL52
    rw [w729358]
    exact hL98 (π*σ') E hL52
  set w := (C.S y).w d with w381514
  have hs: u (σ 0)+u (σ 1)+u (σ 2)+u (σ 3) = 0 := by
    have h := hL0.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨hnn, hL66, w333871⟩ := hn
  have hL150: w (u (σ 0)+u (σ 1)) < w (u (σ 1)) := hL66
  have hL73: w (u (σ 0)+u (σ 1)) < w (u (σ 3)) := w333871
  have h23: w (u (σ 2)) = w (u (σ 3)) := by
    by_contra hL7
    have e: u (σ 0)+u (σ 1) = -(u (σ 2)+u (σ 3)) := by linear_combination hs
    have := Valuation.map_add_of_distinct_val w hL7
    rw [e, Valuation.map_neg, this] at hL73
    exact absurd hL73 (not_lt.2 (le_max_right _ _))
  have hlt: ∀ k, w (u (σ 0)+u (σ 1)) < w (u (σ k)) := by
    intro k
    fin_cases k
    · simpa [hph] using hL150
    · exact hL150
    · simpa [h23] using hL73
    · exact hL73
  have hL120: w (u (π 0)+u (π 1)) = w (u (σ 0)+u (σ 1)) := by
    rcases w020442 u σ π n hπ with e | e
    · rw [e]
    · rw [e, show u (σ 2)+u (σ 3) = -(u (σ 0)+u (σ 1)) by linear_combination hs,
        Valuation.map_neg]
  have hL155: Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ π) < Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ π) := by
    rw [w588810 D w u hu σ π n hπ, w846935,
      ← w846935 D w u σ]
    exact hnn
  have hL133: CondSuccCondition D w (u ∘ π) := by
    refine ⟨hL155, ?_, ?_⟩
    · show w (u (π 0)+u (π 1)) < w (u (π 1))
      rw [hL120, hπ]; exact hlt _
    · show w (u (π 0)+u (π 1)) < w (u (π 3))
      rw [hL120, hπ]; exact hlt _
  obtain ⟨hL182, w237631⟩ := w885606 w u σ π n hπ hph h23
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ π) hL161 _ _ _ h2 hap hfr hL208 hL155
  obtain ⟨hR, -⟩ := hti.2.2 hL133
  have hL12: primrecSucc (Arithmetic.LevelSeven.dEqAdd D w ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have hL8: 0 ≤ primrecSucc (smallerPairValuationRatio w (u ∘ σ)) := w702888 D u hL0 B C σ y d hE
  have hep: 0 ≤ primrecSucc (Arithmetic.LevelSeven.maxWronskianRatio D w u) := w805966 D u hL0 hL3 B C y d hE
  rw [← w729358 π, hR, w060342 w u σ π n hπ, w846935]
    at hL12 hL30
  have hL25: Arithmetic.LevelSeven.maxNonnegative D w ((C.S y).δ d) (u ∘ π) ≠ 0 := fun h => hL30 (by rw [h]; simp)
  have hjs: 0 ≤ primrecSucc (Arithmetic.LevelSeven.maxNonnegative D w ((C.S y).δ d) (u ∘ π)) :=
    w912970 D u hL0 hL3 (C.S y) (C.q y d) d hE i hL133 hL182 w237631 hL25
  have hsep: smallerPairValuationRatio w (u ∘ σ)*Arithmetic.LevelSeven.maxWronskianRatio D w u ≠ 0 := fun h => hL30 (by rw [h]; simp)
  rw [w295601 (pow_ne_zero _ hsep) (pow_ne_zero _ hL25), w858947 hsep,
    w858947 hL25, w295601 (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at hL12
  push_cast at hL12
  omega
end w573090
theorem w934686 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (y: C.V) (d: (C.S y).Dir)
    (hE: ValuationPlaceCondition (C.S y) (C.q y d) (univImageUniv D ((C.S y).δ d) (C.q y d) u) d)
    (hph: (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    primrecSucc (smallerPairValuationRatio ((C.S y).w d) (u ∘ σ)) = 0 := by
  have h2: (C.S y).w d 2 < 1 := by
    have h := w101069 (C.S y) d (g := (2: F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hL86: Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) :=
    { eq := (Equiv.sum_comp σ u).trans hL0.eq
      ne := fun _ => hL0.ne _
      off := fun _ _ h => hL0.off _ _ (σ.injective.ne h)
      atTopAlgebraMap := have ⟨i, j, h⟩ := hL0.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
  obtain ⟨hL30, w729358, -⟩ := hG.1.2.1 K F D u hL0 _ _ _ h2 hap hfr
  have hL98 := w573090.w518486 hG K F D u hL0 B C hT hL2 y d
  have hL100: SubmoduleCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
    intro σ' E hL52
    rw [w729358]
    exact hL98 (σ*σ') E hL52
  have hL96: Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) (u ∘ σ) := by
    rw [w846935]
    exact w573090.w804292 D u hL0 (C.S y) σ (hz y) d
  by_cases hn: CondSuccCondition D ((C.S y).w d) (u ∘ σ)
  · exact w573090.w906942 hG K F D u hL0 hL3 B hB C hT σ hz hL2 y d hE
      hph hn
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ σ) hL86 _ _ _ h2 hap hfr hL100 hL96
  obtain ⟨-, hR⟩ := hti.2.1 hn
  have hL12: primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have hL8 := w573090.w702888 D u hL0 B C σ y d hE
  have hep := w573090.w805966 D u hL0 hL3 B C y d hE
  rw [← w846935 D _ u σ] at hep
  rw [← w729358 σ, hR] at hL12 hL30
  have hsep: smallerPairValuationRatio ((C.S y).w d) (u ∘ σ)*Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) (u ∘ σ) ≠ 0 :=
    fun h => hL30 (by rw [h]; simp)
  rw [w858947 hsep, w295601 (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at hL12
  push_cast at hL12
  omega
theorem w834274 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (y: C.V) (d: (C.S y).Dir)
    (hE: ValuationPlaceCondition (C.S y) (C.q y d) (univImageUniv D ((C.S y).δ d) (C.q y d) u) d)
    (hph: (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    valuationIdentity ((C.S y).w d) u (σ 0) = 0 := by
  have hL8 := w934686 hG K F D u hL0 hL3 B hB C hT σ hz hL2 y d hE hph
  set w := (C.S y).w d with w381514
  have hu := hL0.ne
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hL13: maxCoordinateValuation w u ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu (σ 0)))) (hle _))
  simp only [Arithmetic.LevelSeven.valuationIdentity]
  rcases (hle (σ 0)).lt_or_eq with hlt | heq
  · have hB' : max (w (u (σ 2))) (w (u (σ 3))) = maxCoordinateValuation w u := by
      refine le_antisymm (max_le (hle _) (hle _)) (not_lt.1 fun h => ?_)
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => w (u i))
      have hL17: ∀ i, w (u (σ i)) < maxCoordinateValuation w u := by
        intro i; fin_cases i
        · exact hlt
        · simpa [← hph] using hlt
        · exact lt_of_le_of_lt (le_max_left _ _) h
        · exact lt_of_le_of_lt (le_max_right _ _) h
      have := hL17 (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      have hN: maxCoordinateValuation w u = w (u j) := hj
      rw [← hN] at this
      exact lt_irrefl _ this
    have hs: smallerPairValuationRatio w (u ∘ σ) = w (u (σ 0)) / maxCoordinateValuation w u := by
      unfold smallerPairValuationRatio
      rw [w768261.w388916]
      simp only [Function.comp_apply]
      rw [hB', ← hph, max_self, min_eq_left hlt.le]
    rw [hs] at hL8
    have h0: w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu _)
    have hm := w295601 (div_ne_zero h0 hL13) hL13
    rw [div_mul_cancel₀ _ hL13] at hm
    omega
  · rw [heq]; simp
theorem w573090 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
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
    (hneg: primrecSucc ((C.S x).w d (u (σ 0) / u (σ 3))) < 0) (e: Σ y, (C.S y).Dir) (he: w098372 C x d e)
    (hL14: ¬ ∃ e', C.Edge e e') :
    (k (σ 3): ℤ) ∣ primrecSucc ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) ∧
      (k (σ 2): ℤ) ∣ primrecSucc ((C.S e.1).w e.2 (u (σ 0) / u (σ 2))) := by
  have hu := hL0.ne
  have hph: ∀ f, w098372 C x d f → C.height f.1 ≤ C.height x ∧
      (C.S f.1).w f.2 (u (σ 0)) = (C.S f.1).w f.2 (u (σ 1)) := by
    intro f hf
    induction hf with
    | refl =>
      exact ⟨le_rfl, w642747 D u hL0 (C.S x) σ hx d
        (w464482 hG K F D u hL0 hL3 B hB C hT σ hz hL2 x hx d) hneg⟩
    | @tail e f _ hst ih =>
      obtain ⟨hh, hw⟩ := ih
      obtain ⟨⟨y, d'⟩, w681963, hlt, hf1⟩ := hst
      obtain ⟨f1, f2⟩ := f
      dsimp only at hf1 ⊢
      subst hf1
      have hg := w067933 D u hu (σ 1) (σ 0) ((C.S e.1).δ e.2) (C.q e.1 e.2)
      obtain ⟨-, -, len, -, ht⟩ := C.edge _ _ w681963
      obtain ⟨ho, hl, -⟩ := ht _ hg
      have hg0: u (σ 1) / u (σ 0) ≠ 0 := div_ne_zero (hu _) (hu _)
      have h1: (C.S e.1).w e.2 (u (σ 1) / u (σ 0)) = 1 := by
        rw [map_div₀, hw, div_self ((Valuation.ne_zero_iff _).2 (hu _))]
      rw [h1, normRightCongrRight] at ho
      rw [h1, normRightCongrRight, valueEqZero_15] at hl
      have hy: (C.S f1).finsuppStrictBound (u (σ 1) / u (σ 0)) = 1 := by
        refine w089301 ((Valuation.ne_zero_iff _).2 hg0) one_ne_zero ?_ ?_
        · rw [← (C.S f1).size d', hl, valueEqZero_15]; simp
        · rw [(C.S f1).hPrimrecSuccEqZero, normRightCongrRight]
      have heq: (C.S f1).finsuppStrictBound (u (σ 0)) = (C.S f1).finsuppStrictBound (u (σ 1)) := by
        rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (hu _))] at hy
        exact hy.symm
      have hnb: ¬ w806043 K (C.S f1).finsuppStrictBound u σ := fun hb => by
        have := hL11 f1 hb; simp only at hlt; omega
      obtain ⟨q0, hfr, hlo⟩ := hL2 f1
      obtain ⟨c, hc⟩ :=
        w128870 hG K F D u hL0 (C.S f1) σ (hz f1) q0 hfr hlo hnb heq
      refine ⟨by simp only at hlt ⊢; omega, ?_⟩
      exact w777315 (C.S f1) (hu _) (hu _) heq c hc f2
  obtain ⟨-, hw⟩ := hph e he
  have hL130: ∀ i, primrecSucc ((C.S e.1).w e.2 (u (σ 0) / u i)) =
      valuationIdentity ((C.S e.1).w e.2) u (σ 0) - valuationIdentity ((C.S e.1).w e.2) u i := by
    intro i
    rw [w159499 _ (hu _) (hu _)]
    simp only [Arithmetic.LevelSeven.valuationIdentity]
    omega
  rcases C.kinds e.1 e.2 with hed | hF | hE
  · exact absurd hed hL14
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0: ∀ i, primrecSucc ((C.S e.1).w e.2 (u i)) = 0 := by
      intro i
      obtain ⟨hi, hi'⟩ := hR (u i) (hB (Or.inl ⟨i, rfl⟩))
      have a := (hR' _ hi).2.2.2
      have b := (hR' _ hi').2.2.2
      rw [← one_div, w159499 _ one_ne_zero (hu _), Valuation.map_one,
        normRightCongrRight] at b
      omega
    refine ⟨?_, ?_⟩
    · rw [w159499 _ (hu _) (hu _), h0, h0]; simp
    · rw [w159499 _ (hu _) (hu _), h0, h0]; simp
  · have h0 := w834274 hG K F D u hL0 hL3 B hB C hT σ hz hL2 e.1 e.2 hE hw
    refine ⟨?_, ?_⟩
    · rw [hL130, h0, zero_sub, Int.dvd_neg]; exact hL6 e.1 e.2 hE (σ 3)
    · rw [hL130, h0, zero_sub, Int.dvd_neg]; exact hL6 e.1 e.2 hE (σ 2)
theorem w237407 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) {B: Set F} (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    (x: C.V) (d: (C.S x).Dir) (hd: d ∉ C.evalInProof_2 x) (i j: Fin 4) (m: ℤ)
    (hL14: ∀ e, w098372 C x d e → (¬ ∃ e', C.Edge e e') → m ∣ primrecSucc ((C.S e.1).w e.2 (u i / u j))) :
    m ∣ primrecSucc ((C.S x).w d (u i / u j)) :=
  w842031 C _ (w067933 D u hu i j) m (w098372 C x d)
    (fun _ e' he hlt hP _ => Relation.ReflTransGen.tail hP ⟨e', he, hlt, rfl⟩)
    (fun e hP => (Classical.em (∃ e', C.Edge e e')).imp id (hL14 e hP)) x d hd Relation.ReflTransGen.refl
end w348434
theorem w319036 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x: C.V) (hx: w806043 K (C.S x).finsuppStrictBound u σ) :
    ∃ hL1: K, (C.S x).finsuppStrictBound ((u (σ 0)+u (σ 1)) / (algebraMap K F hL1*u (σ 3)) - 1) < 1 := by
  have hL7: (u (σ 0)+u (σ 1)) / u (σ 3) ≠ 0 :=
    div_ne_zero (hL0.off (σ 0) (σ 1) (σ.injective.ne (by decide))) (hL0.ne (σ 3))
  obtain ⟨hL1, hk⟩ := w348434.w077789 (C.S x) _ hL7
    (w348434.w464482 hG K F D u hL0 hL3 B hB C hT σ hz hL2 x hx)
  exact ⟨hL1, by rw [div_mul_eq_div_div_swap]; exact hk⟩
theorem w218763 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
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
    (hneg: primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F hL1*u (σ 3)))) < 0) :
    (Nat.lcm (k (σ 2)) (k (σ 3)): ℤ) ∣
      primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F hL1*u (σ 3)))) := by
  rw [w348434.w441909 D u hL0 (C.S x) σ hL1 hka d] at hneg ⊢
  have h3: (k (σ 3): ℤ) ∣ primrecSucc ((C.S x).w d (u (σ 0) / u (σ 3))) :=
    w348434.w237407 hL0.ne C x d hd _ _ _ fun e he hL14 =>
      (w348434.w573090 hG K F D u hL0 hL3 B hB C hT k hodd hL6 σ hz hL2 x hx hL11 hL1
        hka d hd hneg e he hL14).1
  have h2: (k (σ 2): ℤ) ∣ primrecSucc ((C.S x).w d (u (σ 0) / u (σ 2))) :=
    w348434.w237407 hL0.ne C x d hd _ _ _ fun e he hL14 =>
      (w348434.w573090 hG K F D u hL0 hL3 B hB C hT k hodd hL6 σ hz hL2 x hx hL11 hL1
        hka d hd hneg e he hL14).2
  rw [w348434.w393744 D u hL0 (C.S x) σ hx d] at h2
  exact Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 h2) (Int.natCast_dvd.1 h3))
theorem w721093 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (k: Fin 4 → ℕ)
    (hodd: ∀ i, Odd (k i)) (hL6: v445937 u C k) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x: C.V) (hx: w806043 K (C.S x).finsuppStrictBound u σ)
    (hL11: ∀ y, w806043 K (C.S y).finsuppStrictBound u σ → C.height x ≤ C.height y) (hL1: K)
    (hka: (C.S x).finsuppStrictBound ((u (σ 0)+u (σ 1)) / (algebraMap K F hL1*u (σ 3)) - 1) < 1)
    (d: (C.S x).Dir) (hd: d ∉ C.evalInProof_2 x) (i: Fin 2)
    (hpos: 0 < primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F hL1*u (σ 3)) -
      algebraMap K F (![0, 1] i)))) :
    (k (σ (Fin.castLE (by norm_num) i)): ℤ) ∣
      primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F hL1*u (σ 3)) - algebraMap K F (![0, 1] i))) := by
  fin_cases i
  · change 0 < primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F hL1*u (σ 3)) - algebraMap K F 0)) at hpos
    change (k (σ 0): ℤ) ∣ primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F hL1*u (σ 3)) - algebraMap K F 0))
    rw [(algebraMap K F).map_zero, sub_zero, w348434.w441909 D u hL0 (C.S x) σ hL1 hka d] at hpos ⊢
    exact w348434.w237407 hL0.ne C x d hd _ _ _ fun e he hL14 =>
      w348434.w066008 hG K F D u hL0 hL3 B hB C hT k hodd hL6 σ hz hL2 x hx hL11 hL1
        hka d hd hpos e he hL14
  · change 0 < primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F hL1*u (σ 3)) - algebraMap K F 1)) at hpos
    change (k (σ 1): ℤ) ∣ primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F hL1*u (σ 3)) - algebraMap K F 1))
    rw [(algebraMap K F).map_one, w348434.w058249 D u hL0 (C.S x) σ hx hL1 hka d] at hpos ⊢
    exact w348434.w237407 hL0.ne C x d hd _ _ _ fun e he hL14 =>
      w348434.w674761 hG K F D u hL0 hL3 B hB C hT k hodd hL6 σ hz hL2 x hx hL11 hL1
        hka d hd hpos e he hL14
theorem w348434 (hM: w950006) (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (k: Fin 4 → ℕ)
    (hodd: ∀ i, Odd (k i)) (hL6: v445937 u C k) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u) (x: C.V) (hx: w806043 K (C.S x).finsuppStrictBound u σ)
    (hL11: ∀ y, w806043 K (C.S y).finsuppStrictBound u σ → C.height x ≤ C.height y) :
    (1: ℚ) ≤ 1 / k (σ 0)+1 / k (σ 1)+1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  obtain ⟨hL1, hka⟩ := w319036 hG K F D u hL0 hL3 B hB C hT σ hz hL2 x hx
  obtain ⟨hg1, w783857⟩ := w560397 D u hL0 (C.S x).finsuppStrictBound σ hx hL1 hka
  have hl: Odd (Nat.lcm (k (σ 2)) (k (σ 3))) :=
    Odd.of_dvd_nat ((hodd _).mul (hodd _)) (Nat.lcm_dvd_mul _ _)
  have hc: ∀ i: Fin 2, (C.S x).finsuppStrictBound (algebraMap K F (![(0: K), 1] i)) ≤ 1 ∧ ∀ j, i ≠ j →
      (C.S x).finsuppStrictBound (algebraMap K F (![(0: K), 1] i - ![(0: K), 1] j)) = 1 := by
    intro i
    fin_cases i
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · simp
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · simp
      · exact absurd rfl hj
  have hk: ∀ i, Odd (![k (σ 0), k (σ 1)] i) := by
    intro i; fin_cases i <;> simp [hodd]
  have key := hM K F D u hL0 (C.S x) (C.evalInProof_2 x) (u (σ 0) / (algebraMap K F hL1*u (σ 3))) 2
    ![0, 1] ![k (σ 0), k (σ 1)] (Nat.lcm (k (σ 2)) (k (σ 3))) (C.levelSeven x) hg1 w783857 hk hl hc
    (by norm_num) (fun d hd => ⟨fun hneg => w218763 hG K F D u hL0 hL3 B hB C hT k
      hodd hL6 σ hz hL2 x hx hL11 hL1 hka d hd hneg, fun i hpos => by
        have := w721093 hG K F D u hL0 hL3 B hB C hT k hodd hL6 σ hz hL2 x hx hL11
          hL1 hka d hd i hpos
        fin_cases i <;> simpa using this⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  push_cast at key ⊢
  linarith
theorem resultantIffRoots (hM: w950006) (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (k: Fin 4 → ℕ)
    (hodd: ∀ i, Odd (k i)) (hL6: v445937 u C k) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u) :
    (1: ℚ) ≤ 1 / k (σ 0)+1 / k (σ 1)+1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  have hL2 := w681441 hG K F D u hL0 hL3 B hB C hT
  obtain ⟨x0, hx0⟩ := w411399 hG K F D u hL0 hL3 B hB C hT σ hz hL2
  have hex: ∃ n, ∃ x, w806043 K (C.S x).finsuppStrictBound u σ ∧ C.height x = n := ⟨_, x0, hx0, rfl⟩
  obtain ⟨x, hx, hxn⟩ := Nat.find_spec hex
  exact w348434 hM hG K F D u hL0 hL3 B hB C hT k hodd hL6 σ hz hL2 x hx
    (fun y hy => hxn ▸ Nat.find_min' hex ⟨y, hy, rfl⟩)
end w768261
open w768261 in
theorem w768261: w695869 := by
  intro hG hM K F _ _ _ _ _ D u hL0 hL3 B hB C hT hL22 k hk hL6
  obtain ⟨i, hi⟩ := w432858 K F D u hL0 B C
    (fun w i j => w774184 K F D u hL0 w i j) hL22
  have hL56: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ (swap 1 i.succ: Perm (Fin 4))) <
      Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u := hi
  have hz2: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound
      (u ∘ (((swap 1 i.succ: Perm (Fin 4))*w658122: Perm (Fin 4)): Fin 4 → Fin 4)) <
      Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u :=
    fun x => by rw [w450151]; exact hL56 x
  have h1 := resultantIffRoots hM hG K F D u hL0 hL3 B hB C hT k hk.1 hL6 _ hL56
  have h2 := resultantIffRoots hM hG K F D u hL0 hL3 B hB C hT k hk.1 hL6 _ hz2
  simp only [Perm.coe_mul, Function.comp_apply, w091328, w866885, w871970, w067888] at h2
  rcases hk.2.2 (swap 1 i.succ) with h | h <;> linarith
end Arithmetic.LevelSeven
end
end

/- P.M78689 · FourTermFunctionFields.LiftAlgebraMap -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w488572
def w070497 {p: ℕ} [Fact p.Prime] {F: Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D: Derivation (PadicAlgCl p) F F} {z: F} {c: PadicAlgCl p} (H: submoduleInProof_22 D z c)
    (a: PadicAlgCl p) (A B C: F → F): Prop :=
  (∀ g, g = A g^2+(z - algebraMap _ F a)*B g^2+2*C g) ∧
  (∀ ρ, IntegralIdentityLogCondition c a ρ → ClsPrimesCondition (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
  (subalgebraInProof c a → ClsPrimesCondition (z - algebraMap _ F a) A B C (H.u a)) ∧
  ∀ b g, subalgebraInProof c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1
def v989340 {p: ℕ} [Fact p.Prime] {F: Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l: PadicAlgCl p → PadicAlgCl p} {D: Derivation (PadicAlgCl p) F F} (A: GenIndexLocRedData l D)
    (s: A.I × PadicAlgCl p): (F → F) × (F → F) × (F → F) :=
  if h: ∃ T: (F → F) × (F → F) × (F → F), w070497 (A.H s.1).tosubmoduleInProof_22 s.2 T.1 T.2.1 T.2.2 then h.choose
  else (id, id, id)
def w942314 {p: ℕ} [Fact p.Prime] {F: Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l: PadicAlgCl p → PadicAlgCl p} {D: Derivation (PadicAlgCl p) F F} (A: GenIndexLocRedData l D)
    (s: A.I × PadicAlgCl p): F → F :=
  lift (A.z s.1 - algebraMap _ F s.2) (v989340 A s).1 (v989340 A s).2.1 (v989340 A s).2.2 ((A.H s.1).δ s.2)
theorem w103232 (hS: SubmoduleConditionDetCondition) {p: ℕ} [Fact p.Prime] (hp: p = 2) {F: Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l: PadicAlgCl p → PadicAlgCl p} {D: Derivation (PadicAlgCl p) F F}
    (A: GenIndexLocRedData l D) (hA: A.AtTopMeasureCondition) (s: A.I × PadicAlgCl p) (hs: subalgebraInProof (A.c s.1) s.2 ∨ s.2 = 0) :
    w070497 (A.H s.1).tosubmoduleInProof_22 s.2 (v989340 A s).1 (v989340 A s).2.1 (v989340 A s).2.2 := by
  have hex: ∃ T: (F → F) × (F → F) × (F → F), w070497 (A.H s.1).tosubmoduleInProof_22 s.2 T.1 T.2.1 T.2.2 := by
    obtain ⟨η, Φ, he, w604799, hpr⟩ := hA s.1
    obtain ⟨A', B', C', h⟩ := hS p F D hp (A.z s.1) (A.c s.1) η Φ (A.H s.1).tosubmoduleInProof_22 he w604799 hpr s.2 hs
    exact ⟨(A', B', C'), h⟩
  unfold v989340
  rw [dif_pos hex]
  exact hex.choose_spec
theorem w472946 (r: ℝ) (s: ℤ) :
    logLeNatAbs (((Multiplicative.ofAdd (toLex (r, s)): Multiplicative (ℝ ×ₗ ℤ))): Γ) = r := by
  unfold logLeNatAbs
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp
theorem w624887 (r: ℝ) (s: ℤ) :
    primrecSucc (((Multiplicative.ofAdd (toLex (r, s)): Multiplicative (ℝ ×ₗ ℤ))): Γ) = -s := by
  unfold primrecSucc
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp
theorem w294304 (γ: Γ) (hγ: γ ≠ 0) :
    ∃ (r: ℝ) (s: ℤ), γ = (((Multiplicative.ofAdd (toLex (r, s)) :
      Multiplicative (ℝ ×ₗ ℤ))): Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  exact ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩
theorem w349557 :
    (1: Γ) = (((Multiplicative.ofAdd (toLex ((0: ℝ), (0: ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ))): Γ) := by
  rfl
theorem w437230 (γ δ: Γ) (hγ: γ ≠ 0) (hδ: δ ≠ 0) :
    logLeNatAbs (γ*δ) = logLeNatAbs γ+logLeNatAbs δ ∧ primrecSucc (γ*δ) = primrecSucc γ+primrecSucc δ ∧ logLeNatAbs γ⁻¹ = -logLeNatAbs γ ∧ primrecSucc γ⁻¹ = -primrecSucc γ ∧
    (γ ≤ δ ↔ logLeNatAbs γ < logLeNatAbs δ ∨ (logLeNatAbs γ = logLeNatAbs δ ∧ primrecSucc δ ≤ primrecSucc γ)) ∧
    (logLeNatAbs γ = logLeNatAbs δ → primrecSucc γ = primrecSucc δ → γ = δ) ∧ logLeNatAbs 1 = 0 ∧ primrecSucc 1 = 0 := by
  obtain ⟨a, m, rfl⟩ := w294304 γ hγ
  obtain ⟨b, n, rfl⟩ := w294304 δ hδ
  have hmul: ((((Multiplicative.ofAdd (toLex (a, m)): Multiplicative (ℝ ×ₗ ℤ))): Γ) *
      (((Multiplicative.ofAdd (toLex (b, n)): Multiplicative (ℝ ×ₗ ℤ))): Γ)) =
      (((Multiplicative.ofAdd (toLex (a+b, m+n)): Multiplicative (ℝ ×ₗ ℤ))): Γ) := by
    rw [← WithZero.coe_mul, ← ofAdd_add]
    rfl
  have hinv: ((((Multiplicative.ofAdd (toLex (a, m)): Multiplicative (ℝ ×ₗ ℤ))): Γ))⁻¹ =
      (((Multiplicative.ofAdd (toLex (-a, -m)): Multiplicative (ℝ ×ₗ ℤ))): Γ) := by
    rw [← WithZero.coe_inv, ← ofAdd_neg]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, w472946, w472946, w472946]
  · rw [hmul, w624887, w624887, w624887]
    ring
  · rw [hinv, w472946, w472946]
  · rw [hinv, w624887, w624887]
  · rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff, w472946,
      w472946, w624887, w624887]
    simp only [ofLex_toLex, neg_le_neg_iff]
  · rw [w472946, w472946, w624887, w624887]
    intro h1 h2
    rw [h1, neg_inj.mp h2]
  · rw [w349557, w472946]
  · rw [w349557, w624887]
    simp
theorem w400804 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof p K F D) (d: S.Dir) :
    (∀ x y, S.w d x ≤ S.w d y → S.finsuppStrictBound x ≤ S.finsuppStrictBound y) ∧ S.w d (p: F) < 1 := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · by_cases hx: x = 0
    · rw [hx, map_zero]
      exact zero_le
    by_cases hy: y = 0
    · rw [hy, map_zero] at hxy
      exact absurd ((S.w d).zero_iff.1 (le_antisymm hxy zero_le)) hx
    have hx0: S.finsuppStrictBound x ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.2 hx
    have hy0: S.finsuppStrictBound y ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.2 hy
    have hxd: S.w d x ≠ 0 := (S.w d).ne_zero_iff.2 hx
    have hL48: S.w d y ≠ 0 := (S.w d).ne_zero_iff.2 hy
    obtain ⟨-, -, -, -, hle, -, -, -⟩ := w437230 _ _ hxd hL48
    obtain ⟨-, -, -, -, w635673, hL53, -, -⟩ := w437230 _ _ hx0 hy0
    rw [hle, S.size, S.size] at hxy
    rcases hxy with h | ⟨h, -⟩
    · exact w635673.2 (Or.inl h)
    · exact (hL53 h ((S.hPrimrecSuccEqZero x).trans (S.hPrimrecSuccEqZero y).symm)).le
  · by_cases hp: (p: F) = 0
    · rw [hp, map_zero]
      exact zero_lt_one
    have h0: S.finsuppStrictBound (p: F) ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.2 hp
    have hd: S.w d (p: F) ≠ 0 := (S.w d).ne_zero_iff.2 hp
    obtain ⟨-, -, -, -, hle, -, h1, w802905⟩ := w437230 1 (S.finsuppStrictBound (p: F)) one_ne_zero h0
    have hlg: logLeNatAbs (S.finsuppStrictBound (p: F)) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      refine absurd S.small (not_lt.2 ?_)
      rw [hle, h1, w802905, S.hPrimrecSuccEqZero]
      rcases hc.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
    obtain ⟨-, -, -, -, hle', -, w860464, -⟩ := w437230 1 (S.w d (p: F)) one_ne_zero hd
    refine lt_of_not_ge ?_
    rw [hle', w860464, S.size]
    rintro (h | ⟨h, -⟩) <;> linarith
theorem w594515 {p: ℕ} [Fact p.Prime] {F: Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l: PadicAlgCl p → PadicAlgCl p} {D: Derivation (PadicAlgCl p) F F} (A: GenIndexLocRedData l D)
    {base: Set F} {T: A.I × PadicAlgCl p → Set F} (N: InjInjectiveCatData A base T)
    (h: ∃ x, Nonempty (N.S x).Dir) (x: N.V): Nonempty (N.S x).Dir := by
  exact ⟨N.up x⟩
theorem w190826 {p: ℕ} [Fact p.Prime] (hp: p = 2) (hF: AevalIdentityCondition_3) {F: Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D: Derivation (PadicAlgCl p) F F} (S: DualNumberInProof 2 (PadicAlgCl p) F D)
    (d: S.Dir) {z: F} {c a: PadicAlgCl p} (H: submoduleInProof_22 D z c) (A B C: F → F) (hd: w070497 H a A B C)
    (hodd: Odd (primrecSucc (S.w d (z - algebraMap _ F a))))
    (hL0: ∀ g h, (∀ ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    BoundMaxOfFnData (S.w d) (S.δ d) (lift (z - algebraMap _ F a) A B C (S.δ d)) := by
  have h2: S.w d (2: F) < 1 := by
    have hB := (w400804 S d).2
    simpa using hB
  refine hF (PadicAlgCl p) F (S.w d) (S.δ d) (z - algebraMap _ F a) A B C h2 (S.ap d) hodd hd.1 ?_
  intro g
  exact ⟨hL0 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).1, hL0 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.1,
    hL0 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.2⟩
theorem w119637 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff
theorem w003364: logLeNatAbs (1: Γ) = 0 ∧ primrecSucc (1: Γ) = 0 := by
  constructor <;> simp [logLeNatAbs, primrecSucc] <;> rfl
theorem w391697 {a: Γ} (h0: logLeNatAbs a = 0) (h1: 0 ≤ primrecSucc a): a ≤ 1 := by
  by_cases ha: a = 0
  · simp [ha]
  · exact (w119637 ha one_ne_zero).2
      (.inr ⟨by rw [h0, w003364.1], by rw [w003364.2]; exact h1⟩)
theorem w901818 {a: Γ} (ha: a ≠ 0) (h0: logLeNatAbs a = 0) (h1: primrecSucc a = 0): a = 1 :=
  le_antisymm (w391697 h0 h1.ge)
    ((w119637 one_ne_zero ha).2 (.inr ⟨by rw [h0, w003364.1],
      by rw [w003364.2, h1]⟩))
theorem w758885 {K F: Type} [Field K] [Field F] [Algebra K F] {u: Valuation F Γ}
    (hu: PlaceImpl K u) {c: K} (hc: c ≠ 0): u (algebraMap K F c) = 1 :=
  w901818 ((Valuation.ne_zero_iff u).2 ((map_ne_zero (algebraMap K F)).2 hc))
    (hu.1 _) (hu.2 c)
theorem w465810 {K F: Type} [Field K] [Field F] [Algebra K F] {u: Valuation F Γ}
    (hu: PlaceImpl K u) (c: K): u (algebraMap K F c) ≤ 1 := by
  by_cases hc: c = 0
  · simp [hc]
  · exact (w758885 hu hc).le
theorem w563430 {p: ℕ} [Fact p.Prime] {F: Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l: PadicAlgCl p → PadicAlgCl p} {D: Derivation (PadicAlgCl p) F F} (A: GenIndexLocRedData l D)
    (hfl: PairSpaceCondition D) (S: DualNumberInProof 2 (PadicAlgCl p) F D) (d: S.Dir) (s: A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd: w070497 (A.H s.1).tosubmoduleInProof_22 s.2 A' B' C') (hδ: S.δ d = (A.H s.1).δ s.2)
    (base: Set F) (hL47: A.HyperbolicNumberFieldCondition base s (S.w d)) :
    SubalgebraBaseCondition S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) base d := by
  obtain ⟨P, hP, hw⟩ := hL47
  have hL3: ∀ b ∈ P, PlaceImpl (PadicAlgCl p) ((A.H s.1).u b) :=
    fun b hb => ((A.H s.1).place b (hP b hb).1).1
  let R: Subalgebra (PadicAlgCl p) F :=
    { carrier := {g | ∀ b ∈ P, (A.H s.1).u b g ≤ 1}
      mul_mem' := fun {x y} hx hy b hb => by
        rw [map_mul]; exact mul_le_one' (hx b hb) (hy b hb)
      one_mem' := fun b _ => by simp
    , add_mem' := fun {x y} hx hy b hb =>
        le_trans (Valuation.map_add _ _ _) (max_le (hx b hb) (hy b hb))
      zero_mem' := fun b _ => by simp
      algebraMap_mem' := fun c b hb => w465810 (hL3 b hb) c }
  have hR: ∀ g, g ∈ R ↔ ∀ b ∈ P, (A.H s.1).u b g ≤ 1 := fun g => Iff.rfl
  have hL10: ∀ x ∈ R, S.δ d x ∈ R := fun x hx b hb => by
    rw [hδ]; exact (A.H s.1).fueterPolyaConjectureStatement s.2 b x (hP b hb).1 (hx b hb)
  have h2: (2: F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
  have hL21: (2: F) ∈ R := by rw [h2]; exact R.algebraMap_mem 2
  have hL45: (2: F)⁻¹ ∈ R := fun b hb => by
    rw [map_inv₀, h2, w758885 (hL3 b hb) two_ne_zero, inv_one]
  have hL18: A.z s.1 - algebraMap _ F s.2 ∈ R := fun b hb => by
    have he: A.z s.1 - algebraMap _ F s.2 =
        (A.z s.1 - algebraMap _ F b)+algebraMap _ F (b - s.2) := by rw [map_sub]; ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (w465810 (hL3 b hb) _))
    have hpb := (A.H s.1).place b (hP b hb).1
    exact w391697 (hpb.1.1 _) (by rw [hpb.2]; exact zero_le_one)
  refine ⟨R, fun g hg => ⟨fun b hb => ?_, fun b hb => ?_⟩, fun g hg => ?_⟩
  · by_cases h0: g = 0
    · simp [h0]
    · rw [w901818 ((Valuation.ne_zero_iff _).2 h0) ((hL3 b hb).1 g) ((hP b hb).2 g hg)]
  · by_cases h0: g = 0
    · simp [h0]
    · rw [map_inv₀,
        w901818 ((Valuation.ne_zero_iff _).2 h0) ((hL3 b hb).1 g) ((hP b hb).2 g hg),
        inv_one]
  have hA: A' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).1
  have hB: B' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.1
  have hC: C' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.2
  refine ⟨fun b hb => hfl.reg _ (hL3 b hb) g (hg b hb), hL10 g hg, ?_, hw g hg⟩
  unfold lift
  rw [div_eq_mul_inv]
  refine add_mem (mul_mem (mul_mem (pow_mem hA 2) hL18) (pow_mem hB 2))
    (pow_mem (sub_mem (sub_mem (mul_mem ?_ hL45) hC) (hL10 _ hC)) 2)
  refine sub_mem (sub_mem (sub_mem (hL10 _ hg) ?_) ?_) ?_
  · exact mul_mem (mul_mem hL21 hA) (hL10 _ hA)
  · exact mul_mem (mul_mem (mul_mem hL21 hL18) hB) (hL10 _ hB)
  · exact mul_mem (pow_mem hB 2) (hL10 _ hL18)
theorem w375600 {F: Type} [Field F] (u: Valuation F Γ) (hu: ∀ g, logLeNatAbs (u g) = 0)
    {g h: F} (hg: g ≠ 0) (hh: h ≠ 0): u g ≤ u h ↔ primrecSucc (u h) ≤ primrecSucc (u g) := by
  have hg' : u g ≠ 0 := (Valuation.ne_zero_iff u).2 hg
  have hh' : u h ≠ 0 := (Valuation.ne_zero_iff u).2 hh
  rw [(w437230 (u g) (u h) hg' hh').2.2.2.2.1, hu, hu]
  simp
theorem w030170 {F: Type} [Field F] (u: Valuation F Γ) (hu: ∀ g, logLeNatAbs (u g) = 0)
    {g: F} (hg: g ≠ 0): u g ≤ 1 ↔ 0 ≤ primrecSucc (u g) := by
  have h1 := w375600 u hu hg one_ne_zero
  rwa [map_one, (w437230 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2] at h1
theorem w542083 {γ: Γ} (hγ: γ ≠ 0) (k: ℕ): primrecSucc (γ^k) = k*primrecSucc γ := by
  induction k with
  | zero => simpa using (w437230 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2
  | succ k ih =>
    rw [pow_succ, (w437230 _ _ (pow_ne_zero _ hγ) hγ).2.1, ih]
    push_cast
    ring
theorem w354966 {γ: Γ} (hγ: γ ≠ 0) (n: ℤ): primrecSucc (γ^n) = n*primrecSucc γ := by
  cases n with
  | ofNat k => simpa using w542083 hγ k
  | negSucc k =>
    rw [zpow_negSucc, (w437230 _ _ (pow_ne_zero _ hγ) hγ).2.2.2.1, w542083 hγ]
    rw [Int.negSucc_eq]
    push_cast
    ring
theorem w198508 {p: ℕ} [Fact p.Prime] {F: Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l: PadicAlgCl p → PadicAlgCl p} {D: Derivation (PadicAlgCl p) F F} (A: GenIndexLocRedData l D)
    (hfl: PairSpaceCondition D) (S: DualNumberInProof 2 (PadicAlgCl p) F D) (d: S.Dir) (s: A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd: w070497 (A.H s.1).tosubmoduleInProof_22 s.2 A' B' C') (hδ: S.δ d = (A.H s.1).δ s.2)
    (w591434: Set F) (hL2: A.PlacePrimrecSuccCondition_2 w591434 s (S.w d)) :
    PlacePrimrecSuccCondition_2 S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) w591434 d
      ((A.H s.1).u s.2) := by
  have hL7: subalgebraInProof (A.c s.1) s.2 := hL2.1
  obtain ⟨hL3, hπ⟩ := (A.H s.1).place s.2 hL7
  have hlg: ∀ g, logLeNatAbs ((A.H s.1).u s.2 g) = 0 := hL3.1
  have hL9: A.z s.1 - algebraMap (PadicAlgCl p) F s.2 ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    simp [primrecSucc] at hπ
  have hL1: ∀ x: F, x ≠ 0 → (A.H s.1).u s.2 x ≠ 0 :=
    fun x hx => ((Valuation.ne_zero_iff _).2 hx)
  have hL24: (A.H s.1).u s.2 (A.z s.1 - algebraMap (PadicAlgCl p) F s.2) ≤ 1 :=
    (w030170 _ hlg hL9).2 (by rw [hπ]; norm_num)
  have h2: (A.H s.1).u s.2 2 = 1 := by
    have h2K: (2: PadicAlgCl p) ≠ 0 := two_ne_zero
    have hL26: (2: F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
    have hL51: (2: F) ≠ 0 := by
      rw [hL26]
      exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 h2K
    have hA1 := w437230 1 1 one_ne_zero one_ne_zero
    refine (w437230 _ _ (hL1 _ hL51) one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [hlg, hA1.2.2.2.2.2.2.1]
    · rw [hA1.2.2.2.2.2.2.2, hL26]
      exact hL3.2 2
  unfold PlacePrimrecSuccCondition_2
  refine ⟨hL3, ⟨_, hπ⟩, ?_, ?_, ?_⟩
  · intro g hL4
    have hg: g ≠ 0 := by
      rintro rfl
      exact hL4 (map_zero D)
    have hreg: ∀ x, (A.H s.1).u s.2 x ≤ 1 → (A.H s.1).u s.2 (D x) ≤ 1 :=
      fun x hx => hfl.reg _ hL3 x hx
    refine ⟨fun h0 => ?_, ?_⟩
    · exact (w030170 _ hlg hL4).1 (hreg g ((w030170 _ hlg hg).2 h0))
    · set u := (A.H s.1).u s.2 with hu
      set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with w340954
      set n := primrecSucc (u g) with hn
      set e := g*π^(-n) with he
      have he0: e ≠ 0 := mul_ne_zero hg (zpow_ne_zero _ hL9)
      have hL20: u π ≠ 0 := hL1 _ hL9
      have hL52: primrecSucc (u e) = 0 := by
        rw [he, map_mul, (w437230 _ _ (hL1 _ hg) (hL1 _ (zpow_ne_zero _ hL9))).2.1, map_zpow₀,
          w354966 hL20, hπ, ← hn]
        ring
      have he1: u e ≤ 1 := (w030170 _ hlg he0).2 hL52.ge
      have hL36: g = e*π^n := by
        rw [he, mul_assoc, ← zpow_add₀ hL9, neg_add_cancel, zpow_zero, mul_one]
      have hL16: D g = D e*π^n+e*((n: F)*(π^(n - 1)*D π)) := by
        conv_lhs => rw [hL36]
        rw [Derivation.leibniz, Derivation.leibniz_zpow]
        simp only [smul_eq_mul, zsmul_eq_mul]
        ring
      have hn1: u (n: F) ≤ 1 := by
        by_cases hL22: (n: F) = 0
        · rw [hL22, map_zero]
          exact zero_le
        · refine (w030170 _ hlg hL22).2 ?_
          rw [← map_intCast (algebraMap (PadicAlgCl p) F) n]
          exact (hL3.2 _).ge
      have hL42: u (D π) ≤ 1 := hreg π hL24
      have hpn: π^n = π^(n - 1)*π := by
        rw [← zpow_add_one₀ hL9, sub_add_cancel]
      have hb: u (D g) ≤ u (π^(n - 1)) := by
        rw [hL16]
        apply Valuation.map_add_le
        · rw [Valuation.map_mul u (D e), hpn, Valuation.map_mul u (π^(n - 1))]
          calc u (D e)*(u (π^(n - 1))*u π) ≤ u (π^(n - 1))*u π :=
                mul_le_of_le_one_left' (hreg e he1)
            _ ≤ u (π^(n - 1)) := mul_le_of_le_one_right' hL24
        · rw [Valuation.map_mul u e, Valuation.map_mul u (n: F), Valuation.map_mul u (π^(n - 1))]
          calc u e*(u (n: F)*(u (π^(n - 1))*u (D π)))
              ≤ u (n: F)*(u (π^(n - 1))*u (D π)) := mul_le_of_le_one_left' he1
            _ ≤ u (π^(n - 1))*u (D π) := mul_le_of_le_one_left' hn1
            _ ≤ u (π^(n - 1)) := mul_le_of_le_one_right' hL42
      have hL6 := (w375600 _ hlg hL4 (zpow_ne_zero _ hL9)).1 hb
      rw [map_zpow₀, w354966 hL20, hπ] at hL6
      linarith
  · intro g
    rw [hδ]
    have hc: ∀ x, (A.H s.1).u s.2 ((A.H s.1).δ s.2 x) ≤ (A.H s.1).u s.2 x :=
      fun x => ((A.H s.1).centre s.2 x hL7).1
    refine ⟨hc g, ?_⟩
    have hP := hd.2.2.1 hL7
    set u := (A.H s.1).u s.2 with hu
    set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with w340954
    set δ := (A.H s.1).δ s.2 with w930953
    have ha: u (A' g)^2 ≤ u g := by simpa [map_pow] using (hP g).1
    have hb: u π*u (B' g)^2 ≤ u g := by simpa [map_mul, map_pow] using (hP g).2.1
    have hcc: u (C' g) ≤ u g := (hP g).2.2
    have t1: u (2*A' g*δ (A' g)) ≤ u g := by
      rw [map_mul, map_mul, h2, one_mul]
      calc u (A' g)*u (δ (A' g)) ≤ u (A' g)*u (A' g) := mul_le_mul_right (hc _) _
        _ = u (A' g)^2 := (sq _).symm
        _ ≤ u g := ha
    have t2: u (2*π*B' g*δ (B' g)) ≤ u g := by
      rw [map_mul, map_mul, map_mul, h2, one_mul]
      calc u π*u (B' g)*u (δ (B' g)) ≤ u π*u (B' g)*u (B' g) :=
            mul_le_mul_right (hc _) _
        _ = u π*u (B' g)^2 := by rw [sq, mul_assoc]
        _ ≤ u g := hb
    have w823203: u (B' g^2*δ π) ≤ u g := by
      rw [map_mul, map_pow]
      calc u (B' g)^2*u (δ π) ≤ u (B' g)^2*u π := mul_le_mul_right (hc _) _
        _ = u π*u (B' g)^2 := mul_comm _ _
        _ ≤ u g := hb
    have hX: u ((δ g - 2*A' g*δ (A' g) - 2*π*B' g*δ (B' g) - B' g^2*δ π) / 2
        - C' g - δ (C' g)) ≤ u g := by
      refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ hcc) ((hc _).trans hcc)
      rw [map_div₀, h2, div_one]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ (hc g) t1) t2) w823203
    unfold lift
    apply Valuation.map_add_le
    · rw [mul_assoc, map_mul, map_pow, sq (u g)]
      exact mul_le_mul' (by simpa [map_pow] using ha) (by simpa [map_mul, map_pow] using hb)
    · rw [map_pow]
      exact pow_le_pow_left' hX 2
  · intro g hg
    exact ⟨(hL2.2 g hg).1, (hL2.2 g hg).2.1⟩
theorem w646667 {p: ℕ} [Fact p.Prime] {F: Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l: PadicAlgCl p → PadicAlgCl p} {D: Derivation (PadicAlgCl p) F F} (A: GenIndexLocRedData l D)
    (hfl: PairSpaceCondition D) (S: DualNumberInProof 2 (PadicAlgCl p) F D) (d: S.Dir) (s: A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd: w070497 (A.H s.1).tosubmoduleInProof_22 s.2 A' B' C') (hδ: S.δ d = (A.H s.1).δ s.2)
    (w591434: Set F) (hL2: A.PlacePrimrecSuccCondition_2 w591434 s (S.w d)) :
    ValuationPlaceCondition S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) w591434 d :=
  ⟨_, w198508 A hfl S d s A' B' C' hd hδ w591434 hL2⟩
theorem w620674 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) (d: S.Dir) (x y: F)
    (h: S.w d x = S.w d y): S.finsuppStrictBound x = S.finsuppStrictBound y :=
  le_antisymm ((w400804 S d).1 x y h.le) ((w400804 S d).1 y x h.ge)
theorem w803396 {p: ℕ} [Fact p.Prime] {F: Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D: Derivation (PadicAlgCl p) F F} (S: DualNumberInProof 2 (PadicAlgCl p) F D) (d: S.Dir) {z: F}
    {c a: PadicAlgCl p} (H: submoduleInProof_22 D z c) (A B C: F → F) (hd: w070497 H a A B C)
    (hodd: Odd (primrecSucc (S.w d (z - algebraMap _ F a))))
    (hL0: ∀ g h, (∀ ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    MaxCondition_4 S.finsuppStrictBound (z - algebraMap _ F a) := by
  set t := z - algebraMap _ F a with ht
  have hB := (w400804 S d).1
  have hL43: primrecSucc (0: Γ) = 0 := by simp [primrecSucc]
  have hL31: t ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, hL43] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hwt: S.w d t ≠ 0 := (Valuation.ne_zero_iff _).2 hL31
  refine ⟨hL31, ?_, ?_⟩
  · intro x y
    by_cases hx: x = 0
    · subst hx; simp
    by_cases hy: y = 0
    · subst hy; simp
    have hwx: S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hwy: S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    have hL1: S.w d (x^2) ≠ S.w d (t*y^2) := by
      intro heq
      have h1 := congrArg primrecSucc heq
      rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_pow, pow_two, pow_two,
        (w437230 _ _ hwx hwx).2.1, (w437230 _ _ hwt (mul_ne_zero hwy hwy)).2.1,
        (w437230 _ _ hwy hwy).2.1] at h1
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum := Valuation.map_add_of_distinct_val (S.w d) hL1
    rw [← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_mul]
    rcases le_total (S.w d (x^2)) (S.w d (t*y^2)) with h | h
    · rw [max_eq_right h] at hsum
      rw [max_eq_right (hB _ _ h)]
      exact w620674 S d _ _ hsum
    · rw [max_eq_left h] at hsum
      rw [max_eq_left (hB _ _ h)]
      exact w620674 S d _ _ hsum
  · intro g
    refine ⟨A g, B g, ?_⟩
    have h1: g - A g^2 - t*B g^2 = 2*C g := by
      have := hd.1 g
      linear_combination this
    rw [h1, ← Valuation.map_mul]
    apply hB
    rw [Valuation.map_mul, Valuation.map_mul]
    gcongr
    exact hL0 _ _ fun ρ hρ => ((hd.2.1 ρ hρ) g).2.2
theorem w071003 {p: ℕ} [Fact p.Prime] {F: Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D: Derivation (PadicAlgCl p) F F} {z: F} {c a: PadicAlgCl p} (H: submoduleInProof_22 D z c)
    (w: Valuation F Γ) (hL0: ∀ g h, (∀ ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ g ≤ H.v a ρ h) → w g ≤ w h)
    (g: F): w (D g*(z - algebraMap _ F a)) ≤ w (g*D (z - algebraMap _ F a)) := by
  have hD: D (z - algebraMap _ F a) = D z := by simp
  rw [hD]
  apply hL0
  intro ρ hρ
  have hL44: algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hρ.2.1
  have hg := H.algebraicIndependentIdentity a ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_div₀] at hg
  have w573381: H.v a ρ (z - algebraMap _ F a) = H.v a ρ (algebraMap _ F ρ) := by
    have hL1: H.v a ρ (algebraMap _ F ρ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact hL44
    rw [div_eq_one_iff_eq hL1] at hg
    exact hg
  have hl := H.evalBoundInProof a ρ hρ g
  rw [map_mul, map_mul, w573381]
  rw [map_mul] at hl
  exact hl
theorem w586647 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (t: F) (hB: FieldCharZeroCharZeroQuotData S t) (τ: S.Dir → F)
    (hlip: ∀ d g, S.w d (D g*τ d) ≤ S.w d (g*D (τ d))) (d: S.Dir) :
    S.finsuppStrictBound (D (τ d))*S.finsuppStrictBound t = S.finsuppStrictBound (τ d)*S.finsuppStrictBound (D t) := by
  have h1 := hB.2 (τ d)
  have h2 := (w400804 S d).1 _ _ (hlip d t)
  rw [map_mul] at h1
  rw [map_mul, map_mul] at h2
  apply le_antisymm h1
  rw [mul_comm (S.finsuppStrictBound (τ d)), mul_comm (S.finsuppStrictBound (D (τ d)))]
  exact h2
theorem w690685 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (t: F) (hB: FieldCharZeroCharZeroQuotData S t) (hL5: D t ≠ 0) (τ: S.Dir → F)
    (hτ: ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip: ∀ d g, S.w d (D g*τ d) ≤ S.w d (g*D (τ d)))
    (g: F) (hg: g ≠ 0) (heq: S.finsuppStrictBound (D g*t) = S.finsuppStrictBound g*S.finsuppStrictBound (D t)) (d: S.Dir) :
    D g ≠ 0 ∧
      primrecSucc (S.w d g)+primrecSucc (S.w d (D (τ d))) ≤ primrecSucc (S.w d (D g))+primrecSucc (S.w d (τ d)) := by
  have ht: t ≠ 0 := by
    rintro rfl
    exact hL5 (map_zero D)
  have hL4: D g ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at heq
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hL5))
      heq.symm
  refine ⟨hL4, ?_⟩
  obtain ⟨hL28, w110744⟩ := hτ d
  have hrel := w586647 S t hB τ hlip d
  have hw0: S.finsuppStrictBound (D g*τ d) = S.finsuppStrictBound (g*D (τ d)) := by
    rw [map_mul, map_mul]
    have hc: S.finsuppStrictBound t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    apply mul_right_cancel₀ hc
    rw [map_mul] at heq
    calc S.finsuppStrictBound (D g)*S.finsuppStrictBound (τ d)*S.finsuppStrictBound t = (S.finsuppStrictBound (D g)*S.finsuppStrictBound t)*S.finsuppStrictBound (τ d) := by ac_rfl
      _ = S.finsuppStrictBound g*(S.finsuppStrictBound (τ d)*S.finsuppStrictBound (D t)) := by rw [heq]; ac_rfl
      _ = S.finsuppStrictBound g*S.finsuppStrictBound (D (τ d))*S.finsuppStrictBound t := by rw [← hrel]; ac_rfl
  have hlg: logLeNatAbs (S.w d (D g*τ d)) = logLeNatAbs (S.w d (g*D (τ d))) := by
    rw [S.size, S.size, hw0]
  have n1: S.w d (D g*τ d) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hL4 hL28)
  have w570428: S.w d (g*D (τ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hg w110744)
  rcases ((w437230 _ _ n1 w570428).2.2.2.2.1).1 (hlip d g) with h | ⟨-, h⟩
  · exact absurd hlg (ne_of_lt h)
  · rw [map_mul, map_mul,
      (w437230 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 w110744)).2.1,
      (w437230 _ _ ((Valuation.ne_zero_iff _).2 hL4) ((Valuation.ne_zero_iff _).2 hL28)).2.1]
      at h
    linarith
theorem w882480 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (t: F) (hB: FieldCharZeroCharZeroQuotData S t) (hL5: D t ≠ 0) (τ: S.Dir → F)
    (hτ: ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip: ∀ d g, S.w d (D g*τ d) ≤ S.w d (g*D (τ d)))
    (h1: ∀ d, primrecSucc (S.w d (τ d)) - primrecSucc (S.w d (D (τ d))) ≤ 1)
    (g: F) (hg: g ≠ 0) (heq: S.finsuppStrictBound (D g*t) = S.finsuppStrictBound g*S.finsuppStrictBound (D t)) (d: S.Dir)
    (hz: primrecSucc (S.w d g) = 0): 0 ≤ primrecSucc (S.w d (D g)) := by
  have hL4 := (w690685 S t hB hL5 τ hτ hlip g hg heq d).1
  have hL41: S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨c, hc⟩ := S.scale g
  have hc0: c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact hL41 hc
  have hci: algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hc0)
  have hA1 := w437230 (1: Γ) 1 one_ne_zero one_ne_zero
  have hL12: logLeNatAbs (1: Γ) = 0 := hA1.2.2.2.2.2.2.1
  have hL13: primrecSucc (1: Γ) = 0 := hA1.2.2.2.2.2.2.2
  have hL16: D (algebraMap K F c⁻¹*g) = algebraMap K F c⁻¹*D g := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hL32: S.finsuppStrictBound (algebraMap K F c⁻¹*g) = 1 := by
    rw [map_mul, hc, ← map_mul, ← RingHom.map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
  have hL25: primrecSucc (S.w d (algebraMap K F c⁻¹)) = 0 := S.const d _
  have hL30: S.w d (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).2 hci
  have hL49: S.w d (algebraMap K F c⁻¹*g) = 1 := by
    have hL1: S.w d (algebraMap K F c⁻¹*g) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hci hg)
    refine (w437230 _ _ hL1 one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [S.size, hL32, hL12]
    · rw [map_mul, (w437230 _ _ hL30 ((Valuation.ne_zero_iff _).2 hg)).2.1, hL25, hz,
        hL13, add_zero]
  obtain ⟨c', hc'⟩ := S.value d _ (le_of_eq hL49)
  set h := algebraMap K F c⁻¹*g - algebraMap K F c' with hh
  have hL17: D h = algebraMap K F c⁻¹*D g := by
    rw [hh, map_sub, Derivation.map_algebraMap, sub_zero, hL16]
  have hL19: h ≠ 0 := by
    intro h0
    have := hL17
    rw [h0, map_zero] at this
    exact mul_ne_zero hci hL4 this.symm
  have hL27: S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 hL19
  have hL35: logLeNatAbs (S.w d h) ≤ 0 := by
    rcases ((w437230 _ _ hL27 one_ne_zero).2.2.2.2.1).1 (le_of_lt hc') with h' | ⟨h', -⟩
    · linarith
    · linarith
  have hL34: S.finsuppStrictBound h ≤ 1 := by
    refine ((w437230 _ _ ((Valuation.ne_zero_iff _).2 hL19) one_ne_zero).2.2.2.2.1).2 ?_
    rw [hL12, hL13, S.hPrimrecSuccEqZero, ← S.size d]
    rcases lt_or_eq_of_le hL35 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_refl _⟩
  have hL46: S.finsuppStrictBound (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 hL5
  have hL29: S.finsuppStrictBound (D h*t) = S.finsuppStrictBound (D t) := by
    rw [hL17, mul_assoc, map_mul, heq, ← mul_assoc, ← map_mul, hL32, one_mul]
  have hL50: S.finsuppStrictBound (D h*t) ≤ S.finsuppStrictBound h*S.finsuppStrictBound (D t) := hB.2 h
  have hL38: S.finsuppStrictBound h*S.finsuppStrictBound (D t) ≤ S.finsuppStrictBound (D t) := mul_le_of_le_one_left' hL34
  have hL23: S.finsuppStrictBound (D h*t) = S.finsuppStrictBound h*S.finsuppStrictBound (D t) :=
    le_antisymm hL50 (by rw [hL29]; exact hL38)
  have hL33: S.finsuppStrictBound h = 1 := by
    apply mul_right_cancel₀ hL46
    rw [one_mul, ← hL23, hL29]
  have hL55: 1 ≤ primrecSucc (S.w d h) := by
    by_contra hcon
    refine absurd hc'
      (not_lt.2 (((w437230 _ _ one_ne_zero hL27).2.2.2.2.1).2 (Or.inr ⟨?_, ?_⟩)))
    · rw [hL12, S.size, hL33, hL12]
    · rw [hL13]; omega
  obtain ⟨-, hk⟩ := w690685 S t hB hL5 τ hτ hlip h hL19 hL23 d
  have hL54: primrecSucc (S.w d (D h)) = primrecSucc (S.w d (D g)) := by
    rw [hL17, map_mul, (w437230 _ _ hL30 ((Valuation.ne_zero_iff _).2 hL4)).2.1, hL25,
      zero_add]
  have := h1 d
  linarith
theorem w227053 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (t: F) (hB: FieldCharZeroCharZeroQuotData S t) (hL5: D t ≠ 0) (τ: S.Dir → F)
    (hτ: ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip: ∀ d g, S.w d (D g*τ d) ≤ S.w d (g*D (τ d)))
    (X: Set S.Dir) (h1: ∀ d, primrecSucc (S.w d (τ d)) - primrecSucc (S.w d (D (τ d))) ≤ 1)
    (h0: ∀ d ∈ X, primrecSucc (S.w d (τ d)) - primrecSucc (S.w d (D (τ d))) ≤ 0): PrimrecSuccBaseCondition S X := by
  refine ⟨t, hB, hL5, fun g hg heq d => ?_⟩
  obtain ⟨-, hk⟩ := w690685 S t hB hL5 τ hτ hlip g hg heq d
  have ha: primrecSucc (S.w d g) - 1 ≤ primrecSucc (S.w d (D g)) := by
    have := h1 d
    linarith
  refine ⟨ha, fun w537520 => ?_, fun hX => ?_⟩
  · rcases lt_or_eq_of_le w537520 with hpos | w579418
    · linarith
    · exact w882480 S t hB hL5 τ hτ hlip h1 g hg heq d w579418.symm
  · have := h0 d hX
    linarith
theorem w076476 (γ: Γ) (hγ: γ ≠ 0) (hl: logLeNatAbs γ = 0): primrecSucc γ = 0 ↔ γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  have hl' : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [logLeNatAbs] using hl
  have ho: primrecSucc (x: Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [primrecSucc]
  rw [ho, neg_eq_zero, ← WithZero.coe_one, WithZero.coe_inj]
  constructor
  · intro h2
    have hy: ofLex (Multiplicative.toAdd x) = 0 := Prod.ext hl' h2
    have: Multiplicative.toAdd x = 0 := by simpa using congrArg toLex hy
    simpa using congrArg Multiplicative.ofAdd this
  · rintro rfl
    rfl
theorem w687121 {K F: Type} [Field K] [Field F] [Algebra K F] (v: Valuation F Γ)
    (w573381: PlaceImpl K v) (g: F) (hg: g ≠ 0): primrecSucc (v g) = 0 ↔ (v g ≤ 1 ∧ v g⁻¹ ≤ 1) := by
  have hL1: v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [w076476 (v g) hL1 (w573381.1 g), map_inv₀, inv_le_one₀ (zero_lt_iff.mpr hL1)]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
theorem w924949 {F: Type} [Field F] (v: Valuation F Γ) (g: F) (hg: g ≠ 0) :
    v g < 1 ↔ ¬ v g⁻¹ ≤ 1 := by
  have hL1: v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr hL1), not_le]
theorem w282416 {K F: Type} [Field K] [Field F] [Algebra K F] (v v' : Valuation F Γ)
    (w573381: PlaceImpl K v) (hv' : PlaceImpl K v') (h: ∀ g, v g ≤ 1 ↔ v' g ≤ 1) (g: F) :
    (primrecSucc (v g) ≠ 0 ↔ primrecSucc (v' g) ≠ 0) ∧ (v g < 1 ↔ v' g < 1) := by
  by_cases hg: g = 0
  · subst hg
    simp
  refine ⟨?_, ?_⟩
  · rw [not_iff_not, w687121 v w573381 g hg, w687121 v' hv' g hg, h g, h g⁻¹]
  · rw [w924949 v g hg, w924949 v' g hg, h g⁻¹]
theorem w300043 (p: ℕ) [hp: Fact p.Prime] :
    ‖((p: ℕ): PadicAlgCl p)‖ ≤ ‖((2: ℕ): PadicAlgCl p)‖ := by
  have h: ∀ n: ℕ, ‖((n: ℕ): PadicAlgCl p)‖ = ‖((n: ℕ): ℚ_[p])‖ := fun n => by
    rw [← PadicAlgCl.norm_extends p (n: ℚ_[p]), map_natCast]
  rw [h, h]
  by_cases h2: p = 2
  · subst h2
    exact le_rfl
  · rw [(Padic.norm_natCast_eq_one_iff).2 ((Nat.coprime_primes hp.out Nat.prime_two).2 h2)]
    exact Padic.norm_p_lt_one.le
theorem w760144 {p: ℕ} [Fact p.Prime] {F: Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l: PadicAlgCl p → PadicAlgCl p}
    {D: Derivation (PadicAlgCl p) F F} (A: GenIndexLocRedData l D) (s: A.I × PadicAlgCl p)
    {w: Valuation F Γ} (hL0: A.SubmoduleMatrixCondition_3 s w) (x c: PadicAlgCl p) (hc: c ≠ 0)
    (hx: ‖x‖ ≤ ‖((2: ℕ): PadicAlgCl p)‖ * ‖c‖) :
    w (algebraMap _ F x) ≤ w ((2: ℕ): F)*w (algebraMap _ F c) := by
  have h2: ((2: ℕ): F) = algebraMap _ F ((2: ℕ): PadicAlgCl p) := (map_natCast _ _).symm
  rw [h2, ← map_mul, ← map_mul]
  apply hL0.2.2
  intro ρ _
  set V := (A.H s.1).v s.2 ρ
  by_cases hx0: x = 0
  · rw [hx0, map_zero, map_zero]
    exact zero_le'
  have hL1: ((2: ℕ): PadicAlgCl p)*c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by norm_num)) hc
  have h1: V (algebraMap _ F x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hx0
  have h3: V (algebraMap _ F (((2: ℕ): PadicAlgCl p)*c)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hL1
  have hlg: logLeNatAbs (V (algebraMap _ F x)) ≤
      logLeNatAbs (V (algebraMap _ F (((2: ℕ): PadicAlgCl p)*c))) := by
    rw [(A.H s.1).norm, (A.H s.1).norm, norm_mul]
    exact Real.log_le_log (norm_pos_iff.2 hx0) hx
  have hL6: primrecSucc (V (algebraMap _ F (((2: ℕ): PadicAlgCl p)*c))) ≤
      primrecSucc (V (algebraMap _ F x)) := by
    rw [(A.H s.1).real, (A.H s.1).real]
  rw [(w437230 _ _ h1 h3).2.2.2.2.1]
  rcases hlg.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hL6⟩
theorem w233843 {p: ℕ} [Fact p.Prime] {F: Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l: PadicAlgCl p → PadicAlgCl p} {D: Derivation (PadicAlgCl p) F F} (A: GenIndexLocRedData l D)
    (S: DualNumberInProof 2 (PadicAlgCl p) F D) (d: S.Dir) (s: A.I × PadicAlgCl p)
    (hδ: S.δ d = (A.H s.1).δ s.2) (hL0: A.SubmoduleMatrixCondition_3 s (S.w d)) (w591434: Set F)
    (hL2: A.PlacePrimrecSuccCondition_2 w591434 s (S.w d)) (v: Valuation F Γ) (w573381: PlaceImpl (PadicAlgCl p) v)
    (hL8: ∀ g, v g ≤ 1 ↔ (A.H s.1).u s.2 g ≤ 1) :
    generatorsCondition 2 (PadicAlgCl p) w591434 (S.w d) (S.δ d) v := by
  set u := (A.H s.1).u s.2 with w428303
  have hu: PlaceImpl (PadicAlgCl p) u := ((A.H s.1).place s.2 hL2.1).1
  have hL15 := w282416 v u w573381 hu hL8
  refine ⟨fun g hg => ⟨fun h => (hL8 g).2 ((hL2.2 g hg).2.1 h), fun c hc h =>
    (hL2.2 g hg).2.2 c hc ((hL15 (g - algebraMap _ F c)).2.1 h)⟩, ?_⟩
  intro g c hc h
  obtain ⟨t', w038255, hL40⟩ := ((A.H s.1).centre s.2 g hL2.1).2 c hc ((hL15 _).2.1 h)
  refine ⟨t', ?_, ?_⟩
  · rw [hδ]
    exact (hL15 _).2.2 w038255
  · rw [hδ, (A.H s.1).coeffEqSupport, ← map_sub]
    exact w760144 A s hL0 (t' - c*l c) c hc
      (hL40.trans (mul_le_mul_of_nonneg_right (w300043 p) (norm_nonneg _)))
theorem w181567 {p: ℕ} [Fact p.Prime] {F: Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l: PadicAlgCl p → PadicAlgCl p} {D: Derivation (PadicAlgCl p) F F} (A: GenIndexLocRedData l D)
    (hA: A.AtTopMeasureCondition) (hfl: PairSpaceCondition D) (i: A.I): D (A.z i) ≠ 0 := by
  obtain ⟨η, Φ, he, -, -⟩ := hA i
  intro h
  obtain ⟨c, hc⟩ := hfl.ker _ h
  exact he.free (hc ▸ isAlgebraic_algebraMap c)
end w488572
theorem w488572: w498333 := by
  intro hN hS hF p _ F _ _ D hp l A w365556 hfl base T hbase hT
  subst hp
  obtain ⟨t0, -⟩ := A.two A.root
  have hL39: D (A.z (A.polynomialInProof ⟨A.root, t0 true⟩).1) ≠ 0 := w488572.w181567 A w365556 hfl _
  let base' : Set F := insert (A.z (A.polynomialInProof ⟨A.root, t0 true⟩).1) (insert 1 base)
  have hsub: ∀ g ∈ base, g ∈ base' := fun g hg =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)
  let T' : A.I × PadicAlgCl 2 → Set F := fun s => T ((A.H s.1).δ s.2) (w488572.w942314 A s)
  obtain ⟨N⟩ := hN 2 F D l A hfl base' T' (Set.Finite.insert _ (Set.Finite.insert _ hbase))
    (fun s => hT _ _)
  have hdir: ∀ x, Nonempty (N.S x).Dir := by
    apply w488572.w594515 A N
    obtain ⟨x, d, -⟩ := N.full _ (Set.mem_insert _ _) 1
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simpa using hL39)
    exact ⟨x, ⟨d⟩⟩
  have hL0: ∀ x (d: (N.S x).Dir), A.SubmoduleMatrixCondition_3 (N.src ⟨x, d⟩) ((N.S x).w d) :=
    fun x d => (N.mvPolynomialEqLam ⟨x, d⟩).1
  have hδ: ∀ x (d: (N.S x).Dir), (N.S x).δ d = (A.H (N.src ⟨x, d⟩).1).δ (N.src ⟨x, d⟩).2 :=
    fun x d => (N.mvPolynomialEqLam ⟨x, d⟩).2.1
  have hL11: ∀ x (d: (N.S x).Dir),
      w488572.w070497 (A.H (N.src ⟨x, d⟩).1).tosubmoduleInProof_22 (N.src ⟨x, d⟩).2
      (w488572.v989340 A (N.src ⟨x, d⟩)).1 (w488572.v989340 A (N.src ⟨x, d⟩)).2.1
      (w488572.v989340 A (N.src ⟨x, d⟩)).2.2 :=
    fun x d => w488572.w103232 hS rfl A w365556 _ (hL0 x d).1
  have hq: ∀ x (d: (N.S x).Dir), w488572.w942314 A (N.src ⟨x, d⟩) =
      lift (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2)
        (w488572.v989340 A (N.src ⟨x, d⟩)).1 (w488572.v989340 A (N.src ⟨x, d⟩)).2.1
        (w488572.v989340 A (N.src ⟨x, d⟩)).2.2 ((N.S x).δ d) := by
    intro x d
    rw [hδ x d]
    rfl
  have key: ∀ x (d: (N.S x).Dir),
      T ((N.S x).δ d) (w488572.w942314 A (N.src ⟨x, d⟩)) = T' (N.src ⟨x, d⟩) := by
    intro x d
    rw [hδ x d]
  have hDz: ∀ x (d: (N.S x).Dir),
      D (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) = D (A.z (N.src ⟨x, d⟩).1) := by
    intro x d
    simp
  have hL1: ∀ x (d: (N.S x).Dir), A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2 ≠ 0 := by
    intro x d h
    have := (hL0 x d).2.1
    rw [h, map_zero] at this
    simp [primrecSucc] at this
  refine ⟨{
    V := N.V
    finite := N.finite
    root := N.root
    S := N.S
    q := fun x d => w488572.w942314 A (N.src ⟨x, d⟩)
    frob := ?_
    Edge := N.Edge
    symm := N.symm
    kinds := ?_
    edge := ?_
    conn := N.conn
    evalInProof_2 := fun x => if N.core x then {d | A.drop (N.src ⟨x, d⟩) ((N.S x).w d) ≤ 0} else {N.up x}
    height := N.height
    levelSeven := ?_
    side := ?_
    full := ?_
    marks := ?_ }, ?_, ?_⟩
  · intro x d
    try dsimp only
    rw [hq x d]
    exact w488572.w190826 rfl hF (N.S x) d (A.H _).tosubmoduleInProof_22 _ _ _ (hL11 x d)
      (hL0 x d).2.1 (hL0 x d).2.2
  · intro x d
    try dsimp only
    rw [key x d, hq x d]
    rcases N.kinds ⟨x, d⟩ with h | h | h
    · exact Or.inl h
    · obtain ⟨R, h1, h2⟩ := w488572.w563430 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (hL11 x d) (hδ x d) base' h
      exact Or.inr (Or.inl ⟨R, fun g hg => h1 g (hsub g hg), h2⟩)
    · exact Or.inr (Or.inr (w488572.w646667 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (hL11 x d) (hδ x d) _ h))
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    obtain ⟨hs, len, hlen, hl⟩ := N.edge _ _ h
    refine ⟨?_, ?_, len, hlen, ?_⟩
    · try dsimp only
      rw [hδ x d, hδ x' d', hs]
    · try dsimp only
      rw [hs]
    · intro g hg
      try dsimp only at hg
      rw [key x d] at hg
      exact hl g hg
  · intro x
    obtain ⟨d0⟩ := hdir x
    refine w488572.w227053 (N.S x)
      (A.z (N.src ⟨x, d0⟩).1 - algebraMap _ F (N.src ⟨x, d0⟩).2) ⟨?_, ?_⟩ ?_
      (fun d => A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) ?_ ?_ _ ?_ ?_
    · exact w488572.w803396 (N.S x) d0 (A.H _).tosubmoduleInProof_22 _ _ _ (hL11 x d0) (hL0 x d0).2.1
        (hL0 x d0).2.2
    · intro g
      rw [← map_mul]
      exact (w488572.w400804 (N.S x) d0).1 _ _
        (w488572.w071003 (A.H _).tosubmoduleInProof_22 _ (hL0 x d0).2.2 g)
    · rw [hDz]
      exact w488572.w181567 A w365556 hfl _
    · intro d
      refine ⟨hL1 x d, ?_⟩
      rw [hDz]
      exact w488572.w181567 A w365556 hfl _
    · intro d g
      exact w488572.w071003 (A.H _).tosubmoduleInProof_22 _ (hL0 x d).2.2 g
    · intro d
      rw [hDz]
      exact (N.mvPolynomialEqLam ⟨x, d⟩).2.2
    · intro d hd
      rw [hDz]
      by_cases hc: N.core x
      · simp only [hc, if_true, Set.mem_setOf_eq] at hd
        exact hd
      · simp only [hc, if_false, Set.mem_singleton_iff] at hd
        subst hd
        exact N.subCard x hc
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    rcases N.side _ _ h with ⟨hc, hu, hh⟩ | ⟨hc, hu⟩ | ⟨hc, -, -, hdr, -⟩
    · right
      refine ⟨?_, hh⟩
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
    · left
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
      rfl
    · left
      try dsimp only at hc hdr ⊢
      rw [if_pos hc]
      exact hdr
  · intro g hg h hh hD
    exact N.full g (hsub g hg) h (hsub h hh) hD
  · rintro v w573381 ⟨g, hg, hL6⟩
    obtain ⟨i, a, hL7, hL8⟩ := A.all v w573381 ⟨g, hL6⟩
    have hL14: primrecSucc ((A.H i).u a g) ≠ 0 :=
      (w488572.w282416 v _ w573381 ((A.H i).place a hL7).1 hL8 g).1.1 hL6
    obtain ⟨⟨x, d⟩, w671154, hL2⟩ := N.marks i a hL7 ⟨g, hsub g hg, hL14⟩
    refine ⟨x, d, ?_⟩
    try dsimp only
    rw [key x d]
    rw [← w671154] at hL2
    have hL37: ∀ g, v g ≤ 1 ↔ (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 g ≤ 1 := by
      rw [w671154]
      exact hL8
    exact w488572.w233843 A (N.S x) d (N.src ⟨x, d⟩) (hδ x d) (hL0 x d) _ hL2 v w573381
      hL37
  · refine ⟨fun c => c*l c, fun x d c => ?_⟩
    try dsimp only
    rw [hδ x d, (A.H _).coeffEqSupport]
  · rintro v w573381 ⟨g, hg, hL6⟩
    obtain ⟨i, a, hL7, hL8⟩ := A.all v w573381 ⟨g, hL6⟩
    have hL14: primrecSucc ((A.H i).u a g) ≠ 0 :=
      (w488572.w282416 v _ w573381 ((A.H i).place a hL7).1 hL8 g).1.1 hL6
    obtain ⟨⟨x, d⟩, w671154, hL2⟩ := N.marks i a hL7 ⟨g, hsub g hg, hL14⟩
    refine ⟨x, d, (A.H i).u a, hL8, ?_⟩
    try dsimp only
    rw [key x d, hq x d]
    rw [← w671154] at hL2
    have hu: (A.H i).u a = (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 := by
      rw [w671154]
    rw [hu]
    exact w488572.w198508 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _ (hL11 x d)
      (hδ x d) _ hL2
end Arithmetic.FourTermFunctionFields
end
end

/- P.M95541 · FourTermFunctionFields.BneInProofLoc -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w440416
structure Loc {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (v: Valuation F Γ) (δ: F → F) (t: F): Prop where
  t0: t ≠ 0
  lt: v t < 1
  D1: ∀ g, v (D g) ≤ v g*(v t)⁻¹
  w109557: ∀ g, v g ≤ 1 → v (D g) ≤ 1
  δle: ∀ g, v (δ g) ≤ v g
  coeffEqSupport: ∀ c: K, c ≠ 0 → v (algebraMap K F c) = 1
end w440416
namespace w440416
section
variable {K F: Type} [Field K] [Field F] [Algebra K F]
def mk (p: ℝ × ℤ): Γ :=
  ((Multiplicative.ofAdd (toLex p): Multiplicative (ℝ ×ₗ ℤ)): Γ)
theorem w857264 (p: ℝ × ℤ): logLeNatAbs (mk p) = p.1 := by
  simp [logLeNatAbs, mk]
theorem w318744 (p: ℝ × ℤ): primrecSucc (mk p) = -p.2 := by
  simp [primrecSucc, mk]
theorem v179638 (p: ℝ × ℤ): mk p ≠ 0 := WithZero.coe_ne_zero
theorem v935861 (p q: ℝ × ℤ): mk p*mk q = mk (p+q) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl
theorem w104479 (p: ℝ × ℤ): (mk p)⁻¹ = mk (-p) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl
theorem v044283: mk 0 = 1 := by
  unfold mk; rfl
theorem w968866 {a: Γ} (ha: a ≠ 0): a = mk (logLeNatAbs a, -primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [mk, logLeNatAbs, primrecSucc]
theorem v104093 (p q: ℝ × ℤ): mk p < mk q ↔ toLex p < toLex q := by
  unfold mk
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.ofAdd_lt
theorem w802239: primrecSucc (0: Γ) = 0 := by simp [primrecSucc]
theorem w299637: logLeNatAbs (0: Γ) = 0 := by simp [logLeNatAbs]
theorem w295601 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  rw [w968866 ha, w968866 hb, v935861]
  simp only [w318744, Prod.snd_add]; ring
theorem w309752 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  rw [w968866 ha, w968866 hb, v935861]
  simp only [w857264, Prod.fst_add]
theorem w234412 (a: Γ): primrecSucc a⁻¹ = -primrecSucc a := by
  by_cases ha: a = 0
  · simp [ha, w802239]
  · rw [w968866 ha, w104479]
    simp only [w318744, Prod.snd_neg]
theorem w012748 (a: Γ): logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  by_cases ha: a = 0
  · simp [ha, w299637]
  · rw [w968866 ha, w104479]
    simp only [w857264, Prod.fst_neg]
theorem normRightCongrRight: primrecSucc (1: Γ) = 0 := by
  rw [← v044283, w318744]; simp
theorem valueEqZero_15: logLeNatAbs (1: Γ) = 0 := by
  rw [← v044283, w857264]; simp
theorem w650837 (a: Γ) (n: ℕ): primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ k ih =>
    by_cases ha: a = 0
    · simp [ha, w802239]
    · rw [pow_succ, w295601 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem w814998 (a: Γ) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ k ih =>
    by_cases ha: a = 0
    · simp [ha, w299637]
    · rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem w013426 (a: Γ) (n: ℤ): primrecSucc (a^n) = n*primrecSucc a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, w650837]
  | negSucc k => rw [zpow_negSucc, w234412, w650837, Int.negSucc_eq]; push_cast; ring
theorem w129929 (a: Γ) (n: ℤ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, w814998]; push_cast; ring
  | negSucc k => rw [zpow_negSucc, w012748, w814998, Int.negSucc_eq]; push_cast; ring
theorem w752792 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a / b) = primrecSucc a - primrecSucc b := by
  rw [div_eq_mul_inv, w295601 ha (inv_ne_zero hb), w234412]; ring
theorem w956040 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (hl: logLeNatAbs a = logLeNatAbs b) (ho: primrecSucc a = primrecSucc b) :
    a = b := by
  rw [w968866 ha, w968866 hb, hl, ho]
theorem v120212 {a: Γ} (ha: a ≠ 0): a < 1 ↔ logLeNatAbs a < 0 ∨ (logLeNatAbs a = 0 ∧ 0 < primrecSucc a) := by
  conv_lhs => rw [w968866 ha, ← v044283, v104093, Prod.Lex.toLex_lt_toLex]
  simp only [Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
theorem w457133 {a: Γ} (ha: a ≠ 0) (h: logLeNatAbs a < 0): a < 1 :=
  (v120212 ha).mpr (Or.inl h)
theorem w109515 {a: Γ} (ha: a ≠ 0) (h1: a < 1) (h0: primrecSucc a = 0): logLeNatAbs a < 0 := by
  rcases (v120212 ha).mp h1 with h | ⟨_, h2⟩
  · exact h
  · omega
theorem w977495 {v: Valuation F Γ} (hP: ∀ g, logLeNatAbs (v g) = 0) {t: F} (ht: primrecSucc (v t) = 1) :
    t ≠ 0 ∧ v t < 1 := by
  have t0: t ≠ 0 := by
    rintro rfl; rw [map_zero, w802239] at ht; exact absurd ht (by norm_num)
  refine ⟨t0, (v120212 ((Valuation.ne_zero_iff v).mpr t0)).mpr (Or.inr ⟨hP t, by omega⟩)⟩
theorem w778248 {v: Valuation F Γ} (hP: ∀ g, logLeNatAbs (v g) = 0) {t: F} (ht: primrecSucc (v t) = 1)
    {g: F} (hg: g ≠ 0): v g = v t^primrecSucc (v g) := by
  have t0 := (w977495 hP ht).1
  refine w956040 ((Valuation.ne_zero_iff v).mpr hg)
    (zpow_ne_zero _ ((Valuation.ne_zero_iff v).mpr t0)) ?_ ?_
  · rw [w129929, hP, hP]; ring
  · rw [w013426, ht]; ring
theorem w495607 {v: Valuation F Γ} (hP: ∀ g, logLeNatAbs (v g) = 0) {t: F} (ht: primrecSucc (v t) = 1)
    {g: F} (hg: g ≠ 0) (n: ℤ): v g ≤ v t^n ↔ n ≤ primrecSucc (v g) := by
  obtain ⟨t0, w344057⟩ := w977495 hP ht
  have w504903: 0 < v t := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr t0)
  conv_lhs => rw [w778248 hP ht hg]
  exact zpow_le_zpow_iff_right_of_lt_one₀ w504903 w344057
theorem w769970 {D: Derivation K F F} {v: Valuation F Γ} {δ: F → F} {t: F}
    (hP: PlaceImpl K v) (ht: primrecSucc (v t) = 1)
    (hD: ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧
      -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (hδ: ∀ g, v (δ g) ≤ v g): Loc D v δ t := by
  obtain ⟨t0, w344057⟩ := w977495 hP.1 ht
  have hL81: v t ≠ 0 := (Valuation.ne_zero_iff v).mpr t0
  refine ⟨t0, w344057, fun g => ?_, fun g hg => ?_, hδ, fun c hc => ?_⟩
  · by_cases hL4: D g = 0
    · rw [hL4, map_zero]; exact zero_le'
    have hg: g ≠ 0 := by rintro rfl; exact hL4 (map_zero D)
    have h1 := (hD g hL4).2
    have e: v g*(v t)⁻¹ = v t^(primrecSucc (v g) - 1) := by
      conv_lhs => rw [w778248 hP.1 ht hg]
      rw [zpow_sub₀ hL81, zpow_one, div_eq_mul_inv]
    rw [e, w495607 hP.1 ht hL4]; omega
  · by_cases hL4: D g = 0
    · rw [hL4, map_zero]; exact zero_le'
    have hg0: g ≠ 0 := by rintro rfl; exact hL4 (map_zero D)
    have h0: 0 ≤ primrecSucc (v g) := by
      rw [← w495607 hP.1 ht hg0 0, zpow_zero]; exact hg
    have := (hD g hL4).1 h0
    rw [← zpow_zero (v t), w495607 hP.1 ht hL4]; exact this
  · have hc' : algebraMap K F c ≠ 0 := (map_ne_zero (algebraMap K F)).mpr hc
    rw [w778248 hP.1 ht hc', hP.2 c, zpow_zero]
def w062698 (w v: Valuation F Γ) (g: F): Prop := primrecSucc (w g) = primrecSucc (v g)
theorem w062698.mul {w v: Valuation F Γ} {g h: F} (h1: w062698 w v g) (h2: w062698 w v h) :
    w062698 w v (g*h) := by
  unfold w062698 at *
  by_cases hg: g = 0
  · simp [hg]
  by_cases hh: h = 0
  · simp [hh]
  rw [map_mul, map_mul, w295601 ((Valuation.ne_zero_iff w).mpr hg)
    ((Valuation.ne_zero_iff w).mpr hh),
    w295601 ((Valuation.ne_zero_iff v).mpr hg) ((Valuation.ne_zero_iff v).mpr hh), h1, h2]
theorem w062698.v308409 {w v: Valuation F Γ} {g: F} (h1: w062698 w v g): w062698 w v g⁻¹ := by
  unfold w062698 at *
  rw [map_inv₀, map_inv₀, w234412, w234412, h1]
theorem w062698.evalLePow {w v: Valuation F Γ} {g h: F} (h1: w062698 w v g) (h2: w062698 w v h) :
    w062698 w v (g / h) := by
  rw [div_eq_mul_inv]; exact h1.mul h2.v308409
theorem w062698.pow {w v: Valuation F Γ} {g: F} (h1: w062698 w v g) (n: ℕ): w062698 w v (g^n) := by
  unfold w062698 at *
  rw [map_pow, map_pow, w650837, w650837, h1]
theorem w062698.existsCharZeroIsAlgClosed {w v: Valuation F Γ} {g: F} (h1: w062698 w v g): w062698 w v (-g) := by
  unfold w062698 at *
  rw [Valuation.map_neg, Valuation.map_neg]; exact h1
theorem w062698.ackMembership {w v: Valuation F Γ}: w062698 w v (1: F) := by
  unfold w062698; rw [map_one, map_one]
theorem w062698.coeffEqSupport {w v: Valuation F Γ} (hw: ∀ c: K, primrecSucc (w (algebraMap K F c)) = 0)
    (w573381: ∀ c: K, primrecSucc (v (algebraMap K F c)) = 0) (c: K): w062698 w v (algebraMap K F c) := by
  unfold w062698; rw [hw c, w573381 c]
theorem w062698.contDiffAtEqFderiv_2 {w v: Valuation F Γ} (hw: ∀ c: K, primrecSucc (w (algebraMap K F c)) = 0)
    (w573381: ∀ c: K, primrecSucc (v (algebraMap K F c)) = 0) (n: ℕ): w062698 w v (n: F) := by
  rw [← map_natCast (algebraMap K F) n]; exact w062698.coeffEqSupport hw w573381 _
theorem w062698.v509348 {w v: Valuation F Γ} (hw: ∀ c: K, primrecSucc (w (algebraMap K F c)) = 0)
    (w573381: ∀ c: K, primrecSucc (v (algebraMap K F c)) = 0) (n: ℕ) [n.AtLeastTwo] :
    w062698 w v (OfNat.ofNat n: F) := by
  rw [← map_ofNat (algebraMap K F) n]; exact w062698.coeffEqSupport hw w573381 _
theorem w493035 {L: List F} {x: F} (hx: x ∈ L) {N: ℕ} (hN: 1 ≤ N) :
    x ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · by_cases h: j = i <;> simp [h] <;> omega
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
theorem w467370 {L: List F} {x y: F} (hx: x ∈ L) (hy: y ∈ L) (hy0: y ≠ 0) {N: ℕ}
    (hN: 1 ≤ N): x / y ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  by_cases hij: i = j
  · subst hij
    exact ⟨fun _ => 0, fun _ => by simp, by simpa using hy0⟩
  refine ⟨fun k => if k = i then 1 else if k = j then -1 else 0, fun k => ?_, ?_⟩
  · have hN' : (1: ℤ) ≤ N := by exact_mod_cast hN
    by_cases h1: k = i <;> by_cases h2: k = j <;> simp [h1, h2, Ne.symm hij] <;> omega
  · rw [Fintype.prod_eq_mul i j hij]
    · simp [Ne.symm hij, div_eq_mul_inv]
    · intro k hk; simp [hk.1, hk.2]
def w840301 (D: Derivation K F F) (δ: F → F) (u: Fin 4 → F): List F :=
  LevelSeven.rangeEqTop D δ u ++ (Finset.univ: Finset (Perm (Fin 4))).toList.flatMap fun σ =>
    w721339 D δ (u ∘ σ) :: nonnegativeMaxNonnegative D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c =>
      [v930430 D (u ∘ σ) c, w281531 D δ (u ∘ σ) c]
theorem w646208 (D: Derivation K F F) (δ: F → F) (u: Fin 4 → F) :
    v013067 D δ u = univImage 100 (w840301 D δ u) := rfl
variable {D: Derivation K F F} {δ: F → F} {u: Fin 4 → F}
theorem w143030 {g: F} (hg: g ∈ w840301 D δ u): g ∈ v013067 D δ u := by
  rw [w646208]; exact w493035 hg (by norm_num)
theorem w948925 {x y: F} (hx: x ∈ w840301 D δ u) (hy: y ∈ w840301 D δ u) (hy0: y ≠ 0) :
    x / y ∈ v013067 D δ u := by
  rw [w646208]; exact w467370 hx hy hy0 (by norm_num)
theorem w733616 (i: Fin 4): u i ∈ w840301 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
theorem w641827 (i j: Fin 4): u i+u j ∈ w840301 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))
theorem w563498 (i j: Fin 4): subringIdentity D (u i / u j) ∈ w840301 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))
theorem w791705 (σ: Perm (Fin 4)) {g: F}
    (hg: g ∈ w721339 D δ (u ∘ σ) :: nonnegativeMaxNonnegative D δ (u ∘ σ) :: ([0, 1, 1 / 7, 1 / 8]: List F).flatMap
      fun c => [v930430 D (u ∘ σ) c, w281531 D δ (u ∘ σ) c]): g ∈ w840301 D δ u := by
  unfold w840301
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⇑σ, ?_, hg⟩)
  simp
theorem w394175 (σ: Perm (Fin 4)): w721339 D δ (u ∘ σ) ∈ w840301 D δ u := w791705 σ (by simp)
theorem w621456 (σ: Perm (Fin 4)): nonnegativeMaxNonnegative D δ (u ∘ σ) ∈ w840301 D δ u := w791705 σ (by simp)
theorem w625838 (σ: Perm (Fin 4)) {c: F} (hc: c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    v930430 D (u ∘ σ) c ∈ w840301 D δ u :=
  w791705 σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)
theorem w256044 (σ: Perm (Fin 4)) {c: F} (hc: c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    w281531 D δ (u ∘ σ) c ∈ w840301 D δ u :=
  w791705 σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)
end
end w440416
namespace w440416
section
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
  {v: Valuation F Γ} {δ: F → F} {t: F}
theorem w796995 (H: Loc D v δ t): 0 < v t ∧ 1 ≤ (v t)⁻¹ := by
  have h0: v t ≠ 0 := (Valuation.ne_zero_iff v).2 H.t0
  have hp: 0 < v t := lt_of_le_of_ne zero_le (Ne.symm h0)
  exact ⟨hp, (one_le_inv₀ hp).2 H.lt.le⟩
theorem w140705 {x y: F} {a b: Γ} (hx: v x ≤ a) (hy: v y ≤ b): v (x*y) ≤ a*b := by
  rw [map_mul]; exact mul_le_mul' hx hy
theorem w205072 {x y: F} (hy: v y = 1): v (x / y) = v x := by
  rw [map_div₀, hy, div_one]
theorem w765578 {x: F} (hx: v x ≤ 1): v (x / t) ≤ (v t)⁻¹ := by
  rw [map_div₀, div_eq_mul_inv]; exact mul_le_of_le_one_left' hx
theorem w648565 (H: Loc D v δ t) {n: ℕ} (hn: (n: F) ≠ 0): v (n: F) = 1 := by
  have e: (n: F) = algebraMap K F (n: K) := (map_natCast (algebraMap K F) n).symm
  rw [e]
  exact H.coeffEqSupport _ (fun h => hn (by rw [e, h, map_zero]))
theorem w544051 [CharZero F] (H: Loc D v δ t): v (2: F) = 1 := by
  have h := w648565 H (n := 2) (by norm_num)
  simpa using h
theorem w052223 (H: Loc D v δ t) {g: F} (hg: g ≠ 0): v (subringIdentity D g) ≤ (v t)⁻¹ := by
  have w573381: v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  unfold subringIdentity
  rw [map_div₀, div_eq_mul_inv]
  calc v (D g)*(v g)⁻¹ ≤ v g*(v t)⁻¹*(v g)⁻¹ := mul_le_mul' (H.D1 g) le_rfl
    _ = (v t)⁻¹ := by rw [mul_right_comm, mul_inv_cancel₀ w573381, one_mul]
theorem w738625 (H: Loc D v δ t) {g: F} (hg: v g = 1): v (subringIdentity D g) ≤ 1 := by
  unfold subringIdentity; rw [map_div₀, hg, div_one]; exact H.w109557 g hg.le
theorem w015698 (H: Loc D v δ t) {g: F} (hg: g ≠ 0): v (δ g / g) ≤ 1 := by
  have w573381: v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  rw [map_div₀, div_eq_mul_inv]
  calc v (δ g)*(v g)⁻¹ ≤ v g*(v g)⁻¹ := mul_le_mul' (H.δle g) le_rfl
    _ = 1 := mul_inv_cancel₀ w573381
theorem w134118 {g G: F} (hg: g ≠ 0) (hG: G ≠ 0) :
    symbol D δ g G = δ g / g*subringIdentity D G - δ G / G*subringIdentity D g := by
  unfold symbol subringIdentity; field_simp
theorem w669570 [CharZero F] (H: Loc D v δ t) (b: Fin 4 → F) (hb: ∀ i, b i ≠ 0)
    (hl: v (lam D b) = 1) (B: Γ) (hB: 1 ≤ B) (hom: v (subringIdentity D (b 0 / b 1)) ≤ B) :
    v (w721339 D δ b) ≤ B := by
  have hg: b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG: b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  unfold w721339 jjImpl
  rw [w205072 hl, w205072 (w544051 H), w134118 hg hG]
  apply Valuation.map_sub_le
  · calc _ ≤ 1*1 := w140705 (w015698 H hg) (show v (subringIdentity D (b 1 / b 3)) ≤ 1 from le_of_eq hl)
      _ ≤ B := by rw [one_mul]; exact hB
  · calc _ ≤ 1*B := w140705 (w015698 H hG) hom
      _ = B := one_mul B
theorem w841339 (H: Loc D v δ t) (b: Fin 4 → F) (hl: v (lam D b) = 1)
    (htA: v (w563421 D b) ≤ (v t)⁻¹) (c: F) (hc: v c ≤ 1) :
    v (v930430 D b c) ≤ (v t)⁻¹*(v t)⁻¹ := by
  have hP := (w796995 H).2
  unfold v930430
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · calc v (w563421 D b) ≤ (v t)⁻¹*1 := by rw [mul_one]; exact htA
      _ ≤ _ := mul_le_mul' le_rfl hP
  · rw [w205072 hl]
    calc v (D (w563421 D b)) ≤ v (w563421 D b)*(v t)⁻¹ := H.D1 _
      _ ≤ _ := mul_le_mul' htA le_rfl
  · calc _ ≤ 1*((v t)⁻¹*(v t)⁻¹) :=
        w140705 hc (by rw [map_pow, sq]; exact mul_le_mul' htA htA)
      _ = _ := one_mul _
theorem w862072 (H: Loc D v δ t) (b: Fin 4 → F) (hl: v (lam D b) = 1)
    (htA: v (w563421 D b) ≤ 1) (c: F) (hc: v c ≤ 1): v (v930430 D b c) ≤ 1 := by
  unfold v930430
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · exact htA
  · rw [w205072 hl]; exact H.w109557 _ htA
  · rw [map_mul, map_pow]; exact mul_le_one' hc (pow_le_one' htA 2)
theorem w111663 [CharZero F] (b: Fin 4 → F) (hb: ∀ i, b i ≠ 0) (hl: lam D b ≠ 0) (c: F) :
    w281531 D δ b c = δ (w563421 D b) - δ (b 1 / b 3) / (b 1 / b 3)*(v930430 D b c - w563421 D b) +
      c*w563421 D b*(δ (b 0 / b 1) / (b 0 / b 1)) := by
  have hg: b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG: b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hL110 := hb 0
  have hb1 := hb 1
  have hL117 := hb 3
  have e1: subringIdentity D (b 1 / b 3) = lam D b := rfl
  have e2: subringIdentity D (b 0 / b 1) = w563421 D b*lam D b := by
    show subringIdentity D (b 0 / b 1) = subringIdentity D (b 0 / b 1) / lam D b*lam D b
    field_simp
  unfold w281531 v930430 w721339 jjImpl
  rw [w134118 hg hG, e1, e2]
  generalize δ (w563421 D b) = w778853
  generalize D (w563421 D b) = w468464
  generalize w563421 D b = T
  field_simp
  ring
theorem w710097 [CharZero F] (H: Loc D v δ t) (b: Fin 4 → F) (hb: ∀ i, b i ≠ 0)
    (hl: v (lam D b) = 1) (B: Γ) (_hB: 1 ≤ B) (htA: v (w563421 D b) ≤ B) (c: F)
    (hc: v c ≤ 1): v (w281531 D δ b c) ≤ max (v (v930430 D b c)) B := by
  have hL10: lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  have hg: b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG: b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  rw [w111663 b hb hL10 c]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · exact ((H.δle _).trans htA).trans (le_max_right _ _)
  · calc _ ≤ 1*max (v (v930430 D b c)) B :=
        w140705 (w015698 H hG) (Valuation.map_sub_le v (le_max_left _ _) (htA.trans (le_max_right _ _)))
      _ = _ := one_mul _
  · calc _ ≤ 1*B*1 := w140705 (w140705 hc htA) (w015698 H hg)
      _ ≤ _ := by rw [one_mul, mul_one]; exact le_max_right _ _
theorem w609379 [CharZero F] (H: Loc D v δ t) (b: Fin 4 → F) (hb: ∀ i, b i ≠ 0) (m: ℕ)
    (hm0: 0 < m) (hm: v (b 0 / b 1) = v t^m) (hl: v (lam D b) = 1) :
    v (v930430 D b ((m: F)⁻¹)) ≤ (v t)⁻¹ := by
  obtain ⟨hp, hP⟩ := w796995 H
  have hg: b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hL2 := H.t0
  have hL69: (m: F) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have hL10: lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  obtain ⟨h, hh⟩ : ∃ h, h = b 0 / b 1 / t^m := ⟨_, rfl⟩
  have hL19: v h = 1 := by
    rw [hh, map_div₀, hm, map_pow, div_self (pow_ne_zero _ hp.ne')]
  have h0: h ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hL19]; exact one_ne_zero)
  have hL106: b 0 / b 1 = t^m*h := by
    rw [hh]; field_simp
  obtain ⟨β, hβ⟩ : ∃ β, β = D h / h := ⟨_, rfl⟩
  have hO: subringIdentity D (b 0 / b 1) = m*D t / t+β := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m - 1, by omega⟩
    rw [hβ]
    unfold subringIdentity
    rw [hL106, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hL103: D (subringIdentity D (b 0 / b 1)) = m*D (D t) / t - m*D t^2 / t^2+D β := by
    rw [hO, map_add D, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have hL68: v930430 D b ((m: F)⁻¹) = (m*D t / t+β) / lam D b -
      (m*D t / t+β)*D (lam D b) / lam D b^3 +
      (m*D (D t) / t+2*D t*β / t+D β+β^2 / m) / lam D b^2 := by
    have htA: w563421 D b = subringIdentity D (b 0 / b 1) / lam D b := rfl
    unfold v930430
    rw [htA, Derivation.leibniz_div, hL103, hO]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hL68]
  have hL51: v (D t) ≤ 1 := H.w109557 t H.lt.le
  have hL98: v (D (D t)) ≤ 1 := H.w109557 _ hL51
  have hL31: v β ≤ 1 := by rw [hβ, map_div₀, hL19, div_one]; exact H.w109557 h hL19.le
  have hL85: v (D β) ≤ 1 := H.w109557 _ hL31
  have hvm: v (m: F) = 1 := w648565 H hL69
  have hL54: v (m*D t / t+β) ≤ (v t)⁻¹ := by rw [← hO]; exact w052223 H hg
  have hL99: v (D (lam D b)) ≤ 1 := H.w109557 _ hl.le
  have hL82: v (lam D b^3) = 1 := by rw [map_pow, hl, one_pow]
  have hL92: v (lam D b^2) = 1 := by rw [map_pow, hl, one_pow]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · rw [w205072 hl]; exact hL54
  · rw [w205072 hL82]
    calc _ ≤ (v t)⁻¹*1 := w140705 hL54 hL99
      _ = _ := mul_one _
  · rw [w205072 hL92]
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · apply w765578
      calc _ ≤ 1*1 := w140705 hvm.le hL98
        _ = 1 := one_mul 1
    · apply w765578
      calc _ ≤ 1*1*1 := w140705 (w140705 (w544051 H).le hL51) hL31
        _ = 1 := by rw [one_mul, one_mul]
    · exact hL85.trans hP
    · rw [map_div₀, hvm, div_one, map_pow]; exact (pow_le_one' hL31 2).trans hP
theorem w239382 [CharZero F] (H: Loc D v δ t) (b: Fin 4 → F) (hb: ∀ i, b i ≠ 0) (m: ℕ)
    (hm: v (b 0 / b 1) = v t^m) (hL112: v (b 1 / b 3) = 1) (hl: v (lam D b) = 1) :
    v (w563421 D b) ≤ (v t)⁻¹ ∧ v (w721339 D δ b) ≤ (v t)⁻¹ ∧
    (∀ c: F, v c ≤ 1 → v (v930430 D b c) ≤ (v t^2)⁻¹) ∧
    (∀ c: F, v c ≤ 1 → v (w281531 D δ b c) ≤ max (v (v930430 D b c)) (v t)⁻¹) ∧
    (m = 0 → v (w563421 D b) ≤ 1 ∧ v (w721339 D δ b) ≤ 1 ∧
      ∀ c: F, v c ≤ 1 → v (v930430 D b c) ≤ 1 ∧ v (w281531 D δ b c) ≤ 1) ∧
    (0 < m → v (v930430 D b ((m: F)⁻¹)) ≤ (v t)⁻¹) := by
  obtain ⟨hp, hP⟩ := w796995 H
  have hg: b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have htA: v (w563421 D b) ≤ (v t)⁻¹ := by
    show v (subringIdentity D (b 0 / b 1) / lam D b) ≤ _
    rw [w205072 hl]; exact w052223 H hg
  refine ⟨htA, w669570 H b hb hl _ hP (w052223 H hg), fun c hc => ?_,
    fun c hc => w710097 H b hb hl _ hP htA c hc, fun h0 => ?_,
    fun hm0 => w609379 H b hb m hm0 hm hl⟩
  · rw [← inv_pow, sq]; exact w841339 H b hl htA c hc
  · have hm1: v (b 0 / b 1) = 1 := by rw [hm, h0, pow_zero]
    have hom: v (subringIdentity D (b 0 / b 1)) ≤ 1 := w738625 H hm1
    have hL26: v (w563421 D b) ≤ 1 := by
      show v (subringIdentity D (b 0 / b 1) / lam D b) ≤ _
      rw [w205072 hl]; exact hom
    refine ⟨hL26, w669570 H b hb hl 1 le_rfl hom, fun c hc => ⟨w862072 H b hl hL26 c hc, ?_⟩⟩
    exact (w710097 H b hb hl 1 le_rfl hL26 c hc).trans (max_le (w862072 H b hl hL26 c hc) le_rfl)
end
end w440416
namespace w440416
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem v585129 {a: Γ} (h: a ≠ 0): 0 < a := lt_of_le_of_ne zero_le' (Ne.symm h)
theorem w076531 (v: Valuation F Γ) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    primrecSucc (v (x*y)) = primrecSucc (v x)+primrecSucc (v y) := by
  rw [map_mul]; exact w295601 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)
theorem w751316 (v: Valuation F Γ) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    primrecSucc (v (x / y)) = primrecSucc (v x) - primrecSucc (v y) := by
  rw [map_div₀]; exact w752792 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)
theorem w845231 (v: Valuation F Γ) (x: F) (n: ℕ): primrecSucc (v (x^n)) = n*primrecSucc (v x) := by
  rw [map_pow]; exact w650837 _ n
def w929975: Perm (Fin 4) := swap 0 2*swap 1 3
theorem w623313 (f: Fin 4 → F): existsFrameFlat f = f ∘ w929975 := by
  funext i; fin_cases i <;> rfl
theorem w055391 (f: Fin 4 → F): existsFrameFlat (existsFrameFlat f) = f := by
  funext i; fin_cases i <;> rfl
theorem w245505 (u: Fin 4 → F) (τ: Perm (Fin 4)): existsFrameFlat (u ∘ τ) = u ∘ ⇑(τ*w929975) := by
  rw [w623313, Perm.coe_mul]; rfl
theorem w046069 (w: Valuation F Γ) (f: Fin 4 → F) (i: Fin 4): w (f i) ≤ maxCoordinateValuation w f :=
  Finset.le_sup (f := fun j => w (f j)) (Finset.mem_univ i)
theorem w396304 (w: Valuation F Γ) (f: Fin 4 → F): ∃ i, maxCoordinateValuation w f = w (f i) := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j => w (f j))
  exact ⟨i, h⟩
theorem w641135 (w: Valuation F Γ) (f: Fin 4 → F) (τ: Perm (Fin 4)) :
    maxCoordinateValuation w (f ∘ τ) = maxCoordinateValuation w f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => w046069 w f (τ i)
  · refine Finset.sup_le fun i _ => ?_
    have := w046069 w (f ∘ τ) (τ.symm i)
    simpa using this
theorem w196516 {w: Valuation F Γ} {b: Fin 4 → F} (hL1: w (b 0) ≤ w (b 1))
    (h23: w (b 2) ≤ w (b 3)): maxCoordinateValuation w b = w (b 1) ∨ maxCoordinateValuation w b = w (b 3) := by
  obtain ⟨i, hi⟩ := w396304 w b
  match i, hi with
  | 0, hi => exact Or.inl (le_antisymm (hi.trans_le hL1) (w046069 w b 1))
  | 1, hi => exact Or.inl hi
  | 2, hi => exact Or.inr (le_antisymm (hi.trans_le h23) (w046069 w b 3))
  | 3, hi => exact Or.inr hi
theorem w962355 {g: F} (hg: g ≠ 0): subringIdentity D g⁻¹ = -subringIdentity D g := by
  simp only [subringIdentity, Derivation.leibniz_inv, smul_eq_mul]
  field_simp
structure v879065 (D: Derivation K F F) (w v: Valuation F Γ) (δ: F → F) (t: F)
    (u: Fin 4 → F): Prop where
  loc: Loc D v δ t
  w835325: ∀ g, logLeNatAbs (v g) = 0
  w326395: primrecSucc (v t) = 1
  tr: ∀ g ∈ v013067 D δ u, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1)
  w127315: ∀ c: K, primrecSucc (w (algebraMap K F c)) = 0
  w427383: ∀ c: K, primrecSucc (v (algebraMap K F c)) = 0
  w372568: w 7 = 1
  ne: ∀ i, u i ≠ 0
  off: ∀ i j, i ≠ j → u i+u j ≠ 0
  polynomialInProof: ∀ i, primrecSucc (v (u i)) - primrecSucc (maxCoordinateValuation v u) = 0 ∨ 7 ≤ primrecSucc (v (u i)) - primrecSucc (maxCoordinateValuation v u)
section
variable [CharZero F] {w v: Valuation F Γ} {δ: F → F} {t: F} {u: Fin 4 → F}
theorem v879065.w330209 (E: v879065 D w v δ t u) {g: F} (hg: g ∈ w840301 D δ u): w062698 w v g :=
  (E.tr g (w143030 hg)).1
theorem v879065.w902978 (E: v879065 D w v δ t u) (n: ℕ): w062698 w v (n: F) := by
  have := w062698.coeffEqSupport E.w127315 E.w427383 (n: K); simpa using this
theorem v879065.v759039 (E: v879065 D w v δ t u) {x: F} (n: ℤ) :
    v x ≤ v t^n ↔ (x ≠ 0 → n ≤ primrecSucc (v x)) := by
  by_cases hx: x = 0
  · subst hx; simp
  · rw [w495607 E.w835325 E.w326395 hx]; exact ⟨fun h _ => h, fun h => h hx⟩
theorem v879065.w947265 (E: v879065 D w v δ t u) {x: F} (h: v x ≤ 1) (hx: x ≠ 0): 0 ≤ primrecSucc (v x) :=
  (E.v759039 0).1 (by rwa [zpow_zero]) hx
theorem v879065.w791527 (E: v879065 D w v δ t u) {x: F} (h: v x ≤ (v t)⁻¹) (hx: x ≠ 0) :
    -1 ≤ primrecSucc (v x) :=
  (E.v759039 (-1)).1 (by rwa [zpow_neg_one]) hx
theorem v879065.w878283 (E: v879065 D w v δ t u) {x: F} (h: v x ≤ (v t^2)⁻¹) (hx: x ≠ 0) :
    -2 ≤ primrecSucc (v x) :=
  (E.v759039 (-2)).1 (by simpa [zpow_neg] using h) hx
theorem v879065.w687516 (E: v879065 D w v δ t u) {n: ℕ} (hn: n ≠ 0): v (n: F) = 1 := by
  have ho: primrecSucc (v (n: F)) = 0 := by have := E.w427383 (n: K); simpa using this
  rw [w778248 E.w835325 E.w326395 (Nat.cast_ne_zero.2 hn), ho, zpow_zero]
theorem v879065.v746011 (E: v879065 D w v δ t u) {x y: F} (hx: x ∈ w840301 D δ u) (hy: y ∈ w840301 D δ u)
    (hx0: x ≠ 0) (hy0: y ≠ 0) (h: primrecSucc (v y) < primrecSucc (v x)): w x < w y := by
  by_contra hc
  simp only [not_lt] at hc
  have h1: w (y / x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (v585129 ((Valuation.ne_zero_iff w).2 hx0))]; exact hc
  have h2 := (E.tr _ (w948925 hy hx hx0)).2 h1
  have h3 := E.w947265 h2 (div_ne_zero hy0 hx0)
  rw [w751316 v hy0 hx0] at h3
  omega
theorem v879065.w345801 (E: v879065 D w v δ t u) {x y: F} (hx: x ∈ w840301 D δ u) (hy: y ∈ w840301 D δ u)
    (hx0: x ≠ 0) (hy0: y ≠ 0) (h: w x ≤ w y): primrecSucc (v y) ≤ primrecSucc (v x) := by
  by_contra hc; simp only [not_le] at hc
  exact absurd h (not_le.2 (E.v746011 hy hx hy0 hx0 hc))
theorem v879065.w933890 (E: v879065 D w v δ t u) {x: F} (hx: w062698 w v x)
    (h: x ≠ 0 → 0 ≤ primrecSucc (v x)): 0 ≤ primrecSucc (w x) := by
  by_cases h0: x = 0
  · rw [h0, map_zero, w802239]
  · rw [show primrecSucc (w x) = primrecSucc (v x) from hx]; exact h h0
theorem v879065.w354250 (E: v879065 D w v δ t u) {a c: F} (ha: w062698 w v a) (hc: w062698 w v c)
    (hac: w062698 w v (a+c)) (hlt: v a < v c): w (a+c) = w c := by
  have ha' : primrecSucc (w a) = primrecSucc (v a) := ha
  have hc' : primrecSucc (w c) = primrecSucc (v c) := hc
  have hL105: primrecSucc (w (a+c)) = primrecSucc (v (a+c)) := hac
  by_cases ha0: a = 0
  · rw [ha0, zero_add]
  have hc0: c ≠ 0 := by
    rintro rfl; rw [map_zero] at hlt; exact not_lt_zero hlt
  have hL91: v (a+c) = v c := Valuation.map_add_eq_of_lt_right v hlt
  have hL46: primrecSucc (v a) ≠ primrecSucc (v c) := by
    intro h
    exact hlt.ne (w956040 ((Valuation.ne_zero_iff v).2 ha0) ((Valuation.ne_zero_iff v).2 hc0)
      (by rw [E.w835325, E.w835325]) h)
  rcases lt_trichotomy (w a) (w c) with h | h | h
  · exact Valuation.map_add_eq_of_lt_right w h
  · exact absurd (by rw [← ha', ← hc', h]) hL46
  · exfalso
    have h1: w (a+c) = w a := Valuation.map_add_eq_of_lt_left w h
    apply hL46
    rw [← ha', ← h1, hL105, hL91]
theorem v879065.v485862 (E: v879065 D w v δ t u) (i: Fin 4): primrecSucc (maxCoordinateValuation v u) ≤ primrecSucc (v (u i)) := by
  rcases E.polynomialInProof i with h | h <;> omega
theorem v879065.v745486 (E: v879065 D w v δ t u): ∃ j, primrecSucc (maxCoordinateValuation v u) = primrecSucc (v (u j)) := by
  obtain ⟨j, hj⟩ := w396304 v u; exact ⟨j, by rw [hj]⟩
theorem w812688 {δ: F → F} {b: Fin 4 → F} {τ: Perm (Fin 4)} (hb: b = u ∘ τ) (i: Fin 4) :
    b i ∈ w840301 D δ u := by
  rw [hb]; exact w733616 (τ i)
theorem v879065.w557745 (E: v879065 D w v δ t u) {b: Fin 4 → F} {τ: Perm (Fin 4)} (hb: b = u ∘ τ)
    (i: Fin 4): b i ≠ 0 ∧ primrecSucc (maxCoordinateValuation v u) ≤ primrecSucc (v (b i)) ∧
      (primrecSucc (v (b i)) - primrecSucc (maxCoordinateValuation v u) = 0 ∨ 7 ≤ primrecSucc (v (b i)) - primrecSucc (maxCoordinateValuation v u)) := by
  subst hb; exact ⟨E.ne _, E.v485862 (τ i), E.polynomialInProof (τ i)⟩
theorem v879065.w062016 (E: v879065 D w v δ t u) {b: Fin 4 → F} {τ: Perm (Fin 4)} (hb: b = u ∘ τ)
    {j: Fin 4} (hj: ∀ i, w (b i) ≤ w (b j)): primrecSucc (v (b j)) = primrecSucc (maxCoordinateValuation v u) := by
  obtain ⟨k, hk⟩ := E.v745486
  have h1: primrecSucc (v (b j)) ≤ primrecSucc (v (b (τ.symm k))) :=
    E.w345801 (w812688 hb _) (w812688 hb _) (E.w557745 hb _).1 (E.w557745 hb _).1 (hj _)
  have h2: b (τ.symm k) = u k := by rw [hb]; simp
  rw [h2] at h1
  have := (E.w557745 hb j).2.1
  omega
theorem w837950 {v: Valuation F Γ} {δ: F → F} {t: F} (H: Loc D v δ t) (h2: v (2: F) = 1)
    {g h: F} (hg: g ≠ 0) (hh: h ≠ 0): v (jjImpl D δ g h) ≤ (v t)⁻¹ := by
  have hL73 := (Valuation.ne_zero_iff v).2 hg
  have hL19 := (Valuation.ne_zero_iff v).2 hh
  have hnum: v (δ g*D h - δ h*D g) ≤ v g*v h*(v t)⁻¹ := by
    apply Valuation.map_sub_le
    · rw [map_mul]
      calc v (δ g)*v (D h) ≤ v g*(v h*(v t)⁻¹) := mul_le_mul' (H.δle g) (H.D1 h)
        _ = v g*v h*(v t)⁻¹ := (mul_assoc _ _ _).symm
    · rw [map_mul]
      calc v (δ h)*v (D g) ≤ v h*(v g*(v t)⁻¹) := mul_le_mul' (H.δle h) (H.D1 g)
        _ = v g*v h*(v t)⁻¹ := by rw [← mul_assoc, mul_comm (v h)]
  have hgh: v g*v h ≠ 0 := mul_ne_zero hL73 hL19
  simp only [jjImpl, symbol, map_div₀, map_mul, h2, div_one]
  calc v (δ g*D h - δ h*D g) / (v g*v h) ≤ v g*v h*(v t)⁻¹ / (v g*v h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hnum le_rfl
    _ = (v t)⁻¹ := by rw [mul_comm (v g*v h), mul_div_assoc, div_self hgh, mul_one]
theorem v879065.w876683 (E: v879065 D w v δ t u) (τ: Perm (Fin 4)) {b: Fin 4 → F} (hb: b = u ∘ τ)
    {L Θ: Γ} (hL1: w (b 0) ≤ w (b 1)) (h3: w (b 3) = maxCoordinateValuation w b) (hH: SubDegLowFlagData D w δ b Θ)
    (hΘ: Θ ≠ 0) (hL5: primrecSucc Θ = 0) (hL: w (lam D b) = L) (hL7: primrecSucc L = 0) (hL6: L ≠ 0) :
    primrecSucc (v (b 1)) = primrecSucc (v (b 3)) := by
  have hL3: ∀ i, b i ∈ w840301 D δ u := w812688 hb
  have bne: ∀ i, b i ≠ 0 := fun i => (E.w557745 hb i).1
  have hL0: ∀ i, w062698 w v (b i) := fun i => E.w330209 (hL3 i)
  have hL15: primrecSucc (v (b 3)) = primrecSucc (maxCoordinateValuation v u) := E.w062016 hb (j := 3) (fun i => h3 ▸ w046069 w b i)
  have h13: primrecSucc (v (b 3)) ≤ primrecSucc (v (b 1)) :=
    E.w345801 (hL3 1) (hL3 3) (bne 1) (bne 3) (h3 ▸ w046069 w b 1)
  have hL59: primrecSucc (v (b 1)) ≤ primrecSucc (v (b 0)) := E.w345801 (hL3 0) (hL3 1) (bne 0) (bne 1) hL1
  have hk := (E.w557745 hb 1).2.2
  have hL47: primrecSucc (w (b 1 / b 3)) = primrecSucc (v (b 1 / b 3)) := (hL0 1).evalLePow (hL0 3)
  have w344057: primrecSucc (w (lam D b)) = primrecSucc (v (lam D b)) := by
    have: w062698 w v (lam D b) := by rw [hb]; exact E.w330209 (w563498 (τ 1) (τ 3))
    exact this
  have hL10: lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact hL6 hL.symm
  have hlo: primrecSucc (v (lam D b)) = 0 := by rw [← w344057, hL, hL7]
  have hL62: w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (bne 1) (bne 3))
  have hlast := (hH h3).2.2.2.2
  split_ifs at hlast with hA
  · have hL109: b 1*nonnegativeMaxNonnegative D δ b / lam D b ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow two_ne_zero] at hlast
      exact mul_ne_zero hΘ hL62 hlast.symm
    have tX: primrecSucc (w (b 1*nonnegativeMaxNonnegative D δ b / lam D b)) = primrecSucc (v (b 1*nonnegativeMaxNonnegative D δ b / lam D b)) := by
      have: w062698 w v (nonnegativeMaxNonnegative D δ b) := by rw [hb]; exact E.w330209 (w621456 τ)
      have: w062698 w v (lam D b) := w344057
      exact ((hL0 1).mul ‹w062698 w v (nonnegativeMaxNonnegative D δ b)›).evalLePow this
    have he := congrArg primrecSucc hlast
    rw [w650837, w295601 hΘ hL62, hL5, hL47, tX, w751316 v (bne 1) (bne 3)] at he
    have hs0: b 0+b 1 ≠ 0 := by rw [hb]; exact E.off _ _ (by simp)
    have hL95: b 1 / b 3 ≠ 0 := div_ne_zero (bne 1) (bne 3)
    have hL72: (b 0+b 1) / b 3 ≠ 0 := div_ne_zero hs0 (bne 3)
    have hXe: b 1*nonnegativeMaxNonnegative D δ b / lam D b =
        (b 0+b 1)*jjImpl D δ (b 1 / b 3) ((b 0+b 1) / b 3) / (b 3*lam D b) := by
      have := bne 1; have := bne 3
      simp only [nonnegativeMaxNonnegative]; field_simp
    have hj0: jjImpl D δ (b 1 / b 3) ((b 0+b 1) / b 3) ≠ 0 := by
      intro h0; apply hL109; rw [hXe, h0]; ring
    have hL111 := E.w791527 (w837950 E.loc (by simpa using E.w687516 (n := 2) (by norm_num)) hL95 hL72) hj0
    have hL116: primrecSucc (v (b 1)) ≤ primrecSucc (v (b 0+b 1)) := by
      refine (E.v759039 _).1 ?_ hs0
      apply Valuation.map_add_le
      · exact (E.v759039 _).2 (fun _ => hL59)
      · exact (E.v759039 _).2 (fun _ => le_refl _)
    rw [hXe, w751316 v (mul_ne_zero hs0 hj0) (mul_ne_zero (bne 3) hL10), w076531 v hs0 hj0,
      w076531 v (bne 3) hL10, hlo] at he
    omega
  · have he := congrArg primrecSucc hlast
    rw [hL47, hL5, w751316 v (bne 1) (bne 3)] at he
    omega
end
end w440416
end Arithmetic.FourTermFunctionFields
end
end
end
