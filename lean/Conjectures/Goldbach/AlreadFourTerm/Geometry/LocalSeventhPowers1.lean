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
/- P.M41015 · DirectionalValuations.Below -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w768261
theorem w388916 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (π: Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ π) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h
theorem w385867 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (π: Perm (Fin 4)) (a b: Fin 4) :
    pp D w (u ∘ π) a b = pp D w u (π a) (π b) := by
  simp only [pp, w388916]; rfl
def w658122: Perm (Fin 4) := swap 0 2*swap 1 3
theorem w091328: w658122 0 = 2 := by decide
theorem w866885: w658122 1 = 3 := by decide
theorem w871970: w658122 2 = 0 := by decide
theorem w067888: w658122 3 = 1 := by decide
theorem w450151 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ ((σ*w658122: Perm (Fin 4)): Fin 4 → Fin 4)) = Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  rw [w385867, w385867, w385867, w385867]
  simp only [Perm.coe_mul, Function.comp_apply, w091328, w866885, w871970, w067888]
  exact max_comm _ _
theorem w084529 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    Arithmetic.LevelSeven.subringIdentity D (x / y) = D x / x - D y / y := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w968708 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (b: Fin 4) :
    ∑ i, u i*(D (u i) / u i - D (u b) / u b) = 0 := by
  have h1: ∀ i, u i*(D (u i) / u i - D (u b) / u b) = D (u i) - u i*(D (u b) / u b) := by
    intro i
    rw [mul_sub]
    congr 1
    field_simp [hL0.ne i]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, hL0.eq, map_zero,
    zero_mul, sub_zero]
theorem w523424 {A B C E e1 e2 w694113: Γ} (hA: A ≠ 0) (hC: C ≤ A) (hE: E ≤ A)
    (h: A*e1 ≤ max (C*e2) (E*w694113)) :
    A*B*e1^7 ≤ max (C*B*e2^7) (E*B*w694113^7) := by
  have key: ∀ X e: Γ, X ≤ A → A*e1 ≤ X*e → A*B*e1^7 ≤ X*B*e^7 := by
    intro X e hX h1
    have hpos: (0: Γ) < A^6 := zero_lt_iff.mpr (pow_ne_zero _ hA)
    have h7: ∀ Y: Γ, Y^7 = Y^6*Y := fun Y => pow_succ Y 6
    have hL252: A^6*(A*B*e1^7) = B*(A*e1)^7 := by
      rw [mul_pow, h7 A]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    have hL193: B*(X*e)^7 = X^6*(X*B*e^7) := by
      rw [mul_pow, h7 X]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    apply le_of_mul_le_mul_left _ hpos
    calc A^6*(A*B*e1^7) = B*(A*e1)^7 := hL252
      _ ≤ B*(X*e)^7 := mul_le_mul' le_rfl (pow_le_pow_left' h1 7)
      _ = X^6*(X*B*e^7) := hL193
      _ ≤ A^6*(X*B*e^7) := mul_le_mul' (pow_le_pow_left' hX 6) le_rfl
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (key C e2 hC h)
  · exact le_max_of_le_right (key E w694113 hE h)
theorem w290541 {A B C e1 e2 w694113: Γ} (hA: A ≤ C) (hB: B ≤ C) (h: e1 ≤ max e2 w694113) :
    A*B*e1^7 ≤ max (A*C*e2^7) (C*B*w694113^7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' le_rfl hB) (pow_le_pow_left' h 7))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' hA le_rfl) (pow_le_pow_left' h 7))
theorem w722420 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (a b c d: Fin 4)
    (hcov: ∀ m: Fin 4, m = a ∨ m = b ∨ m = c ∨ m = d)
    (hPb: u a*(D (u a) / u a - D (u b) / u b)+u c*(D (u c) / u c - D (u b) / u b)
      + u d*(D (u d) / u d - D (u b) / u b) = 0)
    (hPa: u b*(D (u b) / u b - D (u a) / u a)+u c*(D (u c) / u c - D (u a) / u a)
      + u d*(D (u d) / u d - D (u a) / u a) = 0) :
    pp D w u a b ≤
      max (max (pp D w u a c) (pp D w u c b)) (max (pp D w u a d) (pp D w u d b)) := by
  have hpp: ∀ x y, pp D w u x y =
      w (u x)*w (u y)*w (D (u x) / u x - D (u y) / u y)^7 / maxCoordinateValuation w u^2 := by
    intro x y
    unfold pp
    rw [w084529 D (hL0.ne x) (hL0.ne y), map_mul, map_mul, map_pow]
  have hmono: Monotone (fun x: Γ => x / maxCoordinateValuation w u^2) := fun x y h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  have hL46: ∀ x y: Γ, max (x / maxCoordinateValuation w u^2) (y / maxCoordinateValuation w u^2) = max x y / maxCoordinateValuation w u^2 :=
    fun x y => (hmono.map_max (a := x) (b := y)).symm
  rw [hpp a b, hpp a c, hpp c b, hpp a d, hpp d b, hL46, hL46, hL46]
  apply hmono
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hmax: ∀ i, w (u i) ≤ w (u m) := fun i => by
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    rw [hm] at this
    exact this
  have hL7: ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hL0.ne i)
  set va := D (u a) / u a
  set vb := D (u b) / u b
  set w427383 := D (u c) / u c
  set hL27 := D (u d) / u d
  rcases hcov m with h | h | h | h <;> rw [h] at hmax
  · have hL3: w (u a)*w (va - vb) ≤ max (w (u c)*w (w427383 - vb)) (w (u d)*w (hL27 - vb)) := by
      have e: u a*(va - vb) = -(u c*(w427383 - vb)+u d*(hL27 - vb)) := by
        linear_combination hPb
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := w523424 (B := w (u b)) (hL7 a) (hmax c) (hmax d) hL3
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _)))
  · have hL3: w (u b)*w (vb - va) ≤ max (w (u c)*w (w427383 - va)) (w (u d)*w (hL27 - va)) := by
      have e: u b*(vb - va) = -(u c*(w427383 - va)+u d*(hL27 - va)) := by
        linear_combination hPa
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := w523424 (B := w (u a)) (hL7 b) (hmax c) (hmax d) hL3
    rw [Valuation.map_sub_swap w vb va, Valuation.map_sub_swap w w427383 va,
      Valuation.map_sub_swap w hL27 va, mul_comm (w (u b)) (w (u a)),
      mul_comm (w (u c)) (w (u a)), mul_comm (w (u d)) (w (u a))] at this
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
  · have hL105: w (va - vb) ≤ max (w (va - w427383)) (w (w427383 - vb)) := by
      have e: va - vb = (va - w427383)+(w427383 - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_left (w290541 (hmax a) (hmax b) hL105)
  · have hL105: w (va - vb) ≤ max (w (va - hL27)) (w (hL27 - vb)) := by
      have e: va - vb = (va - hL27)+(hL27 - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_right (w290541 (hmax a) (hmax b) hL105)
theorem w774184 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (i j: Fin 3)
    (hi: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D w u)
    (hj: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) < Arithmetic.LevelSeven.maxWronskianRatio D w u): i = j := by
  have hsym: ∀ a b, pp D w u b a = pp D w u a b := by
    intro a b
    unfold pp
    rw [w084529 D (hL0.ne b) (hL0.ne a),
      w084529 D (hL0.ne a) (hL0.ne b), map_mul, map_mul, map_pow, map_mul,
      map_mul, map_pow, Valuation.map_sub_swap, mul_comm (w (u b))]
  have hdiag: ∀ a, pp D w u a a = 0 := by
    intro a
    unfold pp
    rw [div_self (hL0.ne a)]
    unfold Arithmetic.LevelSeven.subringIdentity
    simp
  have hL69 := hsym 0 1
  have hL82 := hsym 0 2
  have hL63 := hsym 0 3
  have hL72 := hsym 1 3
  have hL84 := hsym 2 1
  have f32 := hsym 2 3
  have hL168 := w722420 D u hL0 w 0 1 2 3 (by decide)
    (by have h := w968708 D u hL0 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := w968708 D u hL0 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hL215 := w722420 D u hL0 w 2 3 0 1 (by decide)
    (by have h := w968708 D u hL0 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := w968708 D u hL0 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hL251 := w722420 D u hL0 w 0 2 1 3 (by decide)
    (by have h := w968708 D u hL0 2; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := w968708 D u hL0 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hL231 := w722420 D u hL0 w 1 3 0 2 (by decide)
    (by have h := w968708 D u hL0 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := w968708 D u hL0 1; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hL159 := w722420 D u hL0 w 0 3 1 2 (by decide)
    (by have h := w968708 D u hL0 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := w968708 D u hL0 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hL214 := w722420 D u hL0 w 2 1 0 3 (by decide)
    (by have h := w968708 D u hL0 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := w968708 D u hL0 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hL28: max (pp D w u 0 1) (pp D w u 2 3) ≤
      max (max (pp D w u 0 2) (pp D w u 1 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans hL168 ?_) (le_trans hL215 ?_) <;>
      simp only [hL69, hL82, hL63, hL72, hL84, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have hL50: max (pp D w u 0 2) (pp D w u 1 3) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans hL251 ?_) (le_trans hL231 ?_) <;>
      simp only [hL69, hL82, hL63, hL72, hL84, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have hL118: max (pp D w u 0 3) (pp D w u 2 1) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 2) (pp D w u 1 3)) := by
    refine max_le (le_trans hL159 ?_) (le_trans hL214 ?_) <;>
      simp only [hL69, hL82, hL63, hL72, hL84, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have hL125: ∀ m: Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D w u ≤ max (max (max (pp D w u 0 1) (pp D w u 2 3))
      (max (pp D w u 0 2) (pp D w u 1 3))) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, b⟩ := c
    rcases hL125 a with rfl | rfl | rfl | rfl <;> rcases hL125 b with rfl | rfl | rfl | rfl <;>
      simp only [hdiag, hL69, hL82, hL63, hL72, hL84, f32, zero_le, le_max_iff, le_refl, true_or,
        or_true]
  have hL91: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio toFunInvFun
    rw [w385867, w385867]
    rfl
  have hn1: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio toFunInvFun
    rw [w385867, w385867]
    rfl
  have hn2: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio toFunInvFun
    rw [w385867, w385867]
    rfl
  have hc3: ∀ k: Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hc3 i with rfl | rfl | rfl <;> rcases hc3 j with rfl | rfl | rfl <;>
  first
  | rfl
  | (rw [hL91, hn1, hn2] at * <;> skip
     first
     | exact absurd hep (not_le.mpr (max_lt (max_lt hi hj) (lt_of_le_of_lt hL118 (max_lt hi hj))))
     | exact absurd hep (not_le.mpr (max_lt (max_lt hj hi) (lt_of_le_of_lt hL118 (max_lt hj hi))))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hi (lt_of_le_of_lt hL50 (max_lt hi hj))) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hj (lt_of_le_of_lt hL50 (max_lt hj hi))) hi))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt hL28 (max_lt hi hj)) hi) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt hL28 (max_lt hj hi)) hj) hi)))
theorem w747733 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff
theorem w664968 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc a) := by
  rw [← not_le, w747733 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs a) (logLeNatAbs b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> linarith
theorem w344393 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) (d: S.Dir) {g h: F} (H: S.finsuppStrictBound g < S.finsuppStrictBound h) :
    S.w d g < S.w d h := by
  have hh: h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [w664968 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]; exact lt_irrefl _)
theorem w476448 {F: Type} [Field F] {L: List F} {N: ℕ} {g x: F}
    (hg: g ∈ univImage N L) (hx: x ∈ L) (hx0: x ≠ 0) (k: ℤ) :
    g*x^k ∈ univImage (N+k.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
  refine ⟨(e+Pi.single i k: Fin L.length → ℤ), fun j => ?_, ?_⟩
  · have := he j
    have := abs_nonneg k
    by_cases hj: j = i
    · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]
      have := abs_add_le (e j) k
      push_cast; linarith
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]; push_cast; linarith
  · have h1: ∀ j, L.get j^((e+Pi.single i k: Fin L.length → ℤ) j) =
        L.get j^e j*L.get j^((Pi.single i k: Fin L.length → ℤ) j) := by
      intro j
      by_cases hj: j = i
      · subst hj; simp only [Pi.add_apply]; exact zpow_add₀ hx0 _ _
      · simp [Pi.single_eq_of_ne hj]
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
theorem w315038 {F: Type} [Field F] {L: List F} {N: ℕ} {g: F}
    (hg: g ∈ univImage N L): g⁻¹ ∈ univImage N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun j => by simpa using he j, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]
theorem w955103 {F: Type} [Field F] {L: List F} {N M: ℕ} (h: N ≤ M) {g: F}
    (hg: g ∈ univImage N L): g ∈ univImage M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by exact_mod_cast h), rfl⟩
theorem w993327 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {B: Set F} {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T) (P: C.V → Prop)
    (h: ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x: C.V} (hx: P x) (y: C.V): P y := by
  have key: ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨d, d', e⟩ := e
      exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)
theorem w682628 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (a b c d: Fin 4) :
    pp D w u c d < pp D w u a b ↔
      w (u c*u d*subringIdentity D (u c / u d)^7) < w (u a*u b*subringIdentity D (u a / u b)^7) := by
  have hn: maxCoordinateValuation w u ≠ 0 := by
    have h0: w (u 0) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu 0))) h0)
  unfold pp
  exact div_lt_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hn))
theorem w501706 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (v v' : Valuation F Γ)
    (hT: ∀ a b c d: Fin 4, u a*u b*subringIdentity D (u a / u b)^7 ≠ 0 →
      v (u c*u d*subringIdentity D (u c / u d)^7) < v (u a*u b*subringIdentity D (u a / u b)^7) →
      v' (u c*u d*subringIdentity D (u c / u d)^7) < v' (u a*u b*subringIdentity D (u a / u b)^7))
    (i: Fin 3) (h: Arithmetic.LevelSeven.pairedWronskianRatio D v (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D v u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D v' (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D v' u := by
  obtain ⟨w085426, -, hab⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D v u c.1 c.2)
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D v u = pp D v u w085426.1 w085426.2 := hab
  have key: ∀ c d, pp D v u c d < Arithmetic.LevelSeven.maxWronskianRatio D v u →
      pp D v' u c d < Arithmetic.LevelSeven.maxWronskianRatio D v' u := by
    intro c d hcd
    rw [hep] at hcd
    have hX: u w085426.1*u w085426.2*subringIdentity D (u w085426.1 / u w085426.2)^7 ≠ 0 := by
      intro h0
      have: pp D v u w085426.1 w085426.2 = 0 := by simp [pp, h0]
      rw [this] at hcd
      exact not_lt_zero hcd
    refine lt_of_lt_of_le ((w682628 D v' u hu _ _ c d).2
      (hT _ _ c d hX ((w682628 D v u hu _ _ c d).1 hcd))) ?_
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D v' u c.1 c.2) (Finset.mem_univ w085426)
  unfold Arithmetic.LevelSeven.pairedWronskianRatio at h ⊢
  unfold toFunInvFun at h ⊢
  rw [w385867, w385867] at h ⊢
  exact max_lt (key _ _ (lt_of_le_of_lt (le_max_left _ _) h))
    (key _ _ (lt_of_le_of_lt (le_max_right _ _) h))
theorem w472724 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (a b c d: Fin 4)
    (hab: subringIdentity D (u a / u b) ≠ 0) (hcd: subringIdentity D (u c / u d) ≠ 0) :
    u a*u b*subringIdentity D (u a / u b)^7 / (u c*u d*subringIdentity D (u c / u d)^7) ∈ univImageUniv D δ q u := by
  have hu' : ∀ a, u a ∈ rangeEqTop D δ u := fun a => by
    simp only [rangeEqTop, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
  have hom: ∀ a b, subringIdentity D (u a / u b) ∈ rangeEqTop D δ u := fun a b => by
    simp only [rangeEqTop, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inr ⟨a, Or.inl (Or.inr ⟨b, rfl⟩)⟩)
  have hL: ∀ {x: F}, x ∈ rangeEqTop D δ u → x ∈ rangeEqTop D δ u ++
      (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ) :=
    fun h => List.mem_append_left _ h
  have h1: (1: F) ∈ univImage 0 (rangeEqTop D δ u ++
      (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ)) :=
    ⟨0, fun _ => by simp, by simp⟩
  have hm := w476448 (w476448 (w476448
    (w476448 (w476448 (w476448 h1
      (hL (hu' a)) (hu a) 1) (hL (hu' b)) (hu b) 1) (hL (hom a b)) hab 7)
      (hL (hu' c)) (hu c) (-1)) (hL (hu' d)) (hu d) (-1)) (hL (hom c d)) hcd (-7)
  have he: u a*u b*subringIdentity D (u a / u b)^7 / (u c*u d*subringIdentity D (u c / u d)^7) =
      1*u a^(1: ℤ)*u b^(1: ℤ)*subringIdentity D (u a / u b)^(7: ℤ)*u c^(-1: ℤ) *
        u d^(-1: ℤ)*subringIdentity D (u c / u d)^(-7: ℤ) := by
    simp only [zpow_neg, zpow_ofNat]
    ring
  rw [he]
  exact w955103 (by norm_num) hm
theorem w785614 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (B: Set F) (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    (e e' : Σ x, (C.S x).Dir) (he: C.Edge e e') (a b c d: Fin 4)
    (hX: u a*u b*subringIdentity D (u a / u b)^7 ≠ 0)
    (hlt: (C.S e.1).w e.2 (u c*u d*subringIdentity D (u c / u d)^7) <
      (C.S e.1).w e.2 (u a*u b*subringIdentity D (u a / u b)^7)) :
    (C.S e'.1).w e'.2 (u c*u d*subringIdentity D (u c / u d)^7) <
      (C.S e'.1).w e'.2 (u a*u b*subringIdentity D (u a / u b)^7) := by
  set v := (C.S e.1).w e.2
  set v' := (C.S e'.1).w e'.2
  have hX' : v' (u a*u b*subringIdentity D (u a / u b)^7) ≠ 0 := (Valuation.ne_zero_iff _).2 hX
  by_cases hY: u c*u d*subringIdentity D (u c / u d)^7 = 0
  · rw [hY, map_zero]
    exact zero_lt_iff.2 hX'
  have hab: subringIdentity D (u a / u b) ≠ 0 := fun h => hX (by simp [h])
  have hcd: subringIdentity D (u c / u d) ≠ 0 := fun h => hY (by simp [h])
  have hmem := w472724 D ((C.S e.1).δ e.2) (C.q e.1 e.2) u hu a b c d hab hcd
  obtain ⟨-, -, len, -, hE⟩ := C.edge e e' he
  have hiff := (hE _ hmem).2.2
  have hL24: 0 < v (u c*u d*subringIdentity D (u c / u d)^7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  have hL220: 0 < v' (u c*u d*subringIdentity D (u c / u d)^7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  rw [map_div₀, map_div₀, div_le_one₀ hL24, div_le_one₀ hL220] at hiff
  exact not_le.1 fun h => (not_le.2 hlt) (hiff.2 h)
theorem w432858 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (B: Set F) (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    (hdisj: ∀ (w: Valuation F Γ) (i j: Fin 3), Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D w u →
      Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) < Arithmetic.LevelSeven.maxWronskianRatio D w u → i = j)
    (hL22: ∀ x, NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u) :
    ∃ i: Fin 3, ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u := by
  have hu := hL0.ne
  obtain ⟨i, hi⟩ := hL22 C.root
  have dir: ∀ (x: C.V) (d: (C.S x).Dir) (k: Fin 3),
      Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (toFunInvFun k u) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u →
      Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S x).w d) (toFunInvFun k u) < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) u :=
    fun x d k => w501706 D u hu _ _
      (fun _ _ _ _ _ h => w344393 (C.S x) d h) k
  refine ⟨i, fun y => w993327 C
    (fun x => Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u) ?_ hi y⟩
  intro e e' he hP
  obtain ⟨j, hj⟩ := hL22 e'.1
  have h2 := w501706 D u hu _ _
    (fun a b c d hX h => w785614 D u hu B C e e' he a b c d hX h) i (dir e.1 e.2 i hP)
  obtain rfl := hdisj _ i j h2 (dir e'.1 e'.2 j hj)
  exact hj
theorem w565214 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff
theorem w571396 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc a) := by
  rw [← not_le, w565214 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs a) (logLeNatAbs b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega
theorem w905398 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {p: ℕ} (S: DualNumberInProof p K F D) (d: S.Dir) {g h: F}
    (H: S.finsuppStrictBound g < S.finsuppStrictBound h): S.w d g < S.w d h := by
  have hh: h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [w571396 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]; exact lt_irrefl _)
theorem w046449 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (s: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w940699 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {B: Set F} {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T)
    (P: C.V → Prop) (h: ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x: C.V} (hx: P x)
    (y: C.V): P y := by
  have key: ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)
theorem w467523 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {B: Set F} {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T)
    {u: Fin 4 → F} (s: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B) (x: C.V) :
    Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.atTopAlgebraMap
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  w940699 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x
theorem w476463 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Perm (Fin 4)) (E: F) :
    isUnitIffEval w (u ∘ σ) E = (w ((∏ i, u i)^2 / u (σ 0))*w E^7)^7 := by
  unfold isUnitIffEval
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring
theorem w799219 {X N Y: Γ} (hX: primrecSucc X = 0) (hY: primrecSucc Y = 0) (hl: logLeNatAbs X = logLeNatAbs N)
    (hN: N ≤ Y) (hL223: X ≠ 0 → N ≠ 0): X ≤ Y := by
  rcases eq_or_ne X 0 with rfl | hL19
  · exact zero_le
  have hL13 := hL223 hL19
  have hL24: Y ≠ 0 := fun h => hL13 (le_antisymm (h ▸ hN) zero_le)
  have h1: logLeNatAbs N ≤ logLeNatAbs Y := by
    rcases (w565214 hL13 hL24).1 hN with c | ⟨c, -⟩
    exacts [c.le, c.le]
  rcases (hl ▸ h1).lt_or_eq with c | c
  · exact (w565214 hL19 hL24).2 (.inl c)
  · exact (w565214 hL19 hL24).2 (.inr ⟨c, by rw [hX, hY]⟩)
theorem w681441 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) :
    ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u := by
  intro x
  obtain ⟨t, ht, -, -⟩ := C.levelSeven x
  have h2: (C.S x).finsuppStrictBound 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, w190203⟩ := hG.1.1.1 K F D u hL0 (C.S x).finsuppStrictBound (C.S x).δ0 t h2 (C.S x).subgroupEquivIdentity ht.1
  refine ⟨q0, w190203, fun σ E hE => ?_⟩
  obtain ⟨hL45, w296263, -⟩ := hG.1.2.1 K F D u hL0 (C.S x).finsuppStrictBound (C.S x).δ0 q0 h2 (C.S x).subgroupEquivIdentity w190203
  obtain ⟨d⟩ := w467523 C hL0 hB x
  have hL207: (C.S x).w d 2 < 1 := by
    have := w905398 (C.S x) d (g := 2) (h := 1) (by simpa using h2)
    simpa using this
  have hex := (hG.1.2.2.2.1 K F D u hL0 ((C.S x).w d) ((C.S x).δ d) (C.q x d) hL207
    ((C.S x).ap d) (C.frob x d)).1 (σ 0)
  have hex' : ∃ c: Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      GamEquivCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h1, h2⟩ := hex
    exact ⟨⟨τ, E'⟩, h1, h2⟩
  obtain ⟨Y, hL24, w652660, w297935⟩ := ((hT.2 x).2 (σ 0) d).2 (Set.notMem_empty _)
  have hL154: normedFieldEqNorm D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0) =
      isUnitIffEval ((C.S x).w d) (u ∘ hex'.choose.1) hex'.choose.2 := by
    unfold normedFieldEqNorm; rw [dif_pos hex']
  set c := hex'.choose with w839225
  have hc: c.1 0 = σ 0 ∧ GamEquivCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 :=
    hex'.choose_spec
  have hcomp: (u ∘ σ) ∘ ⇑(σ⁻¹*c.1) = u ∘ c.1 := by
    funext i; simp
  have hL101 := hG.1.2.2.2.2.1 K F D (u ∘ σ) (w046449 hL0 σ) (C.S x) q0 (C.q x)
    ⟨t, ht⟩ w190203 (C.frob x) d (σ⁻¹*c.1) E c.2 (by simp [Perm.mul_apply, hc.1]) hE
    (hcomp ▸ hc.2)
  rw [w296263 σ] at hL101
  have hX: isUnitIffEval (C.S x).finsuppStrictBound (u ∘ σ) c.2 ≤ Y := by
    have e1: isUnitIffEval (C.S x).finsuppStrictBound (u ∘ σ) c.2 = isUnitIffEval (C.S x).finsuppStrictBound (u ∘ c.1) c.2 := by
      rw [w476463, w476463, hc.1]
    rw [e1]
    refine w799219 (N := normedFieldEqNorm D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0))
      ?_ hL24 ?_ w652660 ?_
    · unfold isUnitIffEval; rw [← map_pow]; exact (C.S x).hPrimrecSuccEqZero _
    · rw [hL154]; unfold isUnitIffEval; rw [← map_pow, ← map_pow, (C.S x).size]
    · rw [hL154]; unfold isUnitIffEval; rw [← map_pow, ← map_pow]
      intro h h'
      exact h ((map_eq_zero _).2 ((map_eq_zero _).1 h'))
  have hlt: (C.S x).finsuppStrictBound 2^49*dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 u <
      dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.2 hL45) (pow_lt_one₀ zero_le h2 (by norm_num))
  have hL52: (C.S x).finsuppStrictBound E ≤ (C.S x).finsuppStrictBound (E - c.2) ∨ (C.S x).finsuppStrictBound E ≤ (C.S x).finsuppStrictBound c.2 := by
    have := (C.S x).finsuppStrictBound.map_add (E - c.2) c.2
    rw [sub_add_cancel] at this
    exact le_max_iff.1 this
  rw [w476463] at hL101 hX ⊢
  rcases hL52 with h | h
  · exact lt_of_le_of_lt (le_trans (by gcongr) hL101) hlt
  · exact lt_of_le_of_lt (le_trans (by gcongr) hX) w297935
theorem w324323 {ι: Type} (f: ι → ℤ) (hfin: {d | f d ≠ 0}.Finite)
    (hsum: ∑ᶠ d, f d = 0) (n: ℤ) (a: ι) (h: ∀ d, d ≠ a → n ∣ f d): n ∣ f a := by
  have hsub: Function.support f ⊆ ↑(insert a hfin.toFinset) := by
    intro d hd
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Or.inr hd
  rw [finsum_eq_sum_of_support_subset f hsub,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self a _)] at hsum
  have hL174: n ∣ ∑ d ∈ (insert a hfin.toFinset).erase a, f d :=
    Finset.dvd_sum fun d hd => h d (Finset.ne_of_mem_erase hd)
  have h0: n ∣ f a + ∑ d ∈ (insert a hfin.toFinset).erase a, f d := by rw [hsum]; exact dvd_zero n
  exact (dvd_add_left hL174).mp h0
theorem w933871 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (B: Set F) (T: (F → F) → (F → F) → Set F) (C: ValuationEvalCondition D B T) (g: F)
    (hg: ∀ x d, g ∈ T ((C.S x).δ d) (C.q x d)) (n: ℤ) (w284578: (Σ x, (C.S x).Dir) → Prop)
    (hL157: ∀ e e', C.Edge e e' → e.2 ∉ C.evalInProof_2 e.1 → w284578 e → ∀ d, d ≠ e'.2 → w284578 ⟨e'.1, d⟩)
    (hL234: ∀ e, (¬ ∃ e', C.Edge e e') → w284578 e → n ∣ primrecSucc ((C.S e.1).w e.2 g)) :
    ∀ e, e.2 ∉ C.evalInProof_2 e.1 → w284578 e → n ∣ primrecSucc ((C.S e.1).w e.2 g) := by
  suffices H: ∀ m, ∀ e: (Σ x, (C.S x).Dir), C.height e.1 = m → e.2 ∉ C.evalInProof_2 e.1 → w284578 e →
      n ∣ primrecSucc ((C.S e.1).w e.2 g) from fun e => H _ e rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro e hm he hP
  by_cases hE: ∃ e', C.Edge e e'
  · obtain ⟨e', hee'⟩ := hE
    rcases C.side e e' hee' with hx | ⟨hL229, hlt⟩
    · exact absurd hx he
    obtain ⟨-, -, len, -, hL20⟩ := C.edge e e' hee'
    have h1 := (hL20 g (hg e.1 e.2)).1
    have hd: n ∣ primrecSucc ((C.S e'.1).w e'.2 g) := by
      refine w324323 (fun d => primrecSucc ((C.S e'.1).w d g)) ((C.S e'.1).fin g)
        ((C.S e'.1).sum g) n e'.2 fun d hd => ?_
      refine ih (C.height e'.1) (hm ▸ hlt) ⟨e'.1, d⟩ rfl ?_ (hL157 e e' hee' he hP d hd)
      show d ∉ C.evalInProof_2 e'.1
      rw [hL229, Set.mem_singleton_iff]
      exact hd
    have h2: primrecSucc ((C.S e.1).w e.2 g) = -primrecSucc ((C.S e'.1).w e'.2 g) := by rw [h1]; ring
    rw [h2]
    exact (dvd_neg).mpr hd
  · exact hL234 e hE hP
def w806043 (K: Type) {F: Type} [Field K] [Field F] [Algebra K F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Perm (Fin 4)): Prop :=
  w (u (σ 0)) = w (u (σ 1)) ∧ w (u (σ 0)) < maxCoordinateValuation w u ∧
    ∀ c: K, ¬ w (u (σ 0) / u (σ 1) - algebraMap K F c) < 1
namespace w411399
theorem w252499 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff
theorem w885767 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc a) := by
  rw [← not_le, w252499 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs a) (logLeNatAbs b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega
theorem w292641 {F: Type} [Field F] {N: ℕ} (hN: 0 < N) {L: List F} {a b: F}
    (ha: a ∈ L) (hb: b ∈ L) (h0: b ≠ 0): a / b ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h: i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]
theorem w572425 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (u: Fin 4 → F) (i: Fin 4): u i ∈ Arithmetic.LevelSeven.rangeEqTop D δ u := by
  unfold Arithmetic.LevelSeven.rangeEqTop
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))
theorem w542050 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (a b: Fin 4): u a / u b ∈ univImageUniv D δ q u :=
  w292641 (by norm_num) (List.mem_append_left _ (w572425 D δ u a))
    (List.mem_append_left _ (w572425 D δ u b)) (hu b)
theorem w566473 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof p K F D) (d: S.Dir) {g h: F} (H: S.finsuppStrictBound g < S.finsuppStrictBound h): S.w d g < S.w d h := by
  have hh: h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [w885767 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]; exact lt_irrefl _)
theorem w587279 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof p K F D) (d: S.Dir) {g h: F} (H: S.w d g ≤ S.w d h): S.finsuppStrictBound g ≤ S.finsuppStrictBound h :=
  not_lt.1 fun c => absurd H (not_le.2 (w566473 S d c))
theorem w275652 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {B: Set F} {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T) (P: C.V → Prop)
    (h: ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x: C.V} (hx: P x) (y: C.V): P y := by
  have key: ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)
theorem w530562 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (s: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w482440 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {a b: F} (h: D (b / a) = 0): D (a / b) = 0 := by
  rw [← inv_div, Derivation.leibniz_inv, h]; simp
theorem w819076 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (w: Valuation F Γ) (δ q: F → F) (hw: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (hl: SubmoduleCondition D w δ q u) (σ: Perm (Fin 4))
    (hz: Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D w u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < smallerPairValuationRatio w (u ∘ σ)^2*Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) ∧
      (¬ CondSuccCondition D w (u ∘ σ) → smallerPairValuationRatio w (u ∘ σ) < 1) := by
  have hL48 := w530562 hL0 σ
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [w385867]
      exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w (u ∘ σ) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [w385867] using h
  have hS := hG.1.2.1 K F D u hL0 w δ q hw hap hq
  have hL2: Arithmetic.LevelSeven.SubmoduleCondition D w δ q (u ∘ σ) := fun σ' E h => by
    rw [hS.2.1 σ]
    exact hl (σ*σ') E h
  obtain ⟨h1, h2, -⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) hL48 w δ q hw hap hq hL2 (by rw [hep]; exact hz)
  exact ⟨h1, fun hn => (h2 hn).1⟩
theorem w073115 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (v: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (w: Valuation F Γ)
    (hN: ¬ CondSuccCondition D w v → smallerPairValuationRatio w v < 1) (h0: w (v 0) = maxCoordinateValuation w v) (h1: w (v 1) = maxCoordinateValuation w v) :
    ∃ c: K, w (v 0 / v 1 - algebraMap K F c) < 1 := by
  have hv1: v 1 ≠ 0 := hL0.ne 1
  have hA: maxCoordinateValuation w v ≠ 0 := by rw [← h1]; exact (Valuation.ne_zero_iff w).2 hv1
  have key: w (v 0+v 1) < w (v 1) := by
    by_cases hn: CondSuccCondition D w v
    · exact hn.2.1
    have hs := hN hn
    have hM: max (w (v 2)) (w (v 3)) < maxCoordinateValuation w v := by
      by_contra hc
      rw [not_lt] at hc
      apply (lt_irrefl (1: Γ))
      have: smallerPairValuationRatio w v = 1 := by
        unfold smallerPairValuationRatio
        rw [h0, h1, max_self, min_eq_left hc, div_self hA]
      rwa [this] at hs
    have hsum: v 0+v 1 = -(v 2+v 3) := by
      have := hL0.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    rw [hsum, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add w _ _) hM
  refine ⟨-1, ?_⟩
  rw [map_neg, map_one, sub_neg_eq_add, div_add_one hv1, Valuation.map_div]
  have hw1: w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hv1
  rw [div_lt_one₀ (zero_lt_iff.2 hw1)]
  exact key
theorem w579013 {a: Γ} (ha: a ≠ 0) (hl: logLeNatAbs a = 0) (ho: primrecSucc a = 0) :
    a = 1 := by
  have h1: (1: Γ) ≠ 0 := one_ne_zero
  have l1: logLeNatAbs (1: Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [logLeNatAbs] <;> rfl
  have w802905: primrecSucc (1: Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [primrecSucc] <;> rfl
  apply le_antisymm
  · rw [w252499 ha h1]; exact .inr ⟨by rw [hl, l1], by rw [ho, w802905]⟩
  · rw [w252499 h1 ha]; exact .inr ⟨by rw [hl, l1], by rw [ho, w802905]⟩
theorem w247352 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) {g h: F} (hh: h ≠ 0) (he: S.finsuppStrictBound g = S.finsuppStrictBound h)
    (hc: ∃ c: K, S.finsuppStrictBound (g / h - algebraMap K F c) < 1) (d: S.Dir): S.w d g = S.w d h := by
  obtain ⟨c, hc⟩ := hc
  have hL109: S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have hr: S.finsuppStrictBound (g / h) = 1 := by rw [Valuation.map_div, he, div_self hL109]
  have hc1: S.finsuppStrictBound (algebraMap K F c) = 1 := by
    have e: algebraMap K F c = g / h - (g / h - algebraMap K F c) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [hr]; exact hc), hr]
  have hcd: S.w d (algebraMap K F c) = 1 := by
    have hL7: algebraMap K F c ≠ 0 := by
      rw [← Valuation.ne_zero_iff S.finsuppStrictBound, hc1]; exact one_ne_zero
    refine w579013 ((Valuation.ne_zero_iff _).2 hL7) ?_ (S.const d c)
    rw [S.size, hc1, ← WithZero.coe_one]; simp [logLeNatAbs] <;> rfl
  have hL192: S.w d (g / h - algebraMap K F c) < 1 := by
    have := w566473 S d (g := g / h - algebraMap K F c) (h := 1)
      (by rw [map_one]; exact hc)
    rwa [map_one] at this
  have hrd: S.w d (g / h) = 1 := by
    have e: g / h = (g / h - algebraMap K F c)+algebraMap K F c := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hcd]; exact hL192), hcd]
  rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hh)] at hrd
  exact hrd
theorem w781643 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) {g h: F} (hh: h ≠ 0)
    (hc: S.finsuppStrictBound g = S.finsuppStrictBound h → ∃ c: K, S.finsuppStrictBound (g / h - algebraMap K F c) < 1)
    (H: S.finsuppStrictBound g ≤ S.finsuppStrictBound h) (d: S.Dir): S.w d g ≤ S.w d h :=
  H.lt_or_eq.elim (fun l => (w566473 S d l).le)
    (fun e => (w247352 S hh e (hc e) d).le)
theorem w526241 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) {g h: F} (hh: h ≠ 0)
    (hc: S.finsuppStrictBound g = S.finsuppStrictBound h → ∃ c: K, S.finsuppStrictBound (g / h - algebraMap K F c) < 1)
    (H: S.finsuppStrictBound h ≤ S.finsuppStrictBound g) (d: S.Dir): S.w d h ≤ S.w d g :=
  H.lt_or_eq.elim (fun l => (w566473 S d l).le)
    (fun e => (w247352 S hh e.symm (hc e.symm) d).ge)
theorem w493064 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) {B: Set F}
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (i j: Fin 4) (e e' : Σ x, (C.S x).Dir)
    (he: C.Edge e e') (H: (C.S e.1).w e.2 (u i) ≤ (C.S e.1).w e.2 (u j)) :
    (C.S e'.1).w e'.2 (u i) ≤ (C.S e'.1).w e'.2 (u j) := by
  have hm := w542050 D ((C.S e.1).δ e.2) (C.q e.1 e.2) u hL0.ne i j
  obtain ⟨-, -, len, -, hg⟩ := C.edge e e' he
  have key := (hg (u i / u j) hm).2.2
  have h0: ∀ (v: Valuation F Γ), 0 < v (u j) := fun v =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hL0.ne j))
  rw [Valuation.map_div, Valuation.map_div, div_le_one₀ (h0 _), div_le_one₀ (h0 _)] at key
  exact key.1 H
theorem w979778 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (B: Set F) (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    (a b: Fin 4)
    (hc: ∀ x, (C.S x).finsuppStrictBound (u a) = (C.S x).finsuppStrictBound (u b) →
      ∃ c: K, (C.S x).finsuppStrictBound (u a / u b - algebraMap K F c) < 1) :
    (∀ x d, (C.S x).w d (u a) ≤ (C.S x).w d (u b)) ∨ (∀ x d, (C.S x).w d (u b) ≤ (C.S x).w d (u a)) := by
  have hb: u b ≠ 0 := hL0.ne b
  have ha: u a ≠ 0 := hL0.ne a
  rcases le_total ((C.S C.root).finsuppStrictBound (u a)) ((C.S C.root).finsuppStrictBound (u b)) with h0 | h0
  · left
    have hP: ∀ x, (C.S x).finsuppStrictBound (u a) ≤ (C.S x).finsuppStrictBound (u b) := fun y =>
      w275652 C (fun x => (C.S x).finsuppStrictBound (u a) ≤ (C.S x).finsuppStrictBound (u b))
        (fun e e' he hx => w587279 (C.S e'.1) e'.2
          (w493064 u hL0 C a b e e' he
            (w781643 (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => w781643 (C.S x) hb (hc x) (hP x) d
  · right
    have hP: ∀ x, (C.S x).finsuppStrictBound (u b) ≤ (C.S x).finsuppStrictBound (u a) := fun y =>
      w275652 C (fun x => (C.S x).finsuppStrictBound (u b) ≤ (C.S x).finsuppStrictBound (u a))
        (fun e e' he hx => w587279 (C.S e'.1) e'.2
          (w493064 u hL0 C b a e e' he
            (w526241 (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => w526241 (C.S x) hb (hc x) (hP x) d
theorem w538577 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D v)
    (hL4: D (v 0 / v 1) = 0) (i: Fin 4) (hi: i = 0 ∨ i = 1) :
    D (v i / (v 0+v 1)) = 0 := by
  have h1: v 1 ≠ 0 := hL0.ne 1
  have hL108: v 0+v 1 ≠ 0 := hL0.off 0 1 (by decide)
  have hA: D ((v 0+v 1) / v 1) = 0 := by
    rw [add_div, div_self h1, map_add, hL4, Derivation.map_one_eq_zero, add_zero]
  have hA' : D (v 1 / (v 0+v 1)) = 0 := w482440 D hA
  rcases hi with rfl | rfl
  · have e: v 0 / (v 0+v 1) = v 0 / v 1*(v 1 / (v 0+v 1)) := by field_simp
    rw [e, Derivation.leibniz, hL4, hA']
    simp
  · exact hA'
theorem w410156 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D v)
    (hL4: D (v 0 / v 1) = 0) (i: Fin 4) (hi: i = 0 ∨ i = 1) :
    (v 0+v 1)*subringIdentity D (v i / v 3) = -(v 2*subringIdentity D (v 2 / v 3)) ∧
      (v 0+v 1)*subringIdentity D (v i / v 2) = v 3*subringIdentity D (v 2 / v 3) := by
  have hL7 := hL0.ne
  have hL108: v 0+v 1 ≠ 0 := hL0.off 0 1 (by decide)
  have hL265: v i ≠ 0 := hL7 i
  have h2: v 2 ≠ 0 := hL7 2
  have h3: v 3 ≠ 0 := hL7 3
  have hc := w538577 D v hL0 hL4 i hi
  have hsum: v 0+v 1 = -(v 2+v 3) := by
    have := hL0.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hD: ∀ j, v j ≠ 0 → D (v i / v j) = v i / (v 0+v 1)*D ((v 0+v 1) / v j) := by
    intro j hj
    have e: v i / v j = v i / (v 0+v 1)*((v 0+v 1) / v j) := by field_simp
    rw [e, Derivation.leibniz, hc, smul_eq_mul, smul_eq_mul]
    ring
  have hL205: D ((v 0+v 1) / v 3) = -D (v 2 / v 3) := by
    have e: (v 0+v 1) / v 3 = -(v 2 / v 3) - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have hL244: D ((v 0+v 1) / v 2) = (v 3 / v 2)^2*D (v 2 / v 3) := by
    have e: (v 0+v 1) / v 2 = -(v 2 / v 3)⁻¹ - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_inv,
      smul_eq_mul, inv_div]
    ring
  unfold subringIdentity
  constructor
  · rw [hD 3 h3, hL205]
    field_simp
  · rw [hD 2 h2, hL244]
    field_simp
theorem w747418 {s X Y Z O P A N: Γ} (hA: A ≠ 0) (hL57: A*O = Z*P)
    (hs1: s ≤ 1) (hs: s*X ≤ A) (hL22: Z ≤ A) :
    s^2*(X*Y*O^7 / N^2) ≤ Y*Z*P^7 / N^2 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h7: A^7 ≠ 0 := pow_ne_zero 7 hA
  have hL166: A^7*O^7 = Z^7*P^7 := by rw [← mul_pow, ← mul_pow, hL57]
  have hL249: Z^7 = Z^6*Z := pow_succ Z 6
  have hL227: A^7 = A*A^6 := pow_succ' A 6
  have e1: s^2*(X*Y*O^7)*A^7 = s*(s*X)*Z^6*(Y*Z*P^7) := by
    calc s^2*(X*Y*O^7)*A^7 = s^2*X*Y*(A^7*O^7) := by ac_rfl
      _ = s^2*X*Y*(Z^7*P^7) := by rw [hL166]
      _ = s*(s*X)*Z^6*(Y*Z*P^7) := by rw [hL249, sq]; ac_rfl
  have hle: s*(s*X)*Z^6 ≤ A^7 := by
    rw [hL227]
    calc s*(s*X)*Z^6 ≤ 1*A*A^6 :=
          mul_le_mul' (mul_le_mul' hs1 hs) (pow_le_pow_left' hL22 6)
      _ = A*A^6 := by rw [one_mul]
  have H: s^2*(X*Y*O^7)*A^7 ≤ Y*Z*P^7*A^7 := by
    rw [e1, mul_comm (Y*Z*P^7)]
    exact mul_le_mul_left hle _
  calc s^2*(X*Y*O^7) = s^2*(X*Y*O^7)*A^7*(A^7)⁻¹ :=
        (mul_inv_cancel_right₀ h7 _).symm
    _ ≤ Y*Z*P^7*A^7*(A^7)⁻¹ := mul_le_mul_left H _
    _ = Y*Z*P^7 := mul_inv_cancel_right₀ h7 _
theorem w615048 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (v: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (w: Valuation F Γ) (hL4: D (v 0 / v 1) = 0)
    (h3: w (v 3) ≤ w (v 0+v 1)) (i j: Fin 4) (hi: i = 0 ∨ i = 1) (hj: j = 2 ∨ j = 3) :
    smallerPairValuationRatio w v^2*pp D w v i j ≤ pp D w v 2 3 := by
  have hL7 := hL0.ne
  have hL108: v 0+v 1 ≠ 0 := hL0.off 0 1 (by decide)
  have hL58: w (v 0+v 1) ≠ 0 := (map_ne_zero w).2 hL108
  have hsum: v 2 = -(v 0+v 1) - v 3 := by
    have := hL0.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h2: w (v 2) ≤ w (v 0+v 1) := by
    rw [hsum]
    exact (Valuation.map_sub w _ _).trans (max_le (by rw [Valuation.map_neg]) h3)
  have hnA: ∀ k, w (v k) ≤ maxCoordinateValuation w v := fun k =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k)
  have hL137: maxCoordinateValuation w v ≠ 0 := fun h =>
    (map_ne_zero w).2 (hL7 0) (le_antisymm (h ▸ hnA 0) zero_le)
  have hL8: smallerPairValuationRatio w v ≤ 1 ∧ smallerPairValuationRatio w v*w (v i) ≤ w (v 0+v 1) := by
    unfold smallerPairValuationRatio
    have hm1: min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ maxCoordinateValuation w v :=
      (min_le_left _ _).trans (max_le (hnA 0) (hnA 1))
    have hL258: min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ w (v 0+v 1) :=
      (min_le_right _ _).trans (max_le h2 h3)
    constructor
    · rw [div_eq_mul_inv, ← mul_inv_cancel₀ hL137]
      exact mul_le_mul_left hm1 _
    · rw [div_eq_mul_inv, mul_assoc]
      calc _ ≤ min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) *
            (maxCoordinateValuation w v*(maxCoordinateValuation w v)⁻¹) := by
            rw [mul_comm (maxCoordinateValuation w v)⁻¹]
            exact mul_le_mul_right (mul_le_mul_left (hnA i) _) _
        _ ≤ w (v 0+v 1) := by rw [mul_inv_cancel₀ hL137, mul_one]; exact hL258
  obtain ⟨w303567, w475049⟩ := w410156 D v hL0 hL4 i hi
  unfold pp
  simp only [map_mul, map_pow]
  rcases hj with rfl | rfl
  · exact w747418 hL58 (by rw [← map_mul, ← map_mul, w475049]) hL8.1 hL8.2 h3
  · rw [mul_comm (w (v 2)) (w (v 3))]
    exact w747418 hL58 (by rw [← map_mul, ← map_mul, w303567, Valuation.map_neg])
      hL8.1 hL8.2 h2
theorem w974170 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (i j: Fin 4) :
    Arithmetic.LevelSeven.pp D w v j i = Arithmetic.LevelSeven.pp D w v i j := by
  unfold Arithmetic.LevelSeven.pp
  have h: v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  have hom: Arithmetic.LevelSeven.subringIdentity D ((v i / v j)⁻¹) = - Arithmetic.LevelSeven.subringIdentity D (v i / v j) := by
    unfold Arithmetic.LevelSeven.subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    by_cases hg: v i / v j = 0
    · simp [hg]
    · field_simp
  rw [h, hom, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j) (v i)]
theorem w493197 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (i j: Fin 4)
    (h: D (v i / v j) = 0): Arithmetic.LevelSeven.pp D w v i j = 0 := by
  unfold Arithmetic.LevelSeven.pp Arithmetic.LevelSeven.subringIdentity
  simp [h]
theorem w920254 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (v: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (w: Valuation F Γ) (hL4: D (v 0 / v 1) = 0)
    (hL127: w (v 3) ≤ w (v 0+v 1) → ∀ i j: Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      smallerPairValuationRatio w v^2*pp D w v i j ≤ pp D w v 2 3)
    (hz: Arithmetic.LevelSeven.pairedWronskianRatio D w v < smallerPairValuationRatio w v^2*Arithmetic.LevelSeven.maxWronskianRatio D w v) :
    w (v 0+v 1) < w (v 3) := by
  by_contra h
  push Not at h
  have hnA: ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hL8: smallerPairValuationRatio w v^2 ≤ 1 := by
    apply pow_le_one₀ zero_le
    unfold smallerPairValuationRatio
    have hpos: 0 < maxCoordinateValuation w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hL0.ne 0)) (hnA 0)
    rw [div_le_one₀ hpos]
    exact le_trans (min_le_left _ _) (max_le (hnA 0) (hnA 1))
  have h23: Arithmetic.LevelSeven.pp D w v 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := le_max_right _ _
  have hL22: ∀ i j: Fin 4, (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
      Arithmetic.LevelSeven.pp D w v i j = 0 := by
    intro i j hij
    apply w493197
    rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [div_self (hL0.ne _)]; exact D.map_one_eq_zero
    · exact hL4
    · exact w482440 D hL4
  have hC: ∀ i j: Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨
      ((j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) →
      smallerPairValuationRatio w v^2*Arithmetic.LevelSeven.pp D w v i j ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := by
    intro i j hij
    rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact le_trans (hL127 h i j hi hj) h23
    · rw [w974170 D w v j i]
      exact le_trans (hL127 h j i hj hi) h23
  have hT: ∀ i j: Fin 4, (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) →
      smallerPairValuationRatio w v^2*Arithmetic.LevelSeven.pp D w v i j ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := by
    intro i j hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_trans (mul_le_of_le_one_left zero_le hL8) h23
    · rw [w974170 D w v 2 3]
      exact le_trans (mul_le_of_le_one_left zero_le hL8) h23
  have key: ∀ i j: Fin 4, smallerPairValuationRatio w v^2*Arithmetic.LevelSeven.pp D w v i j ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
        | (rw [hL22 _ _ (by decide)]; simp)
        | exact hC _ _ (by decide)
        | exact hT _ _ (by decide)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w v c.1 c.2)
  have hle: smallerPairValuationRatio w v^2*Arithmetic.LevelSeven.maxWronskianRatio D w v ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    rw [hc]
    exact key _ _
  exact absurd hz (not_lt.2 hle)
theorem w669586 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {x y: F} (hx: D x = 0) (hy: D y = 0): D (x / y) = 0 := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hx, hy]; simp
theorem w281543 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4))
    (h1: D (u (σ 0) / u (σ 1)) = 0) (h2: D (u (σ 3) / (u (σ 0)+u (σ 1))) = 0): False := by
  have hL7: ∀ k, u (σ k) ≠ 0 := fun k => hL0.ne _
  have hoff: u (σ 0)+u (σ 1) ≠ 0 := hL0.off _ _ (σ.injective.ne (by decide))
  have hn1: u (σ 1) ≠ 0 := hL7 1
  have hsum: u (σ 0)+u (σ 1)+u (σ 2)+u (σ 3) = 0 := by
    have := (Equiv.sum_comp σ u).trans hL0.eq
    simpa [Fin.sum_univ_four] using this
  have c1: D (u (σ 1) / u (σ 1)) = 0 := by rw [div_self (hL7 1)]; exact D.map_one_eq_zero
  have w694113: u (σ 3) / u (σ 1) =
      (u (σ 3) / (u (σ 0)+u (σ 1)))*(u (σ 0) / u (σ 1)+1) := by
    field_simp
  have hL36: D (u (σ 3) / u (σ 1)) = 0 := by
    rw [w694113, Derivation.leibniz, map_add, h1, h2, D.map_one_eq_zero]; simp
  have e2: u (σ 2) / u (σ 1) = -(u (σ 0) / u (σ 1)+1+u (σ 3) / u (σ 1)) := by
    have h: u (σ 2) = -(u (σ 0)+u (σ 1)+u (σ 3)) := by linear_combination hsum
    rw [h]; field_simp
  have c2: D (u (σ 2) / u (σ 1)) = 0 := by
    rw [e2, map_neg, map_add, map_add, h1, hL36, D.map_one_eq_zero]; simp
  have call: ∀ m, D (u (σ m) / u (σ 1)) = 0 := by
    intro m; fin_cases m
    exacts [h1, c1, c2, hL36]
  have hL17: ∀ k, D (u k / u (σ 1)) = 0 := fun k => by simpa using call (σ.symm k)
  obtain ⟨i, j, hij⟩ := hL0.atTopAlgebraMap
  apply hij
  rw [← div_div_div_cancel_right₀ (hL7 1) (u i) (u j)]
  exact w669586 D (hL17 i) (hL17 j)
end w411399
theorem w411399 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B: Set F) (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u) :
    ∃ x, w806043 K (C.S x).finsuppStrictBound u σ := by
  by_contra hno
  have hL230: ∀ x, ¬ w806043 K (C.S x).finsuppStrictBound u σ := fun x hx => hno ⟨x, hx⟩
  have hL48 := Arithmetic.LevelSeven.w768261.w411399.w530562 hL0 σ
  have hT: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) <
        smallerPairValuationRatio (C.S x).finsuppStrictBound (u ∘ σ)^2*Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) ∧
      (¬ CondSuccCondition D (C.S x).finsuppStrictBound (u ∘ σ) → smallerPairValuationRatio (C.S x).finsuppStrictBound (u ∘ σ) < 1) := fun x => by
    obtain ⟨q0, hq, hl⟩ := hL2 x
    exact Arithmetic.LevelSeven.w768261.w411399.w819076 hG K F D u hL0 (C.S x).finsuppStrictBound
      (C.S x).δ0 q0 (by simpa using (C.S x).small) (C.S x).subgroupEquivIdentity hq hl σ (hz x)
  have hc: ∀ x, (C.S x).finsuppStrictBound (u (σ 0)) = (C.S x).finsuppStrictBound (u (σ 1)) →
      ∃ c: K, (C.S x).finsuppStrictBound (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun x he => by
    by_cases htop: (C.S x).finsuppStrictBound (u (σ 0)) = maxCoordinateValuation (C.S x).finsuppStrictBound u
    · exact Arithmetic.LevelSeven.w768261.w411399.w073115 K F D (u ∘ σ) hL48 (C.S x).finsuppStrictBound
        (hT x).2 (by rw [w388916]; exact htop) (by rw [w388916]; exact he ▸ htop)
    · by_contra hL7
      push_neg at hL7
      refine hL230 x ⟨he, lt_of_le_of_ne ?_ htop, fun c hc' => absurd hc' (not_lt.2 (hL7 c))⟩
      exact Finset.le_sup (f := fun i => (C.S x).finsuppStrictBound (u i)) (Finset.mem_univ _)
  have hsub: ∀ i j: Fin 4, (∀ x d, (C.S x).w d (u i) ≤ (C.S x).w d (u j)) → D (u j / u i) = 0 :=
    fun i j h => by
      by_contra hD
      obtain ⟨x, d, hlt⟩ := C.full _ (hB (.inl ⟨j, rfl⟩)) _ (hB (.inl ⟨i, rfl⟩)) hD
      exact absurd (h x d) (not_le.2 hlt)
  have hL4: D (u (σ 0) / u (σ 1)) = 0 := by
    rcases Arithmetic.LevelSeven.w768261.w411399.w979778 K F D u hL0 B C (σ 0) (σ 1) hc
      with h | h
    · exact Arithmetic.LevelSeven.w768261.w411399.w482440 D (hsub _ _ h)
    · exact hsub _ _ h
  have hlt: ∀ x, (C.S x).finsuppStrictBound (u (σ 0)+u (σ 1)) < (C.S x).finsuppStrictBound (u (σ 3)) := fun x =>
    Arithmetic.LevelSeven.w768261.w411399.w920254 K F D (u ∘ σ) hL48 (C.S x).finsuppStrictBound hL4
      (fun h3 i j hi hj =>
        Arithmetic.LevelSeven.w768261.w411399.w615048 K F D (u ∘ σ) hL48 (C.S x).finsuppStrictBound hL4
          h3 i j hi hj) (hT x).1
  have h3: D (u (σ 3) / (u (σ 0)+u (σ 1))) = 0 := by
    by_contra hD
    obtain ⟨x, d, hl⟩ := C.full _ (hB (.inl ⟨σ 3, rfl⟩)) _ (hB (.inr ⟨σ 0, σ 1, rfl⟩)) hD
    exact lt_asymm hl (Arithmetic.LevelSeven.w768261.w411399.w566473 (C.S x) d (hlt x))
  exact Arithmetic.LevelSeven.w768261.w411399.w281543 K F D u hL0 σ hL4 h3
theorem w104051 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (σ: Perm (Fin 4))
    (hx: w806043 K w u σ) :
    w (u (σ 2)) = maxCoordinateValuation w u ∧ w (u (σ 3)) = maxCoordinateValuation w u ∧ w (u (σ 0)+u (σ 1)) = w (u (σ 0)) := by
  obtain ⟨hL4, hL15, hnc⟩ := hx
  have hs: u (σ 0)+u (σ 1)+u (σ 2)+u (σ 3) = 0 := by
    have h := hL0.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN: maxCoordinateValuation w u = w (u j) := hj
  have hL94: w (u (σ 1)) < maxCoordinateValuation w u := hL4 ▸ hL15
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hL147: ¬ (w (u (σ 2)) < maxCoordinateValuation w u ∧ w (u (σ 3)) < maxCoordinateValuation w u) := by
    rintro ⟨h2, h3⟩
    have hL17: ∀ i, w (u (σ i)) < maxCoordinateValuation w u := by
      intro i; fin_cases i
      · exact hL15
      · exact hL94
      · exact h2
      · exact h3
    have := hL17 (σ.symm j)
    rw [Equiv.apply_symm_apply, ← hN] at this
    exact lt_irrefl _ this
  have h2: w (u (σ 2)) = maxCoordinateValuation w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h2 => hL147 ⟨h2, ?_⟩)
    have e: u (σ 3) = -(u (σ 0)+u (σ 1)+u (σ 2)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hL15 hL94) h2
  have h3: w (u (σ 3)) = maxCoordinateValuation w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h3 => hL147 ⟨?_, h3⟩)
    have e: u (σ 2) = -(u (σ 0)+u (σ 1)+u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hL15 hL94) h3
  have hne1: u (σ 1) ≠ 0 := hL0.ne (σ 1)
  refine ⟨h2, h3, le_antisymm ?_ (not_lt.1 fun hlt => hnc (-1) ?_)⟩
  · exact (Valuation.map_add _ _ _).trans (max_le le_rfl hL4.ge)
  · have e: u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0)+u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; field_simp; ring
    rw [e, map_div₀, ← hL4]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hL0.ne (σ 0))))).2 hlt
theorem w560397 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (σ: Perm (Fin 4))
    (hx: w806043 K w u σ) (hL1: K)
    (hka: w ((u (σ 0)+u (σ 1)) / (algebraMap K F hL1*u (σ 3)) - 1) < 1) :
    w (u (σ 0) / (algebraMap K F hL1*u (σ 3))) = 1 ∧
      ∀ a: K, ¬ w (u (σ 0) / (algebraMap K F hL1*u (σ 3)) - algebraMap K F a) < 1 := by
  obtain ⟨h2, h3, hbe⟩ := w104051 D u hL0 w σ hx
  obtain ⟨hL4, hL15, hnc⟩ := hx
  have hu0: u (σ 0) ≠ 0 := hL0.ne (σ 0)
  have hu1: u (σ 1) ≠ 0 := hL0.ne (σ 1)
  have hw0: w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hL263: u (σ 0)+u (σ 1) ≠ 0 := hL0.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have hL34: w ((u (σ 0)+u (σ 1)) / (algebraMap K F hL1*u (σ 3))) = 1 := by
    have := Valuation.map_one_add_of_lt w hka
    rwa [add_sub_cancel] at this
  have hc0: algebraMap K F hL1*u (σ 3) ≠ 0 := by
    intro h0; rw [h0, div_zero, Valuation.map_zero] at hL34; exact zero_ne_one hL34
  have hwc: w (u (σ 0)+u (σ 1)) = w (algebraMap K F hL1*u (σ 3)) := by
    rw [map_div₀] at hL34; exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff w).2 hc0)).1 hL34
  refine ⟨by rw [map_div₀, ← hwc, hbe, div_self hw0], fun a ha => ?_⟩
  obtain ⟨r, w125413⟩ : ∃ r, r = u (σ 0) / (u (σ 0)+u (σ 1)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = algebraMap K F a := ⟨_, rfl⟩
  rw [← hA] at ha
  have hr: w r = 1 := by rw [w125413, map_div₀, hbe, div_self hw0]
  have hg: u (σ 0) / (algebraMap K F hL1*u (σ 3)) =
      r*((u (σ 0)+u (σ 1)) / (algebraMap K F hL1*u (σ 3))) := by
    rw [w125413]; field_simp
  have hra: w (r - A) < 1 := by
    have e: r - A = (u (σ 0) / (algebraMap K F hL1*u (σ 3)) - A) +
        -(r*((u (σ 0)+u (σ 1)) / (algebraMap K F hL1*u (σ 3)) - 1)) := by rw [hg]; ring
    rw [e]
    refine Valuation.map_add_lt _ ha ?_
    rw [Valuation.map_neg, Valuation.map_mul, hr, one_mul]
    exact hka
  have hr1: w (1 - r) = 1 := by
    have e: 1 - r = u (σ 1) / (u (σ 0)+u (σ 1)) := by rw [w125413]; field_simp; ring
    rw [e, map_div₀, ← hL4, hbe, div_self hw0]
  have hL58: w A = 1 := by
    have hsub: w (A - r) < w r := by rw [hr, ← neg_sub, Valuation.map_neg]; exact hra
    rw [Valuation.map_eq_of_sub_lt w hsub, hr]
  have hL103: w (1 - A) = 1 := by
    refine le_antisymm ((Valuation.map_sub _ _ _).trans (by rw [Valuation.map_one, hL58,
      max_self])) (not_lt.1 fun hlt => ?_)
    have e: 1 - r = (1 - A) - (r - A) := by ring
    have: w (1 - r) < 1 := by
      rw [e, sub_eq_add_neg]
      exact Valuation.map_add_lt _ hlt (by rw [Valuation.map_neg]; exact hra)
    rw [hr1] at this; exact lt_irrefl _ this
  have hA1: 1 - A ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hL103; exact zero_ne_one hL103
  have hL238: 1 - r ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hr1; exact zero_ne_one hr1
  apply hnc (a / (1 - a))
  have e: u (σ 0) / u (σ 1) - algebraMap K F (a / (1 - a)) = (r - A) / ((1 - r)*(1 - A)) := by
    have hL170: u (σ 0) / u (σ 1) = r / (1 - r) := by
      rw [div_eq_div_iff hu1 hL238, w125413]; field_simp; ring
    rw [map_div₀, map_sub, map_one (algebraMap K F), ← hA, hL170]
    field_simp
    ring
  rw [e, map_div₀, Valuation.map_mul, hr1, hL103, mul_one, div_one]
  exact hra
namespace w348434
theorem multiplicativeIff {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff
theorem w089301 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h: logLeNatAbs a = logLeNatAbs b) (h' : primrecSucc a = primrecSucc b): a = b :=
  le_antisymm ((multiplicativeIff ha hb).2 (.inr ⟨h, h'.ge⟩)) ((multiplicativeIff hb ha).2 (.inr ⟨h.symm, h'.le⟩))
theorem w589295 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc a) := by
  rw [← not_le, multiplicativeIff hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs a) (logLeNatAbs b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega
theorem w309752 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, logLeNatAbs, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl
theorem w295601 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _
theorem valueEqZero_15: logLeNatAbs 1 = 0 := by have := w309752 one_ne_zero one_ne_zero; simp at this; exact this
theorem normRightCongrRight: primrecSucc 1 = 0 := by have := w295601 one_ne_zero one_ne_zero; simp at this; exact this
theorem w439672 {F: Type} [Field F] {N: ℕ} (hN: 0 < N) {L: List F} {a: F} (ha: a ∈ L) :
    a ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual
theorem w467370 {F: Type} [Field F] {N: ℕ} (hN: 0 < N) {L: List F} {a b: F} (ha: a ∈ L)
    (hb: b ∈ L) (h0: b ≠ 0): a / b ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h: i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]
theorem w009693 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (δ: F → F)
    (u: Fin 4 → F) (i: Fin 4): u i ∈ rangeEqTop D δ u := by
  unfold rangeEqTop
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))
theorem w067933 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (i j: Fin 4) (δ q: F → F): u i / u j ∈ univImageUniv D δ q u := by
  unfold univImageUniv
  exact w467370 (by norm_num) (List.mem_append_left _ (w009693 D δ u i))
    (List.mem_append_left _ (w009693 D δ u j)) (hu j)
theorem w101069 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} {p: ℕ}
    (S: DualNumberInProof p K F D) (d: S.Dir) {g h: F} (H: S.finsuppStrictBound g < S.finsuppStrictBound h): S.w d g < S.w d h := by
  have hh: h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [w589295 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]; exact lt_irrefl _)
theorem w842031 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} {B: Set F}
    {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T) (g: F) (hg: ∀ δ q, g ∈ T δ q)
    (k: ℤ) (P: (Σ x, (C.S x).Dir) → Prop)
    (keep: ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (w076362: ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ primrecSucc ((C.S e.1).w e.2 g)) (x: C.V) :
    ∀ d, d ∉ C.evalInProof_2 x → P ⟨x, d⟩ → k ∣ primrecSucc ((C.S x).w d g) := by
  induction' hn: C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (w076362 _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o: primrecSucc ((C.S y).w d' g) = -primrecSucc ((C.S x).w d g) := (t g (hg _ _)).1
  have fin: (Function.support fun a => primrecSucc ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c: a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.evalInProof_2 y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1
theorem w077789 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (h: F) (h0: h ≠ 0) (hd: ∀ d, primrecSucc (S.w d h) = 0) :
    ∃ hL1: K, S.finsuppStrictBound (h / algebraMap K F hL1 - 1) < 1 := by
  obtain ⟨c, hc⟩ := S.scale h
  have hc0: algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hc; exact h0 ((Valuation.zero_iff _).1 hc)
  have hw: S.finsuppStrictBound (h / algebraMap K F c) = 1 := by
    rw [map_div₀, hc, div_self ((Valuation.ne_zero_iff _).2 hc0)]
  have hle: ∀ d, S.w d (h / algebraMap K F c) ≤ 1 := by
    intro d
    have hn: S.w d (h / algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero h0 hc0)
    have hn1: S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    have hL20: primrecSucc (S.w d (h / algebraMap K F c)) = 0 := by
      have := hd d
      rw [show h = h / algebraMap K F c*algebraMap K F c from (div_mul_cancel₀ _ hc0).symm,
        Valuation.map_mul, w295601 hn hn1, S.const] at this
      simpa using this
    have hlg: logLeNatAbs (S.w d (h / algebraMap K F c)) = 0 := by rw [S.size, hw, valueEqZero_15]
    exact le_of_eq (w089301 hn one_ne_zero (by rw [hlg, valueEqZero_15]) (by rw [hL20, normRightCongrRight]))
  obtain ⟨c', hc'⟩ := S.regular _ hle
  have hw' : S.finsuppStrictBound (algebraMap K F c') = 1 := by
    have := Valuation.map_eq_of_sub_lt S.finsuppStrictBound (show S.finsuppStrictBound (algebraMap K F c' - h / algebraMap K F c) <
      S.finsuppStrictBound (h / algebraMap K F c) by rw [hw, ← Valuation.map_neg, neg_sub]; exact hc')
    rw [this, hw]
  have hL267: algebraMap K F c' ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hw'; exact zero_ne_one hw'
  refine ⟨c*c', ?_⟩
  have e: h / algebraMap K F (c*c') - 1 =
      (h / algebraMap K F c - algebraMap K F c') / algebraMap K F c' := by
    rw [map_mul]; field_simp
  rw [e, map_div₀, hw', div_one]; exact hc'
def w098372 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} {B: Set F}
    {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T) (x: C.V) (d: (C.S x).Dir) :
    (Σ y, (C.S y).Dir) → Prop :=
  Relation.ReflTransGen (fun e f => ∃ e', C.Edge e e' ∧ C.height e'.1 < C.height e.1 ∧ f.1 = e'.1) ⟨x, d⟩
theorem w539642 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (s: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (π: Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (π.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨π.symm i, π.symm j, by simpa using h⟩
theorem w428235 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (π: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ π) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [w385867]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using h
theorem w638998 (hG: placeMax) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (B: Set F) (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT: w020247 u C ∅) (σ: Perm (Fin 4))
    (hz: ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hL2: ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x: C.V) (hx: w806043 K (C.S x).finsuppStrictBound u σ) (d: (C.S x).Dir) :
    primrecSucc ((C.S x).w d (subringIdentity D (u (σ 1) / u (σ 3))^7*((u (σ 0)+u (σ 1)) / u (σ 3))^2)) = 0 := by
  have hS: v652425 := hG.1.2.1
  have hL22: w778987 := hG.2.2.2.2.1
  obtain ⟨q0, w029106, hl⟩ := hL2 x
  obtain ⟨t, hb, -⟩ := C.levelSeven x
  have hL221 := (hS K F D u hL0 (C.S x).finsuppStrictBound (C.S x).δ0 q0 (C.S x).small (C.S x).subgroupEquivIdentity w029106).2.1
  have w503105: ∀ d', (C.S x).w d' 2 < 1 := fun d' => by
    have := w101069 (C.S x) d' (show (C.S x).finsuppStrictBound 2 < (C.S x).finsuppStrictBound 1 by simpa using (C.S x).small)
    simpa using this
  have hL180: SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 (u ∘ σ) := by
    intro π E hE
    rw [hL221 σ]
    exact hl (σ*π) E hE
  have hnn: Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) := by
    rw [w428235]; exact hz x
  have hL186: Flat (u ∘ σ) (C.S x) := by
    intro d'
    have h1 := (hT.2 x).1 d'
    unfold v739766 at h1 ⊢
    rw [(hS K F D u hL0 ((C.S x).w d') ((C.S x).δ d') (C.q x d') (w503105 d') ((C.S x).ap d')
      (C.frob x d')).2.1 σ]
    exact h1
  have H := hL22 K F D (u ∘ σ) (w539642 hL0 σ) (C.S x) q0 (C.q x) ⟨t, hb⟩ w029106
    (C.frob x) hL180 hnn
  exact H.2 hL186 hx.1 (by rw [w388916]; exact hx.2.1) hx.2.2 d
namespace w464482
theorem w091661 {ι: Type} {f: ι → ℤ} (hf: f.support.Finite) (h0: ∀ i, 0 ≤ f i)
    (hs: ∑ᶠ i, f i ≤ 0) (i: ι): f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)
theorem w800819 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} {B: Set F}
    {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T) (P: C.V → Prop)
    (h: ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x: C.V} (hx: P x) (y: C.V): P y := by
  have key: ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)
theorem w073671 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} {B: Set F}
    {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T)
    (val: (Σ x, (C.S x).Dir) → Γ) (b: ℝ → Prop) (hb: ∀ r s, b r → r ≤ s → b s)
    (h1: ∀ x d, val ⟨x, d⟩ ≠ 0 → b (logLeNatAbs (val ⟨x, d⟩)) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d'⟩) = logLeNatAbs (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ primrecSucc (val ⟨x, d'⟩)) → ∀ d', primrecSucc (val ⟨x, d'⟩) = 0))
    (h2: ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l: ℝ, 0 < l ∧
      logLeNatAbs (val e') = logLeNatAbs (val e) - l*primrecSucc (val e))
    (h3: ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (val e)) {e0} (n0: val e0 ≠ 0) (hL68: b (logLeNatAbs (val e0))) :
    ∃ Y, Y ≠ 0 ∧ primrecSucc Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A: Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (logLeNatAbs (val ⟨x, d⟩))}
  let m: C.V → ℝ := fun x => if h: x ∈ A then logLeNatAbs (val ⟨x, h.choose⟩) else 0
  have hm: ∀ x d, val ⟨x, d⟩ ≠ 0 → b (logLeNatAbs (val ⟨x, d⟩)) → m x = logLeNatAbs (val ⟨x, d⟩) := fun x d n c => by
    have h: x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, w747348⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, hL68⟩
  rw [hm x0 d0 n1 w747348] at hx
  set M := logLeNatAbs (val ⟨x0, d0⟩)
  have top: ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M ∧ primrecSucc (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ w747348)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have: (primrecSucc (val ⟨x, d'⟩): ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt: M < logLeNatAbs (val e') := by rw [el, (p d').2, c]; nlinarith
      have hL124 := hb _ _ w747348 lt.le
      exact absurd (hm e'.1 e'.2 n' hL124 ▸ hx e'.1 ⟨e'.2, n', hL124⟩) (not_le.2 lt)
    · exact h
  have all := w800819 C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show primrecSucc (val e) = 0 from o, show logLeNatAbs (val e) = M from c]; simp⟩)
    ⟨d0, n1, rfl⟩
  have hL114 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, hL114, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; w089301 n n1 c (o.trans hL114.symm)⟩
theorem w547232 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} {B: Set F}
    {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T) {u: Fin 4 → F} (s: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B) (x: C.V): Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.atTopAlgebraMap
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  w800819 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x
theorem w592753 {a: Γ} (ha: a ≠ 0): logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  have h := w309752 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valueEqZero_15] at h; linarith
theorem w651007 {a: Γ} (ha: a ≠ 0): primrecSucc a⁻¹ = -primrecSucc a := by
  have h := w295601 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, normRightCongrRight] at h; omega
theorem w269595 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem w586990 {a: Γ} (ha: a ≠ 0) (n: ℕ): primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ, w295601 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem w561816 {F: Type} [Field F] (w: Valuation F Γ) (a: Fin 4 → F) (ha: ∀ k, a k ≠ 0) :
    smallerPairValuationRatio w a ≠ 0 := by
  have h: ∀ k, w (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have hA: maxCoordinateValuation w a ≠ 0 := by
    intro h0; apply h 0; apply le_antisymm _ zero_le'
    rw [← h0]; exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
  unfold smallerPairValuationRatio
  refine div_ne_zero ?_ hA
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with e | e <;> rw [e]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))
theorem w710519 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (i j: Fin 4) (δ q: F → F): subringIdentity D (u i / u j) ∈ univImageUniv D δ q u := by
  unfold univImageUniv
  refine w439672 (by norm_num) (List.mem_append_left _ ?_)
  unfold Arithmetic.LevelSeven.rangeEqTop
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))
def v692232 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ)
    (a: Fin 4 → F) (i j: Fin 4): Prop :=
  (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧ w (a 0) ≤ w (a i) ∧ w (a 1) ≤ w (a i) ∧ w (a 2) ≤ w (a j) ∧
    w (a 3) ≤ w (a j) ∧
    ∀ k l: Fin 4, w (a k*a l*subringIdentity D (a k / a l)^7) ≤ w (a i*a j*subringIdentity D (a i / a j)^7)
end w464482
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
namespace w464482
theorem w254198 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (a: Fin 4 → F) (ha: ∀ k, a k ≠ 0) (i j: Fin 4) (h: v692232 D w a i j) :
    Arithmetic.LevelSeven.maxWronskianRatio D w a = smallerPairValuationRatio w a*w (subringIdentity D (a i / a j))^7 := by
  obtain ⟨hi, hj, h0, h1, h2, h3, hc⟩ := h
  have hx: w (a i) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha i)
  have hL4: max (w (a 0)) (w (a 1)) = w (a i) := by
    refine le_antisymm (max_le h0 h1) ?_
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23: max (w (a 2)) (w (a 3)) = w (a j) := by
    refine le_antisymm (max_le h2 h3) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hA: maxCoordinateValuation w a = max (w (a i)) (w (a j)) := by
    unfold maxCoordinateValuation
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (max_le ?_ ?_)
    · fin_cases k
      · exact le_trans h0 (le_max_left _ _)
      · exact le_trans h1 (le_max_left _ _)
      · exact le_trans h2 (le_max_right _ _)
      · exact le_trans h3 (le_max_right _ _)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  have hm: max (w (a i)) (w (a j)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D w a = pp D w a i j := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine le_antisymm (Finset.sup_le fun c _ => ?_)
      (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w a c.1 c.2) (Finset.mem_univ (i, j)))
    unfold pp
    simpa only [div_eq_mul_inv] using mul_le_mul_left (hc c.1 c.2) (maxCoordinateValuation w a^2)⁻¹
  rw [hep]
  unfold pp smallerPairValuationRatio
  rw [hL4, h23, hA, map_mul, map_mul, map_pow, ← min_mul_max (w (a i)) (w (a j)), eq_comm,
    div_mul_eq_mul_div, div_eq_div_iff hm (pow_ne_zero 2 hm), pow_two]
  ac_rfl
def w653470 {F: Type} [Field F] (N: ℕ) (L: List F): Set F :=
  {g | ∃ e: Fin L.length → ℤ, (∀ t, |e t| ≤ N) ∧ (∀ t, e t ≠ 0 → L.get t ≠ 0) ∧
    g = ∏ t, L.get t^e t}
theorem w885830 {F: Type} [Field F] {L: List F} {a: F} (ha: a ∈ L)
    (h0: a ≠ 0): a ∈ w653470 1 L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, fun t ht => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · dsimp only at ht; split_ifs at ht with h
    · rw [h]; exact h0
    · exact absurd rfl ht
  · rw [Finset.prod_eq_single i] <;> simp +contextual
theorem w544217 {F: Type} [Field F] {L: List F} {N M: ℕ} {g h: F}
    (hg: g ∈ w653470 N L) (hh: h ∈ w653470 M L) :
    g*h ∈ w653470 (N+M) L := by
  obtain ⟨e, he, hL42, rfl⟩ := hg
  obtain ⟨f, hf, w827350, rfl⟩ := hh
  refine ⟨fun t => e t+f t, fun t => ?_, fun t ht => ?_, ?_⟩
  · have h1 := abs_le.1 (he t); have h2 := abs_le.1 (hf t)
    rw [abs_le]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · by_cases h: e t = 0
    · exact w827350 t (by simpa [h] using ht)
    · exact hL42 t h
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ha: L.get t = 0
    · have h1: e t = 0 := by by_contra h; exact hL42 t h ha
      have h2: f t = 0 := by by_contra h; exact w827350 t h ha
      simp [h1, h2]
    · exact (zpow_add₀ ha _ _).symm
theorem w819675 {F: Type} [Field F] {L: List F} {N: ℕ} {g: F}
    (hg: g ∈ w653470 N L): g⁻¹ ∈ w653470 N L := by
  obtain ⟨e, he, hL42, rfl⟩ := hg
  refine ⟨fun t => -e t, fun t => by simpa [abs_neg] using he t,
    fun t ht => hL42 t (by simpa using ht), ?_⟩
  simp [zpow_neg, Finset.prod_inv_distrib]
theorem w057843 {F: Type} [Field F] {L: List F} {N: ℕ} {g: F}
    (hg: g ∈ w653470 N L) (n: ℕ) :
    g^n ∈ w653470 (n*N) L := by
  induction n with
  | zero => exact ⟨0, fun t => by simp, fun t ht => absurd rfl ht, by simp⟩
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact w544217 ih hg
theorem w738445 {F: Type} [Field F] {L: List F} {N M: ℕ} {g: F}
    (hg: g ∈ w653470 N L) (hNM: N ≤ M): g ∈ univImage M L := by
  obtain ⟨e, he, -, rfl⟩ := hg
  exact ⟨e, fun t => (he t).trans (by exact_mod_cast hNM), rfl⟩
theorem w512314 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: ∀ k, u k ≠ 0) (δ q: F → F) (i j k l: Fin 4)
    (hij: subringIdentity D (u i / u j) ≠ 0) (hL10: subringIdentity D (u k / u l) ≠ 0) :
    u k*u l*subringIdentity D (u k / u l)^7 / (u i*u j*subringIdentity D (u i / u j)^7) ∈ univImageUniv D δ q u := by
  unfold univImageUniv
  have mu: ∀ m, u m ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ++
      (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => gamEquiv D δ q (u ∘ σ)) :=
    fun m => List.mem_append_left _ (w009693 D δ u m)
  have hL121: ∀ m n, subringIdentity D (u m / u n) ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ++
      (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => gamEquiv D δ q (u ∘ σ)) := by
    intro m n
    refine List.mem_append_left _ ?_
    unfold Arithmetic.LevelSeven.rangeEqTop
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨m, List.mem_finRange m, ?_⟩))
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨n, rfl⟩))
  rw [div_eq_mul_inv]
  refine w738445 (w544217
    (w544217 (w544217
      (w885830 (mu k) (hu k)) (w885830 (mu l) (hu l)))
      (w057843 (w885830 (hL121 k l) hL10) 7))
    (w819675 (w544217
      (w544217 (w885830 (mu i) (hu i))
        (w885830 (mu j) (hu j)))
      (w057843 (w885830 (hL121 i j) hij) 7)))) (by norm_num)
theorem w637218 {F: Type} [Field F] (w w' : Valuation F Γ) {a b: F}
    (hb: b ≠ 0) (h: w (a / b) ≤ 1 ↔ w' (a / b) ≤ 1): w a ≤ w b ↔ w' a ≤ w' b := by
  have key: ∀ x y: Γ, y ≠ 0 → (x ≤ y ↔ x / y ≤ 1) := by
    intro x y hy
    constructor
    · intro hxy
      calc x / y = x*y⁻¹ := div_eq_mul_inv _ _
        _ ≤ y*y⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hy
    · intro hxy
      calc x = x / y*y := (div_mul_cancel₀ x hy).symm
        _ ≤ 1*y := by gcongr
        _ = y := one_mul y
  rw [key _ _ ((Valuation.ne_zero_iff _).2 hb), key _ _ ((Valuation.ne_zero_iff _).2 hb),
    ← map_div₀, ← map_div₀]
  exact h
theorem w968189 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (u: Fin 4 → F) (hu: ∀ k, u k ≠ 0) {B: Set F} (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    (σ: Perm (Fin 4)) {e e' : Σ x, (C.S x).Dir} (he: C.Edge e e') (i j: Fin 4)
    (h: v692232 D ((C.S e.1).w e.2) (u ∘ σ) i j) (hom: subringIdentity D (u (σ i) / u (σ j)) ≠ 0) :
    v692232 D ((C.S e'.1).w e'.2) (u ∘ σ) i j := by
  obtain ⟨hi, hj, h0, h1, h2, h3, hL17⟩ := h
  obtain ⟨-, -, len, -, hT⟩ := C.edge e e' he
  have tr: ∀ a b: F, b ≠ 0 → a / b ∈ univImageUniv D ((C.S e.1).δ e.2) (C.q e.1 e.2) u →
      ((C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b ↔ (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b) :=
    fun a b hb hr => w637218 _ _ hb (hT _ hr).2.2
  have hL64: ∀ m n: Fin 4, (C.S e.1).w e.2 (u (σ m)) ≤ (C.S e.1).w e.2 (u (σ n)) →
      (C.S e'.1).w e'.2 (u (σ m)) ≤ (C.S e'.1).w e'.2 (u (σ n)) :=
    fun m n => (tr _ _ (hu _) (w067933 D u hu _ _ _ _)).1
  refine ⟨hi, hj, hL64 _ _ h0, hL64 _ _ h1, hL64 _ _ h2, hL64 _ _ h3, fun k l => ?_⟩
  show (C.S e'.1).w e'.2 (u (σ k)*u (σ l)*subringIdentity D (u (σ k) / u (σ l))^7) ≤
    (C.S e'.1).w e'.2 (u (σ i)*u (σ j)*subringIdentity D (u (σ i) / u (σ j))^7)
  by_cases hL10: subringIdentity D (u (σ k) / u (σ l)) = 0
  · rw [hL10]; simp
  have hb: u (σ i)*u (σ j)*subringIdentity D (u (σ i) / u (σ j))^7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hu _) (hu _)) (pow_ne_zero _ hom)
  exact (tr _ _ hb (w512314 D u hu _ _ _ _ _ _ hom hL10)).1 (hL17 k l)
theorem w657817 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w989859 {x y z t T c: Γ} (h: x*y*t^7 < c*(x*z*T^7))
    (hc: c*z ≤ y): t < T := by
  have h1: c*(x*z*T^7) ≤ x*y*T^7 := by
    calc c*(x*z*T^7) = x*(c*z)*T^7 := by ac_rfl
      _ ≤ x*y*T^7 := mul_le_mul_left (mul_le_mul_right hc x) _
  have h3: t^7 < T^7 := by
    by_contra hh
    exact absurd (lt_of_lt_of_le h h1) (not_lt.2 (mul_le_mul_right (not_lt.1 hh) _))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h3
theorem w537031 {s s' q T t: Γ} (hs: s < s') (hq: q ≠ 0) (hT: T ≠ 0)
    (h: s' * q*t^7 ≤ s*q*T^7): t < T := by
  by_contra hh
  have hpos: 0 < q*T^7 := zero_lt_iff.2 (mul_ne_zero hq (pow_ne_zero _ hT))
  have h1: s*q*T^7 < s' * q*T^7 := by
    have := mul_lt_mul_of_pos_right hs hpos
    simpa only [mul_assoc] using this
  have h2: s' * q*T^7 ≤ s' * q*t^7 :=
    mul_le_mul_right (pow_le_pow_left' (not_lt.1 hh) 7) _
  exact absurd (lt_of_lt_of_le h1 h2) (not_lt.2 h)
theorem w168775 {k: Fin 4} (h: k.val < 2): k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all
theorem w056527 {k: Fin 4} (h: 2 ≤ k.val): k = 2 ∨ k = 3 := by
  fin_cases k <;> simp_all
theorem w031800 {n x y: Fin 4} (hn: n.val < 2 ↔ x.val < 2)
    (hy: x.val < 2 ↔ y.val < 2) (hxy: x ≠ y): n = x ∨ n = y := by
  rw [Ne, Fin.ext_iff] at hxy
  rw [Fin.ext_iff, Fin.ext_iff]
  have := n.isLt; have := x.isLt; have := y.isLt
  omega
theorem w136589 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (a: Fin 4 → F) (ha: ∀ k, a k ≠ 0)
    (ht: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound a < smallerPairValuationRatio S.finsuppStrictBound a^2*Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound a) :
    ∃ g: F, g ≠ 0 ∧ ∀ d, ∃ i j, v692232 D (S.w d) a i j ∧ S.w d (subringIdentity D (a i / a j)) = S.w d g := by
  have hs0: ∀ k, S.finsuppStrictBound (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have hL75: ∀ k l, subringIdentity D (a k / a l) = subringIdentity D (a k) - subringIdentity D (a l) := fun k l =>
    w657817 D (ha k) (ha l)
  obtain ⟨X, hX⟩ : ∃ X: Fin 4 → Fin 4 → Γ, ∀ k l, X k l =
      S.finsuppStrictBound (a k)*S.finsuppStrictBound (a l)*S.finsuppStrictBound (subringIdentity D (a k) - subringIdentity D (a l))^7 := ⟨_, fun _ _ => rfl⟩
  have hL54: ∀ k l, X k l = X l k := by
    intro k l
    rw [hX, hX, Valuation.map_sub_swap S.finsuppStrictBound (subringIdentity D (a k)) (subringIdentity D (a l)), mul_comm (S.finsuppStrictBound (a k))]
  have hL19: ∀ k, X k k = 0 := by intro k; rw [hX, sub_self, map_zero]; simp
  have hnA: maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h0; apply hs0 0; apply le_antisymm _ zero_le
    rw [← h0]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)
  have hL240: 0 < maxCoordinateValuation S.finsuppStrictBound a^2 := zero_lt_iff.2 (pow_ne_zero _ hnA)
  have hL49: ∀ k l, X k l = Arithmetic.LevelSeven.pp D S.finsuppStrictBound a k l*maxCoordinateValuation S.finsuppStrictBound a^2 := by
    intro k l
    rw [Arithmetic.LevelSeven.pp, div_mul_cancel₀ _ (pow_ne_zero _ hnA), map_mul, map_mul, map_pow, hL75, hX]
  obtain ⟨c0, -, hc0⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => Arithmetic.LevelSeven.pp D S.finsuppStrictBound a c.1 c.2)
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound a = Arithmetic.LevelSeven.pp D S.finsuppStrictBound a c0.1 c0.2 := hc0
  obtain ⟨E, hE⟩ : ∃ E, E = X c0.1 c0.2 := ⟨_, rfl⟩
  have hmax: ∀ k l, X k l ≤ E := by
    intro k l
    rw [hE, hL49, hL49, ← hep]
    exact mul_le_mul_left
      (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D S.finsuppStrictBound a c.1 c.2)
        (Finset.mem_univ (k, l))) _
  have hlt: ∀ k l, Arithmetic.LevelSeven.pp D S.finsuppStrictBound a k l < smallerPairValuationRatio S.finsuppStrictBound a^2*Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound a →
      X k l < smallerPairValuationRatio S.finsuppStrictBound a^2*E := by
    intro k l h
    rw [hL49, hE, hL49, ← mul_assoc, ← hep]
    exact mul_lt_mul_of_pos_right h hL240
  have ht' : max (Arithmetic.LevelSeven.pp D S.finsuppStrictBound a 0 1) (Arithmetic.LevelSeven.pp D S.finsuppStrictBound a 2 3) <
      smallerPairValuationRatio S.finsuppStrictBound a^2*Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound a := ht
  have hL4 := hlt 0 1 (lt_of_le_of_lt (le_max_left _ _) ht')
  have h23 := hlt 2 3 (lt_of_le_of_lt (le_max_right _ _) ht')
  have hL89: E ≠ 0 := by
    intro h0
    have h1: Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound a = 0 := by
      rw [hep]
      have h2 := hL49 c0.1 c0.2
      rw [← hE, h0] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact h3
      · exact absurd h3 (pow_ne_zero _ hnA)
    rw [h1, mul_zero] at ht'
    exact not_lt_zero ht'
  have hL53: smallerPairValuationRatio S.finsuppStrictBound a ≠ 0 := w561816 S.finsuppStrictBound a ha
  have hL88: ∀ k, S.finsuppStrictBound (a k) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun k =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ k)
  have hL152: smallerPairValuationRatio S.finsuppStrictBound a ≤ 1 := by
    unfold smallerPairValuationRatio
    rw [div_le_one₀ (zero_lt_iff.2 hnA)]
    exact le_trans (min_le_left _ _) (max_le (hL88 0) (hL88 1))
  have hL225: smallerPairValuationRatio S.finsuppStrictBound a*maxCoordinateValuation S.finsuppStrictBound a =
      min (max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1))) (max (S.finsuppStrictBound (a 2)) (S.finsuppStrictBound (a 3))) := by
    unfold smallerPairValuationRatio; exact div_mul_cancel₀ _ hnA
  have hL128: ∀ q, smallerPairValuationRatio S.finsuppStrictBound a^2*S.finsuppStrictBound (a q) ≤
      min (max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1))) (max (S.finsuppStrictBound (a 2)) (S.finsuppStrictBound (a 3))) := by
    intro q
    rw [← hL225, sq, mul_assoc]
    exact mul_le_mul_right (le_trans (mul_le_of_le_one_left' hL152) (hL88 q)) _
  have hP: ∀ q, smallerPairValuationRatio S.finsuppStrictBound a^2*S.finsuppStrictBound (a q) ≤ max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1)) := fun q =>
    (hL128 q).trans (min_le_left _ _)
  have hQ: ∀ q, smallerPairValuationRatio S.finsuppStrictBound a^2*S.finsuppStrictBound (a q) ≤ max (S.finsuppStrictBound (a 2)) (S.finsuppStrictBound (a 3)) := fun q =>
    (hL128 q).trans (min_le_right _ _)
  have hL62: 0 < smallerPairValuationRatio S.finsuppStrictBound a^2*E := zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ hL53) hL89)
  have hL80: smallerPairValuationRatio S.finsuppStrictBound a^2*E ≤ E := mul_le_of_le_one_left' (pow_le_one' hL152 2)
  have hL35: ∀ k l: Fin 4, (k.val < 2 ↔ l.val < 2) → X k l < smallerPairValuationRatio S.finsuppStrictBound a^2*E := by
    intro k l h
    rcases lt_or_ge k.val 2 with hk | hk
    · have hl: l.val < 2 := h.1 hk
      rcases w168775 hk with rfl | rfl <;>
        rcases w168775 hl with rfl | rfl
      · rw [hL19]; exact hL62
      · exact hL4
      · rw [hL54]; exact hL4
      · rw [hL19]; exact hL62
    · have hl: 2 ≤ l.val := by by_contra hl; exact absurd (h.2 (by omega)) (by omega)
      rcases w056527             hk with rfl | rfl <;>
        rcases w056527           hl with rfl | rfl
      · rw [hL19]; exact hL62
      · exact h23
      · rw [hL54]; exact h23
      · rw [hL19]; exact hL62
  obtain ⟨i0, hL5, w802658, hj0, w952469⟩ : ∃ i0 hL5: Fin 4, i0.val < 2 ∧ 2 ≤ hL5.val ∧ X i0 hL5 = E := by
    by_cases h1: c0.1.val < 2
    · by_cases h2: c0.2.val < 2
      · exact absurd (lt_of_lt_of_le (hE ▸ hL35 _ _ (iff_of_true h1 h2)) hL80) (lt_irrefl _)
      · exact ⟨c0.1, c0.2, h1, by omega, hE.symm⟩
    · by_cases h2: c0.2.val < 2
      · exact ⟨c0.2, c0.1, h2, by omega, by rw [hL54]; exact hE.symm⟩
      · exact absurd (lt_of_lt_of_le (hE ▸ hL35 _ _ (iff_of_false h1 h2)) hL80) (lt_irrefl _)
  have hgen: ∀ p p' q: Fin 4, (p.val < 2 ↔ p'.val < 2) → X p q = E →
      (S.finsuppStrictBound (a p) < S.finsuppStrictBound (a p') → smallerPairValuationRatio S.finsuppStrictBound a^2*S.finsuppStrictBound (a q) ≤ S.finsuppStrictBound (a p')) →
      S.finsuppStrictBound (a p') ≤ S.finsuppStrictBound (a p) := by
    intro p p' q hpp' hpq hc
    by_contra hL95
    have hlt' := not_le.1 hL95
    have hT: S.finsuppStrictBound (subringIdentity D (a p) - subringIdentity D (a q)) ≠ 0 := by
      intro h0; apply hL89; rw [← hpq, hX, h0]; simp
    have h1: S.finsuppStrictBound (subringIdentity D (a p') - subringIdentity D (a q)) < S.finsuppStrictBound (subringIdentity D (a p) - subringIdentity D (a q)) := by
      refine w537031 hlt' (hs0 q) hT ?_
      rw [← hX, ← hX, hpq]; exact hmax p' q
    have h2: S.finsuppStrictBound (subringIdentity D (a p) - subringIdentity D (a p')) = S.finsuppStrictBound (subringIdentity D (a p) - subringIdentity D (a q)) := by
      have e: subringIdentity D (a p) - subringIdentity D (a p') =
          (subringIdentity D (a p) - subringIdentity D (a q)) - (subringIdentity D (a p') - subringIdentity D (a q)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ h1]
    have h3 := hL35 p p' hpp'
    rw [hX, h2, ← hpq, hX] at h3
    exact lt_irrefl _ (w989859 h3 (hc hlt'))
  have hL146: ∀ m k q: Fin 4, (m.val < 2 ↔ k.val < 2) → S.finsuppStrictBound (a k) < S.finsuppStrictBound (a m) →
      smallerPairValuationRatio S.finsuppStrictBound a^2*S.finsuppStrictBound (a q) ≤ S.finsuppStrictBound (a m) := by
    intro m k q w062960 hlt'
    have hL188: m ≠ k := fun h => by rw [h] at hlt'; exact lt_irrefl _ hlt'
    have hn: ∀ n: Fin 4, (n.val < 2 ↔ m.val < 2) → S.finsuppStrictBound (a n) ≤ S.finsuppStrictBound (a m) := by
      intro n hn
      rcases w031800 hn w062960 hL188 with rfl | rfl
      · exact le_rfl
      · exact hlt'.le
    by_cases hm: m.val < 2
    · exact (hP q).trans (max_le (hn 0 (iff_of_true (by decide) hm))
        (hn 1 (iff_of_true (by decide) hm)))
    · exact (hQ q).trans (max_le (hn 2 (iff_of_false (by decide) hm))
        (hn 3 (iff_of_false (by decide) hm)))
  have hc1: ∀ k l: Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      (∀ m: Fin 4, (m.val < 2 ↔ k.val < 2) → S.finsuppStrictBound (a m) ≤ S.finsuppStrictBound (a k)) ∧
      (∀ m: Fin 4, (m.val < 2 ↔ l.val < 2) → S.finsuppStrictBound (a m) ≤ S.finsuppStrictBound (a l)) := by
    intro k l hk hl hL10
    exact ⟨fun m hm => hgen k m l hm.symm hL10 (hL146 m k l hm),
      fun m hm => hgen l m k hm.symm (by rw [hL54]; exact hL10) (hL146 m l k hm)⟩
  have hL112: ∀ k l: Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E → ∀ m: Fin 4,
      ((m.val < 2 ↔ k.val < 2) → S.finsuppStrictBound (a m) = S.finsuppStrictBound (a k) →
        S.finsuppStrictBound (subringIdentity D (a m) - subringIdentity D (a k)) < S.finsuppStrictBound (subringIdentity D (a k) - subringIdentity D (a l))) ∧
      ((m.val < 2 ↔ l.val < 2) → S.finsuppStrictBound (a m) = S.finsuppStrictBound (a l) →
        S.finsuppStrictBound (subringIdentity D (a m) - subringIdentity D (a l)) < S.finsuppStrictBound (subringIdentity D (a k) - subringIdentity D (a l))) := by
    intro k l hk hl hL10 m
    obtain ⟨hL50, hL132⟩ := hc1 k l hk hl hL10
    refine ⟨fun hm hL18 => ?_, fun hm hL18 => ?_⟩
    · have h := hL35 m k hm
      rw [hX, hL18, ← hL10, hX] at h
      exact w989859 h ((hP l).trans (max_le (hL50 0 (iff_of_true (by decide) hk))
        (hL50 1 (iff_of_true (by decide) hk))))
    · have hl' : ¬ l.val < 2 := by omega
      have h := hL35 m l hm
      rw [hX, hL18, ← hL10, hX, mul_comm (S.finsuppStrictBound (a k)) (S.finsuppStrictBound (a l))] at h
      exact w989859                 h ((hQ k).trans (max_le (hL132 2 (iff_of_false (by decide) hl'))
        (hL132 3 (iff_of_false (by decide) hl'))))
  have hL242: ∀ k l: Fin 4, k.val < 2 → 2 ≤ l.val → S.finsuppStrictBound (a k) = S.finsuppStrictBound (a i0) →
      S.finsuppStrictBound (a l) = S.finsuppStrictBound (a hL5) →
      S.finsuppStrictBound ((subringIdentity D (a k) - subringIdentity D (a i0)) - (subringIdentity D (a l) - subringIdentity D (a hL5))) <
        S.finsuppStrictBound (subringIdentity D (a i0) - subringIdentity D (a hL5)) := by
    intro k l hk hl hL44 hls
    have h1 := (hL112 i0 hL5 w802658 hj0 w952469 k).1 (iff_of_true hk w802658) hL44
    have h2 := (hL112 i0 hL5 w802658 hj0 w952469 l).2 (iff_of_false (by omega) (by omega)) hls
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  have hsplit: ∀ k l: Fin 4, subringIdentity D (a k) - subringIdentity D (a l) = (subringIdentity D (a i0) - subringIdentity D (a hL5)) +
      ((subringIdentity D (a k) - subringIdentity D (a i0)) - (subringIdentity D (a l) - subringIdentity D (a hL5))) := fun k l => by ring
  have hL198: subringIdentity D (a i0) - subringIdentity D (a hL5) ≠ 0 := by
    intro h0; apply hL89; rw [← w952469, hX, h0]; simp
  refine ⟨subringIdentity D (a i0) - subringIdentity D (a hL5), hL198, fun d => ?_⟩
  have hL67: ∀ x y: F, S.w d x ≤ S.w d y → S.finsuppStrictBound x ≤ S.finsuppStrictBound y := fun x y h =>
    not_lt.1 fun h' => not_le.2 (w348434.w101069 S d h') h
  have hL149: ∀ k l: Fin 4, k.val < 2 → 2 ≤ l.val → S.finsuppStrictBound (a k) = S.finsuppStrictBound (a i0) →
      S.finsuppStrictBound (a l) = S.finsuppStrictBound (a hL5) →
      S.finsuppStrictBound (subringIdentity D (a k) - subringIdentity D (a l)) = S.finsuppStrictBound (subringIdentity D (a i0) - subringIdentity D (a hL5)) ∧
      S.w d (subringIdentity D (a k) - subringIdentity D (a l)) = S.w d (subringIdentity D (a i0) - subringIdentity D (a hL5)) := by
    intro k l hk hl hL44 hls
    have h := hL242 k l hk hl hL44 hls
    rw [hsplit k l]
    exact ⟨Valuation.map_add_eq_of_lt_left _ h,
      Valuation.map_add_eq_of_lt_left _ (w348434.w101069 S d h)⟩
  obtain ⟨i, hi, hL178, w069362, w750101⟩ : ∃ i: Fin 4, i.val < 2 ∧ (i = 0 ∨ i = 1) ∧
      S.w d (a 0) ≤ S.w d (a i) ∧ S.w d (a 1) ≤ S.w d (a i) := by
    by_cases h: S.w d (a 1) ≤ S.w d (a 0)
    · exact ⟨0, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨1, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨j, hj, w342634, w346184, w314682⟩ : ∃ j: Fin 4, 2 ≤ j.val ∧ (j = 2 ∨ j = 3) ∧
      S.w d (a 2) ≤ S.w d (a j) ∧ S.w d (a 3) ≤ S.w d (a j) := by
    by_cases h: S.w d (a 3) ≤ S.w d (a 2)
    · exact ⟨2, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨3, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨hI1, hJ1⟩ := hc1 i0 hL5 w802658 hj0 w952469
  have hsi: S.finsuppStrictBound (a i) = S.finsuppStrictBound (a i0) := by
    refine le_antisymm (hI1 i (iff_of_true hi w802658)) ?_
    rcases w168775 w802658 with h | h <;> rw [h]
    · exact hL67 _ _ w069362
    · exact hL67 _ _ w750101
  have hsj: S.finsuppStrictBound (a j) = S.finsuppStrictBound (a hL5) := by
    refine le_antisymm (hJ1 j (iff_of_false (by omega) (by omega))) ?_
    rcases w056527 hj0 with h | h <;> rw [h]
    · exact hL67 _ _ w346184
    · exact hL67 _ _ w314682
  obtain ⟨hL243, w342045⟩ := hL149 i j hi hj hsi hsj
  have hL195: X i j = E := by rw [hX, hsi, hsj, hL243, ← hX, w952469]
  have htop: ∀ k l: Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      S.w d (a k)*S.w d (a l)*S.w d (subringIdentity D (a k) - subringIdentity D (a l))^7 ≤
        S.w d (a i)*S.w d (a j)*S.w d (subringIdentity D (a i) - subringIdentity D (a j))^7 := by
    intro k l hk hl hL10
    have hL44: S.finsuppStrictBound (a k) = S.finsuppStrictBound (a i0) :=
      le_antisymm (hI1 k (iff_of_true hk w802658)) ((hc1 k l hk hl hL10).1 i0 (iff_of_true w802658 hk))
    have hls: S.finsuppStrictBound (a l) = S.finsuppStrictBound (a hL5) :=
      le_antisymm (hJ1 l (iff_of_false (by omega) (by omega)))
        ((hc1 k l hk hl hL10).2 hL5 (iff_of_false (by omega) (by omega)))
    rw [(hL149 k l hk hl hL44 hls).2, w342045]
    refine mul_le_mul_left (mul_le_mul' ?_ ?_) _
    · rcases w168775 hk with h | h <;> rw [h]
      · exact w069362
      · exact w750101
    · rcases w056527 hl with h | h <;> rw [h]
      · exact w346184
      · exact w314682
  refine ⟨i, j, ⟨hL178, w342634, w069362, w750101, w346184, w314682, fun k l => ?_⟩, by rw [hL75]; exact w342045⟩
  rw [map_mul, map_mul, map_pow, hL75, map_mul, map_mul, map_pow, hL75]
  rcases (hmax k l).lt_or_eq with hL10 | hL10
  · have h: S.finsuppStrictBound (a k*a l*(subringIdentity D (a k) - subringIdentity D (a l))^7) <
        S.finsuppStrictBound (a i*a j*(subringIdentity D (a i) - subringIdentity D (a j))^7) := by
      rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, ← hX, ← hX, hL195]
      exact hL10
    have h' := w348434.w101069 S d h
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow] at h'
    exact h'.le
  · by_cases hk: k.val < 2
    · by_cases hl: l.val < 2
      · exact absurd (lt_of_lt_of_le (hL10 ▸ hL35 k l (iff_of_true hk hl)) hL80) (lt_irrefl _)
      · exact htop k l hk (by omega) hL10
    · by_cases hl: l.val < 2
      · rw [Valuation.map_sub_swap (S.w d) (subringIdentity D (a k)) (subringIdentity D (a l)),
          mul_comm (S.w d (a k)) (S.w d (a l))]
        exact htop l k hl (by omega) (by rw [hL54]; exact hL10)
      · exact absurd (lt_of_lt_of_le (hL10 ▸ hL35 k l (iff_of_false hk hl)) hL80) (lt_irrefl _)
theorem w239032 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (s: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w824247 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w385867]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [w385867] using h
theorem w912766 (hG: placeMax) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D: Derivation K F F} (u: Fin 4 → F) (hL0: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (w: Valuation F Γ) (δ q: F → F) (hw: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (hl: SubmoduleCondition D w δ q u) (σ: Perm (Fin 4)) (hz: Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D w u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < smallerPairValuationRatio w (u ∘ σ)^2*Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) := by
  have hs := w239032 hL0 σ
  have hR: dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u := (hG.1.2.1 K F D u hL0 w δ q hw hap hq).2.1 σ
  have hL: SubmoduleCondition D w δ q (u ∘ σ) := fun τ E hE => by
    rw [hR]
    exact hl (σ*τ) E hE
  have he := w824247 D w u σ
  exact (hG.1.2.2.2.2.2 K F D (u ∘ σ) hs w δ q hw hap hq hL (he ▸ hz)).1
end w464482
end w348434
end w768261
end Arithmetic.LevelSeven
end
end
end
