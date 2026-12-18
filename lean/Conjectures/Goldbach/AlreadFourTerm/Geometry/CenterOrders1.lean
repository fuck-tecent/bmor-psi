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
/- P.M53427 · DirectionalValuations.NeronKeyPermChoice -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w335994
theorem w042134 {γ: Γ} (h0: γ ≠ 0) (h1: γ ≤ 1): logLeNatAbs γ ≤ 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx: x ≤ 1 := WithZero.coe_le_one.mp h1
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have: Multiplicative.toAdd x ≤ 0 := hx
  rcases (Prod.Lex.le_iff).mp this with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h
theorem w337596 {γ: Γ} (h0: γ ≠ 0) (hl: logLeNatAbs γ ≤ 0) (ho: primrecSucc γ = 0): γ ≤ 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.coe_le_one.mpr ?_
  show Multiplicative.toAdd x ≤ 0
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho⟩)
theorem w994737 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof p K F D) {g: F} (hg: S.finsuppStrictBound g ≤ 1)
    (hc: ∀ c: K, ¬ S.finsuppStrictBound (g - algebraMap K F c) < 1): ∃ d, 0 < primrecSucc (S.w d g) := by
  by_contra hL1
  simp only [not_exists, not_lt] at hL1
  have w586492: g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have hfin: (Function.support fun d => primrecSucc (S.w d g)).Finite := S.fin g
  have hL29: ∀ d, primrecSucc (S.w d g) = 0 := by
    have hs := S.sum g
    rw [finsum_eq_sum _ hfin] at hs
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun d _ => hL1 d)).mp hs
    intro d
    by_contra h
    exact h (hz d (by simpa using h))
  have hle: ∀ d, S.w d g ≤ 1 := fun d =>
    w337596 ((S.w d).ne_zero_iff.mpr w586492)
      (by rw [S.size]; exact w042134 ((S.finsuppStrictBound).ne_zero_iff.mpr w586492) hg) (hL29 d)
  obtain ⟨c, hc'⟩ := S.regular g hle
  exact hc c hc'
theorem w615454 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (u: Fin 4 → F) (hm: MatrixAlgCondition u S) :
    ∃ i j d, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u ∧ 0 < primrecSucc (S.w d (u j / u i)) := by
  obtain ⟨i, j, hi, hc⟩ := hm
  have hL39: u i ≠ 0 := by
    intro h
    apply hc 0
    simp [h]
  have hle: S.finsuppStrictBound (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr hL39)), hi]
    exact Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ j)
  obtain ⟨d, hd⟩ := w994737 S hle hc
  exact ⟨i, j, d, hi, hd⟩
def w658122: Perm (Fin 4) := swap 0 2*swap 1 3
theorem w641135 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) (ρ: Perm (Fin 4)) :
    maxCoordinateValuation w (v ∘ ρ) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun k _ => Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ (ρ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun k => w ((v ∘ ρ) k)) (Finset.mem_univ (ρ.symm k))
    simpa using this
theorem w126806 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F): pairedWronskianRatio D w (v ∘ w658122) = pairedWronskianRatio D w v := by
  unfold pairedWronskianRatio pp
  rw [w641135]
  simp [w658122, swap_apply_of_ne_of_ne, max_comm]
theorem v760076 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (I: Set (Fin 4)) (hI: I.Nonempty) (i: Fin 3)
    (hz: pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u)
    (hL24: swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I)
    (h23: swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I) :
    ∃ σ: Perm (Fin 4), pairedWronskianRatio D w (u ∘ σ) < maxWronskianRatio D w u ∧
      (I = Set.univ ∨ I = {σ 0, σ 1}) := by
  set τ: Perm (Fin 4) := swap 1 i.succ with hτ
  have hL52: pairedWronskianRatio D w (u ∘ τ) < maxWronskianRatio D w u := hz
  have hL29: ∀ k, ∃ m, k = τ m := fun k => ⟨τ.symm k, by simp⟩
  obtain ⟨hL0, hL8⟩ := hI
  by_cases a: τ 0 ∈ I
  · refine ⟨τ, hL52, ?_⟩
    by_cases b: τ 2 ∈ I
    · left
      ext k
      obtain ⟨m, rfl⟩ := hL29 k
      fin_cases m <;> simp [a, b, hL24.mp a, h23.mp b]
    · right
      ext k
      obtain ⟨m, rfl⟩ := hL29 k
      have hL118: τ 3 ∉ I := fun h => b (h23.mpr h)
      fin_cases m <;> simp [a, b, hL118, hL24.mp a, τ.injective.eq_iff]
  · have a1: τ 1 ∉ I := fun h => a (hL24.mpr h)
    have b: τ 2 ∈ I := by
      obtain ⟨m, rfl⟩ := hL29 hL0
      fin_cases m
      · exact absurd hL8 a
      · exact absurd hL8 a1
      · exact hL8
      · exact h23.mpr hL8
    refine ⟨τ*w658122, ?_, Or.inr ?_⟩
    · have: u ∘ ⇑(τ*w658122) = (u ∘ τ) ∘ w658122 := rfl
      rw [this, w126806]
      exact hL52
    · ext k
      obtain ⟨m, rfl⟩ := hL29 k
      have e0: (τ*w658122) 0 = τ 2 := by
        show τ (w658122 0) = τ 2
        rw [show w658122 0 = 2 by decide]
      have e1: (τ*w658122) 1 = τ 3 := by
        show τ (w658122 1) = τ 3
        rw [show w658122 1 = 3 by decide]
      rw [e0, e1]
      fin_cases m <;> simp [a, a1, b, h23.mp b, τ.injective.eq_iff]
def w139049: Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → w830753 u S q I →
  MatrixAlgCondition u S → (∀ d, maxWronskianRatio D (S.w d) u ≤ maxWronskianRatio D S.finsuppStrictBound u) → NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u
def w208514: Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S _ q => ∀ I, w830753 u S q I → MatrixAlgCondition u S →
  (∀ d, maxWronskianRatio D (S.w d) u ≤ maxWronskianRatio D S.finsuppStrictBound u) → ∀ i: Fin 3, pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) < maxWronskianRatio D S.finsuppStrictBound u →
  (swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I) ∧
    (swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I)
theorem w708520 (h1: w139049) (h2: w208514): w924343 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb w029106 hf I hI hT hM hE
  obtain ⟨i, hi⟩ := h1 K F D u hs S q0 q hb w029106 hf I hI hT hM hE
  obtain ⟨a, b⟩ := h2 K F D u hs S q0 q hb w029106 hf I hT hM hE i hi
  exact v760076 D S.finsuppStrictBound u I hI i hi a b
def w192698 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (u: Fin 4 → F) (S: DualNumberInProof 2 K F D) (q0: F → F) (q: S.Dir → F → F) (I: Set (Fin 4)) :
    Prop :=
  Loc ∧ SubMatrixRelEqCases D u ∧ (∃ t, FieldCharZeroCharZeroQuotData S t) ∧ BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0 ∧ (∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) ∧
    w830753 u S q I ∧ MatrixAlgCondition u S ∧ ∀ d, maxWronskianRatio D (S.w d) u ≤ maxWronskianRatio D S.finsuppStrictBound u
theorem w210832 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (ρ: Perm (Fin 4)) (i j: Fin 4) :
    pp D w (v ∘ ρ) i j = pp D w v (ρ i) (ρ j) := by
  unfold pp
  rw [w641135]
  rfl
theorem w847387 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (ρ: Perm (Fin 4)): maxWronskianRatio D w (v ∘ ρ) = maxWronskianRatio D w v := by
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w210832]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (v ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [w210832] using this
theorem w962355 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) {g: F}
    (hg: g ≠ 0): subringIdentity D g⁻¹ = -subringIdentity D g := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp
theorem w407444 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (i j: Fin 4): pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  by_cases hi: v i = 0
  · simp [hi]
  by_cases hj: v j = 0
  · simp [hj]
  have h: subringIdentity D (v j / v i) = -subringIdentity D (v i / v j) := by
    rw [show v j / v i = (v i / v j)⁻¹ by rw [inv_div]]
    exact w962355 D (div_ne_zero hi hj)
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j)]
theorem w748902 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F): pairedWronskianRatio D w (v ∘ swap 0 1) = pairedWronskianRatio D w v := by
  unfold pairedWronskianRatio
  rw [w210832, w210832, show (swap 0 1: Perm (Fin 4)) 0 = 1 by decide,
    show (swap 0 1: Perm (Fin 4)) 1 = 0 by decide, show (swap 0 1: Perm (Fin 4)) 2 = 2 by decide,
    show (swap 0 1: Perm (Fin 4)) 3 = 3 by decide, w407444 D w v 1 0]
theorem w444334 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b ∧ primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add, neg_add]
  exact ⟨trivial, trivial⟩
theorem w409183: logLeNatAbs (1: Γ) = 0 ∧ primrecSucc (1: Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero]
  exact ⟨rfl, rfl⟩
theorem w811794 {a: Γ} (ha: a ≠ 0) (n: ℕ) :
    logLeNatAbs (a^n) = n*logLeNatAbs a ∧ primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero => simpa using w409183
  | succ n ih =>
    rw [pow_succ, (w444334 (pow_ne_zero n ha) ha).1,
      (w444334 (pow_ne_zero n ha) ha).2, ih.1, ih.2]
    push_cast
    constructor <;> ring
theorem w219211 {a b: Γ} (hb: b ≠ 0) (h: logLeNatAbs a < logLeNatAbs b): a < b := by
  by_cases ha: a = 0
  · rw [ha]
    exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)
theorem w755193 {γ: Γ} (h0: γ ≠ 0) (h: γ < 1) (ho: primrecSucc γ = 0): logLeNatAbs γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx: Multiplicative.toAdd x < 0 := WithZero.coe_lt_one.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hx with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    have: (ofLex (Multiplicative.toAdd x)).2 < 0 := h2
    omega
theorem w022077 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: SubMatrixRelEqCases D u) (σ: Perm (Fin 4)) :
    SubMatrixRelEqCases D (u ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ u]
    exact hs.eq
  ne i := hs.ne (σ i)
  off i j h := hs.off (σ i) (σ j) (σ.injective.ne h)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hs.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w054707 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} (h: MatrixAlgCondition u S)
    (σ: Perm (Fin 4)): MatrixAlgCondition (u ∘ σ) S := by
  obtain ⟨i, j, hi, hc⟩ := h
  refine ⟨σ.symm i, σ.symm j, ?_, ?_⟩
  · rw [w641135]
    simpa using hi
  · simpa using hc
theorem w550649 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) (X: F) :
    isUnitIffEval w v X = w ((∏ i, v i)^2 / v 0)^7*w X^49 := by
  unfold isUnitIffEval
  rw [mul_div_right_comm, map_mul, map_pow, mul_pow, ← pow_mul]
theorem w101376 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    {X Y: F} (h: w X ≤ w Y): isUnitIffEval w v X ≤ isUnitIffEval w v Y := by
  rw [w550649, w550649]
  gcongr
theorem w642525 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (a b: Perm (Fin 4)) (h: a 0 = b 0) (X: F): isUnitIffEval w (u ∘ a) X = isUnitIffEval w (u ∘ b) X := by
  unfold isUnitIffEval
  simp only [Function.comp_apply, Equiv.prod_comp, h]
theorem w145227 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hL35: v652425) (hL61: w558669)
    (hs: SubMatrixRelEqCases D u) {w: Valuation F Γ} {δ q: F → F} (hw: w 2 < 1) (ha: IsHomogeneousSubalgebraCondition 2 w δ)
    (hf: BoundMaxOfFnData w δ q) (σ: Perm (Fin 4)) (k: Fin 4) :
    normedFieldEqNorm D w δ q (u ∘ σ) k ≤ max (normedFieldEqNorm D w δ q u (σ k)) (w 2^49*dEqAdd D w δ u) ∧
      (w 2^49*dEqAdd D w δ u < normedFieldEqNorm D w δ q u (σ k) →
        normedFieldEqNorm D w δ q (u ∘ σ) k = normedFieldEqNorm D w δ q u (σ k)) := by
  obtain ⟨hL346, -⟩ := hL61 K F D (u ∘ σ) (w022077 hs σ) w δ q hw ha hf
  obtain ⟨hL291, -⟩ := hL61 K F D u hs w δ q hw ha hf
  have h1: ∃ c: Perm (Fin 4) × F, c.1 0 = k ∧ GamEquivCondition D w δ q ((u ∘ σ) ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := hL346 k
    exact ⟨(τ, E), h0, hE⟩
  have h2: ∃ c: Perm (Fin 4) × F, c.1 0 = σ k ∧ GamEquivCondition D w δ q (u ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := hL291 (σ k)
    exact ⟨(τ, E), h0, hE⟩
  unfold normedFieldEqNorm
  rw [dif_pos h1, dif_pos h2]
  obtain ⟨e1, n1⟩ := h1.choose_spec
  obtain ⟨e2, w570428⟩ := h2.choose_spec
  generalize h1.choose = a at e1 n1 ⊢
  generalize h2.choose = b at e2 w570428 ⊢
  obtain ⟨-, hN2⟩ := hL61 K F D (u ∘ b.1) (w022077 hs b.1) w δ q hw ha hf
  have hρ: (b.1⁻¹*(σ*a.1): Perm (Fin 4)) 0 = 0 := by
    rw [Perm.mul_apply, Perm.mul_apply, e1, ← e2]
    simp
  have hcomp: (u ∘ b.1) ∘ ⇑(b.1⁻¹*(σ*a.1)) = (u ∘ σ) ∘ a.1 := by
    funext x
    simp
  have hd := (hN2 b.2 w570428).2 _ a.2 hρ (by rw [hcomp]; exact n1)
  rw [(hL35 K F D u hs w δ q hw ha hf).2.1 b.1] at hd
  have hp: isUnitIffEval w ((u ∘ σ) ∘ a.1) a.2 = isUnitIffEval w (u ∘ b.1) a.2 :=
    w642525 w u (σ*a.1) b.1 (by rw [Perm.mul_apply, e1, e2]) a.2
  rw [hp]
  have key: w a.2 = w (b.2 - (b.2 - a.2)) := by rw [sub_sub_cancel]
  constructor
  · rcases le_total (w b.2) (w (b.2 - a.2)) with h | h
    · have: w a.2 ≤ w (b.2 - a.2) := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le h le_rfl)
      exact le_max_of_le_right ((w101376 w _ this).trans hd)
    · have: w a.2 ≤ w b.2 := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le le_rfl h)
      exact le_max_of_le_left (w101376 w _ this)
  · intro hlt
    have hlt' : w (b.2 - a.2) < w b.2 := by
      by_contra hc
      push_neg at hc
      exact absurd (hd.trans_lt hlt) (not_lt.mpr (w101376 w _ hc))
    have hab: w a.2 = w b.2 := by
      rw [key]
      exact w.map_sub_eq_of_lt_left hlt'
    rw [w550649, w550649, hab]
theorem w376705 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) (σ: Perm (Fin 4)) :
    w192698 (u ∘ σ) S q0 q (σ ⁻¹' I) := by
  obtain ⟨hL, hs, hb, w029106, hf, ⟨hL72, hT⟩, hM, hE⟩ := hS
  have hL35: v652425 := hL.2.1
  have hL133: ForAllDataValCondition := hL.2.2.1
  have hL61: w558669 := hL.2.2.2.1
  have h2: (2: F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have hw0: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL265: logLeNatAbs (S.finsuppStrictBound 2) < 0 :=
    w755193 ((S.finsuppStrictBound).ne_zero_iff.mpr h2) hw0 (S.hPrimrecSuccEqZero 2)
  have hL142: ∀ d, logLeNatAbs (S.w d 2) < 0 := fun d => by rw [S.size]; exact hL265
  have hL191: ∀ d, S.w d 2 < 1 := fun d =>
    w219211 one_ne_zero (by rw [w409183.1]; exact hL142 d)
  have hL36: ∀ d, primrecSucc (S.w d 2) = 0 := fun d => by
    have := S.const d 2
    rwa [map_ofNat] at this
  have hL177 := hL35 K F D u hs S.finsuppStrictBound S.δ0 q0 hw0 S.subgroupEquivIdentity w029106
  have hL193: ∀ d, _ := fun d => hL35 K F D u hs (S.w d) (S.δ d) (q d) (hL191 d) (S.ap d) (hf d)
  refine ⟨hL, w022077 hs σ, hb, w029106, hf, ⟨?_, ?_⟩, w054707 hM σ, ?_⟩
  · intro d
    show primrecSucc (dEqAdd D (S.w d) (S.δ d) (u ∘ σ)) = 0
    rw [(hL193 d).2.1 σ]
    exact hL72 d
  · intro k d
    rw [hL177.2.1 σ]
    have hR: dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := hL177.1
    have hL120: dEqAdd D (S.w d) (S.δ d) u ≠ 0 := (hL193 d).1
    have hL90: S.w d 2 ≠ 0 := (S.w d).ne_zero_iff.mpr h2
    have hm := w444334 (pow_ne_zero 49 hL90) hL120
    have hp := w811794 hL90 49
    have hla: logLeNatAbs (S.w d 2^49*dEqAdd D (S.w d) (S.δ d) u) < logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
      rw [hm.1, hp.1, hL133 K F D u hs S q0 q hb w029106 hf d]
      have := hL142 d
      push_cast
      linarith
    have hL160 := w219211 hR hla
    have hL117: primrecSucc (S.w d 2^49*dEqAdd D (S.w d) (S.δ d) u) = 0 := by
      rw [hm.2, hp.2, hL36 d]
      have: primrecSucc (dEqAdd D (S.w d) (S.δ d) u) = 0 := hL72 d
      rw [this]
      ring
    obtain ⟨hle, heq⟩ := w145227 hL35 hL61 hs (hL191 d) (S.ap d) (hf d) σ k
    obtain ⟨hI, hnI⟩ := hT (σ k) d
    constructor
    · intro hk
      rw [heq (by rw [hI hk]; exact hL160), hI hk]
    · intro hk
      obtain ⟨Y, hL25, w651264, w185478⟩ := hnI hk
      refine ⟨max Y _, ?_, hle.trans (max_le_max w651264 le_rfl), max_lt w185478 hL160⟩
      rcases max_choice Y (S.w d 2^49*dEqAdd D (S.w d) (S.δ d) u) with h | h <;> rw [h]
      · exact hL25
      · exact hL117
  · intro d
    rw [w847387, w847387]
    exact hE d
theorem w212302: primrecSucc (0: Γ) = 0 := by
  simp [primrecSucc]
theorem w380943: primrecSucc (1: Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl
theorem w596338 {a b: Γ} (ha: primrecSucc a = 0) (hb: primrecSucc b = 0): primrecSucc (a*b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [primrecSucc]
  rcases eq_or_ne b 0 with rfl | hL28
  · simp [primrecSucc]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hL28
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add] at ha hb ⊢
  linarith
theorem w830229 {a: Γ} (ha: primrecSucc a = 0): primrecSucc a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [primrecSucc]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  rw [← WithZero.coe_inv]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg] at ha ⊢
  linarith
theorem w157572 {a b: Γ} (ha: primrecSucc a = 0) (hb: primrecSucc b = 0): primrecSucc (a / b) = 0 := by
  rw [div_eq_mul_inv]
  exact w596338 ha (w830229 hb)
theorem w313926 {a: Γ} (ha: primrecSucc a = 0) (n: ℕ): primrecSucc (a^n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact w380943
  | succ n ih => rw [pow_succ]; exact w596338 ih ha
theorem w769234 {a b: Γ} (ha: primrecSucc a = 0) (hb: primrecSucc b = 0): primrecSucc (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption
theorem w939940 {a b: Γ} (ha: primrecSucc a = 0) (hb: primrecSucc b = 0): primrecSucc (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption
theorem w845083 {ι: Type} (s: Finset ι) (f: ι → Γ) (hf: ∀ i, primrecSucc (f i) = 0) :
    primrecSucc (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sup_empty]; exact w212302
  | cons a s _ ih =>
    rw [Finset.sup_cons]
    rcases le_total (f a) (s.sup f) with h | h
    · rw [sup_of_le_right h]; exact ih
    · rw [sup_of_le_left h]; exact hf a
theorem w649385 {F: Type} [Field F] {w: Valuation F Γ} (h0: ∀ g, primrecSucc (w g) = 0)
    (v: Fin 4 → F): primrecSucc (maxCoordinateValuation w v) = 0 :=
  w845083 _ _ fun i => h0 (v i)
theorem w073425 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} (h0: ∀ g, primrecSucc (w g) = 0) (v: Fin 4 → F) (i j: Fin 4) :
    primrecSucc (pp D w v i j) = 0 := by
  unfold pp
  exact w157572 (h0 _) (w313926 (w649385 h0 v) 2)
theorem w242023 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} (h0: ∀ g, primrecSucc (w g) = 0) (v: Fin 4 → F): primrecSucc (maxWronskianRatio D w v) = 0 := by
  unfold maxWronskianRatio
  exact w845083 _ _ fun c => w073425 D h0 v c.1 c.2
theorem w545554 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} (h0: ∀ g, primrecSucc (w g) = 0) (v: Fin 4 → F): primrecSucc (pairedWronskianRatio D w v) = 0 := by
  unfold pairedWronskianRatio
  exact w769234 (w073425 D h0 v 0 1) (w073425 D h0 v 2 3)
theorem w357896 {F: Type} [Field F] {w: Valuation F Γ} (h0: ∀ g, primrecSucc (w g) = 0)
    (v: Fin 4 → F): primrecSucc (smallerPairValuationRatio w v) = 0 := by
  unfold smallerPairValuationRatio
  exact w157572 (w939940 (w769234 (h0 _) (h0 _))
    (w769234 (h0 _) (h0 _))) (w649385 h0 v)
theorem w972842 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} (δ: F → F) (h0: ∀ g, primrecSucc (w g) = 0) (v: Fin 4 → F) :
    primrecSucc (matrixIdentityEqToP D w δ v) = 0 := by
  unfold matrixIdentityEqToP
  exact w157572 (h0 _) (w313926 (w649385 h0 v) 4)
theorem w329653 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} (δ: F → F) (h0: ∀ g, primrecSucc (w g) = 0) (v: Fin 4 → F) :
    primrecSucc (Arithmetic.LevelSeven.maxNonnegative D w δ v) = 0 := by
  unfold Arithmetic.LevelSeven.maxNonnegative
  split_ifs
  · exact w596338 (h0 _) (w313926 (w649385 h0 v) 3)
  · exact w972842 D δ h0 v
  · exact w972842 D δ h0 _
theorem w562722 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} (δ: F → F) (h0: ∀ g, primrecSucc (w g) = 0)
    (v: Fin 4 → F): primrecSucc (Arithmetic.LevelSeven.maxNonnegative_2 D w δ v) = 0 := by
  have e := w242023 D h0 v
  have n := w545554 D h0 v
  have s := w357896 h0 v
  have j := w329653 D δ h0 v
  have a := w649385 h0 v
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  refine w769234 (w769234 ?_ ?_) (w769234 ?_ ?_)
  · exact w313926 (w596338 e n) 7
  · exact w313926 (w157572 (w596338
      (w313926 (w157572 (h0 _) a) 7) (w313926 e 2))
      (w313926 s 5)) 7
  · exact w596338 (w313926 (w596338 s e) 6)
      (w313926 j 8)
  · exact w313926 j 14
theorem w012290 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} (δ: F → F) (h0: ∀ g, primrecSucc (w g) = 0)
    (v: Fin 4 → F): primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ v) = 0 := by
  unfold Arithmetic.LevelSeven.dEqAdd
  split_ifs
  · exact w562722 D δ h0 _
  · exact w313926 (w769234 (w242023 D h0 v)
      (w845083 _ _ fun k => w972842 D δ h0 _)) 14
theorem w033386 {a b: Γ} (ha: a ≠ 0) (h: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  have hb: b ≠ 0 := fun e => ha (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy: Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h
theorem w786162 {a b: Γ} (hb: b ≠ 0) (h: logLeNatAbs a < logLeNatAbs b): a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr (not_le.mp fun hyx => ?_)
  have hyx' : Multiplicative.toAdd y ≤ Multiplicative.toAdd x := hyx
  rcases (Prod.Lex.le_iff).mp hyx' with h' | ⟨h', _⟩
  · exact absurd h (not_lt.mpr h'.le)
  · exact absurd h (not_lt.mpr h'.le)
theorem w193171 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (hl: logLeNatAbs a = logLeNatAbs b)
    (ho: primrecSucc a = primrecSucc b): a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  have hxy: x = y :=
    Multiplicative.toAdd.injective (ofLex.injective (Prod.ext hl ho))
  rw [hxy]
theorem w158265 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir): S.w d 2 < 1 := by
  by_cases h2: (2: F) = 0
  · rw [h2, map_zero]
    exact zero_lt_one
  have h0: S.finsuppStrictBound 2 ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr h2
  have hs: S.finsuppStrictBound 2 < 1 := S.small
  have hL165: (1: Γ) ≠ 0 := one_ne_zero
  have hl: logLeNatAbs (S.finsuppStrictBound 2) < logLeNatAbs 1 := by
    rcases (w033386 h0 hs.le).lt_or_eq with h | h
    · exact h
    · exact absurd (w193171 h0 hL165 h (by rw [S.hPrimrecSuccEqZero, w380943])) hs.ne
  apply w786162 hL165
  rw [S.size]
  exact hl
theorem w700817 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) {X X' : F}
    (h: w X ≤ w X'): isUnitIffEval w v X ≤ isUnitIffEval w v X' := by
  have key: ∀ E: F, isUnitIffEval w v E = (w (∏ i, v i)^2*w E^7 / w (v 0))^7 := by
    intro E
    rw [isUnitIffEval, map_div₀, map_mul, map_pow, map_pow]
  rw [key, key, div_eq_mul_inv, div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _) 7
theorem w791022 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) (σ: Perm (Fin 4)) (E: F)
    (hE: GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E) :
    (σ 0 ∈ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E = dEqAdd D S.finsuppStrictBound S.δ0 u) ∧
      (σ 0 ∉ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E < dEqAdd D S.finsuppStrictBound S.δ0 u) := by
  have hL308 := w376705 hS σ
  obtain ⟨hL, hs, hB, hF0, hF, ⟨-, hT⟩, hM, -⟩ := hS
  obtain ⟨-, w607907, -, w670323, w315391, -⟩ := hL
  have hL122: SubMatrixRelEqCases D (u ∘ σ) := hL308.2.1
  obtain ⟨-, -, d, -, -⟩ := w615454 S u hM
  have hnl := w670323 K F D u hs (S.w d) (S.δ d) (q d) (w158265 S d) (S.ap d) (hF d)
  have hex: ∃ c: Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      GamEquivCondition D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h0, h1⟩ := hnl.1 (σ 0)
    exact ⟨(τ, E'), h0, h1⟩
  have hL335: normedFieldEqNorm D (S.w d) (S.δ d) (q d) u (σ 0) =
      isUnitIffEval (S.w d) (u ∘ hex.choose.1) hex.choose.2 := by
    unfold normedFieldEqNorm
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hc0, hL34⟩ := hex.choose_spec
  set c := hex.choose.1 with hc
  set E' := hex.choose.2 with w656409
  have hL114: (σ⁻¹*c) 0 = 0 := by
    simp [Perm.mul_apply, hc0]
  have hcomp: (u ∘ σ) ∘ ⇑(σ⁻¹*c) = u ∘ c := by
    funext x
    simp
  have hL49 := w315391 K F D (u ∘ σ) hL122 S q0 q hB hF0 hF d (σ⁻¹*c) E E' hL114 hE
    (by rw [hcomp]; exact hL34)
  have hsy := w607907 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hF0
  rw [hsy.2.1 σ] at hL49
  have hL17: dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := hsy.1
  have hL152: primrecSucc (dEqAdd D S.finsuppStrictBound S.δ0 u) = 0 := w012290 D S.δ0 S.hPrimrecSuccEqZero u
  have hL129: S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u < dEqAdd D S.finsuppStrictBound S.δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.mpr hL17) (pow_lt_one₀ zero_le S.small (by norm_num))
  have hL209 := lt_of_le_of_lt hL49 hL129
  set y := (∏ i, (u ∘ σ) i)^2*E' ^ 7 / (u ∘ σ) 0 with hy
  have e1: (∏ i, (u ∘ c) i)^2*E' ^ 7 / (u ∘ c) 0 = y := by
    rw [hy, Function.comp_apply, Function.comp_apply, hc0]
    congr 3
    exact (Equiv.prod_comp c u).trans (Equiv.prod_comp σ u).symm
  have hL178: normedFieldEqNorm D (S.w d) (S.δ d) (q d) u (σ 0) = S.w d (y^7) := by
    rw [hL335, isUnitIffEval, e1, map_pow]
  have hy0: isUnitIffEval S.finsuppStrictBound (u ∘ σ) E' = S.finsuppStrictBound (y^7) := by
    rw [isUnitIffEval, map_pow]
  have hL153: logLeNatAbs (S.finsuppStrictBound (y^7)) = logLeNatAbs (S.w d (y^7)) := (S.size d _).symm
  have hL36: primrecSucc (S.finsuppStrictBound (y^7)) = 0 := S.hPrimrecSuccEqZero _
  have hmax: isUnitIffEval S.finsuppStrictBound (u ∘ σ) E ≤ max (isUnitIffEval S.finsuppStrictBound (u ∘ σ) E') (isUnitIffEval S.finsuppStrictBound (u ∘ σ) (E - E')) := by
    have h: S.finsuppStrictBound E ≤ max (S.finsuppStrictBound E') (S.finsuppStrictBound (E - E')) := by
      calc S.finsuppStrictBound E = S.finsuppStrictBound (E' + (E - E')) := by rw [add_sub_cancel]
        _ ≤ _ := S.finsuppStrictBound.map_add _ _
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (w700817 _ _ h)
    · exact le_max_of_le_right (w700817 _ _ h)
  constructor
  · intro hk
    have w573381: S.w d (y^7) = dEqAdd D S.finsuppStrictBound S.δ0 u := by
      rw [← hL178]
      exact (hT (σ 0) d).1 hk
    have hL1: S.finsuppStrictBound (y^7) ≠ 0 := by
      have h1: S.w d (y^7) ≠ 0 := by rw [w573381]; exact hL17
      exact (S.finsuppStrictBound).ne_zero_iff.mpr ((S.w d).ne_zero_iff.mp h1)
    have heq: isUnitIffEval S.finsuppStrictBound (u ∘ σ) E' = dEqAdd D S.finsuppStrictBound S.δ0 u := by
      rw [hy0]
      exact w193171 hL1 hL17 (by rw [hL153, w573381]) (by rw [hL36, hL152])
    have hL330: S.finsuppStrictBound (E - E') < S.finsuppStrictBound E' := by
      by_contra hL21
      have h2 := w700817 S.finsuppStrictBound (u ∘ σ) (not_lt.mp hL21)
      rw [heq] at h2
      exact absurd hL209 (not_lt.mpr h2)
    have hL146: S.finsuppStrictBound E = S.finsuppStrictBound E' := S.finsuppStrictBound.map_eq_of_sub_lt hL330
    rw [← heq]
    exact le_antisymm (w700817 _ _ hL146.le) (w700817 _ _ hL146.ge)
  · intro hk
    obtain ⟨Y, hL25, w482259, w297935⟩ := (hT (σ 0) d).2 hk
    rw [hL178] at w482259
    have h1: isUnitIffEval S.finsuppStrictBound (u ∘ σ) E' < dEqAdd D S.finsuppStrictBound S.δ0 u := by
      rw [hy0]
      by_cases hz: S.w d (y^7) = 0
      · have h7: y^7 = 0 := (S.w d).zero_iff.mp hz
        rw [h7, map_zero]
        exact zero_lt_iff.mpr hL17
      · have hL175: Y ≠ 0 := fun h => hz (le_antisymm (h ▸ w482259) zero_le)
        have hL236: logLeNatAbs Y < logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
          rcases (w033386 hL175 w297935.le).lt_or_eq with h | h
          · exact h
          · exact absurd (w193171 hL175 hL17 h (by rw [hL25, hL152])) w297935.ne
        apply w786162 hL17
        rw [hL153]
        exact lt_of_le_of_lt (w033386 hz w482259) hL236
    exact lt_of_le_of_lt hmax (max_lt h1 hL209)
theorem w033151 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) :
    ∀ i j, i ≠ j → S.finsuppStrictBound (u i) < maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u := by
  intro a b hab ha
  obtain ⟨-, hs, -, -, -, -, ⟨i, j, hi, hc⟩, -⟩ := hS
  by_contra hL28
  have hb: S.finsuppStrictBound (u b) < maxCoordinateValuation S.finsuppStrictBound u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ b)) hL28
  have hL39: u i ≠ 0 := hs.ne i
  have hpos: 0 < S.finsuppStrictBound (u i) := zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr hL39)
  have small: ∀ x: F, S.finsuppStrictBound x < maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (x / u i) < 1 := fun x hx => by
    rw [map_div₀, div_lt_one₀ hpos, hi]
    exact hx
  have hia: i ≠ a := fun h => ha.ne (h ▸ hi)
  have hib: i ≠ b := fun h => hb.ne (h ▸ hi)
  by_cases hji: j = i
  · apply hc 1
    rw [hji, div_self hL39, map_one, sub_self, map_zero]
    exact zero_lt_one
  by_cases hL104: j = a
  · apply hc 0
    rw [map_zero, sub_zero, hL104]
    exact small _ ha
  by_cases hL108: j = b
  · apply hc 0
    rw [map_zero, sub_zero, hL108]
    exact small _ hb
  have hu: ∀ a b i j: Fin 4, a ≠ b → i ≠ a → i ≠ b → j ≠ i → j ≠ a → j ≠ b →
      (Finset.univ: Finset (Fin 4)) = {j, i, a, b} := by decide
  have hsum := hs.eq
  rw [hu a b i j hab hia hib hji hL104 hL108, Finset.sum_insert (by simp [hji, hL104, hL108]),
    Finset.sum_insert (by simp [hia, hib]), Finset.sum_pair hab] at hsum
  apply hc (-1)
  have e: u j / u i - algebraMap K F (-1) = -(u a+u b) / u i := by
    rw [map_neg, map_one, sub_neg_eq_add, eq_div_iff hL39, add_mul, div_mul_cancel₀ _ hL39]
    linear_combination hsum
  rw [e]
  apply small
  rw [Valuation.map_neg]
  exact (S.finsuppStrictBound).map_add_lt ha hb
theorem w451635 {N a b c x y: Γ} (hN: 0 < N) (hb: b ≤ N) (hc: c ≤ N)
    (h: N*x ≤ b*y): a*c*x^7 ≤ a*b*y^7 := by
  have hxy: x ≤ y := by
    have h2: N*x ≤ N*y := h.trans (by gcongr)
    exact le_of_mul_le_mul_left h2 hN
  calc a*c*x^7 = a*(c*x)*x^6 := by rw [pow_succ' x 6]; ac_rfl
    _ ≤ a*(N*x)*y^6 := by gcongr
    _ ≤ a*(b*y)*y^6 := by gcongr
    _ = a*b*y^7 := by rw [pow_succ' y 6]; ac_rfl
theorem w727260 {F: Type} [Field F] (w: Valuation F Γ) {N: Γ}
    {a a' c c' x x' y y' : F} (hN: 0 < N) (ha: w a ≤ N) (ha' : w a' ≤ N) (hc: w c ≤ N)
    (hc' : w c' ≤ N) (h0: a+a' + c+c' = 0) (h1: a*x+a' * x' + c*y+c' * y' = 0)
    (hs: w (a+a') = N) :
    w (a*c*(x - y)^7) ≤ max (w (a*a' * (x - x')^7)) (w (c*c' * (y - y')^7)) := by
  have e: (a+a')*(x - y) = a' * (x - x')+c' * (y - y') := by
    linear_combination h1 - y*h0
  have h2: N*w (x - y) ≤ max (w a' * w (x - x')) (w c' * w (y - y')) := by
    rw [← hs, ← map_mul, e, ← map_mul, ← map_mul]
    exact w.map_add _ _
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp h2 with h | h
  · exact le_max_of_le_left (w451635 hN ha' hc h)
  · rw [mul_comm (w a) (w c)]
    exact le_max_of_le_right (w451635 hN hc' ha h)
theorem w431003 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (w: Valuation F Γ) (hs: SubMatrixRelEqCases D u) (i j: Fin 4) :
    pp D w u i j = w (u i*u j*(D (u i) / u i - D (u j) / u j)^7) / maxCoordinateValuation w u^2 := by
  have hi := hs.ne i
  have hj := hs.ne j
  have e: subringIdentity D (u i / u j) = D (u i) / u i - D (u j) / u j := by
    unfold subringIdentity
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold pp
  rw [e]
theorem w458291 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (w: Valuation F Γ) (hs: SubMatrixRelEqCases D u) (h: w (u 0+u 1) = maxCoordinateValuation w u) :
    maxWronskianRatio D w u ≤ pairedWronskianRatio D w u := by
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hN: 0 < maxCoordinateValuation w u :=
    (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))).trans_le (hle 0)
  have h0: u 0+u 1+u 2+u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hl: ∀ i, u i*(D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hs.ne i)
  have h1: D (u 0)+D (u 1)+D (u 2)+D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h0, map_zero]
  have hL99: ∀ a a' c c' : Fin 4, u a+u a' + u c+u c' = 0 →
      D (u a)+D (u a')+D (u c)+D (u c') = 0 → w (u a+u a') = maxCoordinateValuation w u →
      pp D w u a c ≤ max (pp D w u a a') (pp D w u c c') := by
    intro a a' c c' e0 e1 e2
    have k := w727260 w (x := D (u a) / u a) (x' := D (u a') / u a')
      (y := D (u c) / u c) (y' := D (u c') / u c') hN (hle a) (hle a') (hle c) (hle c') e0
      (by rw [hl, hl, hl, hl]; exact e1) e2
    rw [w431003 D u w hs, w431003 D u w hs, w431003 D u w hs]
    rcases le_max_iff.mp k with k | k
    · exact le_max_of_le_left (div_le_div_of_nonneg_right k zero_le)
    · exact le_max_of_le_right (div_le_div_of_nonneg_right k zero_le)
  have h' : w (u 1+u 0) = maxCoordinateValuation w u := by rwa [add_comm]
  have hL80: pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
  have hL96: pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
  have hL103: pp D w u 1 0 ≤ pairedWronskianRatio D w u := w407444 D w u 0 1 ▸ hL80
  have hL137: pp D w u 3 2 ≤ pairedWronskianRatio D w u := w407444 D w u 2 3 ▸ hL96
  have hL158: pp D w u 0 2 ≤ pairedWronskianRatio D w u := (hL99 0 1 2 3 h0 h1 h).trans (max_le hL80 hL96)
  have w061671: pp D w u 0 3 ≤ pairedWronskianRatio D w u :=
    (hL99 0 1 3 2 (by linear_combination h0) (by linear_combination h1) h).trans
      (max_le hL80 hL137)
  have hL212: pp D w u 1 2 ≤ pairedWronskianRatio D w u :=
    (hL99 1 0 2 3 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le hL103 hL96)
  have hL151: pp D w u 1 3 ≤ pairedWronskianRatio D w u :=
    (hL99 1 0 3 2 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le hL103 hL137)
  have hL340: pp D w u 2 0 ≤ pairedWronskianRatio D w u := w407444 D w u 0 2 ▸ hL158
  have hL237: pp D w u 3 0 ≤ pairedWronskianRatio D w u := w407444 D w u 0 3 ▸ w061671
  have hL339: pp D w u 2 1 ≤ pairedWronskianRatio D w u := w407444 D w u 1 2 ▸ hL212
  have hL233: pp D w u 3 1 ≤ pairedWronskianRatio D w u := w407444 D w u 1 3 ▸ hL151
  have pd: ∀ i, pp D w u i i ≤ pairedWronskianRatio D w u := fun i => by
    rw [w431003 D u w hs]
    simp
  unfold maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  exacts [pd 0, hL80, hL158, w061671, hL103, pd 1, hL212, hL151, hL340, hL339, pd 2, hL96, hL237, hL233, hL137, pd 3]
theorem w599454 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (w: Valuation F Γ) (hs: SubMatrixRelEqCases D u) (hz: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (h1: ∀ i j, i ≠ j → w (u i) < maxCoordinateValuation w u → w (u j) = maxCoordinateValuation w u): ∀ i, w (u i) = maxCoordinateValuation w u := by
  intro i
  by_contra hL325
  have hi: w (u i) < maxCoordinateValuation w u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)) hL325
  refine hz.not_ge (w458291 D u w hs ?_)
  have h0: u 0+u 1 = -(u 2+u 3) := by
    have := hs.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have key: ∀ a b: Fin 4, a ≠ b → w (u a) < maxCoordinateValuation w u → w (u a+u b) = maxCoordinateValuation w u := by
    intro a b hab ha
    have hb := h1 a b hab ha
    rw [← hb] at ha ⊢
    exact w.map_add_eq_of_lt_right ha
  fin_cases i
  · exact key 0 1 (by decide) hi
  · rw [add_comm]
    exact key 1 0 (by decide) hi
  · rw [h0, Valuation.map_neg]
    exact key 2 3 (by decide) hi
  · rw [h0, Valuation.map_neg, add_comm]
    exact key 3 2 (by decide) hi
theorem w675135 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {g h: F} (hg: g ≠ 0) (hh: h ≠ 0): subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w680264 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (w: Valuation F Γ) (hs: SubMatrixRelEqCases D u) (hz: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hu: ∀ i, w (u i) = maxCoordinateValuation w u): CondSuccCondition D w u := by
  have hN: 0 < maxCoordinateValuation w u := by
    rw [← hu 0]
    exact zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))
  have hpp: ∀ i j, pp D w u i j = w (subringIdentity D (u i) - subringIdentity D (u j))^7 := fun i j => by
    unfold pp
    rw [w675135 D (hs.ne i) (hs.ne j), map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  suffices h: w (u 0+u 1) < maxCoordinateValuation w u from ⟨hz, by rwa [hu 1], by rwa [hu 3]⟩
  by_contra hL21
  rw [not_lt] at hL21
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hD: D (u 0)+D (u 1)+D (u 2)+D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hL: ∀ i, u i*subringIdentity D (u i) = D (u i) := fun i => by
    unfold subringIdentity
    exact mul_div_cancel₀ _ (hs.ne i)
  have key: (u 0+u 1)*(subringIdentity D (u 1) - subringIdentity D (u 3)) =
      -(u 0*(subringIdentity D (u 0) - subringIdentity D (u 1))+u 2*(subringIdentity D (u 2) - subringIdentity D (u 3))) := by
    linear_combination hD - subringIdentity D (u 3)*hsum+hL 0+hL 1+hL 2+hL 3
  obtain ⟨M, hM⟩ : ∃ M, M = max (w (subringIdentity D (u 0) - subringIdentity D (u 1))) (w (subringIdentity D (u 2) - subringIdentity D (u 3))) :=
    ⟨_, rfl⟩
  have hL24: w (subringIdentity D (u 0) - subringIdentity D (u 1)) ≤ M := hM ▸ le_max_left _ _
  have h23: w (subringIdentity D (u 2) - subringIdentity D (u 3)) ≤ M := hM ▸ le_max_right _ _
  have h13: w (subringIdentity D (u 1) - subringIdentity D (u 3)) ≤ M := by
    have h1: w ((u 0+u 1)*(subringIdentity D (u 1) - subringIdentity D (u 3))) ≤ maxCoordinateValuation w u*M := by
      rw [key, Valuation.map_neg]
      refine w.map_add_le ?_ ?_
      · rw [map_mul, hu 0]
        exact mul_le_mul_of_nonneg_left hL24 hN.le
      · rw [map_mul, hu 2]
        exact mul_le_mul_of_nonneg_left h23 hN.le
    rw [map_mul] at h1
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right hL21 zero_le).trans h1) hN
  have h3: ∀ i, w (subringIdentity D (u i) - subringIdentity D (u 3)) ≤ M := fun i => by
    fin_cases i
    · have e: subringIdentity D (u 0) - subringIdentity D (u 3) =
          (subringIdentity D (u 0) - subringIdentity D (u 1))+(subringIdentity D (u 1) - subringIdentity D (u 3)) := by ring
      show w (subringIdentity D (u 0) - subringIdentity D (u 3)) ≤ M
      rw [e]
      exact w.map_add_le hL24 h13
    · exact h13
    · exact h23
    · show w (subringIdentity D (u 3) - subringIdentity D (u 3)) ≤ M
      rw [sub_self, map_zero]
      exact zero_le
  have hL29: ∀ i j, w (subringIdentity D (u i) - subringIdentity D (u j)) ≤ M := fun i j => by
    have e: subringIdentity D (u i) - subringIdentity D (u j) =
        (subringIdentity D (u i) - subringIdentity D (u 3)) - (subringIdentity D (u j) - subringIdentity D (u 3)) := by ring
    rw [e]
    exact w.map_sub_le (h3 i) (h3 j)
  have hL288: M^7 ≤ pairedWronskianRatio D w u := by
    unfold pairedWronskianRatio
    rw [hpp, hpp, hM]
    rcases le_total (w (subringIdentity D (u 0) - subringIdentity D (u 1))) (w (subringIdentity D (u 2) - subringIdentity D (u 3))) with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  refine absurd hz (not_lt.mpr ?_)
  unfold maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  rw [hpp]
  exact (pow_le_pow_left₀ zero_le (hL29 _ _) 7).trans hL288
theorem w398978 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (hl: logLeNatAbs a = logLeNatAbs b) (h: a ≤ b) :
    primrecSucc b ≤ primrecSucc a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy: Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h
theorem w997390 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a / b) = primrecSucc a - primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_div]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_div, ofLex_sub,
    Prod.snd_sub]
  ring
theorem w732867 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (u: Fin 4 → F) (hu: ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) (hM: MatrixAlgCondition u S) :
    (Function.support fun d => primrecSucc (maxCoordinateValuation (S.w d) u)).Finite ∧ ∑ᶠ d, primrecSucc (maxCoordinateValuation (S.w d) u) < 0 := by
  obtain ⟨i, j, d0, hi, w579870⟩ := w615454 S u hM
  have hL39: u i ≠ 0 := by
    intro h
    simp [h, primrecSucc] at w579870
  have u0: ∀ k, u k ≠ 0 := fun k =>
    (S.finsuppStrictBound).ne_zero_iff.mp (by rw [hu k, ← hu i]; exact (S.finsuppStrictBound).ne_zero_iff.mpr hL39)
  have finsuppStrictBound: ∀ d k, S.w d (u k) ≠ 0 := fun d k => (S.w d).ne_zero_iff.mpr (u0 k)
  have hex: ∀ d, ∃ k, maxCoordinateValuation (S.w d) u = S.w d (u k) := fun d => by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    exact ⟨k, hk⟩
  have hle: ∀ d k, primrecSucc (maxCoordinateValuation (S.w d) u) ≤ primrecSucc (S.w d (u k)) := fun d k => by
    have h1: S.w d (u k) ≤ maxCoordinateValuation (S.w d) u :=
      Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
    obtain ⟨l, hl⟩ := hex d
    rw [hl] at h1 ⊢
    refine w398978 (finsuppStrictBound d k) (finsuppStrictBound d l) ?_ h1
    rw [S.size, S.size, hu k, hu l]
  have hU: (⋃ k, {d | primrecSucc (S.w d (u k)) ≠ 0}).Finite :=
    Set.finite_iUnion fun k => S.fin (u k)
  have hsub: (Function.support fun d => primrecSucc (maxCoordinateValuation (S.w d) u)) ⊆
      ⋃ k, {d | primrecSucc (S.w d (u k)) ≠ 0} := by
    intro d hd
    obtain ⟨l, hl⟩ := hex d
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    rw [Function.mem_support, hl] at hd
    exact hd
  refine ⟨hU.subset hsub, ?_⟩
  have hlt: primrecSucc (maxCoordinateValuation (S.w d0) u) < primrecSucc (S.w d0 (u j)) := by
    rw [map_div₀, w997390 (finsuppStrictBound d0 j) (finsuppStrictBound d0 i)] at w579870
    have := hle d0 i
    omega
  have hT: (insert d0 (⋃ k, {d | primrecSucc (S.w d (u k)) ≠ 0})).Finite := hU.insert d0
  have h1: (Function.support fun d => primrecSucc (maxCoordinateValuation (S.w d) u)) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    exact hsub.trans (Set.subset_insert _ _)
  have h2: (Function.support fun d => primrecSucc (S.w d (u j))) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    intro d hd
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, hd⟩)
  rw [← S.sum (u j), finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  exact Finset.sum_lt_sum (fun d _ => hle d j)
    ⟨d0, hT.mem_toFinset.mpr (Set.mem_insert _ _), hlt⟩
theorem w099434 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {g h: F} (hg: g ≠ 0)
    (hh: h ≠ 0) :
    S.finsuppStrictBound (jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h) ≤ max (S.finsuppStrictBound (subringIdentity D g)) (S.finsuppStrictBound (subringIdentity D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2: (2: F) ≠ 0 := by
    have: (2: F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have key: ∀ x: F, x ≠ 0 → S.finsuppStrictBound ((S.δ d x - S.δ0 x - φ*D x) / (2*x)) ≤ 1 := by
    intro x hx
    have hx2: S.finsuppStrictBound (2*x) ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr (mul_ne_zero h2 hx)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hx2), map_mul]
    simpa using hφ x
  have e: jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ*D g) / (2*g)*subringIdentity D h -
        (S.δ d h - S.δ0 h - φ*D h) / (2*h)*subringIdentity D g := by
    unfold jjImpl symbol subringIdentity
    field_simp
    ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key g hg)) (le_max_right _ _)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key h hh)) (le_max_left _ _)
theorem w034367 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {g h k: F}
    (hg: g ≠ 0) (hh: h ≠ 0) (hk: k ≠ 0) :
    w (jjImpl D δ (g*h) k - jjImpl D δ g k - jjImpl D δ h k) ≤ w (subringIdentity D k) := by
  have hm := hA.mul g h
  have e: jjImpl D δ (g*h) k - jjImpl D δ g k - jjImpl D δ h k =
      (δ (g*h) - g*δ h - h*δ g)*subringIdentity D k / (2*(g*h)) := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hp: 0 < w (2*(g*h)) :=
    zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 (mul_ne_zero hg hh)))
  rw [e, map_div₀, div_le_iff₀ hp, map_mul, mul_comm (w (subringIdentity D k)), map_mul, map_mul]
  exact mul_le_mul_left (by simpa using hm) _
theorem w212269 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring
theorem w576605 {a: Γ} (ha: a ≠ 0) (n: ℕ): primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [primrecSucc]
    rfl
  | succ n ih =>
    rw [pow_succ, w212269 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring
theorem w845417 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (ho: primrecSucc a = primrecSucc b) (h: a < b) :
    logLeNatAbs a < logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy: Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho h.ne
theorem w128401 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h: logLeNatAbs a < logLeNatAbs b): a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact (Prod.Lex.lt_iff).mpr (Or.inl h)
theorem w513572 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) {x y: F} (h: S.finsuppStrictBound x < S.finsuppStrictBound y) (d: S.Dir) :
    S.w d x < S.w d y := by
  have hy: y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx: x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine w128401 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact w845417 ((S.finsuppStrictBound).ne_zero_iff.mpr hx) ((S.finsuppStrictBound).ne_zero_iff.mpr hy)
    (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h
theorem w400068 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) {x y: F} (h: S.finsuppStrictBound (x - y) < S.finsuppStrictBound y)
    (d: S.Dir): S.w d x = S.w d y := by
  have h' := w513572 S h d
  calc S.w d x = S.w d ((x - y)+y) := by rw [sub_add_cancel]
    _ = S.w d y := (S.w d).map_add_eq_of_lt_right h'
theorem w141496 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, w (u i) = maxCoordinateValuation w u)
    (hL3: maxCoordinateValuation w u ≠ 0) (i j: Fin 4): pp D w u i j = w (subringIdentity D (u i / u j))^7 := by
  unfold pp
  rw [map_mul, map_mul, map_pow]
  simp only [hu]
  rw [← pow_two, mul_div_cancel_left₀ _ (pow_ne_zero 2 hL3)]
theorem w531876 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) {u: Fin 4 → F} (hL1: ∀ i, u i ≠ 0)
    (hN: CondSuccCondition D S.finsuppStrictBound u) (d: S.Dir): CondSuccCondition D (S.w d) u := by
  obtain ⟨hz, h1, h3⟩ := hN
  refine ⟨?_, w513572 S h1 d, w513572 S h3 d⟩
  have hpos: ∀ w: Valuation F Γ, 0 < maxCoordinateValuation w u^2 := fun w => by
    refine pow_pos ((zero_lt_iff.mpr (w.ne_zero_iff.mpr (hL1 0))).trans_le ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.finsuppStrictBound u c.1 c.2)
  have hep: maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u c.1 c.2 := hc
  have step: ∀ i j, pp D S.finsuppStrictBound u i j ≤ pairedWronskianRatio D S.finsuppStrictBound u →
      pp D (S.w d) u i j < pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    have h0: pp D S.finsuppStrictBound u i j < pp D S.finsuppStrictBound u c.1 c.2 := by
      rw [← hep]
      exact hij.trans_lt hz
    unfold pp at h0 ⊢
    rw [div_lt_div_iff_of_pos_right (hpos _)] at h0 ⊢
    exact w513572 S h0 d
  have hd: pp D (S.w d) u c.1 c.2 ≤ maxWronskianRatio D (S.w d) u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  exact (max_lt (step 0 1 (le_max_left _ _)) (step 2 3 (le_max_right _ _))).trans_le hd
theorem w730814 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hz: pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (hu: ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u)
    (hN: CondSuccCondition D S.finsuppStrictBound u): maxNonnegative D S.finsuppStrictBound S.δ0 u^14 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
  obtain ⟨L, hs, hb, w029106, hf, hT, hM, -⟩ := hS
  obtain ⟨-, hL35, hL133, -, -, -⟩ := L
  have hL1 := hs.ne
  have hL24: u 0+u 1 ≠ 0 := hs.off 0 1 (by decide)
  have hL3: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    rw [← hu 0]
    exact (S.finsuppStrictBound).ne_zero_iff.mpr (hL1 0)
  have hL128: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL90: ∀ d, S.w d 2 < 1 := fun d => by
    have := w513572 S (x := 2) (y := 1) (by rwa [map_one]) d
    rwa [map_one] at this
  obtain ⟨hL304, -, hL106⟩ := hL35 K F D u hs S.finsuppStrictBound S.δ0 q0 hL128 S.subgroupEquivIdentity w029106
  have hL6 := hL106 hz
  have hL256: maxNonnegative D S.finsuppStrictBound S.δ0 u^14 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 u := by
    unfold maxNonnegative_2
    exact le_max_of_le_right (le_max_right _ _)
  by_contra hlt
  have hle: dEqAdd D S.finsuppStrictBound S.δ0 u ≤ maxNonnegative D S.finsuppStrictBound S.δ0 u^14 := not_lt.mp hlt
  have hL174: maxNonnegative D S.finsuppStrictBound S.δ0 u^14 = dEqAdd D S.finsuppStrictBound S.δ0 u := le_antisymm (hL256.trans_eq hL6.symm) hle
  have hL19: maxNonnegative D S.finsuppStrictBound S.δ0 u ≠ 0 := by
    have hL278: maxNonnegative D S.finsuppStrictBound S.δ0 u^14 ≠ 0 := hL174 ▸ hL304
    exact fun h => hL278 (by rw [h]; norm_num)
  have hL95: smallerPairValuationRatio S.finsuppStrictBound u = 1 := by
    unfold smallerPairValuationRatio
    rw [hu 0, hu 1, hu 2, hu 3, max_self, min_self, div_self hL3]
  have hL324: maxWronskianRatio D S.finsuppStrictBound u*pairedWronskianRatio D S.finsuppStrictBound u ≤ maxNonnegative D S.finsuppStrictBound S.δ0 u^2 := by
    have hL135: (maxWronskianRatio D S.finsuppStrictBound u*pairedWronskianRatio D S.finsuppStrictBound u)^7 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 u := by
      unfold maxNonnegative_2
      exact le_max_of_le_left (le_max_left _ _)
    have h: (maxWronskianRatio D S.finsuppStrictBound u*pairedWronskianRatio D S.finsuppStrictBound u)^7 ≤ (maxNonnegative D S.finsuppStrictBound S.δ0 u^2)^7 := by
      rw [← pow_mul]
      exact hL135.trans (hL6.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have hL293: (S.finsuppStrictBound (u 0+u 1) / maxCoordinateValuation S.finsuppStrictBound u)^7*maxWronskianRatio D S.finsuppStrictBound u^2 ≤ maxNonnegative D S.finsuppStrictBound S.δ0 u^2 := by
    have hz2: ((S.finsuppStrictBound (u 0+u 1) / maxCoordinateValuation S.finsuppStrictBound u)^7*maxWronskianRatio D S.finsuppStrictBound u^2 / smallerPairValuationRatio S.finsuppStrictBound u^5)^7 ≤
        maxNonnegative_2 D S.finsuppStrictBound S.δ0 u := by
      unfold maxNonnegative_2
      exact le_max_of_le_left (le_max_right _ _)
    rw [hL95, one_pow, div_one] at hz2
    have h: ((S.finsuppStrictBound (u 0+u 1) / maxCoordinateValuation S.finsuppStrictBound u)^7*maxWronskianRatio D S.finsuppStrictBound u^2)^7 ≤
        (maxNonnegative D S.finsuppStrictBound S.δ0 u^2)^7 := by
      rw [← pow_mul]
      exact hz2.trans (hL6.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have hL16: maxWronskianRatio D S.finsuppStrictBound u ≠ 0 := (zero_le.trans_lt hz).ne'
  have hB1: S.finsuppStrictBound (u 0+u 1) / maxCoordinateValuation S.finsuppStrictBound u < 1 := by
    rw [div_lt_one₀ (zero_lt_iff.mpr hL3), ← hu 1]
    exact hN.2.1
  have hB0: S.finsuppStrictBound (u 0+u 1) / maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := div_ne_zero ((S.finsuppStrictBound).ne_zero_iff.mpr hL24) hL3
  have hc1: (S.finsuppStrictBound (u 0+u 1) / maxCoordinateValuation S.finsuppStrictBound u)^7*maxWronskianRatio D S.finsuppStrictBound u < maxNonnegative D S.finsuppStrictBound S.δ0 u := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    have hp: 0 < (S.finsuppStrictBound (u 0+u 1) / maxCoordinateValuation S.finsuppStrictBound u)^7*maxWronskianRatio D S.finsuppStrictBound u^2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ hL16))
    calc ((S.finsuppStrictBound (u 0+u 1) / maxCoordinateValuation S.finsuppStrictBound u)^7*maxWronskianRatio D S.finsuppStrictBound u)^2
        = (S.finsuppStrictBound (u 0+u 1) / maxCoordinateValuation S.finsuppStrictBound u)^7 *
          ((S.finsuppStrictBound (u 0+u 1) / maxCoordinateValuation S.finsuppStrictBound u)^7*maxWronskianRatio D S.finsuppStrictBound u^2) := by
          rw [mul_pow, pow_two ((S.finsuppStrictBound (u 0+u 1) / maxCoordinateValuation S.finsuppStrictBound u)^7), mul_assoc]
      _ < (S.finsuppStrictBound (u 0+u 1) / maxCoordinateValuation S.finsuppStrictBound u)^7*maxWronskianRatio D S.finsuppStrictBound u^2 :=
          mul_lt_of_lt_one_left hp (pow_lt_one₀ zero_le hB1 (by norm_num))
      _ ≤ maxNonnegative D S.finsuppStrictBound S.δ0 u^2 := hL293
  have hL216: pairedWronskianRatio D S.finsuppStrictBound u < maxNonnegative D S.finsuppStrictBound S.δ0 u := by
    rcases eq_or_ne (pairedWronskianRatio D S.finsuppStrictBound u) 0 with h | h
    · rw [h]
      exact zero_lt_iff.mpr hL19
    · refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
      calc pairedWronskianRatio D S.finsuppStrictBound u^2 = pairedWronskianRatio D S.finsuppStrictBound u*pairedWronskianRatio D S.finsuppStrictBound u := pow_two _
        _ < maxWronskianRatio D S.finsuppStrictBound u*pairedWronskianRatio D S.finsuppStrictBound u := mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h)
        _ ≤ maxNonnegative D S.finsuppStrictBound S.δ0 u^2 := hL324
  have hP: S.finsuppStrictBound (∏ i, u i) = maxCoordinateValuation S.finsuppStrictBound u^4 := by
    rw [map_prod, Fin.prod_univ_four, hu, hu, hu, hu]
    simp only [pow_succ, pow_zero, one_mul]
  have hL124: maxNonnegative D S.finsuppStrictBound S.δ0 u = S.finsuppStrictBound ((∏ i, u i)*nonnegativeMaxNonnegative D S.δ0 u^7)*maxCoordinateValuation S.finsuppStrictBound u^3 := by
    unfold maxNonnegative
    rw [if_pos hN]
  have hL4: maxNonnegative D S.finsuppStrictBound S.δ0 u = S.finsuppStrictBound (u 3*nonnegativeMaxNonnegative D S.δ0 u)^7 := by
    rw [hL124, map_mul, map_pow, hP, map_mul, mul_pow, hu 3, mul_right_comm, ← pow_add]
  have hL284: ∀ i j, pp D S.finsuppStrictBound u i j ≤ maxWronskianRatio D S.finsuppStrictBound u := fun i j =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2) (Finset.mem_univ (i, j))
  have hL50: S.finsuppStrictBound ((u 0+u 1) / u 1)*S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) <
      S.finsuppStrictBound (u 3*nonnegativeMaxNonnegative D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← hL4, mul_pow, map_div₀, hu 1, ← w141496 D S.finsuppStrictBound u hu hL3 1 3]
    exact (mul_le_mul_right (hL284 1 3) _).trans_lt hc1
  have w759487: (u 0+u 1) / u 1*subringIdentity D ((u 0+u 1) / u 3) = -(u 2 / u 1)*subringIdentity D (u 2 / u 3) := by
    have h1 := hL1 1
    have h2 := hL1 2
    have h3 := hL1 3
    have hsum: u 0+u 1+u 2+u 3 = 0 := by
      have := hs.eq
      rwa [Fin.sum_univ_four] at this
    have hL298: D ((u 0+u 1) / u 3) = -D (u 2 / u 3) := by
      have e: (u 0+u 1) / u 3 = -(u 2 / u 3) - 1 := by
        field_simp
        linear_combination hsum
      rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold subringIdentity
    rw [hL298]
    field_simp
  have hL27: S.finsuppStrictBound ((u 0+u 1) / u 1)*S.finsuppStrictBound (subringIdentity D ((u 0+u 1) / u 3)) <
      S.finsuppStrictBound (u 3*nonnegativeMaxNonnegative D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← hL4, ← map_mul, w759487, map_mul, Valuation.map_neg, map_div₀, hu 1, hu 2, div_self hL3,
      one_mul, ← w141496 D S.finsuppStrictBound u hu hL3 2 3]
    exact (le_max_right _ _: pp D S.finsuppStrictBound u 2 3 ≤ pairedWronskianRatio D S.finsuppStrictBound u).trans_lt hL216
  have w694113: ∀ δ: F → F, u 3*nonnegativeMaxNonnegative D δ u =
      (u 0+u 1) / u 1*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3) := by
    intro δ
    have h1 := hL1 1
    have h3 := hL1 3
    unfold nonnegativeMaxNonnegative
    field_simp
  rw [w694113] at hL50 hL27
  have hL60: ∀ d, S.w d (nonnegativeMaxNonnegative D (S.δ d) u) = S.w d (nonnegativeMaxNonnegative D S.δ0 u) := by
    intro d
    have hd := w400068 S (x := u 3*nonnegativeMaxNonnegative D (S.δ d) u) (y := u 3*nonnegativeMaxNonnegative D S.δ0 u) ?_ d
    · rw [map_mul, map_mul] at hd
      exact mul_left_cancel₀ ((S.w d).ne_zero_iff.mpr (hL1 3)) hd
    · rw [w694113, w694113, ← mul_sub, map_mul]
      rcases le_max_iff.mp (w099434 S d (div_ne_zero (hL1 1) (hL1 3)) (div_ne_zero hL24 (hL1 3)))
        with h | h
      · exact (mul_le_mul_right h _).trans_lt hL50
      · exact (mul_le_mul_right h _).trans_lt hL27
  have hg: (∏ i, u i)*nonnegativeMaxNonnegative D S.δ0 u^7 ≠ 0 := by
    intro h
    apply hL19
    rw [hL124, h, map_zero, zero_mul]
  have hL29: ∀ d, 0 ≤ primrecSucc (S.w d ((∏ i, u i)*nonnegativeMaxNonnegative D S.δ0 u^7))+3*primrecSucc (maxCoordinateValuation (S.w d) u) := by
    intro d
    have hL143 := w531876 S hL1 hN d
    obtain ⟨hL303, -, w384879⟩ := hL35 K F D u hs (S.w d) (S.δ d) (q d) (hL90 d) (S.ap d) (hf d)
    have hL120 := w384879 hL143.1
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    have hnA: maxCoordinateValuation (S.w d) u = S.w d (u k) := hk
    have hL207: maxNonnegative D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i)*nonnegativeMaxNonnegative D S.δ0 u^7)*maxCoordinateValuation (S.w d) u^3 := by
      unfold maxNonnegative
      rw [if_pos hL143]
      simp only [map_mul, map_pow, hL60 d]
    have hG: (∏ i, u i)*nonnegativeMaxNonnegative D S.δ0 u^7*u k^3 ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (hL1 k))
    have hL205: maxNonnegative D (S.w d) (S.δ d) u = S.w d ((∏ i, u i)*nonnegativeMaxNonnegative D S.δ0 u^7*u k^3) := by
      rw [hL207, hnA, map_mul (S.w d) _ (u k^3), map_pow]
    have hL297: maxNonnegative D S.finsuppStrictBound S.δ0 u = S.finsuppStrictBound ((∏ i, u i)*nonnegativeMaxNonnegative D S.δ0 u^7*u k^3) := by
      rw [hL124, map_mul S.finsuppStrictBound _ (u k^3), map_pow, hu k]
    have hlg: logLeNatAbs (maxNonnegative D (S.w d) (S.δ d) u^14) = logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) := by
      rw [hL133 K F D u hs S q0 q hb w029106 hf d, hL205, ← map_pow, S.size, map_pow, ← hL297, hL174]
    have hL270: maxNonnegative D (S.w d) (S.δ d) u^14 ≤ dEqAdd D (S.w d) (S.δ d) u := by
      rw [hL120]
      unfold maxNonnegative_2
      exact le_max_of_le_right (le_max_right _ _)
    have hL199: maxNonnegative D (S.w d) (S.δ d) u ≠ 0 := by
      rw [hL205]
      exact (S.w d).ne_zero_iff.mpr hG
    have hL36 := w398978 (pow_ne_zero 14 hL199) hL303 hlg hL270
    have hfl: primrecSucc (dEqAdd D (S.w d) (S.δ d) u) = 0 := hT.1 d
    have hgd: S.w d ((∏ i, u i)*nonnegativeMaxNonnegative D S.δ0 u^7) ≠ 0 := (S.w d).ne_zero_iff.mpr hg
    have hnd: maxCoordinateValuation (S.w d) u ≠ 0 := by
      rw [hnA]
      exact (S.w d).ne_zero_iff.mpr (hL1 k)
    rw [hfl, w576605 hL199, hL207, w212269 hgd (pow_ne_zero 3 hnd),
      w576605 hnd] at hL36
    push_cast at hL36
    omega
  obtain ⟨hL292, w959942⟩ := w732867 S u hu hM
  have h3: (Function.support fun d => 3*primrecSucc (maxCoordinateValuation (S.w d) u)).Finite := by
    refine hL292.subset fun d hd => ?_
    simp only [Function.mem_support] at hd ⊢
    intro h
    exact hd (by rw [h, mul_zero])
  have hL279: ∑ᶠ d, (primrecSucc (S.w d ((∏ i, u i)*nonnegativeMaxNonnegative D S.δ0 u^7))+3*primrecSucc (maxCoordinateValuation (S.w d) u)) =
      3 * ∑ᶠ d, primrecSucc (maxCoordinateValuation (S.w d) u) := by
    rw [finsum_add_distrib (S.fin _) h3, S.sum, zero_add, mul_finsum]
  have hnn := finsum_nonneg hL29
  rw [hL279] at hnn
  omega
theorem w221181 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g*h) = subringIdentity D g+subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w832529 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w929119 {R x y: Γ} (hx: (x^2)^49 < R) (hy: (y^2)^49 < R) :
    (max x y^2)^49 < R := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact hy
  · rw [max_eq_left h]
    exact hx
theorem w109324 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hA: IsHomogeneousSubalgebraCondition 2 w δ): w (δ (-1)) ≤ w 2 := by
  have h0: δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have h1: w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
    exact this
  have h2 := hA.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, max_self, map_one, mul_one, h0] at h2
  simp only [Nat.cast_ofNat] at h2
  have e: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h2) h1
theorem w519415 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (hvw: ∀ i, w (v i) = w (v 3)): maxCoordinateValuation w v = w (v 3) :=
  le_antisymm (Finset.sup_le fun i _ => (hvw i).le)
    (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
theorem w585223 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (w573381: ∀ i, v i ≠ 0) (hvw: ∀ i, w (v i) = w (v 3)) (E: F) :
    isUnitIffEval w v E = w (v 3*E)^49 := by
  have hN: w (v 3) ≠ 0 := w.ne_zero_iff.mpr (w573381 3)
  have hC: w (v 0 / v 3*(v 1 / v 3)^2*(v 2 / v 3)^2) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self hN, one_pow, mul_one]
  have e: (∏ i, v i)^2*E^7 / v 0 =
      (v 3*E)^7*(v 0 / v 3*(v 1 / v 3)^2*(v 2 / v 3)^2) := by
    rw [Fin.prod_univ_four]
    have := w573381 0
    have := w573381 1
    have := w573381 2
    have := w573381 3
    field_simp
  unfold isUnitIffEval
  rw [e, Valuation.map_mul, Valuation.map_pow, hC, mul_one, ← pow_mul]
theorem w473849 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0)
    (hvw: ∀ i, w (v i) = w (v 3)) (hN: CondSuccCondition D w v) :
    maxNonnegative D w δ v = w ((v 0+v 1) / v 3*jjImpl D δ (v 1 / v 3) ((v 0+v 1) / v 3))^7 := by
  have hL272: w (v 3) ≠ 0 := w.ne_zero_iff.mpr (w573381 3)
  have hC: w (v 0 / v 1*(v 2 / v 1)*(v 3 / v 1)^4) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self hL272, one_pow, mul_one]
  have e: (∏ i, v i)*((v 0+v 1)*jjImpl D δ (v 1 / v 3) ((v 0+v 1) / v 3) / (v 1*v 3))^7 *
      v 3^3 = ((v 0+v 1) / v 3*jjImpl D δ (v 1 / v 3) ((v 0+v 1) / v 3))^7 *
      (v 0 / v 1*(v 2 / v 1)*(v 3 / v 1)^4) := by
    rw [Fin.prod_univ_four]
    have := w573381 0
    have := w573381 1
    have := w573381 2
    have := w573381 3
    field_simp
  unfold maxNonnegative nonnegativeMaxNonnegative
  rw [if_pos hN, w519415 w v hvw, ← Valuation.map_pow w (v 3) 3, ← Valuation.map_mul w, e,
    Valuation.map_mul, Valuation.map_pow, hC, mul_one]
theorem w968560 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) {b: F} (hb: b ≠ 0): w (b*jjImpl D δ (-1) b) ≤ w (D b) := by
  have e: b*jjImpl D δ (-1) b = -(δ (-1) / 2)*D b := by
    unfold jjImpl symbol
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  have hL251: 0 < w 2 := zero_lt_iff.mpr (w.ne_zero_iff.mpr h2)
  rw [e, Valuation.map_mul, Valuation.map_neg]
  refine mul_le_of_le_one_left' ?_
  rw [map_div₀, div_le_one₀ hL251]
  exact w109324 w δ hA
theorem w836475 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) {U V b: F} (hU: U ≠ 0) (hV: V ≠ 0) :
    (b^2*natDegreeIdentity D δ q (U*V) b+b*subringIdentity D (U*V)*(subringIdentity D b - subringIdentity D (U*V))) -
      (b^2*natDegreeIdentity D δ q U b+b*subringIdentity D U*(subringIdentity D b - subringIdentity D U)) =
    b^2*(natDegreeIdentity D δ q (U*V) b - natDegreeIdentity D δ q U b - natDegreeIdentity D δ q V b)+b^2*natDegreeIdentity D δ q V b +
      subringIdentity D V*(b*subringIdentity D b - 2*b*subringIdentity D U - b*subringIdentity D V) := by
  rw [w221181 D hU hV]
  ring
theorem w336760 {a p q r M: Γ} (hp: a*p ≤ M) (hq: a*q ≤ M)
    (hr: a*r ≤ M): a*max p (max q r) ≤ M := by
  rcases le_total p (max q r) with h | h
  · rw [max_eq_right h]
    rcases le_total q r with h' | h'
    · rw [max_eq_right h']
      exact hr
    · rw [max_eq_left h']
      exact hq
  · rw [max_eq_left h]
    exact hp
theorem w577623 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (u: Fin 4 → F) (R: Γ)
    (hL1: ∀ i, u i ≠ 0) (hu: ∀ i, w (u i) = w (u 3)) (hoff: u 0+u 1 ≠ 0)
    (hsum: u 0+u 1+u 2+u 3 = 0) (w503105: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q)
    (h2: (2: F) ≠ 0)
    (hL116: ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 → w (natDegreeIdentity D δ q (g*g') h - natDegreeIdentity D δ q g h -
      natDegreeIdentity D δ q g' h) ≤ w 2*max (size D w δ g h) (size D w δ g' h)^2)
    (hb: w (u 0+u 1) < w (u 3)) (hR: R ≠ 0)
    (hm: (max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3)))^2)^49 < R)
    (hJ1: (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))^2)^49 < R)
    (hL19: (w ((u 0+u 1) / u 3*jjImpl D δ (u 0 / u 3) ((u 0+u 1) / u 3))^2)^49 < R)
    (hX: w (u 3*(gam_3 D δ q (u ∘ swap 0 1) / u 1))^49 ≤ R) :
    w (u 3*(gam_3 D δ q u / u 0+gam_3 D δ q (u ∘ swap 0 1) / u 1))^49 < R := by
  obtain ⟨b, w860044⟩ : ∃ b, b = (u 0+u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨U, w119769⟩ : ∃ U, U = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨V, w885043⟩ : ∃ V, V = u 0 / u 1 := ⟨_, rfl⟩
  obtain ⟨x, w099048⟩ : ∃ x, x = u 1 / u 3 := ⟨_, rfl⟩
  have hL245 := hL1 0
  have hne1 := hL1 1
  have hne2 := hL1 2
  have hL65 := hL1 3
  have hL28: b ≠ 0 := by rw [w860044]; exact div_ne_zero hoff hL65
  have hL46: U ≠ 0 := by rw [w119769]; exact div_ne_zero (neg_ne_zero.mpr hne1) hL65
  have hV0: V ≠ 0 := by rw [w885043]; exact div_ne_zero hL245 hne1
  have hx0: x ≠ 0 := by rw [w099048]; exact div_ne_zero hne1 hL65
  have hN: w (u 3) ≠ 0 := w.ne_zero_iff.mpr hL65
  have unit: ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, hu i, hu j, div_self hN]
  have hwb: w b < 1 := by
    rw [w860044, map_div₀, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact hb
  have hL76: w b ≤ 1 := hwb.le
  have hL172: w 2 ≤ 1 := w503105.le
  have hbu: u 0 = b*u 3 - u 1 := by rw [w860044]; field_simp; ring
  have h1b: 1+b = -(u 2 / u 3) := by
    rw [w860044]
    field_simp
    linear_combination hsum
  have hL81: w (1+b) = 1 := by rw [h1b, Valuation.map_neg, unit]
  have hL355: 1+b ≠ 0 := by
    intro h
    rw [h, map_zero] at hL81
    exact zero_ne_one hL81
  obtain ⟨hL125, w651203⟩ : ∃ X, X = b^2*natDegreeIdentity D δ q U b+b*subringIdentity D U*(subringIdentity D b - subringIdentity D U) :=
    ⟨_, rfl⟩
  obtain ⟨hL32, w090455⟩ : ∃ X, X = b^2*natDegreeIdentity D δ q (U*V) b +
      b*subringIdentity D (U*V)*(subringIdentity D b - subringIdentity D (U*V)) := ⟨_, rfl⟩
  have hL333: gam_3 D δ q u = hL125 / (1+b)^2 := by
    rw [w651203, w860044, w119769]
    rfl
  have e0: (u ∘ swap (0: Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1: (u ∘ swap (0: Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have w694113: (u ∘ swap (0: Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3: Fin 4) ≠ 0 by decide)
      (show (3: Fin 4) ≠ 1 by decide)]
  have hL182: gam_3 D δ q (u ∘ swap 0 1) = hL32 / (1+b)^2 := by
    have hUV: U*V = -u 0 / u 3 := by rw [w119769, w885043]; field_simp
    rw [w090455, hUV, w860044]
    simp only [gam_3, e0, e1, w694113, add_comm (u 1) (u 0)]
  have hsplit: u 3*(gam_3 D δ q u / u 0+gam_3 D δ q (u ∘ swap 0 1) / u 1) =
      u 3 / u 0*(u 3 / u 1)*(u 1 / u 3*(hL125 - hL32)+b*hL32) / (1+b)^2 := by
    rw [hL333, hL182]
    field_simp
    rw [hbu]
    ring
  have hL250: w hL32^49 ≤ R := by
    have e: u 3*(gam_3 D δ q (u ∘ swap 0 1) / u 1) = u 3 / u 1*hL32 / (1+b)^2 := by
      rw [hL182]
      field_simp
    rw [e, map_div₀, Valuation.map_mul, unit, one_mul, Valuation.map_pow, hL81, one_pow,
      div_one] at hX
    exact hX
  obtain ⟨m, w358442⟩ : ∃ m, m = max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) := ⟨_, rfl⟩
  rw [← w358442] at hm
  have hwa: w (subringIdentity D V) ≤ m := by rw [w358442, w885043]; exact le_max_left _ _
  have hL329: D b = -(u 2 / u 3)*subringIdentity D (u 2 / u 3) := by
    have hb' : b = -1 - u 2 / u 3 := by linear_combination h1b
    have h23: u 2 / u 3 ≠ 0 := div_ne_zero hne2 hL65
    rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold subringIdentity
    field_simp
  have hL267: w (D b) ≤ m := by
    rw [hL329, Valuation.map_mul, Valuation.map_neg, unit, one_mul, w358442]
    exact le_max_right _ _
  have hL87: b*subringIdentity D b = D b := by
    unfold subringIdentity
    field_simp
  have hUx: U = -x := by rw [w119769, w099048, neg_div]
  have hL60: b*subringIdentity D x = -(u 0 / u 3*subringIdentity D (u 0 / u 1)+u 2 / u 3*subringIdentity D (u 2 / u 3)) := by
    have hu2: u 2 = -(u 0+u 1+u 3) := by linear_combination hsum
    have hD: D (u 2) = -(D (u 0)+D (u 1)+D (u 3)) := by
      conv_lhs => rw [hu2]
      rw [map_neg, map_add, map_add]
    have h2' : u 0+u 1+u 3 ≠ 0 := by
      intro h
      apply hne2
      rw [hu2, h, neg_zero]
    rw [w860044, w099048]
    unfold subringIdentity
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [hD, hu2]
    field_simp
    ring
  have hbe: w b*w (subringIdentity D U) ≤ m := by
    rw [hUx, w832529, ← Valuation.map_mul, hL60, Valuation.map_neg]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, w358442]
      exact le_max_left _ _
    · rw [Valuation.map_mul, unit, one_mul, w358442]
      exact le_max_right _ _
  rw [← w860044, ← w099048] at hJ1
  rw [← w860044] at hL19
  obtain ⟨M, w357003⟩ : ∃ M, M = max (max (w (b*jjImpl D δ x b)) (w (b*jjImpl D δ (u 0 / u 3) b))) m :=
    ⟨_, rfl⟩
  have hM: (M^2)^49 < R := by
    rw [w357003]
    exact w929119 (w929119 hJ1 hL19) hm
  have hmM: m ≤ M := by rw [w357003]; exact le_max_right _ _
  have hL179: w (b*jjImpl D δ x b) ≤ M := by
    rw [w357003]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hL285: w (b*jjImpl D δ (u 0 / u 3) b) ≤ M := by
    rw [w357003]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hL56: w (D b) ≤ M := le_trans hL267 hmM
  have hL74: ∀ g, w (b*g) ≤ w b*w (subringIdentity D b) → w (b*g) ≤ M := fun g h => by
    refine le_trans h ?_
    rw [← Valuation.map_mul, hL87]
    exact hL56
  have hL262: w (b*jjImpl D δ U b) ≤ M := by
    have em := w034367 D w δ hA h2 (neg_ne_zero.mpr one_ne_zero) hx0 hL28
    have hL231: b*jjImpl D δ U b = b*jjImpl D δ (-1) b+b*jjImpl D δ x b +
        b*(jjImpl D δ (-1*x) b - jjImpl D δ (-1) b - jjImpl D δ x b) := by
      rw [hUx, show -x = -1*x by ring]
      ring
    rw [hL231]
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ hL179) ?_
    · exact le_trans (w968560 D w δ hA h2 hL28) hL56
    · refine hL74 _ ?_
      rw [Valuation.map_mul]
      exact mul_le_mul' le_rfl em
  have hL196: w (b*jjImpl D δ V b) ≤ M := by
    have em := w034367 D w δ hA h2 hV0 hx0 hL28
    have hVx: u 0 / u 3 = V*x := by rw [w885043, w099048]; field_simp
    have hL344: b*jjImpl D δ V b = b*jjImpl D δ (u 0 / u 3) b - b*jjImpl D δ x b -
        b*(jjImpl D δ (V*x) b - jjImpl D δ V b - jjImpl D δ x b) := by
      rw [hVx]
      ring
    rw [hL344]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w hL285 hL179) ?_
    refine hL74 _ ?_
    rw [Valuation.map_mul]
    exact mul_le_mul' le_rfl em
  have hL180: w b*w (subringIdentity D b) ≤ M := by rw [← Valuation.map_mul, hL87]; exact hL56
  have hL50: w (b^2*(natDegreeIdentity D δ q (U*V) b - natDegreeIdentity D δ q U b - natDegreeIdentity D δ q V b)) ≤ M^2 := by
    have hl := hL116 U b V hL46 hL28 hV0
    have hsU: w b*size D w δ U b ≤ M := by
      unfold size
      refine w336760 ?_ ?_ hL180
      · rw [← Valuation.map_mul]; exact hL262
      · exact le_trans hbe hmM
    have hL238: w b*size D w δ V b ≤ M := by
      unfold size
      refine w336760 ?_ ?_ hL180
      · rw [← Valuation.map_mul]; exact hL196
      · exact le_trans (mul_le_of_le_one_left' hL76) (le_trans hwa hmM)
    have hmax: w b*max (size D w δ U b) (size D w δ V b) ≤ M := by
      rcases le_total (size D w δ U b) (size D w δ V b) with h | h
      · rw [max_eq_right h]; exact hL238
      · rw [max_eq_left h]; exact hsU
    rw [Valuation.map_mul, Valuation.map_pow]
    calc w b^2*w (natDegreeIdentity D δ q (U*V) b - natDegreeIdentity D δ q U b - natDegreeIdentity D δ q V b)
        ≤ w b^2*(w 2*max (size D w δ U b) (size D w δ V b)^2) := mul_le_mul' le_rfl hl
      _ ≤ w b^2*max (size D w δ U b) (size D w δ V b)^2 :=
          mul_le_mul' le_rfl (mul_le_of_le_one_left' hL172)
      _ = (w b*max (size D w δ U b) (size D w δ V b))^2 := by rw [mul_pow]
      _ ≤ M^2 := pow_le_pow_left' hmax 2
  have hL27: w (b^2*natDegreeIdentity D δ q V b) ≤ M^2 := by
    have hL242: b^2*natDegreeIdentity D δ q V b = (b*jjImpl D δ V b)^2+q V / V^2*(b*subringIdentity D b)^2 +
        q b*subringIdentity D V^2+b*subringIdentity D V*(b*subringIdentity D b) := by
      unfold natDegreeIdentity
      field_simp
    have hqV: w (q V / V^2) ≤ 1 := by
      rw [map_div₀, Valuation.map_pow,
        div_le_one₀ (pow_pos (zero_lt_iff.mpr (w.ne_zero_iff.mpr hV0)) 2)]
      exact hF.bound V
    have hqb: w (q b) ≤ 1 := le_trans (hF.bound b) (pow_le_one' hL76 2)
    rw [hL242, hL87]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [Valuation.map_pow]; exact pow_le_pow_left' hL196 2
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqV) (pow_le_pow_left' hL56 2)
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqb) (pow_le_pow_left' (le_trans hwa hmM) 2)
    · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
      exact mul_le_mul' (le_trans (mul_le_of_le_one_left' hL76) (le_trans hwa hmM)) hL56
  have hL132: w (subringIdentity D V*(b*subringIdentity D b - 2*b*subringIdentity D U - b*subringIdentity D V)) ≤ M^2 := by
    rw [Valuation.map_mul, pow_two]
    refine mul_le_mul' (le_trans hwa hmM) ?_
    rw [hL87]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w hL56 ?_) ?_
    · rw [mul_assoc, Valuation.map_mul, Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' hL172) (le_trans hbe hmM)
    · rw [Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' hL76) (le_trans hwa hmM)
  have hdiff: w (hL32 - hL125) ≤ M^2 := by
    rw [w090455, w651203, w836475 D δ q hL46 hV0]
    exact Valuation.map_add_le w (Valuation.map_add_le w hL50 hL27) hL132
  have hbound: w (u 3*(gam_3 D δ q u / u 0+gam_3 D δ q (u ∘ swap 0 1) / u 1)) ≤
      max (M^2) (w b*w hL32) := by
    rw [hsplit, map_div₀, Valuation.map_mul, Valuation.map_mul, unit, unit, one_mul, one_mul,
      Valuation.map_pow, hL81, one_pow, div_one]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, ← Valuation.map_neg, neg_sub]
      exact le_trans hdiff (le_max_left _ _)
    · rw [Valuation.map_mul]
      exact le_max_right _ _
  refine lt_of_le_of_lt (pow_le_pow_left' hbound 49) ?_
  rcases le_total (M^2) (w b*w hL32) with h | h
  · rw [max_eq_right h, mul_pow]
    calc w b^49*w hL32^49 ≤ w b^49*R := mul_le_mul' le_rfl hL250
      _ < R := mul_lt_of_lt_one_left (zero_lt_iff.mpr hR) (pow_lt_one₀ zero_le hwb (by norm_num))
  · rw [max_eq_left h]
    exact hM
theorem w459233 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hz: pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (hu: ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u)
    (hN: CondSuccCondition D S.finsuppStrictBound u) (hL4: maxNonnegative D S.finsuppStrictBound S.δ0 u^14 < dEqAdd D S.finsuppStrictBound S.δ0 u)
    (hJ' : maxNonnegative D S.finsuppStrictBound S.δ0 (u ∘ swap 0 1)^14 < dEqAdd D S.finsuppStrictBound S.δ0 u) :
    isUnitIffEval S.finsuppStrictBound u (gam_3 D S.δ0 q0 u / u 0+gam_3 D S.δ0 q0 (u ∘ swap 0 1) / u 1) <
      dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hS' := w376705 hS (swap 0 1)
  have hs' : SubMatrixRelEqCases D (u ∘ swap 0 1) := hS'.2.1
  have hF: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0 := hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hF
  have hL116 := hS.1.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hF
  have hnl := hS.1.2.2.2.1 K F D (u ∘ swap 0 1) hs' S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hF
  have hL17: dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := hsy.1
  have hL106: dEqAdd D S.finsuppStrictBound S.δ0 u = maxNonnegative_2 D S.finsuppStrictBound S.δ0 u := hsy.2.2 hz
  have hL254: dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ swap 0 1) = dEqAdd D S.finsuppStrictBound S.δ0 u := hsy.2.1 (swap 0 1)
  have h2: (2: F) ≠ 0 := by
    have: (2: F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3: ∀ i, S.finsuppStrictBound (u i) = S.finsuppStrictBound (u 3) := fun i => (hu i).trans (hu 3).symm
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hz' : pairedWronskianRatio D S.finsuppStrictBound (u ∘ swap 0 1) < maxWronskianRatio D S.finsuppStrictBound (u ∘ swap 0 1) := by
    rw [w748902, w847387]
    exact hz
  have hu' : ∀ i, S.finsuppStrictBound ((u ∘ swap 0 1) i) = maxCoordinateValuation S.finsuppStrictBound (u ∘ swap 0 1) := fun i => by
    rw [w641135]
    exact hu _
  have hN' : CondSuccCondition D S.finsuppStrictBound (u ∘ swap 0 1) := w680264 D _ S.finsuppStrictBound hs' hz' hu'
  have hL187: ∀ i, S.finsuppStrictBound ((u ∘ swap 0 1) i) = S.finsuppStrictBound ((u ∘ swap 0 1) 3) := fun i =>
    (hu' i).trans (hu' 3).symm
  have e: ∀ y: Γ, (y^2)^49 = (y^7)^14 := fun y => by rw [← pow_mul, ← pow_mul]
  have hL241: (maxWronskianRatio D S.finsuppStrictBound u*pairedWronskianRatio D S.finsuppStrictBound u)^7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [hL106]
    unfold maxNonnegative_2
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hm: (max (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3)))^2)^49 <
      dEqAdd D S.finsuppStrictBound S.δ0 u := by
    have hL3: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
      rw [← hu 0]
      exact S.finsuppStrictBound.ne_zero_iff.mpr (hs.ne 0)
    have hpp: ∀ i j, pp D S.finsuppStrictBound u i j = S.finsuppStrictBound (subringIdentity D (u i / u j))^7 := fun i j => by
      unfold pp
      rw [map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hL3)]
    have hle: max (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3)))^7 ≤ pairedWronskianRatio D S.finsuppStrictBound u := by
      unfold pairedWronskianRatio
      rw [hpp, hpp]
      rcases le_total (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_left _ _
    rw [e]
    refine lt_of_le_of_lt (pow_le_pow_left' hle 14) ?_
    by_cases h0: pairedWronskianRatio D S.finsuppStrictBound u = 0
    · rw [h0, zero_pow (by norm_num)]
      exact zero_lt_iff.mpr hL17
    · have hlt: pairedWronskianRatio D S.finsuppStrictBound u*pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u*pairedWronskianRatio D S.finsuppStrictBound u :=
        mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h0)
      have e2: pairedWronskianRatio D S.finsuppStrictBound u^14 = (pairedWronskianRatio D S.finsuppStrictBound u*pairedWronskianRatio D S.finsuppStrictBound u)^7 := by
        rw [← pow_two, ← pow_mul]
      rw [e2]
      exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hL241
  have hJ1: (S.finsuppStrictBound ((u 0+u 1) / u 3*jjImpl D S.δ0 (u 1 / u 3) ((u 0+u 1) / u 3))^2)^49 <
      dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [w473849 D S.finsuppStrictBound S.δ0 u hs.ne hu3 hN] at hL4
    rw [e]
    exact hL4
  have e0: (u ∘ swap (0: Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1: (u ∘ swap (0: Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have w694113: (u ∘ swap (0: Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3: Fin 4) ≠ 0 by decide)
      (show (3: Fin 4) ≠ 1 by decide)]
  have hL19: (S.finsuppStrictBound ((u 0+u 1) / u 3*jjImpl D S.δ0 (u 0 / u 3) ((u 0+u 1) / u 3))^2)^49 <
      dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [w473849 D S.finsuppStrictBound S.δ0 (u ∘ swap 0 1) hs'.ne hL187 hN', e0, e1, w694113, add_comm (u 1) (u 0)] at hJ'
    rw [e]
    exact hJ'
  have hL112: GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ swap 0 1) (gam_3 D S.δ0 q0 (u ∘ swap 0 1) / u 1) :=
    Or.inl ⟨hN', rfl⟩
  have hX := (hnl.2 _ hL112).1
  rw [w585223 S.finsuppStrictBound _ hs'.ne hL187, hL254, w694113] at hX
  rw [w585223 S.finsuppStrictBound u hs.ne hu3]
  exact w577623 D S.finsuppStrictBound S.δ0 q0 u _ hs.ne hu3 (hs.off 0 1 (by decide)) hsum S.small
    S.subgroupEquivIdentity hF h2 (fun g h g' hg hh hg' => (hL116 g h g' hg hh hg').1) hN.2.2 hL17 hm hJ1 hL19 hX
theorem w268150 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (hL33 hL57: F) (R: Γ)
    (hL24: w (u 0) = w (u 1)) (h0: isUnitIffEval w u hL33 = R) (hs: isUnitIffEval w u (hL33+hL57) < R) :
    isUnitIffEval w (u ∘ swap 0 1) hL57 = R := by
  have key: ∀ (v: Fin 4 → F) (E: F),
      isUnitIffEval w v E = (w (∏ i, v i)^2*w E^7 / w (v 0))^7 := by
    intro v E
    rw [isUnitIffEval, map_div₀, map_mul, map_pow, map_pow]
  have hlt: w (hL33+hL57) < w hL33 := by
    by_contra hL21
    have hle: w hL33 ≤ w (hL33+hL57) := not_lt.mp hL21
    refine absurd hs (not_lt.mpr ?_)
    rw [← h0, key, key, div_eq_mul_inv, div_eq_mul_inv]
    exact pow_le_pow_left' (mul_le_mul_left
      (mul_le_mul_right (pow_le_pow_left' hle 7) _) _) 7
  have hE: w hL57 = w hL33 := by
    have h1: w (hL57 - -hL33) < w (-hL33) := by
      rw [sub_neg_eq_add, add_comm, w.map_neg]
      exact hlt
    rw [w.map_eq_of_sub_lt h1, w.map_neg]
  have hp: ∏ i, (u ∘ swap 0 1) i = ∏ i, u i := Equiv.prod_comp (swap 0 1) u
  have hL315: (u ∘ swap (0: Fin 4) 1) 0 = u 1 := by
    rw [Function.comp_apply, swap_apply_left]
  rw [← h0, key, key, hp, hL315, hE, hL24]
theorem w419490 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hz: pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (h0: 0 ∈ I): 1 ∈ I := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hu := w599454 D u S.finsuppStrictBound hs hz (w033151 hS)
  have hN := w680264 D u S.finsuppStrictBound hs hz hu
  have hS' := w376705 hS (swap 0 1)
  have hz' : pairedWronskianRatio D S.finsuppStrictBound (u ∘ swap 0 1) < maxWronskianRatio D S.finsuppStrictBound (u ∘ swap 0 1) := by
    rw [w748902, w847387]
    exact hz
  have hs' : SubMatrixRelEqCases D (u ∘ swap 0 1) := hS'.2.1
  have hu' := w599454 D _ S.finsuppStrictBound hs' hz' (w033151 hS')
  have hN' := w680264 D _ S.finsuppStrictBound hs' hz' hu'
  have hL4 := w730814 hS hz hu hN
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have hL6: dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ swap 0 1) = dEqAdd D S.finsuppStrictBound S.δ0 u := hsy.2.1 (swap 0 1)
  have hJ' : maxNonnegative D S.finsuppStrictBound S.δ0 (u ∘ swap 0 1)^14 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [← hL6]
    exact w730814 hS' hz' hu' hN'
  have hP := w459233 hS hz hu hN hL4 hJ'
  have hL16: GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ⇑(1: Perm (Fin 4))) (gam_3 D S.δ0 q0 u / u 0) :=
    Or.inl ⟨hN, rfl⟩
  have n0: isUnitIffEval S.finsuppStrictBound u (gam_3 D S.δ0 q0 u / u 0) = dEqAdd D S.finsuppStrictBound S.δ0 u :=
    (w791022 hS 1 _ hL16).1 (by simpa using h0)
  have hL112: GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ⇑(swap (0: Fin 4) 1))
      (gam_3 D S.δ0 q0 (u ∘ swap 0 1) / u 1) := Or.inl ⟨hN', rfl⟩
  have n1 := w268150 S.finsuppStrictBound u _ _ _ ((hu 0).trans (hu 1).symm) n0 hP
  by_contra h1
  have := (w791022 hS (swap 0 1) _ hL112).2 (by simpa using h1)
  exact (ne_of_lt this) n1
def w114185 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ)
    (δ: F → F) (u: Fin 4 → F): Γ :=
  Finset.univ.sup fun k: Fin 4 => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)
theorem w297143 {γ γ' : Γ} (h0: γ ≠ 0) (hL2: γ' ≠ 0) (hl: logLeNatAbs γ = logLeNatAbs γ')
    (ho: primrecSucc γ = primrecSucc γ'): γ = γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hL2
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho
theorem w789752 {γ γ' : Γ} (hL2: γ' ≠ 0) (hl: logLeNatAbs γ < logLeNatAbs γ'): γ < γ' := by
  by_cases h0: γ = 0
  · rw [h0]
    exact zero_lt_iff.mpr hL2
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hL2
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl hl)
theorem w323286 {γ γ' : Γ} (h0: γ ≠ 0) (h: γ < γ') (ho: primrecSucc γ = primrecSucc γ') :
    logLeNatAbs γ < logLeNatAbs γ' := by
  have hL2: γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hL2
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy: Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases Prod.Lex.lt_iff.mp hxy with h1 | ⟨_, h1⟩
  · exact h1
  · exact absurd ho (ne_of_lt h1)
theorem w756398 {a b: Γ} (h: a^7 = b^7): a = b := by
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h
theorem w683882 {A N a b t: Γ} (hA: A ≠ 0) (hN: N ≠ 0) (hb: b ≠ 0)
    (ht: t < 1) (h: (A*a^7 / N)^7 ≤ t^49*(A*b^7 / N)^7): a < b := by
  by_contra hab
  rw [not_lt] at hab
  have hX: (A*b^7 / N)^7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero hA (pow_ne_zero _ hb)) hN)
  have h1: (A*b^7 / N)^7 ≤ (A*a^7 / N)^7 := by
    gcongr
    exact zero_le
  have h2: t^49*(A*b^7 / N)^7 < (A*b^7 / N)^7 := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hX) (pow_lt_one₀ zero_le ht (by norm_num))
  exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt h h2))
theorem w395276 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (σ: Perm (Fin 4)) (E: F) (hE: GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E) (hk: σ 0 ∈ I) :
    (∀ d, primrecSucc (S.w d ((∏ i, u i)^2*E^7 / u (σ 0))) = 0) ∧
      ∃ c: K, S.finsuppStrictBound ((∏ i, u i)^2*E^7 / u (σ 0) - algebraMap K F c) <
        S.finsuppStrictBound ((∏ i, u i)^2*E^7 / u (σ 0)) := by
  have hA := w376705 hS σ
  have hB := (w791022 hS σ E hE).1 hk
  obtain ⟨hL, hs, hb, w029106, hf, hT, -, -⟩ := hS
  have hL122: SubMatrixRelEqCases D (u ∘ σ) := hA.2.1
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL161 := hL.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity w029106
  have hL17: dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := hL161.1
  have hL69: ∀ ρ: Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  set f := (∏ i, u i)^2*E^7 / u (σ 0) with w059655
  have hBf: S.finsuppStrictBound f^7 = dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [← hB]
    unfold isUnitIffEval
    rw [hL69]
    rfl
  have hL64: S.finsuppStrictBound f ≠ 0 := fun h => hL17 (by rw [← hBf, h, zero_pow (by norm_num)])
  have hu: ∀ i, u i ≠ 0 := hs.ne
  have hL189: E ≠ 0 := by
    rintro rfl
    exact hL64 (by simp [f])
  have key: ∀ d, S.w d f = S.finsuppStrictBound f := by
    intro d
    have w573381 := (hT.2 (σ 0) d).1 hk
    have hex: ∃ c: Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        GamEquivCondition D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
      by_contra hL1
      unfold normedFieldEqNorm at w573381
      rw [dif_neg hL1] at w573381
      exact hL17 w573381.symm
    unfold normedFieldEqNorm at w573381
    rw [dif_pos hex] at w573381
    obtain ⟨hc0, w613851⟩ := hex.choose_spec
    set π := hex.choose.1 with hπ
    set E' := hex.choose.2 with hL34
    have hv' : S.w d ((∏ i, u i)^2*E' ^ 7 / u (σ 0))^7 = dEqAdd D S.finsuppStrictBound S.δ0 u := by
      rw [← w573381]
      unfold isUnitIffEval
      rw [hL69, Function.comp_apply, hc0]
    have hρ: (σ⁻¹*π) 0 = 0 := by
      simp [Perm.mul_apply, hc0]
    have hcomp: (u ∘ σ) ∘ ⇑(σ⁻¹*π) = u ∘ π := by
      ext i
      simp
    have hL49 := hL.2.2.2.2.1 K F D (u ∘ σ) hL122 S q0 q hb w029106 hf d (σ⁻¹*π) E E' hρ hE
      (by rw [hcomp]; exact w613851)
    rw [hL161.2.1 σ, ← hBf] at hL49
    unfold isUnitIffEval at hL49
    rw [hL69, Function.comp_apply] at hL49
    have hL79: S.w d E' = S.w d E := by
      by_cases hL140: E = E'
      · rw [hL140]
      have hL253: S.finsuppStrictBound (E - E') < S.finsuppStrictBound E := by
        refine w683882 (A := S.finsuppStrictBound ((∏ i, u i)^2)) (N := S.finsuppStrictBound (u (σ 0)))
          (t := S.finsuppStrictBound 2) ?_ ?_ ?_ h2 ?_
        · exact (S.finsuppStrictBound.ne_zero_iff).mpr (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
            fun i _ => hu i))
        · exact (S.finsuppStrictBound.ne_zero_iff).mpr (hu _)
        · exact (S.finsuppStrictBound.ne_zero_iff).mpr hL189
        · simpa only [f, map_div₀, map_mul, map_pow] using hL49
      have hl: logLeNatAbs (S.w d (E - E')) < logLeNatAbs (S.w d E) := by
        rw [S.size, S.size]
        exact w323286 ((S.finsuppStrictBound.ne_zero_iff).mpr (sub_ne_zero.mpr hL140)) hL253
          (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
      have hlt := w789752 ((S.w d).ne_zero_iff.mpr hL189) hl
      exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have h1: S.w d f = S.w d ((∏ i, u i)^2*E' ^ 7 / u (σ 0)) := by
      simp only [f, map_div₀, map_mul, map_pow, hL79]
    rw [h1]
    exact w756398 (hv'.trans hBf.symm)
  have hL36: ∀ d, primrecSucc (S.w d f) = 0 := fun d => by rw [key d, S.hPrimrecSuccEqZero]
  refine ⟨hL36, ?_⟩
  obtain ⟨ρ, hρ⟩ := S.scale f
  have hL114: algebraMap K F ρ ≠ 0 := fun h => hL64 (by rw [hρ, h, map_zero])
  have hg: ∀ d, S.w d (f / algebraMap K F ρ) ≤ 1 := by
    intro d
    have hd: S.w d (algebraMap K F ρ) = S.w d f := by
      rw [key d]
      refine w297143 ((S.w d).ne_zero_iff.mpr hL114) hL64 ?_ ?_
      · rw [S.size, hρ]
      · rw [S.const, S.hPrimrecSuccEqZero]
    rw [map_div₀, hd, div_self (by rw [key d]; exact hL64)]
  obtain ⟨c, hc⟩ := S.regular _ hg
  refine ⟨ρ*c, ?_⟩
  have he: f - algebraMap K F (ρ*c) =
      algebraMap K F ρ*(f / algebraMap K F ρ - algebraMap K F c) := by
    rw [map_mul]
    field_simp
  rw [he, map_mul, ← hρ]
  have := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr hL64)
  simpa using this
end w335994
end Arithmetic.LevelSeven
end
end

/- P.M53427 · DirectionalValuations.NeronKeyPermChoice -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w335994
theorem w137558 {γ γ' : Γ} (h0: γ ≠ 0) (h: γ ≤ γ') (hl: logLeNatAbs γ = logLeNatAbs γ') :
    primrecSucc γ' ≤ primrecSucc γ := by
  have hL2: γ' ≠ 0 := fun e => h0 (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hL2
  have hx: x ≤ y := WithZero.coe_le_coe.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy: Multiplicative.toAdd x ≤ Multiplicative.toAdd y := hx
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h
theorem w543949 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (d: S.Dir) :
    ∃ a, maxCoordinateValuation (S.w d) u = S.w d (u a) ∧ maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u a) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  refine ⟨a, ha, le_antisymm (Finset.sup_le fun k _ => ?_)
    (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ a))⟩
  have hk: u k / u a ≠ 0 := div_ne_zero (hu k) (hu a)
  have h1: S.w d (u k / u a) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr (hu a))), ← ha]
    exact Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
  have h2 := w042134 ((S.w d).ne_zero_iff.mpr hk) h1
  rw [S.size] at h2
  have h3 := w337596 (S.finsuppStrictBound.ne_zero_iff.mpr hk) h2 (S.hPrimrecSuccEqZero _)
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr (hu a)))] at h3
theorem w696831 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (i j: Fin 4) (h: pp D S.finsuppStrictBound u i j = maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir) :
    0 ≤ primrecSucc (pp D (S.w d) u i j) := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hE: maxWronskianRatio D (S.w d) u ≤ maxWronskianRatio D S.finsuppStrictBound u := hS.2.2.2.2.2.2.2 d
  have hle: pp D (S.w d) u i j ≤ pp D S.finsuppStrictBound u i j := by
    rw [h]
    exact le_trans (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (i, j))) hE
  obtain ⟨a, ha, ha0⟩ := w543949 S u hs.ne d
  have e1: pp D (S.w d) u i j = S.w d (u i*u j*subringIdentity D (u i / u j)^7 / u a^2) := by
    rw [pp, ha, map_div₀, map_pow (S.w d) (u a)]
  have e0: pp D S.finsuppStrictBound u i j = S.finsuppStrictBound (u i*u j*subringIdentity D (u i / u j)^7 / u a^2) := by
    rw [pp, ha0, map_div₀, map_pow S.finsuppStrictBound (u a)]
  by_cases hz: pp D (S.w d) u i j = 0
  · rw [hz]
    simp [primrecSucc]
  · have := w137558 hz hle (by rw [e1, e0, S.size])
    rwa [e0, S.hPrimrecSuccEqZero] at this
theorem w811224 {N a t M R x: Γ} (hN: N ≠ 0) (hx: x ≤ t*(N*M)^2)
    (hM: a*M^7 / N ≤ R) :
    ((N*N*a*N)^2*(x / (N*N^2))^7 / N)^7 ≤ t^49*R^14 := by
  have e: ((N*N*a*N)^2*(t*(N*M)^2 / (N*N^2))^7 / N)^7 =
      t^49*(a*M^7 / N)^14 := by
    field_simp
  refine le_trans ?_ (le_trans e.le (mul_le_mul_right (pow_le_pow_left' hM 14) _))
  simp only [div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right
    (pow_le_pow_left' (mul_le_mul_left hx _) 7) _) _) 7
theorem w170647 {N a R x y: Γ} (hx: a*x^7 / N ≤ R) (hy: a*y^7 / N ≤ R) :
    a*max x y^7 / N ≤ R := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
theorem w154220 (f: Fin 4 → Fin 4 → Γ) (hf: ∀ i j, f i j = f j i) (τ: Perm (Fin 4)) :
    ∃ j: Fin 3, max (f (τ 0) (τ 1)) (f (τ 2) (τ 3)) =
      max (f (swap 1 j.succ 0) (swap 1 j.succ 1)) (f (swap 1 j.succ 2) (swap 1 j.succ 3)) := by
  have key: ∀ a b c d: Fin 4, [a, b, c, d].Nodup → ∃ j: Fin 3,
      (s(a, b) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(c, d) = s(swap 1 j.succ 2, swap 1 j.succ 3)) ∨
      (s(c, d) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(a, b) = s(swap 1 j.succ 2, swap 1 j.succ 3)) := by
    decide
  have hs: ∀ a b c d: Fin 4, s(a, b) = s(c, d) → f a b = f c d := by
    intro a b c d h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hf _ _
  have hn: [τ 0, τ 1, τ 2, τ 3].Nodup :=
    List.Nodup.map τ.injective (show [(0: Fin 4), 1, 2, 3].Nodup by decide)
  obtain ⟨j, h | h⟩ := key (τ 0) (τ 1) (τ 2) (τ 3) hn
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2]⟩
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2, max_comm]⟩
theorem w097546 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) (h: NonnegativeMaxNonnegativeCondition D w (u ∘ σ)) :
    NonnegativeMaxNonnegativeCondition D w u := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := w154220 (pp D w u) (w407444 D w u) (σ*swap 1 i.succ)
  refine ⟨j, ?_⟩
  have e1: toFunInvFun i (u ∘ σ) = u ∘ ⇑(σ*swap 1 i.succ) := rfl
  have e2: toFunInvFun j u = u ∘ ⇑(swap 1 j.succ) := rfl
  rw [e1, w847387, pairedWronskianRatio, w210832, w210832, hj] at hi
  rw [e2, pairedWronskianRatio, w210832, w210832]
  exact hi
theorem w077983 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0)
    (h0: w (v 0) = maxCoordinateValuation w v) (h1: w (v 1) = maxCoordinateValuation w v) (h3: w (v 3) = maxCoordinateValuation w v)
    (hk: w (v 1^2*prodMemF D δ q v+v 0^2*prodMemF D δ q (v ∘ swap 0 1) -
        v 0*v 1*subringIdentity D (v 2 / v 3)*gam D v) ≤
      w 2*max (max (w (v 1)*size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0)*size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3*subringIdentity D (v 2 / v 3)))^2) :
    w ((∏ i, v i)^2*(prodMemF D δ q v / v 0+v 0*prodMemF D δ q (v ∘ swap 0 1) / v 1^2 -
      subringIdentity D (v 2 / v 3)*gam D v / v 1)^7 / v 0)^7 ≤
      w 2^49*max (maxWronskianRatio D w v) (w114185 D w δ v)^14 := by
  have hN: maxCoordinateValuation w v ≠ 0 := h0 ▸ w.ne_zero_iff.mpr (w573381 0)
  have ha: w (v 2) ≤ maxCoordinateValuation w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  have hP: w (∏ i, v i) = maxCoordinateValuation w v*maxCoordinateValuation w v*w (v 2)*maxCoordinateValuation w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have hpp: ∀ i j, pp D w v i j ≤ max (maxWronskianRatio D w v) (w114185 D w δ v) := fun i j =>
    le_max_of_le_left (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (i, j)))
  have hjk: ∀ k, matrixIdentityEqToP D w δ (v ∘ swap 0 k) ≤ max (maxWronskianRatio D w v) (w114185 D w δ v) := fun k =>
    le_max_of_le_right (Finset.le_sup (f := fun k: Fin 4 => matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 k))
      (Finset.mem_univ k))
  have hom: ∀ i, w (v 2) ≤ w (v i) →
      w (v 2)*w (subringIdentity D (v i / v 3))^7 / maxCoordinateValuation w v ≤ max (maxWronskianRatio D w v) (w114185 D w δ v) := by
    intro i hi
    refine le_trans ?_ (hpp i 3)
    have e: pp D w v i 3 = w (v i)*w (subringIdentity D (v i / v 3))^7 / maxCoordinateValuation w v := by
      rw [pp, map_mul, map_mul, map_pow, h3]
      field_simp
    rw [e, div_eq_mul_inv _ (maxCoordinateValuation w v), div_eq_mul_inv _ (maxCoordinateValuation w v)]
    exact mul_le_mul_left (mul_le_mul_left hi _) _
  have hL183: ∀ (k: Fin 4) (g: F), (v ∘ swap 0 k) 1 = g → (v ∘ swap 0 k) 2 = v 2 →
      (v ∘ swap 0 k) 3 = v 3 → w (v 2)*w (jjImpl D δ (g / v 3) (v 2 / v 3))^7 / maxCoordinateValuation w v ≤
        max (maxWronskianRatio D w v) (w114185 D w δ v) := by
    intro k g e1 e2 w694113
    refine le_trans (le_of_eq ?_) (hjk k)
    have hp: ∏ i, (v ∘ swap 0 k) i = ∏ i, v i := Equiv.prod_comp (swap 0 k) v
    rw [matrixIdentityEqToP, w641135, hp, e1, e2, w694113, map_mul, map_pow, hP]
    field_simp
  have hL217 := hom 0 (h0 ▸ ha)
  have w802905 := hom 1 (h1 ▸ ha)
  have w538570 := hom 2 le_rfl
  have hL299 := hL183 0 (v 1) rfl rfl rfl
  have hL255 := hL183 1 (v 0) rfl rfl rfl
  have hM := w170647 (w170647 (w170647 hL299 (w170647 w802905 w538570))
    (w170647 hL255 (w170647 hL217 w538570))) w538570
  rw [map_mul, h0, h1, h3, ← mul_max, ← mul_max] at hk
  have e: prodMemF D δ q v / v 0+v 0*prodMemF D δ q (v ∘ swap 0 1) / v 1^2 -
      subringIdentity D (v 2 / v 3)*gam D v / v 1 =
      (v 1^2*prodMemF D δ q v+v 0^2*prodMemF D δ q (v ∘ swap 0 1) -
        v 0*v 1*subringIdentity D (v 2 / v 3)*gam D v) / (v 0*v 1^2) := by
    have := w573381 0
    have := w573381 1
    field_simp
  rw [e, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_pow, hP, h0, h1]
  exact w811224 hN hk hM
theorem w810703 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hz: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) (σ: Perm (Fin 4))
    (h0: S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u) (h1: S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u)
    (h3: S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u) :
    S.finsuppStrictBound ((∏ i, u i)^2*(prodMemF D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0)*prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1)^2 -
      subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u (σ 1))^7 / u (σ 0))^7 ≤
      S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hs' : SubMatrixRelEqCases D (u ∘ σ) := by
    obtain ⟨i, j, hij⟩ := hs.atTopAlgebraMap
    exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩
  have hN := (w641135 S.finsuppStrictBound u σ).symm
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have hL60: v870906 := hS.1.1.2.2.1
  have hk := (hL60 K F D (u ∘ σ) hs' S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1 (h3.trans hN)).2
  have hb := w077983 D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) hs'.ne (h0.trans hN) (h1.trans hN)
    (h3.trans hN) hk
  have hR: dEqAdd D S.finsuppStrictBound S.δ0 u =
      max (maxWronskianRatio D S.finsuppStrictBound (u ∘ σ)) (w114185 D S.finsuppStrictBound S.δ0 (u ∘ σ))^14 := by
    rw [← hsy.2.1 σ, dEqAdd, dite_eq_right fun h => hz (w097546 D S.finsuppStrictBound u σ h)]
    rfl
  have hp: ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hR, ← hp]
  exact hb
def w357267 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (u: Fin 4 → F) (S: DualNumberInProof 2 K F D) (q0: F → F) (I: Set (Fin 4)): Prop :=
  ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u ∧
  (∀ (σ: Perm (Fin 4)) E, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E →
    (σ 0 ∈ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E = dEqAdd D S.finsuppStrictBound S.δ0 u) ∧
      (σ 0 ∉ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E < dEqAdd D S.finsuppStrictBound S.δ0 u)) ∧
  (∀ (σ: Perm (Fin 4)) E, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
    (∀ d, primrecSucc (S.w d ((∏ i, u i)^2*E^7 / u (σ 0))) = 0) ∧
      ∃ c: K, S.finsuppStrictBound ((∏ i, u i)^2*E^7 / u (σ 0) - algebraMap K F c) <
        S.finsuppStrictBound ((∏ i, u i)^2*E^7 / u (σ 0))) ∧
  (∀ i j, pp D S.finsuppStrictBound u i j = maxWronskianRatio D S.finsuppStrictBound u → ∀ d, 0 ≤ primrecSucc (pp D (S.w d) u i j)) ∧
  (∀ σ: Perm (Fin 4), S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u →
    S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u →
    S.finsuppStrictBound ((∏ i, u i)^2*(prodMemF D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0)*prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1)^2 -
      subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u (σ 1))^7 / u (σ 0))^7 ≤
      S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u) ∧
  w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u
structure Choice {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (u: Fin 4 → F) (S: DualNumberInProof 2 K F D) (q0: F → F) (I: Set (Fin 4)) where
  σ: Fin 4 → Perm (Fin 4)
  E: Fin 4 → F
  c: Fin 4 → K
  fix: ∀ k, σ k 0 = k
  w841413: ∀ k, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ k) (E k)
  coeffEqSupport: ∀ k ∈ I, S.finsuppStrictBound ((∏ i, u i)^2*E k^7 / u k - algebraMap K F (c k)) <
    S.finsuppStrictBound ((∏ i, u i)^2*E k^7 / u k)
def w479638 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F): Γ :=
  maxWronskianRatio D w u^4*maxCoordinateValuation w u^16
theorem w936297 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hM: w357267 u S q0 I): Nonempty (Choice u S q0 I) := by
  have hN := (hS.1.2.2.2.1 K F D u hS.2.1 S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1).1
  choose σ E hfix hL18 using hN
  have hc: ∀ k, ∃ c: K, k ∈ I →
      S.finsuppStrictBound ((∏ i, u i)^2*E k^7 / u k - algebraMap K F c) <
        S.finsuppStrictBound ((∏ i, u i)^2*E k^7 / u k) := by
    intro k
    by_cases hk: k ∈ I
    · obtain ⟨c, hc⟩ := (hM.2.2.1 (σ k) (E k) (hL18 k) (by rw [hfix k]; exact hk)).2
      rw [hfix k] at hc
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hc
  exact ⟨⟨σ, E, c, hfix, hL18, hc⟩⟩
def w401350 {F: Type} [Field F] (W: Valuation F Γ) (c T: Γ) (x: F): Prop :=
  W x^7*c ≤ T
theorem w557010 {F: Type} [Field F] {W: Valuation F Γ} {c T: Γ} {x y: F}
    (hx: w401350 W c T x) (hy: w401350 W c T y) :
    w401350 W c T (x+y) := by
  unfold w401350 at *
  rcases le_total (W x) (W y) with h | h
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx
theorem w147799 {F: Type} [Field F] {W: Valuation F Γ} {c T: Γ} {x: F}
    (hx: w401350 W c T x): w401350 W c T (-x) := by
  unfold w401350 at *
  rwa [Valuation.map_neg]
theorem w782841 {F: Type} [Field F] {W: Valuation F Γ} {c T: Γ} {x y: F}
    (hx: w401350 W c T x) (hy: w401350 W c T y) :
    w401350 W c T (x - y) := by
  rw [sub_eq_add_neg]
  exact w557010 hx (w147799 hy)
theorem w625535 {F: Type} [Field F] {W: Valuation F Γ} {c t T: Γ} {x: F}
    (ht: t < 1) (hT: T ≠ 0) (h: w401350 W c (t^7*T) x): W x^7*c < T :=
  lt_of_le_of_lt h (mul_lt_of_lt_one_left (zero_lt_iff.mpr hT)
    (pow_lt_one₀ zero_le ht (by norm_num)))
theorem w509434 {F: Type} [Field F] {W: Valuation F Γ} {c T: Γ} {x y: F}
    (hx: W x^7*c < T) (hy: W y^7*c < T): W (x+y)^7*c < T := by
  rcases le_total (W x) (W y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx
theorem w938115 {F: Type} [Field F] {W: Valuation F Γ} {c T: Γ} {x y: F}
    (hx: W x^7*c < T) (hy: W y^7*c < T): W (x - y)^7*c < T := by
  rw [sub_eq_add_neg]
  exact w509434 hx (by rwa [Valuation.map_neg])
theorem w466223 {F: Type} [Field F] (W: Valuation F Γ) {P Z w273140 ul: F} {N t e: Γ}
    (hN: N ≠ 0) (hL30: W w273140 = N) (hul: W ul ≤ N)
    (h: W (P^2*Z^7 / w273140)^7 ≤ t^49*e^14) :
    w401350 W (W P^2) (t^7*(e^2*N^8)) (ul*Z) := by
  have h1: W P^2*W Z^7 / N ≤ t^7*e^2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    have hL296: (t^7*e^2)^7 = t^49*e^14 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [hL296]
    rwa [map_div₀, map_mul, map_pow, map_pow, hL30] at h
  have h2: W P^2*W Z^7 ≤ t^7*e^2*N :=
    (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  unfold w401350
  calc W (ul*Z)^7*W P^2 = W ul^7*(W P^2*W Z^7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z^7)]
    _ ≤ N^7*(t^7*e^2*N) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hul 7) h2
    _ = t^7*(e^2*N^8) := by rw [pow_succ N 7]; ac_rfl
theorem w530408 {F: Type} [Field F] (W: Valuation F Γ) {P Z w273140 ul: F} {N e: Γ}
    (hN: N ≠ 0) (he: e ≠ 0) (hL30: W w273140 = N) (hul: W ul < N)
    (h: W (P^2*Z^7 / w273140)^7 ≤ e^14) :
    W (ul*Z)^7*W P^2 < e^2*N^8 := by
  have h1: W P^2*W Z^7 / N ≤ e^2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    rw [← pow_mul]
    rwa [map_div₀, map_mul, map_pow, map_pow, hL30] at h
  have h2: W P^2*W Z^7 ≤ e^2*N := (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  calc W (ul*Z)^7*W P^2 = W ul^7*(W P^2*W Z^7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z^7)]
    _ ≤ W ul^7*(e^2*N) := mul_le_mul' le_rfl h2
    _ < N^7*(e^2*N) := mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ hul zero_le (by norm_num))
        (zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he) hN))
    _ = e^2*N^8 := by rw [pow_succ N 7]; ac_rfl
theorem w944544 {t e N w353565 a b hL73 ub: Γ} (ha: hL73*a^7 ≤ e*N)
    (hb: ub*b^7 ≤ e*N) (hPa: w353565 ≤ N^3*hL73) (hPb: w353565 ≤ N^3*ub) :
    (t*a*b)^7*w353565^2 ≤ t^7*(e^2*N^8) := by
  calc (t*a*b)^7*w353565^2 = t^7*(a^7*b^7*(w353565*w353565)) := by
        rw [mul_pow, mul_pow, pow_two]; ac_rfl
    _ ≤ t^7*(a^7*b^7*(N^3*hL73*(N^3*ub))) := by gcongr
    _ = t^7*(N^3*N^3*((hL73*a^7)*(ub*b^7))) := by ac_rfl
    _ ≤ t^7*(N^3*N^3*((e*N)*(e*N))) := by gcongr
    _ = t^7*(e^2*N^8) := by
        rw [pow_two, show N^8 = N^3*N^3*N*N by
          rw [← pow_add, ← pow_succ, ← pow_succ]]
        ac_rfl
theorem w502615 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w840711 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (W: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (a: Fin 4)
    (ha: W (u a) = maxCoordinateValuation W u) :
    ∃ A: Fin 4 → F, (∀ i j, subringIdentity D (u i / u j) = A i - A j) ∧
      ∀ i, W (u i)*W (A i)^7 ≤ maxWronskianRatio D W u*maxCoordinateValuation W u := by
  refine ⟨fun i => subringIdentity D (u i / u a), fun i j => ?_, fun i => ?_⟩
  · simp only [w502615 D (hu _) (hu _)]
    ring
  · have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D W u c.1 c.2)
      (Finset.mem_univ (i, a))
    change pp D W u i a ≤ maxWronskianRatio D W u at h
    have hN: maxCoordinateValuation W u ≠ 0 := ha ▸ W.ne_zero_iff.mpr (hu a)
    rw [Arithmetic.LevelSeven.pp, map_mul, map_mul, map_pow, ha,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))] at h
    have h' : (W (u i)*W (subringIdentity D (u i / u a))^7)*maxCoordinateValuation W u ≤
        (maxWronskianRatio D W u*maxCoordinateValuation W u)*maxCoordinateValuation W u := by
      calc _ = W (u i)*maxCoordinateValuation W u*W (subringIdentity D (u i / u a))^7 := by ac_rfl
        _ ≤ maxWronskianRatio D W u*maxCoordinateValuation W u^2 := h
        _ = _ := by rw [pow_two]; ac_rfl
    exact le_of_mul_le_mul_right h' (zero_lt_iff.mpr hN)
theorem w124834 {F: Type} [Field F] (W: Valuation F Γ) (u: Fin 4 → F) (i: Fin 4) :
    W (∏ k, u k) ≤ maxCoordinateValuation W u^3*W (u i) := by
  have hle: ∀ k, W (u k) ≤ maxCoordinateValuation W u := fun k =>
    Finset.le_sup (f := fun k => W (u k)) (Finset.mem_univ k)
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i), map_mul, map_prod, mul_comm]
  refine mul_le_mul' ?_ le_rfl
  calc _ ≤ maxCoordinateValuation W u^(Finset.univ.erase i).card :=
        Finset.prod_le_pow_card _ _ _ fun k _ => hle k
    _ = _ := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
theorem w545007 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {I: Set (Fin 4)}
    (hM: w357267 u S q0 I): dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u^14 := by
  rw [Arithmetic.LevelSeven.dEqAdd, dite_eq_right_iff.mpr fun h => absurd h hM.1]
  exact congrArg (· ^ 14) (max_eq_left hM.2.2.2.2.2)
theorem w919797 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {w: Valuation F Γ} {u: Fin 4 → F} (hz: ¬ NonnegativeMaxNonnegativeCondition D w u)
    (σ: Perm (Fin 4)) (i: Fin 3): ¬ CondSuccCondition D w (toFunInvFun i (u ∘ σ)) := by
  intro hN
  apply hz
  apply w097546 D w u (σ*swap 1 i.succ)
  refine ⟨0, ?_⟩
  have e: toFunInvFun 0 (u ∘ ⇑(σ*swap 1 i.succ)) = toFunInvFun i (u ∘ σ) := by
    funext j
    simp [toFunInvFun]
  rw [e, w847387]
  have h := hN.1
  rwa [show toFunInvFun i (u ∘ σ) = u ∘ ⇑(σ*swap 1 i.succ) from rfl, w847387] at h
theorem w169964 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hz: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) (C: Choice u S q0 I) (σ: Perm (Fin 4)) (k: Fin 4)
    (hk: σ 0 = k) (hb: S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u) :
    S.finsuppStrictBound ((∏ i, u i)^2*(C.E k - prodMemF D S.δ0 q0 (u ∘ σ) / u k)^7 / u k)^7 ≤
      S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hL113: SubMatrixRelEqCases D (u ∘ C.σ k) := by
    obtain ⟨i, j, hij⟩ := hs.atTopAlgebraMap
    exact ⟨(Equiv.sum_comp (C.σ k) u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ ((C.σ k).injective.ne h), (C.σ k).symm i, (C.σ k).symm j,
      by simpa using hij⟩
  have hN := (hS.1.2.2.2.1 K F D (u ∘ C.σ k) hL113 S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity
    hS.2.2.2.1).2 (C.E k) (C.w841413 k)
  have hρ: ((C.σ k)⁻¹*σ) 0 = 0 := by
    rw [Perm.mul_apply, hk, Perm.inv_eq_iff_eq]
    exact (C.fix k).symm
  have w573381: (u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹*σ) = u ∘ σ := by
    funext i
    simp
  have hE: GamEquivCondition D S.finsuppStrictBound S.δ0 q0 ((u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹*σ))
      (prodMemF D S.δ0 q0 (u ∘ σ) / u k) := by
    rw [w573381]
    refine Or.inr ⟨w919797 hz σ, Or.inl ⟨?_, ?_⟩⟩
    · rw [w641135]
      simpa [hk] using hb
    · simp [hk]
  have h := hN.2 _ _ hρ hE
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  rw [hsy.2.1 (C.σ k)] at h
  unfold Arithmetic.LevelSeven.isUnitIffEval at h
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h
theorem w833847 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {I: Set (Fin 4)} (hM: w357267 u S q0 I) (C: Choice u S q0 I) (k: Fin 4) :
    S.finsuppStrictBound ((∏ i, u i)^2*C.E k^7 / u k)^7 ≤ maxWronskianRatio D S.finsuppStrictBound u^14 := by
  have h := hM.2.1 (C.σ k) (C.E k) (C.w841413 k)
  have h' : isUnitIffEval S.finsuppStrictBound (u ∘ C.σ k) (C.E k) ≤ dEqAdd D S.finsuppStrictBound S.δ0 u := by
    by_cases hk: C.σ k 0 ∈ I
    · exact (h.1 hk).le
    · exact (h.2 hk).le
  rw [w545007 hM] at h'
  unfold Arithmetic.LevelSeven.isUnitIffEval at h'
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h'
theorem w235057 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hM: w357267 u S q0 I) (C: Choice u S q0 I) {A: Fin 4 → F}
    (hA: ∀ i j, subringIdentity D (u i / u j) = A i - A j) (σ: Perm (Fin 4)) (k l m j: Fin 4)
    (h0: σ 0 = k) (h1: σ 1 = l) (h2: σ 2 = m) (h3: σ 3 = j)
    (hL67: S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u) (hL109: S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u)
    (hL311: S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u) :
    w401350 S.finsuppStrictBound (S.finsuppStrictBound (∏ i, u i)^2)
      (S.finsuppStrictBound 2^7*(maxWronskianRatio D S.finsuppStrictBound u^2*maxCoordinateValuation S.finsuppStrictBound u^8))
      (u l*C.E k+u k*C.E l - (A m - A j)*(A k - A l+A m - A j)) := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hN: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := hL67 ▸ S.finsuppStrictBound.ne_zero_iff.mpr (hs.ne k)
  have hR := w545007 hM
  have hle: ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have hY := hM.2.2.2.2.1 σ (by rw [h0]; exact hL67) (by rw [h1]; exact hL109)
    (by rw [h3]; exact hL311)
  have d1 := w169964 hS hM.1 C σ k h0 hL67
  have d2 := w169964 hS hM.1 C (σ*swap 0 1) l
    (by rw [Perm.mul_apply, swap_apply_left, h1]) hL109
  have hc: prodMemF D S.δ0 q0 (u ∘ ⇑(σ*swap 0 1: Perm (Fin 4))) =
      prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [hR] at hY d1 d2
  rw [hc] at d2
  rw [h0, h1, h2, h3] at hY
  have hg: gam D (u ∘ σ) = A k - A l+(A m - A j) := by
    simp only [gam, Function.comp_apply, h0, h1, h2, h3, hA]
  have e: u l*C.E k+u k*C.E l - (A m - A j)*(A k - A l+A m - A j) =
      u l*(prodMemF D S.δ0 q0 (u ∘ σ) / u k+u k*prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l^2 -
        subringIdentity D (u m / u j)*gam D (u ∘ σ) / u l) +
      u l*(C.E k - prodMemF D S.δ0 q0 (u ∘ σ) / u k) +
      u k*(C.E l - prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) := by
    rw [hg, hA m j]
    have := hs.ne k
    have := hs.ne l
    field_simp
    ring
  rw [e]
  exact w557010 (w557010
    (w466223 S.finsuppStrictBound hN hL67 (hle l) hY) (w466223 S.finsuppStrictBound hN hL67 (hle l) d1))
    (w466223 S.finsuppStrictBound hN hL109 (hle k) d2)
end w335994
end Arithmetic.LevelSeven
end
end
end
